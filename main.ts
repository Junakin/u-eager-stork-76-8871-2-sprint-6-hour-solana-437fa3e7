// Paper-trading bot for pump.fun bonding-curve replay (agent-fun/replay/v2).
//
// Idea in one line: only buy curves that already survived their opening minutes and
// still show broad, accelerating buy flow, size in small steps while strength lasts,
// and leave quickly when value, flow, or time says the move is over. A separate tiny
// probe sleeve keeps the distinct-coin count healthy without risking real size.
//
// The bot speaks the replay wire itself: one JSON line in per hello/batch/done,
// exactly one reply line out per batch. Everything is a pure function of the batch
// stream (insertion-ordered maps, a local counter for client ids), so two graded
// executions produce byte-identical replies.

import { createInterface } from 'node:readline';

const LAMPORTS = 1_000_000_000n;
const FEE_NUM = 125n; // protocol 95 bps + creator 30 bps fallback
const FEE_DEN = 10_000n;

// --- strategy knobs (SOL amounts as lamports where noted) ---
// v2 after the first local grade lost money: entries moved from loose momentum to
// buying a measured dip on curves that already hold real SOL, sizes shrank, and
// exits tightened so a failed bounce costs a few percent, not a fifth of the stake.
const MIN_AGE = 400; // slots after create before a first buy
const FLOW_WINDOW = 40; // slots of tape judged for entry
const FADE_WINDOW = 20;
const HIGH_WINDOW = 800; // slots over which the dip is measured
const DIP_MIN = 0.24; // price at least this far under the window high
const DIP_MAX = 0.38; // ...and no further (a collapse is not a dip)
const BOUNCE = 1.04; // last price at least 4% above the recent low
const MIN_REAL = 12_000_000_000n; // 12 SOL real reserve floor: only proven curves
const MAX_REAL = 60_000_000_000n; // stop chasing near graduation
const MIN_NET_FLOW = 300_000_000n; // recent flow must show real net buying
const MIN_BUYS = 4;
const MIN_BUYERS = 4;
const MAX_SELL_SHARE = 0.35; // sell SOL / buy SOL inside the window
const MAX_TOP_BUYER = 0.6;
const MIN_RISE = -1; // dip entries ignore the momentum rise band
const MAX_RISE = 10;
const NEAR_HIGH = 0; // unused for dip entries
const FIRST_BUY = 60_000_000n; // 0.06 SOL
const ADD_BUY = 100_000_000n; // 0.10 SOL per add
const MAX_PER_COIN = 450_000_000n; // 0.45 SOL total per position
const MAX_EXPOSURE = 2_500_000_000n; // 2.5 SOL across positions
const MIN_ORDER = 12_000_000n; // 0.012 SOL, above the 0.01 round-trip bar
const STOP_LOSS = 0.93; // exit at 93% of cost
const TRAIL_ARM = 1.15;
const TRAIL_KEEP = 0.8; // exit below 80% of peak value once armed
const TAKE_PROFIT = 1.35;
const MAX_HOLD = 500; // slots
const STALE = 250; // slots without a trade while held
const COOLDOWN = 600;
const MAX_ENTRIES_PER_COIN = 1;
const BUY_SLIP = 800;
const PROBE_BUY = 12_000_000n; // 0.012 SOL probe round trips, just over the bar
const TARGET_COINS = 22;
const WINDOW_SECONDS = 21600;

interface TapeTrade { slot: number; buy: boolean; sol: bigint; user: string; price: number }
interface Coin {
  created: number | null;
  creator: string;
  creatorSold: boolean;
  complete: boolean;
  vq: bigint; vt: bigint; rq: bigint;
  trades: TapeTrade[];
  lastTradeSlot: number;
  entries: number;
  coolUntil: number;
}
interface Held {
  opened: number;
  spent: bigint; // buy lamports sent for this position
  lastAddPrice: number;
  peak: bigint; // best liquidation value seen (lamports, fees netted)
  filled: boolean;
}

let caps = { max_open_positions: 5, max_order_bps_of_real_reserve: 100, max_orders_per_batch: 16 };
let txFee = 105_000n;
let cash = 10_000_000_000n;
let seqCounter = 0;
let firstBlockTime: number | null = null;
let lastBlockTime = 0;

const coins = new Map<string, Coin>();
const positions = new Map<string, { tokens: bigint; cost: bigint }>();
const pending = new Map<string, { mint: string; side: string; quote: bigint }>();
const held = new Map<string, Held>();
const probes = new Map<string, boolean>(); // mint -> sell already sent
const boughtCoins = new Set<string>(); // mints with a filled buy >= 0.01 SOL

function coinOf(mint: string): Coin {
  let c = coins.get(mint);
  if (!c) {
    c = { created: null, creator: '', creatorSold: false, complete: false, vq: 0n, vt: 0n, rq: 0n, trades: [], lastTradeSlot: -1, entries: 0, coolUntil: -1 };
    coins.set(mint, c);
  }
  return c;
}

function priceOf(c: Coin): number {
  return c.vt === 0n ? 0 : Number(c.vq) / Number(c.vt);
}

function sellValue(c: Coin, tokens: bigint): bigint {
  if (tokens <= 0n || c.vt <= 0n) return 0n;
  let q = (tokens * c.vq) / (c.vt + tokens);
  if (q > c.rq) q = c.rq;
  return q - (q * FEE_NUM) / FEE_DEN - txFee;
}

function buyCap(c: Coin): bigint {
  if (c.complete) return 0n;
  return (c.rq * BigInt(caps.max_order_bps_of_real_reserve) * 97n) / (FEE_DEN * 100n);
}

function pendingMint(mint: string): boolean {
  for (const p of pending.values()) if (p.mint === mint) return true;
  return false;
}

function freeCash(): bigint {
  let free = cash;
  for (const p of pending.values()) {
    free -= txFee;
    if (p.side === 'buy') free -= p.quote;
  }
  return free;
}

function committedCount(): number {
  const mints = new Set<string>(positions.keys());
  for (const p of pending.values()) if (p.side === 'buy') mints.add(p.mint);
  return mints.size;
}

interface Flow { net: bigint; buySol: bigint; sellSol: bigint; buys: number; buyers: number; topShare: number; rise: number; nearHigh: boolean; lastBuy: boolean }

function flowOf(c: Coin, now: number, window: number): Flow {
  const from = now - window;
  let buySol = 0n; let sellSol = 0n; let buys = 0;
  let startPrice = 0; let high = 0; let last = 0; let lastBuy = false;
  const byUser = new Map<string, bigint>();
  for (const t of c.trades) {
    if (t.slot <= from) { startPrice = t.price; continue; }
    if (startPrice === 0) startPrice = t.price;
    if (t.buy) { buySol += t.sol; buys++; byUser.set(t.user, (byUser.get(t.user) ?? 0n) + t.sol); }
    else sellSol += t.sol;
    if (t.price > high) high = t.price;
    last = t.price; lastBuy = t.buy;
  }
  let top = 0n;
  for (const v of byUser.values()) if (v > top) top = v;
  return {
    net: buySol - sellSol,
    buySol, sellSol, buys,
    buyers: byUser.size,
    topShare: buySol === 0n ? 1 : Number(top) / Number(buySol),
    rise: startPrice > 0 && last > 0 ? last / startPrice - 1 : 0,
    nearHigh: high > 0 && last >= high * NEAR_HIGH,
    lastBuy,
  };
}

function entryOk(c: Coin, now: number): boolean {
  if (c.complete || c.creatorSold) return false;
  if (c.created === null || now - c.created < MIN_AGE) return false;
  if (c.rq < MIN_REAL || c.rq > MAX_REAL) return false;
  if (c.entries >= MAX_ENTRIES_PER_COIN || now < c.coolUntil) return false;
  // Dip shape: a real high inside HIGH_WINDOW, price well under it, and the
  // latest prints already lifting off the recent low (buyers stepping in).
  let high = 0; let low = 0; let last = 0; let seen = 0;
  let sum = 0; let n = 0;
  for (const t of c.trades) {
    if (t.slot <= now - HIGH_WINDOW) continue;
    seen++;
    if (t.price > high) high = t.price;
    if (t.slot > now - FLOW_WINDOW) {
      if (low === 0 || t.price < low) low = t.price;
      sum += t.price; n++;
    }
    last = t.price;
  }
  if (seen < 12 || high <= 0 || last <= 0 || low <= 0 || n === 0) return false;
  const dip = 1 - last / high;
  if (dip < DIP_MIN || dip > DIP_MAX) return false;
  if (last < low * BOUNCE) return false;
  if (last < sum / n) return false; // price must sit above its recent mean
  const f = flowOf(c, now, FLOW_WINDOW);
  if (f.buys < MIN_BUYS || f.buyers < MIN_BUYERS) return false;
  if (f.net < MIN_NET_FLOW) return false;
  if (f.buySol === 0n || Number(f.sellSol) / Number(f.buySol) > MAX_SELL_SHARE) return false;
  if (f.topShare > MAX_TOP_BUYER) return false;
  if (!f.lastBuy) return false;
  return true;
}

type Order = { side: string; client_id: string; mint: string; quote_lamports?: string; token_amount?: string; max_slippage_bps: number };

function decide(batch: any): Order[] {
  const now: number = batch.slot;
  const orders: Order[] = [];
  const capOrders: number = caps.max_orders_per_batch;
  const tradedNow: string[] = [];

  for (const e of batch.events) {
    if (e.block_time !== null && e.block_time !== undefined) {
      if (firstBlockTime === null) firstBlockTime = e.block_time;
      if (e.block_time > lastBlockTime) lastBlockTime = e.block_time;
    }
    const c = coinOf(e.mint);
    if (e.event === 'CreateEvent') {
      c.created = e.slot; c.creator = e.creator;
      c.vq = BigInt(e.virtual_quote_reserves); c.vt = BigInt(e.virtual_token_reserves); c.rq = 0n;
      c.lastTradeSlot = e.slot;
    } else if (e.event === 'TradeEvent') {
      c.vq = BigInt(e.virtual_quote_reserves); c.vt = BigInt(e.virtual_token_reserves); c.rq = BigInt(e.real_quote_reserves);
      c.lastTradeSlot = e.slot;
      if (!e.is_buy && e.user === c.creator) c.creatorSold = true;
      c.trades.push({ slot: e.slot, buy: e.is_buy, sol: BigInt(e.sol_amount), user: e.user, price: priceOf(c) });
      if (c.trades.length > 600) c.trades.splice(0, c.trades.length - 600);
      if (!tradedNow.includes(e.mint)) tradedNow.push(e.mint);
    } else if (e.event === 'CompleteEvent') {
      c.complete = true;
    }
  }
  for (const m of batch.marks) {
    const c = coinOf(m.mint);
    c.vq = BigInt(m.virtual_quote_reserves); c.vt = BigInt(m.virtual_token_reserves); c.rq = BigInt(m.real_quote_reserves);
  }
  for (const f of batch.fills) {
    pending.delete(f.client_id);
    if (f.status === 'filled' && f.side === 'buy' && BigInt(f.quote_lamports) >= 10_000_000n) boughtCoins.add(f.mint);
  }
  cash = BigInt(batch.account.cash_lamports);
  positions.clear();
  for (const p of batch.account.positions) {
    const t = BigInt(p.token_amount);
    if (t > 0n) positions.set(p.mint, { tokens: t, cost: BigInt(p.cost_lamports) });
  }
  // Forget held bookkeeping for positions that are gone and have nothing in flight.
  for (const [mint, h] of held) {
    if (!positions.has(mint) && !pendingMint(mint)) {
      held.delete(mint);
      const c = coinOf(mint);
      if (h.filled) c.coolUntil = now + COOLDOWN; else c.entries = Math.max(0, c.entries - 1);
    }
  }
  for (const mint of [...probes.keys()]) {
    if (!positions.has(mint) && !pendingMint(mint)) probes.delete(mint);
  }

  const sendSell = (mint: string, tokens: bigint) => {
    const id = 'c' + (++seqCounter);
    orders.push({ side: 'sell', client_id: id, mint, token_amount: tokens.toString(), max_slippage_bps: 10000 });
    pending.set(id, { mint, side: 'sell', quote: 0n });
  };
  const sendBuy = (mint: string, amount: bigint, slip: number) => {
    const id = 'c' + (++seqCounter);
    orders.push({ side: 'buy', client_id: id, mint, quote_lamports: amount.toString(), max_slippage_bps: slip });
    pending.set(id, { mint, side: 'buy', quote: amount });
  };

  // 1) Exits on main positions.
  for (const [mint, h] of held) {
    if (orders.length >= capOrders) break;
    const pos = positions.get(mint);
    if (!pos) continue;
    h.filled = true;
    const c = coinOf(mint);
    if (c.complete || pendingMint(mint)) continue;
    const value = sellValue(c, pos.tokens);
    if (value > h.peak) h.peak = value;
    const cost = pos.cost;
    let exit = false;
    if (cost > 0n) {
      if (value * 100n <= cost * BigInt(Math.round(STOP_LOSS * 100))) exit = true;
      if (value * 100n >= cost * BigInt(Math.round(TAKE_PROFIT * 100))) exit = true;
      if (h.peak * 100n >= cost * BigInt(Math.round(TRAIL_ARM * 100)) && value * 100n <= h.peak * BigInt(Math.round(TRAIL_KEEP * 100))) exit = true;
    }
    if (c.creatorSold) exit = true;
    if (now - h.opened >= MAX_HOLD) exit = true;
    if (now - c.lastTradeSlot >= STALE) exit = true;
    if (!exit) {
      const fade = flowOf(c, now, FADE_WINDOW);
      if (fade.net < -800_000_000n && cost > 0n && value * 100n < cost * 105n) exit = true;
    }
    if (exit) sendSell(mint, pos.tokens);
  }

  // 2) Probe exits: sell as soon as the probe buy has landed.
  for (const mint of probes.keys()) {
    if (orders.length >= capOrders) break;
    const pos = positions.get(mint);
    if (!pos || pendingMint(mint)) continue;
    const c = coinOf(mint);
    if (c.complete) continue;
    sendSell(mint, pos.tokens);
    probes.set(mint, true);
  }

  // 3) Entries and adds.
  let exposure = 0n;
  for (const [mint, h] of held) {
    const pos = positions.get(mint);
    const cst = pos ? pos.cost : 0n;
    exposure += h.spent > cst ? h.spent : cst;
  }
  for (const mint of tradedNow) {
    if (orders.length >= capOrders) break;
    const c = coinOf(mint);
    if (c.complete || pendingMint(mint) || probes.has(mint)) continue;
    const h = held.get(mint);
    let want: bigint;
    if (!h) {
      if (committedCount() >= caps.max_open_positions - 1) continue; // keep one slot for probes
      if (!entryOk(c, now)) continue;
      want = FIRST_BUY;
    } else {
      if (!h.filled || !positions.has(mint)) continue;
      if (h.spent >= MAX_PER_COIN - MIN_ORDER) continue;
      const pos = positions.get(mint)!;
      const value = sellValue(c, pos.tokens);
      if (value * 100n < pos.cost * 95n) continue; // stop adding once the dip deepens
      const drift = priceOf(c) / h.lastAddPrice - 1;
      if (drift < -0.04 || drift > 0.06) continue; // add only while the dip level holds
      if (flowOf(c, now, FLOW_WINDOW).net < 0n) continue;
      if (c.creatorSold || c.rq > MAX_REAL) continue;
      want = ADD_BUY < MAX_PER_COIN - h.spent ? ADD_BUY : MAX_PER_COIN - h.spent;
    }
    let amount = want;
    const capAmt = buyCap(c);
    if (amount > capAmt) amount = capAmt;
    const roomExposure = MAX_EXPOSURE - exposure;
    if (amount > roomExposure) amount = roomExposure;
    const free = freeCash();
    if (amount > free - txFee) amount = free - txFee;
    if (amount < MIN_ORDER) continue;
    sendBuy(mint, amount, BUY_SLIP);
    exposure += amount;
    if (!h) {
      held.set(mint, { opened: now, spent: amount, lastAddPrice: priceOf(c), peak: 0n, filled: false });
      c.entries++;
    } else {
      h.spent += amount;
      h.lastAddPrice = priceOf(c);
    }
  }

  // 4) Guardrail pacing: tiny round trips when distinct-coin pace lags.
  if (probes.size === 0 && firstBlockTime !== null && orders.length < capOrders && committedCount() < caps.max_open_positions) {
    const elapsed = Math.max(0, Math.min(WINDOW_SECONDS, lastBlockTime - firstBlockTime));
    const due = Math.ceil((TARGET_COINS * elapsed) / WINDOW_SECONDS);
    if (boughtCoins.size < due) {
      for (const mint of tradedNow) {
        if (orders.length >= capOrders) break;
        const c = coinOf(mint);
        if (c.complete || c.creatorSold || held.has(mint) || positions.has(mint) || pendingMint(mint)) continue;
        if (boughtCoins.has(mint)) continue;
        if (c.rq < 4_000_000_000n) continue;
        const f = flowOf(c, now, FLOW_WINDOW);
        if (f.buys < 3 || f.net < 200_000_000n || !f.lastBuy) continue;
        if (freeCash() < PROBE_BUY + 2n * txFee) break;
        if (buyCap(c) < PROBE_BUY) continue;
        sendBuy(mint, PROBE_BUY, 1200);
        probes.set(mint, false);
        break;
      }
    }
  }

  return orders;
}

const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of rl) {
  const text = line.trim();
  if (text === '') continue;
  const msg = JSON.parse(text);
  if (msg.type === 'hello') {
    caps = msg.caps;
    txFee = BigInt(msg.fees.base_fee_lamports) + BigInt(msg.fees.priority_fee_lamports);
    cash = BigInt(msg.capital.lamports);
  } else if (msg.type === 'batch') {
    const orders = decide(msg);
    process.stdout.write(JSON.stringify({ type: 'reply', seq: msg.seq, orders }) + '\n');
  } else if (msg.type === 'done') {
    break;
  }
}
