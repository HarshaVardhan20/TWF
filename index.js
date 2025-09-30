// server.js
const express = require("express");
const bodyParser = require("body-parser");

const app = express();
app.use(bodyParser.json());

// --- Nodes & distances (use only given distances; others use shortest path via these) ---
const NODES = ["C1", "C2", "C3", "L1"];
const nodeIndex = n => NODES.indexOf(n);

const edges = {
  "C1|C2": 4,
  "C1|L1": 3,
  "C2|L1": 2.5,
  "C3|L1": 2,
  "C2|C3": 3
};
// symmetric
for (const k of Object.keys({...edges})) {
  const [a,b] = k.split("|");
  edges[`${b}|${a}`] = edges[k];
}

// Compute all-pairs shortest distances (Floyd–Warshall)
const INF = 1e12;
const dist = Array.from({ length: NODES.length }, () => Array(NODES.length).fill(INF));
for (let i = 0; i < NODES.length; ++i) dist[i][i] = 0;
for (const k of Object.keys(edges)) {
  const [a,b] = k.split("|");
  dist[nodeIndex(a)][nodeIndex(b)] = edges[k];
}
for (let k = 0; k < NODES.length; ++k)
  for (let i = 0; i < NODES.length; ++i)
    for (let j = 0; j < NODES.length; ++j)
      dist[i][j] = Math.min(dist[i][j], dist[i][k] + dist[k][j]);

function shortest(a, b) {
  return dist[nodeIndex(a)][nodeIndex(b)];
}

// --- Product location and weights from PDF ---
const productCenter = {
  A: "C1", B: "C1", C: "C1",
  D: "C2", E: "C2", F: "C2",
  G: "C3", H: "C3", I: "C3"
};
const productWeight = {
  A: 3, B: 2, C: 8,
  D: 12, E: 25, F: 15,
  G: 0.5, H: 1, I: 2
};

// cost per unit distance function (table: 0-5kg -> 10; every additional 5kg -> +8)
function costPerUnitDistance(weight) {
  if (weight <= 5.0) return 10.0;
  const extra = Math.ceil((weight - 5.0) / 5.0);
  return 10.0 + 8.0 * extra;
}

// Simple binary min-heap for Dijkstra
class MinHeap {
  constructor() { this.a = []; }
  push(item) { this.a.push(item); this._siftUp(this.a.length - 1); }
  pop() {
    if (!this.a.length) return null;
    const top = this.a[0];
    const end = this.a.pop();
    if (this.a.length) { this.a[0] = end; this._siftDown(0); }
    return top;
  }
  _siftUp(i) {
    while (i > 0) {
      const p = Math.floor((i - 1) / 2);
      if (this.a[p][0] <= this.a[i][0]) break;
      [this.a[p], this.a[i]] = [this.a[i], this.a[p]];
      i = p;
    }
  }
  _siftDown(i) {
    const n = this.a.length;
    while (true) {
      let left = 2 * i + 1;
      let right = left + 1;
      let smallest = i;
      if (left < n && this.a[left][0] < this.a[smallest][0]) smallest = left;
      if (right < n && this.a[right][0] < this.a[smallest][0]) smallest = right;
      if (smallest === i) break;
      [this.a[i], this.a[smallest]] = [this.a[smallest], this.a[i]];
      i = smallest;
    }
  }
  isEmpty() { return this.a.length === 0; }
}

// Dijkstra on state space
function computeMinCost(order) {
  // build item-level list (each ordered unit is an individual item)
  const items = []; // { prod, center, w }
  for (const prod of Object.keys(order)) {
    const qty = parseInt(order[prod] || 0, 10);
    if (isNaN(qty) || qty < 0) throw new Error(`Invalid qty for ${prod}`);
    for (let i = 0; i < qty; ++i) items.push({
      prod,
      center: productCenter[prod],
      w: productWeight[prod]
    });
  }
  const n = items.length;
  if (n === 0) return 0.0;
  // Safety limit (exponential state). Increase if you understand cost blowup.
  if (n > 20) throw new Error("Too many item units ( > 20 ). This implementation is exponential in units.");

  // items indices by center for quick lookup
  const itemsAtCenter = { C1: [], C2: [], C3: [] };
  for (let i = 0; i < n; ++i) itemsAtCenter[items[i].center].push(i);

  // precompute weight for every bitmask of items
  const maskWeight = new Array(1 << n).fill(0.0);
  for (let mask = 1; mask < (1 << n); ++mask) {
    // compute weight incrementally: get last set bit
    const lb = mask & -mask;
    const idx = Math.log2(lb) | 0;
    const prev = mask ^ lb;
    maskWeight[mask] = maskWeight[prev] + items[idx].w;
  }

  const targetMask = (1 << n) - 1;
  const heap = new MinHeap();
  const best = new Map(); // key => cost, key = delivered|carried|loc (joined string)

  function stateKey(delivered, carried, locIdx) {
    return `${delivered}|${carried}|${locIdx}`;
  }

  // initial states: vehicle can start at any center
  for (const start of ["C1", "C2", "C3"]) {
    const key = stateKey(0, 0, nodeIndex(start));
    best.set(key, 0.0);
    heap.push([0.0, 0, 0, nodeIndex(start)]); // [cost, delivered, carried, locIdx]
  }

  while (!heap.isEmpty()) {
    const top = heap.pop();
    const [costSoFar, delivered, carried, locIdx] = top;
    const keyNow = stateKey(delivered, carried, locIdx);
    if (best.get(keyNow) + 1e-12 < costSoFar) continue; // outdated entry

    if (delivered === targetMask) return costSoFar; // done

    const locName = NODES[locIdx];
    if (locName === "L1") {
      // drop carried items at L1 (if any)
      const delivered2 = delivered | carried;
      const carried2 = 0;
      if (delivered2 === targetMask) return costSoFar;
      // go to any center
      for (const nxt of ["C1", "C2", "C3"]) {
        const d = shortest("L1", nxt);
        const w = maskWeight[carried2];
        const cpu = costPerUnitDistance(w);
        const edgeCost = d * cpu;
        const newCost = costSoFar + edgeCost;
        const key2 = stateKey(delivered2, carried2, nodeIndex(nxt));
        if (newCost + 1e-12 < (best.get(key2) ?? INF)) {
          best.set(key2, newCost);
          heap.push([newCost, delivered2, carried2, nodeIndex(nxt)]);
        }
      }
    } else {
      // at a center (C1/C2/C3): pick any subset of available items at this center (including empty)
      const availIndices = itemsAtCenter[locName].filter(i => ((delivered >> i) & 1) === 0 && ((carried >> i) & 1) === 0);
      const m = availIndices.length;
      const subsetCount = 1 << m;
      for (let s = 0; s < subsetCount; ++s) {
        let pickMask = 0;
        for (let j = 0; j < m; ++j) if ((s >> j) & 1) pickMask |= (1 << availIndices[j]);
        const newCarried = carried | pickMask;
        // move to any other node
        for (const nxtName of NODES) {
          if (nxtName === locName) continue;
          const d = shortest(locName, nxtName);
          const w = maskWeight[newCarried];
          const cpu = costPerUnitDistance(w);
          const edgeCost = d * cpu;
          let newDelivered = delivered;
          let newCarried2 = newCarried;
          if (nxtName === "L1") {
            newDelivered = delivered | newCarried;
            newCarried2 = 0;
          }
          const newCost = costSoFar + edgeCost;
          const key2 = stateKey(newDelivered, newCarried2, nodeIndex(nxtName));
          if (newCost + 1e-12 < (best.get(key2) ?? INF)) {
            best.set(key2, newCost);
            heap.push([newCost, newDelivered, newCarried2, nodeIndex(nxtName)]);
          }
        }
      }
    }
  }

  throw new Error("Could not compute minimal cost (search exhausted)");
}

// API endpoint
app.post("/calculate", (req, res) => {
  try {
    const order = req.body || {};
    // Validate input keys: must be subset of A..I
    for (const k of Object.keys(order)) {
      if (!productCenter.hasOwnProperty(k)) {
        return res.status(400).json({ error: `Unknown product key: ${k}` });
      }
      if (!Number.isInteger(order[k]) || order[k] < 0) {
        return res.status(400).json({ error: `Invalid quantity for ${k}` });
      }
    }
    const minCost = computeMinCost(order);
    // return nicely formatted number: integer if whole, else up to 2 decimals
    const rounded = Math.abs(Math.round(minCost) - minCost) < 1e-9 ? Math.round(minCost) : Math.round(minCost * 100) / 100;
    return res.json({ minimumCost: rounded });
  } catch (err) {
    return res.status(400).json({ error: err.message });
  }
});

// start server
const PORT = process.env.PORT || 3000;
app.listen(PORT, () => console.log(`Server listening on port ${PORT}`));
