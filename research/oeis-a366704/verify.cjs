// Independent verifier for both conjectures in OEIS A366704.
// Run with Node.js: node verify.cjs
// All counts and occupancy masks use BigInt. Number is used for small
// coordinates, cell indices, the 343 matrix indices, and loop counters.
'use strict';
const assert = require('node:assert/strict');

// [a,b,d] is one unit triangle. Its centroid has oblique coordinates
// (a+(1+d)/3, b+(1+d)/3). Here d=0 denotes an upward-pointing triangle.
const base = [[0,0,0],[0,0,1],[1,0,0],[1,0,1],[2,0,0],[0,1,0]];
const key = ([a,b,d]) => a + ',' + b + ',' + d;
const bit = i => 1n << BigInt(i);
const lowestBitIndex = m => (m & -m).toString(2).length - 1;
const patterns = [];
for (const reflected of [false,true]) {
  // Apply the lattice symmetries to three times the centroids.
  let points = base.map(([a,b,d]) => [3*a+1+d, 3*b+1+d]);
  if (reflected) points = points.map(([x,y]) => [y,x]);
  for (let turn=0; turn<6; turn++) {
    const tile = points.map(([x,y]) => {
      const a = Math.floor(x/3), b = Math.floor(y/3);
      const d = x-3*a-1;
      assert.ok((d===0 || d===1) && y-3*b===1+d);
      return [a,b,d];
    });
    const minA = Math.min(...tile.map(cell => cell[0]));
    const minB = Math.min(...tile.map(cell => cell[1]));
    patterns.push(tile.map(([a,b,d]) => [a-minA,b-minB,d]));
    points = points.map(([x,y]) => [-y,x+y]);
  }
}
assert.equal(new Set(patterns.map(p => p.map(key).sort().join('|'))).size,12);
for (const pattern of patterns) {
  const coordinates = pattern.map(([a, b, d]) => [a, b, -1-d-a-b]);
  const spans = [0, 1, 2].map(axis => {
    const values = coordinates.map(cell => cell[axis]);
    return Math.max(...values) - Math.min(...values);
  });
  assert.deepEqual(spans.sort(), [1, 2, 2]);
}

// The coordinates of each pattern have minima zero, so the anchor in
// this enumeration is the pair of minima of the translated tile.
function enumerate(minA,maxA,minB,maxB,visit) {
  for (const p of patterns)
    for (let a=minA; a<=maxA; a++)
      for (let b=minB; b<=maxB; b++)
        visit(p.map(([x,y,d]) => [a+x,b+y,d]));
}

// Direct exact cover of the whole specified frame for the eight small cases.
// The order of cells only determines the first uncovered cell to branch on.
function smallCase(hole) {
  const side=hole+12, cells=[];
  for (let a=0; a<side; a++) for (let b=0; b<side; b++)
    for (const d of [0,1]) {
      const c=side-1-d-a-b;
      if (c<0 || Math.min(a,b,c)>=4) continue;
      let sector, column, depth;
      if (b<4 && a>=4) [sector,column,depth]=[0,a,b];
      else if (c<4 && b>=4) [sector,column,depth]=[1,b,c];
      else {
        assert.ok(a<4 && c>=4);
        [sector,column,depth]=[2,c,a];
      }
      cells.push({cell:[a,b,d],sector,column,depth,d});
    }
  cells.sort((p,q) => p.sector-q.sector || p.column-q.column
    || p.depth-q.depth || p.d-q.d);
  assert.equal(cells.length,side*side-hole*hole);
  const index = new Map(cells.map((p,i) => [key(p.cell),i]));
  const byFirst = cells.map(() => []);
  enumerate(0,side-1,0,side-1,tile => {
    const indices=tile.map(cell => index.get(key(cell)));
    if (indices.some(i => i===undefined)) return;
    const first=Math.min(...indices);
    byFirst[first].push(indices.reduce((mask,i) => mask|bit(i-first), 0n));
  });
  const memo=cells.map(() => new Map());
  function count(i,occupied) {
    while (occupied&1n) { occupied>>=1n; i++; }
    if (i===cells.length) return 1n;
    const saved=memo[i].get(occupied);
    if (saved!==undefined) return saved;
    let total=0n;
    for (const tile of byFirst[i]) if (!(tile&occupied))
      total+=count(i+1,(tile|occupied)>>1n);
    memo[i].set(occupied,total);
    return total;
  }
  return count(0,0n);
}

// At a straight cut a=0, list all possible right-hand occupancy masks.
// A crossing tile occupies cells with -3 <= a <= 2. Enumerating pairwise
// disjoint crossing tiles uses a six-column mask, then keeps the right half.
const crossing=[];
enumerate(-3,-1,0,3,tile => {
  if (tile.every(([a,b]) => b<4) && tile.some(([a]) => a>=0)) {
    crossing.push(tile.reduce((m,[a,b,d]) => m|bit(8*(3+a)+2*b+d),0n));
  }
});
const maskSet=new Set();
function crossSubsets(first,occupied) {
  maskSet.add(occupied>>24n);
  for (let i=first; i<crossing.length; i++) if (!(occupied&crossing[i]))
    crossSubsets(i+1,occupied|crossing[i]);
}
crossSubsets(0,0n);
const states=[...maskSet].sort((a,b) => a<b?-1:a>b?1:0);
const stateIndex=new Map(states.map((m,i) => [m,i]));
assert.equal(crossing.length,48);
assert.equal(states.length,343);

// Enumerate tilings of a block given each initial occupancy mask. 'tiles'
// gives indices in block order followed by the next three strip columns.
// The recurrence always chooses the first uncovered cell in the block.
function transition(blockSize,tiles) {
  const target=bit(blockSize)-1n;
  const byFirst=Array.from({length:blockSize},() => []);
  for (const cells of tiles) {
    const first=Math.min(...cells);
    if (first<blockSize)
      byFirst[first].push(cells.reduce((m,i) => m|bit(i),0n));
  }
  return states.map(initial => {
    const row=new Map();
    function fill(occupied) {
      const remaining=target&~occupied;
      if (!remaining) {
        const j=stateIndex.get(occupied>>BigInt(blockSize));
        assert.notEqual(j,undefined);
        row.set(j,(row.get(j)??0n)+1n);
        return;
      }
      for (const tile of byFirst[lowestBitIndex(remaining)])
        if (!(tile&occupied)) fill(occupied|tile);
    }
    fill(initial);
    return row;
  });
}

const stripTiles=[];
enumerate(0,0,0,3,tile => {
  if (tile.every(([,b]) => b<4))
    stripTiles.push(tile.map(([a,b,d]) => 8*a+2*b+d));
});
const T=transition(8,stripTiles);

// Make the constant corner block using any outer side at least 24. Use
// side=48. Replacing 48 by N translates all these cells by (N-48,0).
const side=48, pad=12, cornerIndex=new Map();
function addCorner(a,b,d) {
  const k=key([a,b,d]);
  assert.ok(!cornerIndex.has(k));
  cornerIndex.set(k,cornerIndex.size);
}
for (let a=side-pad; a<side; a++) for (let b=0; b<4; b++)
  for (const d of [0,1]) if (side-1-d-a-b>=0) addCorner(a,b,d);
for (let b=4; b<pad; b++) for (let c=0; c<4; c++)
  for (const d of [0,1]) addCorner(side-1-d-b-c,b,d);
const cornerSize=cornerIndex.size;
for (let b=pad; b<pad+3; b++) for (let c=0; c<4; c++)
  for (const d of [0,1]) addCorner(side-1-d-b-c,b,d);
const cornerTiles=[];
enumerate(0,side-1,0,pad+2,tile => {
  const indices=tile.map(cell => cornerIndex.get(key(cell)));
  if (indices.every(i => i!==undefined)) cornerTiles.push(indices);
});
const C=transition(cornerSize,cornerTiles);

function multiply(A,B) {
  return A.map(row => {
    const product=new Map();
    for (const [j,x] of row) for (const [k,y] of B[j])
      product.set(k,(product.get(k)??0n)+x*y);
    return product;
  });
}
function traceCube(A) {
  let sum=0n;
  for (let i=0; i<A.length; i++) for (const [j,x] of A[i])
    for (const [k,y] of A[j]) sum+=x*y*(A[k].get(i)??0n);
  return sum;
}
function equalSupport(A,B) {
  return A.every((row,i) => row.size===B[i].size && [...row.keys()].every(j => B[i].has(j)));
}
const nonzero=M => M.reduce((sum,row) => sum+row.size,0);
assert.equal(cornerSize,144);
assert.equal(nonzero(T),164);
assert.equal(nonzero(C),314);
console.log('Straight-cut masks:',states.length,'; nonzero entries of T and C:',nonzero(T),nonzero(C));

const B=multiply(T,multiply(T,T));
for (const r of [1,2]) {
  // In this residue class A_k=B^k A corresponds to hole side 12+r+3k.
  let A=multiply(T,C);
  if (r===2) A=multiply(T,A);
  const BA=multiply(B,A);
  const BBA=multiply(B,BA);
  assert.ok(equalSupport(A,BA));
  const active=A.map(() => new Set());
  for (let i=0; i<A.length; i++) for (const j of A[i].keys())
    for (const k of A[j].keys()) if (A[k].has(i)) active[i].add(j);
  assert.equal(nonzero(active),r===1?20:10);
  for (let i=0; i<A.length; i++) for (const j of active[i]) {
    // (BA)[i,j] depends only on other active entries of A.
    for (const h of B[i].keys()) if (A[h].has(j)) assert.ok(active[h].has(j));
    assert.equal(BBA[i].get(j)-2n*BA[i].get(j)+A[i].get(j),0n);
  }
  const values=[];
  for (let k=0; k<4; k++) {
    const value=traceCube(A);
    assert.equal(value,r===1?936n+180n*BigInt(k):144n);
    values.push(String(value));
    A=multiply(B,A);
  }
  console.log('Residue',r,'active entries',nonzero(active),'four trace values',values.join(', '));
}
for (const hole of [1,2,4,5,7,8,10,11]) {
  const count=smallCase(hole);
  const k=BigInt(Math.floor(hole/3));
  assert.equal(count,hole%3===1?180n*k+216n:144n);
  console.log('Direct exact cover, hole side',hole,'count',String(count));
}
