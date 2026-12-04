// node --single-threaded --max-old-space-size=128 check.cjs BO-43
// All checks are finite. The proof document covers arbitrarily large forests.
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const stem = process.argv[2] || 'BO-43';
const fn = ext => path.join(__dirname, stem + ext);
const raw = fs.readFileSync(fn('.tm'));
const cert = JSON.parse(fs.readFileSync(fn('.json'),'utf8'));
assert.equal(crypto.createHash('sha256').update(raw).digest('hex'),cert.sha256);
if (stem === 'BO-43') {
  assert.deepEqual(fs.readFileSync(path.join(__dirname, 'transitions.txt')), raw);
}
const table = raw.toString('ascii').trim().split(/\r?\n/).map((row,q)=>{
  const [id,...ops]=row.split(/\s+/); assert.equal(+id,q); assert.equal(ops.length,2);
  return ops.map(op=>{const m=/^([01])([LR])(H|\d+)$/.exec(op);assert(m);return [+m[1],m[2]==='R'?1:-1,m[3]==='H'?-1:+m[3]]})
});
assert.equal(table.length,cert.binary_states);
for(const row of table) for(const [,d,t] of row) assert(Math.abs(d)===1 && -1<=t && t<table.length);
const edges=Object.fromEntries(cert.rules.map(([q,c,w,d,t])=>[q+':'+c,[w,d,t]]));
{
  const {reductionRules} = require('./rules.cjs');
  assert.equal(cert.start, 0);
  assert.equal(cert.bootKind, 'forest');
  assert.equal(cert.haltMode, 'blank');
  assert(Number.isInteger(cert.seedSteps) && cert.seedSteps>=0 && cert.seedSteps<=60000);
  if (stem === 'BO-43') assert.equal(cert.seedSteps,2588);
  assert.deepEqual(edges, reductionRules());
  assert.deepEqual(cert.encoding, {Z:[0,0],O:[1,0],C:[1,1],X:[0,1]});
  const entryDirections = new Map([['tip', -1]]);
  for (const [,direction,next] of Object.values(edges)) {
    if (next === 'H') continue;
    if (entryDirections.has(next)) assert.equal(entryDirections.get(next),direction);
    entryDirections.set(next,direction);
  }
  const entries = Array.from(entryDirections, ([q,d]) => q+(d>0?'>':'<')).sort();
  assert.deepEqual(Object.keys(cert.roles).sort(),entries);
}
const state=(q,d)=>cert.roles[q+(d===1?'>':'<')];
const represents=(q,d,v)=>q==='H'?v===-1:v===state(q,d);
const code=cert.encoding;
const decode=Object.fromEntries(Object.entries(code).map(([s,c])=>[2*c[0]+c[1],s]));
let local=0;const ordinaryStates=new Set();
for (const role of Object.keys(cert.roles)) {
  const q=role.slice(0,-1),d=role.endsWith('>')?1:-1;
  const u=state(q,d);
  for (const [s,word] of Object.entries(code)) {
    if (!edges[q+':'+s]) continue;
    const [w,m,t]=edges[q+':'+s], bits=[...word];let head=+(d<0),v=u,n=0;
    if(t==='H'){
      // Verify the blank exterior here; the actual bootstrap residue is checked below.
      assert.equal(q,'tip');assert.equal(s,'Z');const tape=new Set();let h=0;
      for(let i=0;i<2000 && v>=0;i++){const [b,m,j]=table[v][+tape.has(h)];
        if(b)tape.add(h);else tape.delete(h);h+=m;v=j;}
      assert.equal(v,-1);local++;continue;
    }
    while (0<=head && head<2 && n++<10) {ordinaryStates.add(v);const [val,mv,next]=table[v][bits[head]];bits[head]=val;head+=mv;v=next;}
    assert.deepEqual(bits,code[w]);assert.equal(head,m===1?2:-1);assert(represents(t,m,v));local++;
  }
}

// Blank to the named mathematical seed, with a generous fixed spatial bound.
function checkInitial(){
  const bits=new Uint8Array(65536), base=32768;let h=base,v=0;
  const op=table.flat().map(([w,d,t])=>[w,d,t]);
  const startupStates=new Set();
  function forward(n,record){for(let i=0;i<n;i++){assert(v>=0 && h>0&&h+1<bits.length);if(record)record.add(v);const e=op[2*v+bits[h]];bits[h]=e[0];h+=e[1];v=e[2];}}
  forward(cert.seedSteps,startupStates);
  assert.equal(v,state('tip',-1));
  let lo=h+1;
  while(lo>=2 && bits[lo-2]===1) lo-=2;
  assert(lo>=2 && h-lo<2400 && bits[lo-1]===0 && bits[lo-2]===0);
  assert(bits.subarray(h+1).every(b=>b===0));
  let word='';
  for(let j=lo;j<=h;j+=2) word+=decode[bits[j]*2+bits[j+1]];
  const matrix=[],parents=[];let maxRank=0;
  for(let j=0;j<word.length;){
    while(word[j]==='C'){assert(parents.length);parents.pop();j++;}
    assert.equal(word[j++],'O');let deficit=0;
    while(word[j]==='C'){deficit++;j++;}
    assert.equal(word[j++],'O');
    const rank=(parents.length?parents.at(-1)+1:0)-deficit;
    assert(rank>=0);maxRank=Math.max(maxRank,rank);
    matrix.push([parents.length,rank]);parents.push(rank);
  }
  assert.equal(encode(matrix),word);assert(maxRank>=11);
  assert.deepEqual(cert.seedForest,{columns:matrix.length,rank:maxRank,width:h+1-lo});
  if(stem==='BO-43'){
    assert.equal(h,base+70);assert.equal(word,'O'.repeat(30)+'COO');
    const residue='0000110110111011000';
    assert.equal(bits.slice(lo-residue.length,lo).join(''),residue);
    assert(bits.subarray(0,lo-residue.length).every(b=>b===0));
  }
  // Preserve all left-hand residue and replay the exact final configuration.
  bits.fill(0,lo);h=lo-1;v=state('tip',-1);let endSteps=0;
  while(v>=0&&endSteps<2000){forward(1);endSteps++;}
  assert.equal(v,-1);if(stem==='BO-43')assert.equal(endSteps,3);
  return {columns:matrix.length,rank:maxRank,bootSteps:cert.seedSteps,startupStates:startupStates.size,endSteps};
}
const seed=checkInitial();

function numeric(m){
  if(!m.length||m.at(-1)[0]===0)return m.slice(0,-1);
  const [a,b]=m.at(-1);let low=a,p=m.length-1;
  while(--p>=0){const [z,r]=m[p];if(z<low){if(!b||r<b)break;low=z;}}
  assert(p>=0);const delta=b?a-m[p][0]:0;
  return [...m.slice(0,-1),...m.slice(p,-1).map(([a,b])=>[a+delta,b])];
}
function encode(m){
  const s=[],stk=[];
  for(const [d,b] of m){s.push('C'.repeat(stk.length-d));stk.length=d;const u=(d?stk[d-1]+1:0)-b;assert(u>=0);s.push('O'+'C'.repeat(u)+'O');stk.push(b);}
  return s.join('');
}
function round(m){
  const a=encode(m), goal=encode(numeric(m)); const T=new Uint8Array(32768),base=4096;
  for(let i=0;i<a.length;i++)T.set(code[a[i]],base+2*i);
  let h=base+2*a.length-1,d=-1,q='tip',v=state(q,d);
  for(let macro=0;macro<100000;macro++){
    const left=h-+(d<0); assert(left>0&&left+2<T.length);const s=decode[2*T[left]+T[left+1]];
    if(macro>0&&q==='tip'&&(s==='O'||s==='Z')){
      assert.equal(h,base+2*goal.length-1);for(let i=0;i<Math.max(a.length,goal.length)+3;i++)assert.equal(decode[2*T[base+2*i]+T[base+2*i+1]],goal[i]||'Z');return;
    }
    const [w,move,t]=edges[q+':'+s];
    let i=0;while(v>=0&&h>=left&&h<=left+1&&i++<10){const [z,n,j]=table[v][T[h]];T[h]=z;h+=n;v=j;}
    assert(represents(t,move,v));assert.deepEqual([T[left],T[left+1]],code[w]);q=t;d=move;
  }
  throw Error('one-round budget exceeded');
}
// All legal root/child/sibling decisions through five columns, including nonstandard forests.
let exhaustive=0;
function allSmall(m, path) {
  if (m.length) { round(m); exhaustive++; }
  if (m.length === 5) return;
  for (let d=0;d<=path.length;d++) {
    const bound=d?path[d-1]+1:0;
    for (let b=0;b<=bound;b++) allSmall([...m,[d,b]],[...path.slice(0,d),b]);
  }
}
allSmall([],[]);
let rand=1247185;const draw=n=>{rand=(Math.imul(rand,1664525)+1013904223)>>>0;return rand%n;};
let cases=0;
for(let i=0;i<500;i++){const n=1+draw(23),m=[],p=[];for(let j=0;j<n;j++){if(j&&draw(4)===0)p.length=draw(p.length+1);const d=p.length,b=d?draw(p.at(-1)+2):0;p.push(b);m.push([d,b]);}round(m);cases++;}
console.log(JSON.stringify({states:table.length,ordinaryStates:ordinaryStates.size,logicalTransitions:local,blankSeed:seed,exhaustiveThroughFiveColumns:exhaustive,additionalRounds:cases,sha256:cert.sha256}));
