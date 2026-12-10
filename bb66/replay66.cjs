'use strict';
// Blank tape through the x=7 forest witness, using the physical binary table.
const fs = require('node:fs');
const path = require('node:path');
const read = file => fs.readFileSync(path.join(__dirname, file), 'utf8').trim();
const cfg = JSON.parse(read('certificate-66.json'));
const check = (condition, message) => { if (!condition) throw Error(message); };
const ops = read('BMS-66-x7.tm').split(/\r?\n/).flatMap((line,i) => {
    const [id,...row] = line.split(' ');
    check(+id === i && row.length === 2,'row format');
    return row.map(s => [+s[0],s[1] === 'R' ? 1 : -1,s.slice(2) === 'H' ? -1 : +s.slice(2)]);
});
function vm(ops, start) {
    return {
        w: Uint8Array.from(ops, x => x[0]), d: Int8Array.from(ops, x => x[1]),
        t: Int16Array.from(ops, x => x[2]), tape: new Uint8Array(1 << 18),
        p: 1 << 17, lo: 1 << 17, hi: 1 << 17, q: start, time: 0, detours: 0
    };
}
function advance(m, target, tracked, deadline) {
    do {
        if (!(m.time & 65535)) check(m.time < 50000000 && Date.now() < deadline, 'replay budget');
        check(m.p >= 0 && m.p < m.tape.length && m.q >= 0,'early exit');
        const bit = m.tape[m.p], arm = m.q*2 + bit;
        if (m.q === tracked && bit === 0) m.detours++;
        m.tape[m.p] = m.w[arm]; m.p += m.d[arm]; m.q = m.t[arm]; m.time++;
        if (m.lo > m.p) m.lo = m.p;
        if (m.hi < m.p) m.hi = m.p;
    } while (m.q !== target);
}
function checkTape(m, fields) {
    for (let i=m.p+1; i<=m.hi; i++) check(!m.tape[i],'right exterior');
    let p=m.p;
    for (const w of fields) {
        for (let j=0; j<w; j++) check(m.tape[p--] === 1,'field width');
        check(!m.tape[p--],'separator');
    }
    for (;p>=m.lo;p--) check(!m.tape[p],'left exterior');
}
const lines = read('reference-kernel.txt').split(/\r?\n/).map(l => l.split(' '));
const states = [...new Set(lines.map(l => l[0]))];
const ids = new Map(states.map((q,i) => [q,i]));
const named = Array.from({length: 2*states.length}, () => [0,1,-1]);
for (const [q,b,w,d,t] of lines) named[2*ids.get(q)+Number(b)] = [+w, d === 'R'?1:-1, ids.get(t) ?? -1];
const old = vm(named, ids.get(cfg.start)), newer = vm(ops, 0);
const nf = 'next_field';
check(Object.values(cfg.state_map).filter(i=>i===cfg.state_map[nf]).length===1, 'unique field entry');
const deadline = Date.now()+30000;
let fields=Array(10).fill(27), slot=31, cuts=0, empty=0, visits=0;
while (cuts<7) {
    advance(old,ids.get(nf),ids.get('E10'),deadline);
    advance(newer,cfg.state_map[nf],-1,deadline);
    if (visits) {
        const [tip,...tail]=fields;
        if (tip===3) { fields=tail; empty++; slot--; }
        else {
            const d=tip-5;
            while(tail.length<d+1)tail.push(3);
            const chunk=[];
            for(let i=1;i<d;i++)chunk.push(tail[i]+(tail[i]>=17+d-1-i ? d : 0));
            fields=chunk.concat(tail);cuts++;slot+=d-2;
        }
    }
    check(old.time+2*old.detours===newer.time,'time identity');
    checkTape(old,fields);checkTape(newer,fields);
    if(!visits){
        check(old.time===5634&&newer.time===5634,'startup length');
        console.log('Seed:',old.time,'reference moves,',newer.time,'binary moves.');
    }
    visits++;
}
const cols=Array.from({length:Math.floor(slot/22)+1},()=>[]);
fields.forEach((w,i)=>{
    if(w===3)return;
    const j=slot-i,d=w-5;
    check(j>=d && d%22===0,'span');
    cols[Math.floor(j/22)][j%22]=Math.floor((j-d)/22);
});
const f=[2,3,5,7,8,9,10,11,12,13,14], heights=[0,1,2,9,1,1,1,1,1,1,1];
let edges=0;
check(f.at(-1)===cols.length-1,'endpoint');
for(let j=1;j<f.length;j++)for(let r=0;r<heights[j];r++){
    let v=f[j];const p=f[j-1];
    while(v>p){const n=cols[v][r];check(Number.isInteger(n)&&n>=0&&n<v,'ancestor');v=n;}
    check(v===p,'forest edge');edges++;
}
check(old.time===24627148 && cuts===7 && empty===13 && edges===19,'public witness');
check(newer.time===24639854 && old.detours===6353 && visits===21,'66-state witness time');
console.log('Witness:',olderFormat(old.time),'reference moves,',olderFormat(newer.time),'binary moves,',old.detours,'detours.');
console.log(cols.length,'columns,',edges,'forest edges,',visits,'field snapshots.');
function olderFormat(x){return x.toLocaleString('en-US');}
