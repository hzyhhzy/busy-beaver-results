'use strict';
// Compare a binary machine directly with the named reference from blank.
// Bounded to 50 million transitions for each program, including the printer.
const fs = require('node:fs'), path = require('node:path');
const get = file => fs.readFileSync(path.join(__dirname,file),'utf8').trim();
const assert = (x,msg) => {if(!x) throw Error(msg);};
const s=+(process.argv[2]||65);
assert(s===64||s===65,'select 64 or 65');
const small=s===64;
const wide=small && process.argv[3]!=='4';
const H=wide?9:small?7:10, K=wide?22:small?16:22, T=wide?19:small?15:17, x=wide?6:small?4:7;
const cfg = JSON.parse(get('certificate-'+s+'-x'+x+'.json')), mp=cfg.state_map;
const rows = get('BMS-'+s+'-x'+x+'.tm').split(/\r?\n/).flatMap((line,q)=>{
  const [k,...arms]=line.split(' ');
  assert(q===+k&&arms.length===2,'format');
  return arms.map(a=>[+a[0],a[1]==='R'?1:-1,a.slice(2)==='H'?-1:+a.slice(2)]);
});
const source = get('../bb66/reference-kernel.txt').split(/\r?\n/).map(x=>x.split(' '));
if(small){
  for(const row of source){
    if(row[0]==='mul_4'){row[3]='R';row[4]='mul_5';}
    if(row[0]==='home_mode'&&row[1]==='0')row[4]='literal_4';
    if(row[0]==='left_gap2')row[4]='literal_3';
  }
  if(wide){
    source.push(['mul_5','0','1','R','mul_6'],['mul_6','0','1','R','mul_7'],['mul_7','0','1','L','d2']);
    source.find(row=>row[0]==='literal_1')[4]='mul_6';
  }else source.push(['mul_5','0','1','L','d2']);
}
const names = [...new Set(source.map(l=>l[0]))], id = q=>names.indexOf(q);
const orig = Array.from({length:names.length*2},()=>[0,1,-2]);
for(const [q,b,w,d,t] of source) orig[2*id(q)+Number(b)]=[+w,d==='R'?1:-1,id(t)];
const N=1<<17, deadline = Date.now()+30000;
const e10=id('E10'), eraser=id('erase_atom');
function machine(table,start,stop){
  return {w:Uint8Array.from(table,a=>a[0]),d:Int8Array.from(table,a=>a[1]),
    j:Int16Array.from(table,a=>a[2]), tape:new Uint8Array(2*N), use:new Uint32Array(table.length),
    p:N,t:0,q:start,stop};
}
function field(m){
  do{
    if(!(m.t&65535))assert(m.t<50000000&&Date.now()<deadline,'replay limit');
    assert(m.p>=0&&m.p<2*N && m.q>=0 && m.q*2<m.j.length,'invalid configuration');
    if(m===old && m.q===e10 && !m.tape[m.p]){
      assert(m.tape[m.p-1] && !m.tape[m.p+1] && m.tape[m.p+2],'1001 at E10');
    }
    if(m===old && m.q===eraser && !m.tape[m.p])assert(m.tape[m.p+1],'nonempty run after erasure');
    const k=m.q*2+m.tape[m.p];
    m.use[k]++; m.tape[m.p]=m.w[k];m.p+=m.d[k];m.q=m.j[k];m.t++;
  }while(m.q!==m.stop || (wide && m!==old && m.tape[m.p+1]===1));
}
function checkTape(m,fields){
  let k=m.p;
  for(const w of fields){
    for(let l=0;l<w;l++)assert(m.tape[k--]===1,'run '+w+' at step '+m.t);
    assert(!m.tape[k--],'separator at step '+m.t);
  }
  assert(m.tape.indexOf(1,m.p+1)<0&&m.tape.indexOf(1)>k,'exterior at '+m.t);
}
const old=machine(orig,id(cfg.start),id('next_field')),newer=machine(rows,0,mp.next_field);
let deck=Array(H).fill(K+5),top=K+H-1,cuts=0,pops=0;
const goal=small&&!wide?6:7;
for(let i=0;cuts<goal;i++){
  assert(i<100,'field limit');
  field(old);field(newer);
  // The extra 111 at boot lets the first cut skip one four-step padding routine.
  assert(newer.t===old.t+(i===0?10:6)+2*old.use[2*e10],'time identity at '+i);
  if(i){
    const [tip,...tail]=deck;
    if(tip===3){deck=tail;top--;pops++;}
    else{
      const d=tip-5;
      while(tail.length<d+1)tail.push(3);
      const block=[];
      for(let j=1;j<d;j++)block.push(tail[j]+(tail[j]>=T+d-1-j?d:0));
      deck=block.concat(tail);top+=d-2;cuts++;
    }
  }
  checkTape(old,deck);
  checkTape(newer,i===0?deck.concat(3):deck);
  if(i>0)assert(newer.p===old.p&&newer.tape.every((v,k)=>v===old.tape[k]),'exact alignment');
  if(i<2||cuts===goal)console.log({boundary:i,ref:old.t,binary:newer.t,head:newer.p-N,cuts,pops});
}
const cols=Array.from({length:Math.floor(top/K)+1},()=>[]);
deck.forEach((w,k)=>{
  if(w===3)return;
  const j=top-k,d=w-5;
  assert(j>=d&&d%K===0&&j%K<H,'span');
  cols[Math.floor(j/K)][j%K]=Math.floor((j-d)/K);
});
const img=wide?[2,3,5,6,7,8,10,11,12,14]:small?[1,2,4,5,6,8,9,11]:[2,3,5,7,8,9,10,11,12,13,14],heights=[0,1,2,x+2,...Array(x).fill(1)];
let edges=0;
assert(img.at(-1)===cols.length-1,'last column');
for(let j=1;j<img.length;j++){
  for(let r=0;r<heights[j];r++){
    let v=img[j];
    while(v>img[j-1]){
      const p=cols[v][r];
      assert(Number.isInteger(p)&&0<=p&&p<v,'ancestor chain');v=p;
    }
    assert(v===img[j-1],'edge not covered');edges++;
  }
}
assert(edges===2*x+5&&cuts===goal,'witness');
if(!small)assert(old.t===24627148&&pops===13,'reference time');
assert(newer.t===(wide?22499793:small?4364761:24639860),'physical time');
console.log({states:s,covered:edges,columns:cols.length,refDetours:old.use[2*id('E10')]});

// Additional one-cut boundary tests. These are independent of the blank run.
const checkOne=machine(rows,mp.next_field,mp.next_field);
function oneCut(input,expected){
  const m=checkOne;
  m.q=mp.next_field;m.p=N;m.tape.fill(0);
  let p=N;
  for(const w of input){m.tape.fill(1,p-w+1,p+1);p-=w+1;}
  field(m);checkTape(m,expected);
}
oneCut([3,3,5+K],[3,5+K]);
for(const d of [6,K])for(const offset of [-1,0,1]){
  const tail=Array.from({length:d+1},(_,i)=>i>0&&i<d?T+d-1-i+offset:3);
  const block=tail.slice(1,d).map(w=>w+(offset>=0?d:0));
  oneCut([5+d,...tail],block.concat(tail));
}
console.log('Seven additional one-field tests passed, including both sides of the threshold and equality.');
