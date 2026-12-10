'use strict';
const fs=require('node:fs'), path=require('node:path');
function check(v, message){if(!v)throw Error(message);}
const tab=fs.readFileSync(path.join(__dirname,'BMS-61-seeded-x7.tm'),'utf8').trim()
    .split(/\r?\n/).flatMap((s,i)=>{
        const [id,...r]=s.split(' ');check(+id===i&&r.length===2,'table row');
        return r.map(a=>[+a[0],a[1]==='R'?1:-1,a.slice(2)==='H'?-1:+a.slice(2)]);
    });
const w=Uint8Array.from(tab,a=>a[0]),d=Int8Array.from(tab,a=>a[1]),t=Int16Array.from(tab,a=>a[2]);
const tape=new Uint8Array(1<<17);
let p=65536,lo=p,hi=p,q=0,steps=0,cuts=0,deleted=0,slot=31;
let word=Array(10).fill(27),write=p;
for(const v of word){for(let i=0;i<v;i++)tape[write--]=1;write--;}
lo=write;
function compare(){
    for(let i=p+1;i<=hi;i++)check(tape[i]===0,'right exterior');
    let i=p;
    for(const v of word){for(let j=0;j<v;j++)check(tape[i--]===1,'width');check(tape[i--]===0,'delimiter');}
    for(;i>=lo;i--)check(tape[i]===0,'left exterior');
}
const deadline=Date.now()+30000;
while(cuts<7){
    compare();
    const [tip,...tail]=word;
    if(tip===3){word=tail;slot--;deleted++;}
    else{
        const span=tip-5;while(tail.length<span+1)tail.push(3);
        const block=[];
        for(let i=1;i<span;i++)block.push(tail[i]+(tail[i]>=17+span-1-i?span:0));
        word=block.concat(tail);slot+=span-2;cuts++;
    }
    do{
        if(!(steps&65535))check(steps<35000000&&Date.now()<deadline,'replay budget');
        const a=2*q+tape[p];tape[p]=w[a];p+=d[a];q=t[a];steps++;
        check(p>=0&&p<tape.length&&q>=0,'unexpected halt or tape limit');
        if(p<lo)lo=p;if(p>hi)hi=p;
    }while(q!==0);
}
compare();
const cols=Array.from({length:Math.floor(slot/22)+1},()=>[]);
word.forEach((v,i)=>{
    if(v===3)return;
    const j=slot-i,span=v-5;check(j>=span&&span%22===0,'parent span');
    cols[Math.floor(j/22)][j%22]=Math.floor((j-span)/22);
});
const f=[2,3,5,7,8,9,10,11,12,13,14],heights=[0,1,2,9,1,1,1,1,1,1,1];
check(f.at(-1)===cols.length-1,'forest endpoint');
let edges=0;
for(let k=1;k<f.length;k++)for(let r=0;r<heights[k];r++){
    let j=f[k],dest=f[k-1];
    while(j>dest){const prev=cols[j][r];check(Number.isInteger(prev)&&prev>=0&&prev<j,'ancestor');j=prev;}
    check(j===dest,'forest edge');edges++;
}
check(cuts===7&&deleted===13&&edges===19,'forest size');
check(steps===24634234 && cols.length===15,'seeded witness time');
console.log({steps,cuts,deleted,columns:cols.length,edges});
