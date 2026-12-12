// Only execute this checker. Standalone golf files are mathematical large instances.
const fs = require('node:fs')
const path = require('node:path')
const vm = require('node:vm')
const assert = require('node:assert/strict')
const deadline = Date.now() + 11000

function code(h,short=false) {
    return short
        ? 'for(a={},i=n='+(h-2)+'n,j=d='+(2*h-1)+'n;i;)--j?a[++i]=(x=a[i-d]??=i<d||d)>d-j+'+(h-2)+'n?x+d:x:j=d=a[i--],++n'
        : 'for(a={},n=i=d=j='+(2*h-2)+'n;i;)j--?a[++i]=(x=a[i-d]??=j<'+(h-1)+'&&d)>d-j+'+(h-2)+'n?x+d:x:j=d=a[i--],++n'
}

// Independent ordinary BM4. Column numbers are absolute, -1 denotes no parent.
function twice(M) {
    const J=M.length-1, tip=M[J], r=tip.findLastIndex(p=>p>=0)
    assert(r>=0)
    const c=tip[r], L=J-c, B=M.slice(0,J)
    const phi=(p,t)=>p<c?p:p+t*L
    for (const t of [1,2]) {
        B.push(tip.map((p,s)=>s<r?phi(p,t-1):M[c][s]))
        for (let u=c+1;u<J;u++) B.push(M[u].map(p=>phi(p,t)))
    }
    return {B,r,L}
}

function cover(M,h,short) {
    const range=(s,t)=>Array.from({length:t-s},(_,i)=>s+i)
    const b=Math.ceil(h/2), l=Math.floor((h-2)/2)
    const cols=short?[0,b-2,b,b+1,...range(b+2,b+l+1),...range(2*b,3*b-1)]:
        [0,h-3,h,...range(h+1,2*h-1)]
    assert.equal(cols.length,h+1)
    for(let u=1;u<cols.length;u++){
        const height=u===3?h-1:u===2?2:1
        for(let s=0;s<height;s++){
            let q=cols[u]
            for(let t=0;t<cols[u]&&q>cols[u-1];t++) q=M[q][s]
            assert.equal(q,cols[u-1])
        }
    }
}

// Independent dense rule from the Python loop, with its original unpadded seed.
function denseCut(a) {
    while(a.length&&!a.at(-1)) a.pop()
    const d=a.pop()
    assert(d>0&&d<=a.length)
    const b=a.slice(-d)
    const r=b.reverse().indexOf(0)
    assert(r>=0)
    b.reverse()
    for (let t=0;t<d;t++) a.push(b[t]>t+r?b[t]+d:b[t])
}

function replay(h,short,text,limit=400) {
    const K=short?2*h-1:2*h-2, C=short?0:K-h+2
    const blank=Array(h).fill(-1)
    let M=[blank,Array(h).fill(0)]
    const dense=blank.map(()=>0).concat(Array(h).fill(h))
    const initial=short?h-2:K
    let top=h-1, calls=0, copies=0, hit=false, used=0, done=false, stop=false
    const target=short?Math.ceil(h/2)+2:h+1
    // Each complete operation consumes one pop plus d or d-1 writes.
    // The initial pop has already been performed when the program starts.
    let when=K-Number(short)
    function after(a,i,n) {
        used++
        assert(used<=500000&&Date.now()<deadline)
        assert.equal(n,BigInt(initial+used))
        if(used===when) {
            const s=top%K
            const isPositive=top>=0&&s<h&&M.at(-1)[s]!==-1
            if(isPositive) {
                const {B,r,L}=twice(M)
                assert.equal(s,r)
                top+=K*L-1-Number(short)
                assert(top<=72000)
                M=B.slice(0,2+Math.floor(top/K))
                M[M.length-1]=M.at(-1).map((p,u)=>u<=top%K?p:-1)
                copies++
                if(!short) denseCut(dense)
            } else {
                if(s===0) M.pop()
                top--
            }
            calls++
            assert.equal(i,BigInt(top+C))
            let densePos=h
            for(let u=0;u<=top;u++) {
                const J=1+Math.floor(u/K), row=u%K, P=row<h?M[J][row]:-1
                const slot=a[u+C]
                if(short&&copies===1&&u===h-2) {
                    assert.equal(slot,undefined)
                    assert.equal(K*(J-P),K)
                } else assert.equal(slot,P<0?short:BigInt(K*(J-P)))
                if(!short&&isPositive&&row<h) {
                    assert.equal(dense[densePos++],P<0?0:h*(J-P))
                }
            }
            if(!short&&isPositive) assert.equal(densePos,dense.length)
            if(top<0) for(let u=1;u<=top+C;u++) assert.equal(a[u],false)
            if(!hit&&h>=5&&copies===target) {
                cover(M,h,short)
                hit=true
            }
            const p=top<0||top%K>=h?-1:M.at(-1)[top%K]
            when+=1+(p<0?0:K*(M.length-1-p)-Number(short))
            if(calls>=limit||top>34000||when>480000) stop=true
        }
        done=i===0n
        return n
    }
    const guarded=text.replace(';i;',';i&&go();').replace(',++n',',after(a,i,++n)')
    assert(guarded.includes('go()')&&guarded.includes('after('))
    const value=vm.runInNewContext(guarded,{go:()=>!stop,after},{timeout:3000})
    assert.equal(value,BigInt(initial+used))
    if(done&&h<=3) assert.equal(vm.runInNewContext(text,{}, {timeout:250}),value)
    return {h,short,calls,copies,used,hit,done,value}
}

function huge(text) {
    const body=text.slice(text.indexOf('a[++i]='),text.indexOf(':j=d='))
    const apply=vm.runInNewContext('(a,i,d,j)=>{'+body+';return a[i]}',{})
    for (const k of [53n,160n,1100n]) {
        const d=18n<<k, i=3n*d+1n, offset=d*2n/3n
        for(const c of [-1n,0n,1n]) {
            const v=offset+10n+c
            assert.equal(apply({[i-d]:v},i-1n,d,d-1n-offset),c<0n?v:v+d)
        }
    }
}

for(const [h,short,bytes] of [[10,false,82],[50,false,84],[100,false,85],[103,false,87],[10,true,85]]) {
    const file=(short?'short':'bms')+'-'+(h-3)+'.golf.js'
    const text=fs.readFileSync(path.join(__dirname,file),'utf8')
    assert.equal(text,code(h,short))
    assert.equal(Buffer.byteLength(text),bytes)
    new vm.Script(text)
    const stats=replay(h,short,text)
    assert(stats.hit)
    if(h===10) huge(text)
    console.log(file,bytes,stats)
}
for(const h of [2,3,4,5,6,7,8,9,11,12,13,24,49]) {
    for(const short of (h>=5?[true,false]:[false])) {
        const stats=replay(h,short,code(h,short),180)
        if(h>=5) assert(stats.hit)
        if(h===2) {
            assert(stats.done)
            console.log('tiny complete',stats)
        }
    }
}
console.log('All bounded checks passed.')
