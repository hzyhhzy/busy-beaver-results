'use strict';
// Balanced variant of check-tree-program.cjs. All macros are expanded;
// application-spine height counts one inference for a complete application.
// The new bounds and proof are in ADDITIVE-SHIFT.zh-CN.md.
const fs=require('node:fs'),path=require('node:path');
let typeId=0,termId=0,varId=0;
const types=new Map();
function ty(key,data){if(types.has(key))return types.get(key);const t={...data,id:typeId++};types.set(key,t);return t;}
const O=j=>ty('O'+j,{tag:'o',j});
const A=(a,b)=>ty('A'+a.id+','+b.id,{tag:'a',a,b});
const arrows=(as,z)=>as.reduceRight((t,a)=>A(a,t),z);
const rank=t=>t.rank??=(t.tag==='o'?0:Math.max(rank(t.a)+1,rank(t.b)));
const node=(tag,data)=>({tag,...data,id:termId++});
const v=(type)=>node('v',{name:'v'+varId++,type});
const l=(type,f)=>{const x=v(type);return node('l',{x,body:f(x)});};
const ls=(ts,f,acc=[])=>ts.length?l(ts[0],x=>ls(ts.slice(1),f,[...acc,x])):f(acc);
const ap=(f,x)=>node('a',{f,x});
const aps=(f,...xs)=>xs.reduce(ap,f);
const consCache=new Map();
function constant(key,type,extra){if(consCache.has(key))return consCache.get(key);const t=node('c',{key,type,...extra});consCache.set(key,t);return t;}
const Z=j=>constant('Z'+j,O(j),{kind:'zero',j});
const S=j=>constant('S'+j,A(O(j),O(j)),{kind:'succ',j});
const L=(r,j)=>constant('L'+r+','+j,A(A(O(j),O(r)),O(r)),{kind:'lim',r,j});
function recType(R,X){return arrows([X,A(O(R),A(X,X)),...Array.from({length:R},(_,j)=>arrows([A(O(j),O(R)),A(O(j),X)],X)),O(R)],X);}
const Rec=(R,X)=>constant('Rec'+R+','+X.id,recType(R,X),{kind:'rec',R,X});
const E=(j,R)=>j===R?l(O(R),x=>x):constant('E'+j+','+R,A(O(j),O(R)),{kind:'embed',j,R});
const num=n=>{let t=Z(0);while(n--)t=ap(S(0),t);return t;};
function build(k){
  const R=k+1,OR=O(R),N=O(0),cache=new Map();
  const memo=(key,f)=>{if(cache.has(key))return cache.get(key);const t=f();cache.set(key,t);return t;};
  const fold=(r,X)=>memo('F'+r+','+X.id,()=>{
    const ts=[X,A(X,X),...Array.from({length:r},(_,j)=>A(A(O(j),X),X)),O(r)];
    return ls(ts,vs=>{
      const z=vs[0],s=vs[1],algs=vs.slice(2,2+r),t=vs.at(-1);
      return aps(Rec(R,X),z,ls([OR,X],([u,w])=>ap(s,w)),
        ...Array.from({length:R},(_,j)=>ls([A(O(j),OR),A(O(j),X)],([f,g])=>j<r?ap(algs[j],g):z)),
        ap(E(r,R),t));
    });
  });
  const retract=q=>memo('T'+q,()=>l(OR,t=>aps(Rec(R,O(q)),Z(q),ls([OR,O(q)],([u,w])=>ap(S(q),w)),
    ...Array.from({length:R},(_,j)=>ls([A(O(j),OR),A(O(j),O(q))],([f,g])=>j<q?ap(L(q,j),g):Z(q))),t)));
  const embed=(j,s)=>memo('e'+j+','+s,()=>s===R?E(j,R):l(O(j),t=>ap(retract(s),ap(E(j,R),t))));
  const omega=j=>memo('W'+j,()=>ap(L(j+1,j),embed(j,j+1)));
  const iterate=X=>memo('I'+X.id,()=>ls([N,A(X,X),X],([n,f,a])=>aps(fold(0,X),a,f,n)));
  const add=r=>memo('a'+r,()=>ls([O(r),O(r)],([a,b])=>aps(fold(r,O(r)),a,S(r),
    ...Array.from({length:r},(_,j)=>L(r,j)),b)));
  const mult=r=>memo('m'+r,()=>ls([O(r),N],([a,n])=>aps(iterate(O(r)),n,l(O(r),z=>aps(add(r),z,a)),Z(r))));
  const ifzero=X=>memo('if'+X.id,()=>ls([N,X,X],([n,a,b])=>aps(fold(0,X),a,l(X,z=>b),n)));
  const cons=memo('cons',()=>ls([OR,OR],([a,b])=>ap(L(R,0),l(N,n=>aps(ifzero(OR),n,a,b)))));
  const pick=b=>memo('pick'+b,()=>l(OR,t=>aps(Rec(R,OR),Z(R),ls([OR,OR],()=>Z(R)),
    ...Array.from({length:R},(_,j)=>ls([A(O(j),OR),A(O(j),OR)],([f,g])=>j===0?ap(f,num(b)):Z(R))),t)));
  const head=pick(0),tail=pick(1);
  const ell=Math.ceil(Math.log2(R)),leafCount=2**ell;
  const proj=Array.from({length:R},(_,i)=>l(OR,p=>{
    let t=p;
    for(let bit=ell-1;bit>=0;bit--)t=ap(((i>>bit)&1)?tail:head,t);
    return ap(retract(i+1),t);
  }));
  function tuple(vals){
    const leaves=Array.from({length:leafCount},(_,i)=>i<R?ap(E(i+1,R),vals[i]):Z(R));
    function go(start,size){
      if(size===1)return leaves[start];
      const half=size/2;
      return aps(cons,go(start,half),go(start+half,half));
    }
    return go(0,leafCount);
  }
  const component=(p,i)=>ap(proj[i],p);
  const zeroAlg=tuple(Array.from({length:R},(_,i)=>omega(i)));
  const succAlg=l(OR,p=>tuple(Array.from({length:R},(_,i)=>ap(L(i+1,0),l(N,n=>aps(mult(i+1),component(p,i),ap(S(0),n)))))));
  const limAlg=Array.from({length:R},(_,j)=>l(A(O(j),OR),f=>tuple(Array.from({length:R},(_,i)=>{
    if(i>=j)return ap(L(i+1,j),l(O(j),z=>component(ap(f,z),i)));
    return ap(L(i+1,0),l(N,n=>{
      const step=l(O(j),z=>component(ap(f,z),j-1));
      const zn=aps(iterate(O(j)),n,step,omega(j-1));
      return component(ap(f,zn),i);
    }));
  }))));
  const C=l(OR,t=>aps(fold(R,OR),zeroAlg,succAlg,...limAlg,t));
  const F=A(N,N);
  const hardy=l(O(1),a=>aps(fold(1,F),l(N,x=>x),
    ls([F,N],([f,n])=>ap(f,ap(S(0),n))),
    ls([A(N,F),N],([u,n])=>aps(u,n,n)),a));
  const M=l(N,n=>aps(hardy,component(ap(C,omega(k)),0),n));
  return {k,R,ell,M,C,hardy,proj,cache,zeroAlg,succAlg,limAlg,tuple,cons,head,tail};
}
const memo=new Map();
function check(t){
  if(memo.has(t.id))return memo.get(t.id);
  let type,free=new Map(),children=[];
  if(t.tag==='v'){type=t.type;free.set(t.name,type);}
  if(t.tag==='c')type=t.type;
  if(t.tag==='l'){
    const b=check(t.body);children=[b];type=A(t.x.type,b.type);free=new Map(b.free);free.delete(t.x.name);
  }
  if(t.tag==='a'){
    const f=check(t.f),x=check(t.x);children=[f,x];
    if(f.type.tag!=='a'||f.type.a!==x.type)throw Error('type mismatch '+t.id);
    type=f.type.b;free=new Map([...f.free,...x.free]);
  }
  const p={type,free,height:children.length?1+Math.max(...children.map(x=>x.height)):0,
    maxRank:Math.max(rank(type),...children.map(x=>x.maxRank)),
    size:1n+children.reduce((s,c)=>s+c.size,0n),
    maxRec:Math.max(t.tag==='c'&&t.kind==='rec'?t.R:-1,...children.map(x=>x.maxRec)),
    minRec:Math.min(t.tag==='c'&&t.kind==='rec'?t.R:Infinity,...children.map(x=>x.minRec))};
  memo.set(t.id,p);return p;
}
const spineMemo=new Map();
function spineHeight(t){
  if(spineMemo.has(t.id))return spineMemo.get(t.id);
  let height=0;
  if(t.tag==='l')height=spineHeight(t.body);
  if(t.tag==='a'){
    let head=t,maximum=0;
    while(head.tag==='a'){
      maximum=Math.max(maximum,spineHeight(head.x));
      head=head.f;
    }
    height=1+Math.max(maximum,spineHeight(head));
  }
  spineMemo.set(t.id,height);return height;
}
const result=[],families=[];
for(const k of [1,2,3,4,5,7,8,12,15,16,20,31,32]){
  const f=build(k),p=check(f.M);families.push(f);
  if(p.free.size||p.type!==A(O(0),O(0)))throw Error('bad final function');
  if(p.maxRec!==f.R||p.minRec!==f.R)throw Error('nonuniform recursion class');
  const s=spineHeight(f.M),bound=2*f.ell+14;
  if(s>bound||p.maxRank>4)throw Error('proved spine-height bound');
  if(bound+4+6>k+26)throw Error('absorption parameter');
  const macroBounds=[['Cons',f.cons,5],['Head',f.head,2],['Tail',f.tail,3],
    ['Z',f.zeroAlg,f.ell+5],['S',f.succAlg,2*f.ell+8],
    ['C',f.C,2*f.ell+11],['hardy',f.hardy,3],
    ...f.proj.map((t,i)=>['P'+i,t,f.ell+4]),
    ...f.limAlg.map((t,j)=>['Q'+j,t,2*f.ell+10])];
  const macroChecks=macroBounds.map(([name,t,b])=>{
    const actual=spineHeight(t);
    if(actual>b)throw Error('macro bound '+name+': '+actual+' > '+b);
    return {name,actual,bound:b};
  });
  result.push({k,R:f.R,ell:f.ell,binaryHeight:p.height,spineHeight:s,spineBound:bound,
    paddedParameter:k+26,maxRank:p.maxRank,expandedSize:p.size.toString(),macroChecks,
    onlyRecursorClass:p.maxRec});
}
// Finite semantic checks. E is identity on the underlying tree; types record
// its source and target classes. Branches carry their explicit class index.
const zeroTree={tag:'z'};
const nat=n=>{let t=zeroTree;while(n--)t={tag:'s',child:t};return t;};
const natValue=t=>{let n=0;while(t.tag==='s'){n++;t=t.child;}if(t.tag!=='z')throw Error('nonnumeral');return n;};
let steps=0;
const values=new Map();
const curry=(n,f,args=[])=>n?x=>curry(n-1,f,[...args,x]):f(args);
function evalTerm(t,env=new Map()){
  if(++steps>3000000)throw Error('evaluation limit');
  const closed=check(t).free.size===0;
  if(closed&&values.has(t.id))return values.get(t.id);
  let v;
  if(t.tag==='v'){if(!env.has(t.name))throw Error('unbound variable');v=env.get(t.name);}
  if(t.tag==='l')v=x=>{const e=new Map(env);e.set(t.x.name,x);return evalTerm(t.body,e);};
  if(t.tag==='a')v=evalTerm(t.f,env)(evalTerm(t.x,env));
  if(t.tag==='c'){
    if(t.kind==='zero')v=zeroTree;
    if(t.kind==='succ')v=x=>({tag:'s',child:x});
    if(t.kind==='lim')v=f=>({tag:'lim',j:t.j,f});
    if(t.kind==='embed')v=x=>x;
    if(t.kind==='rec')v=curry(t.R+3,args=>{
      const [z,s]=args,algs=args.slice(2,2+t.R),tree=args.at(-1);
      const go=x=>{
        if(++steps>3000000)throw Error('recursion evaluation limit');
        if(x.tag==='z')return z;
        if(x.tag==='s')return s(x.child)(go(x.child));
        return algs[x.j](x.f)(y=>go(x.f(y)));
      };
      return go(tree);
    });
  }
  if(closed)values.set(t.id,v);return v;
}
const projectionChecks=[];
for(const f of families.slice(0,7)){
  const encoded=evalTerm(f.tuple(Array.from({length:f.R},(_,i)=>{
    let t=Z(i+1);
    for(let j=0;j<=i;j++)t=ap(S(i+1),t);
    return t;
  })));
  for(let i=0;i<f.R;i++){
    const actual=natValue(evalTerm(f.proj[i])(encoded));
    if(actual!==i+1)throw Error('balanced projection '+f.k+','+i);
    projectionChecks.push({k:f.k,i,actual,expected:i+1});
  }
}
const semantic=[];
for(const f of families.slice(0,3)){
  const C=evalTerm(f.C),pi0=evalTerm(f.proj[0]),h=evalTerm(f.hardy);
  for(const j of [0,1])for(const n of [0,1,2]){
    const tree=pi0(C(nat(j))),actual=natValue(h(tree)(nat(n)));
    const expected=j===0?2*n:n*2**(n+1);
    if(actual!==expected)throw Error('bad semantics');
    semantic.push({k:f.k,finiteInput:j,n,actual,expected});
  }
}
const omegaTree=j=>({tag:'lim',j,f:x=>x});
function treeAdd(a,b){
  if(b.tag==='z')return a;
  if(b.tag==='s')return {tag:'s',child:treeAdd(a,b.child)};
  return {tag:'lim',j:b.j,f:x=>treeAdd(a,b.f(x))};
}
function treeMul(a,n){let t=zeroTree;for(let i=0;i<n;i++)t=treeAdd(t,a);return t;}
function directCollapse(i,a){
  if(a.tag==='z')return omegaTree(i);
  if(a.tag==='s')return {tag:'lim',j:0,f:n=>treeMul(directCollapse(i,a.child),natValue(n)+1)};
  if(a.j<=i)return {tag:'lim',j:a.j,f:z=>directCollapse(i,a.f(z))};
  return {tag:'lim',j:0,f:n=>{
    let z=omegaTree(a.j-1);
    for(let t=0;t<natValue(n);t++)z=directCollapse(a.j-1,a.f(z));
    return directCollapse(i,a.f(z));
  }};
}
let comparedNodes=0;
function compareTrees(a,b,depth){
  comparedNodes++;
  if(a.tag!==b.tag)throw Error('tree constructor mismatch');
  if(depth===0||a.tag==='z')return;
  if(a.tag==='s'){compareTrees(a.child,b.child,depth-1);return;}
  if(a.j!==b.j)throw Error('tree branch class mismatch');
  const inputs=a.j===0?[nat(0),nat(1)]:[nat(0),nat(1),omegaTree(0)];
  for(const x of inputs)compareTrees(a.f(x),b.f(x),depth-1);
}
const collapseChecks=[];
for(const f of families.slice(0,3)){
  const c=evalTerm(f.C);
  for(let j=0;j<f.R;j++){
    const input=omegaTree(j),encoded=c(input);
    for(let i=0;i<f.R;i++){
      const actual=evalTerm(f.proj[i])(encoded),expected=directCollapse(i,input);
      compareTrees(actual,expected,2);
      collapseChecks.push({k:f.k,inputOmega:j,collapseHead:i,observationDepth:2});
    }
  }
}
const report={description:'Balanced tuples and application-spine height; only Rec_R, embeddings, constructors',
  checks:result,projectionChecks,semanticChecks:semantic,collapseChecks,comparedNodes,evaluationSteps:steps,
  termDagNodes:termId,typeDagNodes:typeId};
if(process.argv.includes('--save'))fs.writeFileSync(path.join(__dirname,'balanced-tree-program-checkpoints.json'),JSON.stringify(report,null,2)+'\n');
const compact={checks:result.map(({macroChecks,...r})=>r),projectionChecks:projectionChecks.length,
  semanticChecks:semantic.length,collapseChecks:collapseChecks.length,comparedNodes,evaluationSteps:steps,
  termDagNodes:termId,typeDagNodes:typeId};
console.log(JSON.stringify(process.argv.includes('--verbose')?report:compact,null,2));
