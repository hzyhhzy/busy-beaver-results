#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <string>
#include <cstring>
#include <cassert>
#include <unordered_map>
using namespace std;
enum {P,A,B,R,K,S,T,F,G,H};
#ifdef LARGE_GRAPH
constexpr int M=96;
#else
constexpr int M=56;
#endif
struct Node {
 int e[2]; // 4*target+2*dir+write; direction is 0 L, 1 R; -1 undef
};
struct Graph {
 Node n[M]; int N;
 void init(int k){N=k;memset(n,255,sizeof(n));}
 int add(){n[N]={-1,-1}; return N++;}
 void set(int i,int x,int b,int d,int j){assert(n[i].e[x]<0);n[i].e[x]=4*j+2*d+b;}
 string str() const { string s;
 for(int i=0;i<N;i++){if(i)s+='_';for(auto e:n[i].e)if(e<0)s+="---";else{s+=char('0'+(e&1));s+="LR"[(e>>1)&1];s+=char('A'+(e>>2));}} return s;}
};
int targets=20,lim=43,flags=0;
int entry=-1,hook=-1,extra=-1,extra1=-1,haltcode=-1,ext=0;
long long eligible=0;
long long cnt[55]={},graphs=0,tries=0;
string name;
string earlyPattern="";
void complete(Graph);
struct Fold {
 Graph g; int roles;
 bool inc[M][M]; int col[M], next[M];
 int bound[M];
 bool propagate(){
  memset(inc,0,sizeof(inc));
  for(int i=0;i<roles;i++) for(int j=0;j<i;j++)inc[i][j]=inc[j][i]=true;
  bool ch;
  do{ch=false;
   for(int i=1;i<g.N;i++)for(int j=0;j<i;j++)if(!inc[i][j])for(int b=0;b<2;b++){
    int x=g.n[i].e[b],y=g.n[j].e[b];
    if(x>=0&&y>=0&&((x&3)!=(y&3)||inc[x>>2][y>>2])){
     inc[i][j]=inc[j][i]=true; ch=true; break;
    }
   }
  }while(ch);
  for(int i=0;i<g.N;i++)col[i]=i;
  return true;
 }
 struct Q {
  Graph f; int id[M];
  bool unify(int i,int j){
   i=id[i]; j=id[j]; if(i==j)return true;
   if(i>j)swap(i,j);
   for(int a=0;a<f.N;a++)if(id[a]==j) id[a]=i;
   for(int b=0;b<2;b++){
    int x=f.n[id[i]].e[b],y=f.n[j].e[b];
    if(y<0) continue;
    if(x<0){f.n[id[i]].e[b]=y;continue;}
    if((x&3)!=(y&3)||!unify(x>>2,y>>2))return false;
   }return true;
  }
 };
 bool fast=true;
 void dfs(Q &q,int u,int k){
  tries++; if(k>targets)return;
  while(u<g.N&&q.id[u]!=u)u++;
  if(u==g.N){
    Graph f;f.init(k);
    int nu[M],v=0;
    for(int i=0;i<u;i++)if(q.id[i]==i)nu[i]=v++;
    for(int i=0;i<u;i++)if(q.id[i]==i)for(int b=0;b<2;b++){
     int e=q.f.n[i].e[b];
     if(e>=0)f.n[nu[i]].e[b]=(e&3)+4*nu[q.id[e>>2]];
    }
    cnt[k]++; int n=2*k; for(int i=0;i<k;i++)for(int e:f.n[i].e)n-=(e==-1);
    if(flags&256){if(n<2*targets)complete(f);return;}
    if(flags&128){
      if(n>=2*targets)return;
      if(f.n[K].e[0]>=0&&f.n[K].e[0]==f.n[K].e[1])return;
      ++eligible;
      cout<<name<<" "<<k<<" "<<n<<" "<<f.str()<<'\n';
      return;
    }
    if(k<targets||n<lim){
     cout<<name<<" "<<k<<" "<<n<<" "<<f.str()<<endl;
     targets=k;lim=min(lim,n);
    }
    return;
  }
  for(int i=0;i<u;i++)if(q.id[i]==i&&!inc[u][i]){
    Q t=q; if(!t.unify(i,u))continue;
    bool ok=true;
    for(int j=0;j<u;j++)if(q.id[j]==j&&t.id[j]!=j)ok=false;
    if(!ok)continue;
    dfs(t,u+1,k);
  }
  if(k<targets)dfs(q,u+1,k+1);
 }
 void run(){
  graphs++;propagate();
  int deg[M]={},idx[M],n=g.N;
  for(int i=0;i<n;i++){idx[i]=i;for(int j=0;j<n;j++)deg[i]+=inc[i][j];}
  sort(idx+roles,idx+n,[&](int a,int b){return deg[a]>deg[b];});
  bool used[M]={};
  int nn[M];int k=0;
  for(int i=0;i<n;i++){
   int a=idx[i];bool cl=true;
   for(int j=0;j<k;j++)if(!inc[a][nn[j]]) {cl=false;break;}
   if(cl){nn[k++]=a;used[a]=true;if(k>targets)return;}
  }
  int m=k;for(int i=0;i<n;i++)if(!used[idx[i]])nn[m++]=idx[i];
  Q q; q.f.init(n); for(int i=0;i<n;i++)q.id[i]=i,idx[nn[i]]=i;
  bool inc2[M][M];memcpy(inc2,inc,sizeof(inc));
  for(int i=0;i<n;i++){
    for(int b=0;b<2;b++){int e=g.n[nn[i]].e[b];if(e>=0)q.f.n[i].e[b]=4*idx[e>>2]+(e&3);}
    for(int j=0;j<i;j++)inc[i][j]=inc2[nn[i]][nn[j]];
  }
  dfs(q,k,k);
 }
};
struct Gen{
 int nr;
 int d[12]={1,1,0,0,1,0,0,1,0,1};
 int rule[12][4];
 Fold f;
 void init(int n){nr=n; memset(rule,255,sizeof(rule));}
 void set(int i,int x,int y,int j){assert(rule[i][x]==-1);rule[i][x]=4*j+y;}
 int bit(int x,int a){return (x>>a)&1;}
 void build(int r,int budget){
  auto &g=f.g;
  if(r>=2*nr){
   if(extra<0) { f.run();return; }
   auto &h=g.n[F].e;
   h[extra]=g.n[S].e[extra];
   if(extra1>=0)h[!extra]=4*extra1+2+(!extra);
   f.run();h[extra]=h[!extra]=-1;
   return;
  }
  int i=r/2,x=r%2,a=d[i],z[2];
  for(int y=0;y<2;y++)z[y]=rule[i][(x<<a)|(y<<(1-a))];
  if(z[0]==-1&&z[1]==-1){build(r+1,budget);return;}
  bool one=true;int c=-1,md=0;
  for(int y=0;y<2;y++)if(z[y]>=0){
   int m=4*(z[y]>>2)+bit(z[y],a);
   if(d[m>>2]==a||bit(z[y],1-a)!=y||(c>=0&&c!=m))one=false;
   c=m;
   if(d[c>>2]==a)md|=1<<(m&1);
  }
  if(one){
   g.set(i,x,c&1,!a,c>>2);build(r+1,budget);g.n[i].e[x]=-1;if(budget==0)return;
  }
  for(int w=0;w<2;w++)for(int mask=0;mask<=((budget>0)?3:0);mask++){
   if(mask==0&&(md&(1<<(1-w)))!=0)continue;
   if((mask&1)&&z[0]<0||(mask&2)&&z[1]<0)continue;
   int pay=one+(mask&1)+(mask>>1);
   if(pay>budget)continue;
   for(int choices=0;choices<(1<<((mask&1)+(mask>>1)));choices++){
   int q=choices;
   int N=g.N;
   int h=g.add();g.set(i,x,w,a,h);
   bool ok=true;
   for(int y=0;y<2;y++)if(z[y]>=0){
    int j=z[y]>>2;
    if((mask>>y)&1){
     int t=q&1;q>>=1;int ll=g.add(),hh=g.add();g.set(h,y,t,!a,ll);
     if(d[j]==a){g.set(ll,w,bit(z[y],a),a,hh);g.set(hh,t,bit(z[y],1-a),a,j);}
     else{int l=g.add();g.set(ll,w,1-w,a,hh);g.set(hh,t,bit(z[y],1-a),!a,l);g.set(l,1-w,bit(z[y],a),!a,j);}
    }else if(d[j]==a){
      if(w!=bit(z[y],a)){ok=false;break;}
      g.set(h,y,bit(z[y],1-a),a,j);
    } else{int l=g.add();g.set(h,y,bit(z[y],1-a),!a,l);g.set(l,w,bit(z[y],a),!a,j);}
   }
   if(ok)build(r+1,budget-pay);g.N=N;g.n[i].e[x]=-1;
   }
  }
 }
 void go(){f.roles=(flags&1048576)?0:nr;f.g.init(nr);build(0,ext);}
 void with_prefix(Graph q){f.roles=(flags&1048576)?0:nr;f.g=q;build(0,ext);}
 void base(int mode){
  array<int,4> m={0,1,2,3},v=m;
  // m = matched O,C; pending=fuel; separator=blank
  // v = traversed O,C; match marker=Ocursor; Ccursor
  do{if(m[3]!=0)continue;
  do{
   int o=m[0],c=m[1],y=m[2],a=v[0],b=v[1],x=v[2],z=v[3];
   for(int i=0;i<4;i++){
    int u=i&1?x:a,l=i&2?z:b;
    init(mode==0||mode==3||mode==4?8:7);
    if(mode>=19&&mode<=27){
      // Leave the parent as a guard. Consume v C O first, the cursor
      // is separated from the guard.  B restores all W through the guard.
      for(int ow=0;ow<4;ow++)for(int cw=0;cw<4;cw++)if(ow!=cw)
      for(int guard=0;guard<4;guard++)if(guard!=ow&&guard!=cw){
        if(i)continue;
        init(7);
        for(int j=0;j<2;j++){
          set(P,m[j],v[j],P);set(A,m[j],v[j],A);
          set(R,v[j],m[j],R);
          set(B,j?cw:ow,m[j],B);
          set(K,m[j],v[j+2],j?P:A);
          set(R,v[j+2],j?cw:ow,K);
        }
        set(P,y,c,R);set(A,y,o,R);
        set(P,0,0,R);set(A,0,0,R);
        set(S,cw,0,S);set(S,ow,guard,K);set(S,guard,guard,K);
        set(B,guard,o,S);
        set(T,cw,y,T);
        if(mode==20)set(T,ow,c,S);
        if(mode==21||mode==22||mode==23){
          set(K,0,mode==22?o:c,F);
          d[F]=0;nr=8;
          if(mode!=22){set(F,cw,c,B);set(F,guard,o,S);}
          if(mode==22){set(F,ow,y,T);}
          if(mode==23){
            d[G]=1;nr=9;
            set(F,ow,y,G);set(G,c,o,T);
            if(cw!=y)set(T,y,y,T);
          }
        }
        if(mode>=24){
          int blank=flags&16?o:c;
          d[F]=1;nr=8;
          set(T,ow,c,F);set(F,y,o,S);
        }
        if(flags&1)rule[S][guard]=-1;
        if(flags&2)rule[S][ow]=-1;
        if(flags&4)rule[B][guard]=-1;
        if(flags&8)rule[T][cw]=-1;
        name=to_string(mode)+":"+to_string(ow)+to_string(cw)+to_string(guard)+".";
        for(int q:m)name+=char(q+48);name+='.';for(int q:v)name+=char(q+48);
        if(earlyPattern.empty()||name.find(earlyPattern)!=string::npos)go();
      }
      continue;
    }
    if(mode==14||mode==15||mode==16||mode==17||mode==18){
      // A literal rotating binary queue with an external strip of fuel.
      init(mode==14?5:mode==15?6:7);
      int pp=(flags&16384)?A:P,pa=pp^1,bl=(flags&32768)?R:B,rl=bl^1;
      for(int j=0;j<2;j++){
        set(P,m[j],v[j],pp);set(A,m[j],v[j],pa);
        set(R,v[j],m[j],rl);
        set(B,v[j],m[j],bl);
        set(K,m[j],v[j+2],j?pp:pa);
      }
      set(P,y,c,rl);set(A,y,o,rl);
      set(R,x,(i&1)?x:a,K);set(R,z,(i&2)?z:b,K);
      if(!(flags&1))set(P,0,0,rl);
      if(!(flags&2))set(A,0,0,rl);
      if(mode>=15){
        set(B,x,o,S);
        set(S,a,x,P);set(S,b,y,S);
      }
      if(mode>=16){
        set(T,a,0,S);set(T,b,y,T);
      }
      name=to_string(mode)+"."+to_string(i)+".";for(int q:m)name+=char(q+48);name+='.';for(int q:v)name+=char(q+48);
      if(earlyPattern.empty()||name.find(earlyPattern)!=string::npos)go();
      continue;
    }
    if(mode==11||mode==12||mode==13){
      // 6-symbol style queue drained by P and A before T.
      int op=i;for(int cl=0;cl<4;cl++)if(op!=cl)
      for(int w=0;w<4;w++)if(w!=cl&&w!=op){
       init(mode==11?7:mode==12?8:9);
       for(int j=0;j<2;j++){
        set(P,m[j],v[j],P);set(A,m[j],v[j],A);
        set(B,v[j],m[j],B);set(R,v[j],m[j],R);
        set(K,m[j],z,j?P:A);
       }
       set(B,x,o,S);set(R,x,op,K);set(B,z,cl,K);set(R,z,op,K);
       set(S,op,x,P);set(S,cl,y,S);set(S,w,w,K);
       set(T,op,0,S);set(T,cl,y,T);
       set(P,y,c,B);set(A,y,o,R);
       if(mode==11){
         set(A,0,0,R);
         set(K,0,y,T);
       }
       if(mode==12){
         // first 0 of P at a blank-blank drain emits b as in a fresh expansion
         set(P,0,b,F);set(F,0,0,B);set(F,y,o,R);
         set(A,0,0,R);set(K,0,y,T);
       }
       if(mode==13){
         d[G]=1;
         set(A,0,0,F);set(F,0,0,R);set(F,y,0,R);
         set(K,0,y,G);set(G,0,y,T);
       }
       name=to_string(mode)+"."+to_string(op)+to_string(cl)+to_string(w)+".";for(int q:m)name+=char(q+48);name+='.';for(int q:v)name+=char(q+48);
       if(earlyPattern.empty()||name.find(earlyPattern)!=string::npos)go();
      }
      continue;
    }
    if(mode==9||mode==10){
      // S=D moves right on finalization. a,b are V, x,z are U.
      d[S]=1;
      init(7);
      int pp=flags&16384?A:P,pa=pp^1,bl=flags&32768?R:B,rl=bl^1;
      for(int j=0;j<2;j++){
        set(P,m[j],v[j],pp);set(A,m[j],v[j],pa);
        set(B,v[j],m[j],bl);set(R,v[j],m[j],rl);
        set(R,v[j+2],v[j+2],K);
        set(K,m[j],v[j+2],j?pp:pa);
        set(S,m[j],v[j+2],S);
      }
      if(!(flags&1))set(B,x,a,P);
      if(!(flags&2)&&mode==9)set(B,z,0,B);
      set(P,0,c,bl);set(A,0,(i&1)?o:c,bl);
      set(P,y,c,rl);set(A,y,o,rl);
      set(S,0,(i&2)?0:y,T);set(S,y,y,T);
      set(T,z,y,T);if(!(flags&4))set(T,x,y,B);
      if(flags&8)rule[S][0]=-1;
      if(flags&16)rule[S][y]=-1;
      if(flags&32)rule[R][x]=rule[R][z]=-1;
      if(flags&64)rule[P][0]=-1;
      if(flags&512)rule[A][0]=-1;
      if(flags&1024)rule[K][o]=-1;
      if(flags&2048)rule[K][c]=-1;
      if(flags&4096)rule[R][x]=-1;
      if(flags&8192)rule[R][z]=-1;
      name=to_string(mode)+"."+to_string(i)+".";for(int q:m)name+=char(q+48);name+='.';for(int q:v)name+=char(q+48);
      if(earlyPattern.empty()||name.find(earlyPattern)!=string::npos)go();continue;
    }
    int pp=flags&2097152?A:P,pa=pp^1,bl=flags&4194304?R:B,rl=bl^1;
    for(int j=0;j<2;j++){
     set(P,m[j],v[j],pp);set(A,m[j],v[j],pa);
     set(B,v[j],m[j],bl);set(R,v[j],m[j],rl);
    }
    set(B,x,o,S);set(bl,z,l,K);set(R,x,u,K);
    set(P,y,c,B);set(P,0,b,mode==0?F:A);
    if(mode==0){set(F,y,o,rl);set(F,0,0,bl);}
    set(A,y,o,rl);set(A,0,y,T);
    set(K,c,z,pp);set(K,o,x,pa);
    set(T,a,0,S);set(T,b,y,T);if(!(flags&1))set(T,x,0,S);
    set(S,a,x,P);set(S,b,y,S);if(!(flags&2))set(S,x,x,P);
    if(mode==0){if(l!=b)continue;set(S,z,z,(flags&32)?A:K);}
    else if(mode==1){set(S,z,y,S);}
    if(mode==5||mode==6){
     if(l!=b)continue;
     rule[P][0]=4*K+b;
     set(K,0,0,B);set(K,y,o,R);
     if(mode==5)set(S,z,z,A);
    }
    if(mode==3||mode==4){
     if(l!=b||u!=a||((b^a)&1)!=0)continue;
     extra=b&1;d[F]=0;
     set(S,z,y,F);
     if(mode==3){extra1=K;set(K,y,z,K);}
     else extra1=-1;
    }
    if(flags&4)rule[S][z]=-1;
    if(flags&8)rule[T][b]=-1;
    if(flags&16)rule[S][b]=-1;
    if(flags&64) set(T,x,0,bl);
    if(mode==7||mode==8){
     if(l!=b)continue;
     if(!(flags&4))set(S,z,z,(flags&32)?A:K);
     rule[P][0]=-1;
     if(mode==8)set(rl,z,b,K);
    }
    if(flags&512)rule[A][0]=-1;
    if(flags&1024)rule[R][x]=-1;
    if(flags&2048)rule[bl][z]=-1;
    if(flags&4096)rule[P][y]=-1;
    if(flags&8192)rule[A][y]=-1;
    if(flags&16384)rule[B][x]=-1;
    if(flags&32768)rule[T][a]=-1;
    if(flags&65536)rule[S][a]=-1;
    if(flags&131072)rule[K][o]=-1;
    if(flags&262144)rule[K][c]=-1;
    name=to_string(mode)+"."+to_string(i)+".";for(int q:m) name+=char(q+48);name+='.';for(int q:v)name+=char(q+48);
    if(earlyPattern.empty()||name.find(earlyPattern)!=string::npos)go();
   }
  }while(next_permutation(v.begin(),v.end()));
  }while(next_permutation(m.begin(),m.end()));
 }
};
#ifndef EMBED
void complete(Graph){}
int main(int argc,char**argv){
 Gen gen; if(argc>2)targets=atoi(argv[2]);
 if(argc>3)flags=atoi(argv[3]);
 if(argc>4)ext=atoi(argv[4]);
 gen.base(argc>1?atoi(argv[1]):0);
 cout<<"graphs "<<graphs<<" dfs "<<tries<<endl;
 for(int i=0;i<50;i++)if(cnt[i])cout<<i<<" "<<cnt[i]<<endl;
}
#endif
