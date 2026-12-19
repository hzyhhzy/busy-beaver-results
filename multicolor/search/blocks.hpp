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
constexpr int M=64;
constexpr int AZ=RADIX;
struct Node {
 int e[AZ]; // 8*target+4*dir+write; direction is 0 L, 1 R; -1 undef
};
struct Graph {
 Node n[M]; int N;
 void init(int k){N=k;memset(n,255,sizeof(n));}
 int add(){memset(n+N,255,sizeof(Node)); return N++;}
 void set(int i,int x,int b,int d,int j){assert(n[i].e[x]<0);n[i].e[x]=8*j+4*d+b;}
 string str() const { string s;
 for(int i=0;i<N;i++){if(i)s+='_';for(auto e:n[i].e)if(e<0)s+="---";else{s+=char('0'+(e&3));s+="LR"[(e>>2)&1];s+=char('A'+(e>>3));}} return s;}
};
int targets=20,lim=43,flags=0;
int entry=-1,hook=-1,extra=-1,extra1=-1,haltcode=-1,ext=0;
long long eligible=0;
long long cnt[55]={},graphs=0,tries=0;
string name;
string earlyPattern="";
void complete(Graph,const int*);
struct Fold {
 Graph g; int roles; int order[M];
 bool inc[M][M]; int col[M], next[M];
 int bound[M];
 bool propagate(){
  memset(inc,0,sizeof(inc));
  for(int i=0;i<roles;i++) for(int j=0;j<i;j++)inc[i][j]=inc[j][i]=true;
  bool ch;
  do{ch=false;
   for(int i=1;i<g.N;i++)for(int j=0;j<i;j++)if(!inc[i][j])for(int b=0;b<AZ;b++){
    int x=g.n[i].e[b],y=g.n[j].e[b];
    if(x>=0&&y>=0&&((x&7)!=(y&7)||inc[x>>3][y>>3])){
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
   for(int b=0;b<AZ;b++){
    int x=f.n[id[i]].e[b],y=f.n[j].e[b];
    if(y<0) continue;
    if(x<0){f.n[id[i]].e[b]=y;continue;}
    if((x&7)!=(y&7)||!unify(x>>3,y>>3))return false;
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
    for(int i=0;i<u;i++)if(q.id[i]==i)for(int b=0;b<AZ;b++){
     int e=q.f.n[i].e[b];
     if(e>=0)f.n[nu[i]].e[b]=(e&7)+8*nu[q.id[e>>3]];
    }
    cnt[k]++; int n=AZ*k; for(int i=0;i<k;i++)for(int e:f.n[i].e)n-=(e==-1);
    if(flags&256){if(n<AZ*targets){int rolesOut[M];for(int i=0;i<12&&i<u;i++)rolesOut[i]=nu[q.id[order[i]]];complete(f,rolesOut);}return;}
    if(flags&128){
      if(n>=AZ*targets)return;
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
  memcpy(order,idx,sizeof(idx));bool inc2[M][M];memcpy(inc2,inc,sizeof(inc));
  for(int i=0;i<n;i++){
    for(int b=0;b<AZ;b++){int e=g.n[nn[i]].e[b];if(e>=0)q.f.n[i].e[b]=8*idx[e>>3]+(e&7);}
    for(int j=0;j<i;j++)inc[i][j]=inc2[nn[i]][nn[j]];
  }
  dfs(q,k,k);
 }
};
#define EMBED

#include <fstream>
#include <deque>
#include <functional>
#include <sstream>
namespace var{
struct Action {
  string inp,out;
  int target;
};
struct Work{
  int at,head,depth;
  string history;
  vector<Action> paths;
};
string o,c,f,p,a,b,x,z,shield;
int pm=0,rm=0,symb=0,mode=0,role=0;
int parts=0,valid=0,graphs0=0;
ofstream out;
int alt=0;
bool starts(const string&a,const string&b){return a.size()<=b.size()&&b.substr(0,a.size())==a;}
bool overlap(const string&a,const string&b){return starts(a,b)||starts(b,a);}
string mir(string x){reverse(x.begin(),x.end());return x;}
string nr(int a,int k){string r="";for(int i=0;i<k;i++)r+=char(48+(a>>i&1));return r;}
struct Compile {
  Fold f0;
  int dir[10]={1,1,0,0,1,0,1,0,1,0};
  vector<Work> todo;
  int reserve=0;
  void init(int n=7){
    f0.roles=n;
    f0.g.init(n);todo.clear();
    for(int i=0;i<n;i++)todo.push_back({i,i,0,"",{}});
  }
  void rule(int i,string l,string r,int dst){
    assert(l.size()==r.size()&&i<f0.roles&&dst<f0.roles);
    if(!dir[i])l=mir(l),r=mir(r);
    todo[i].paths.push_back({l,r,dst});
  }
  void march(int idx=0,int ch=0,int extra=0){
    if(idx==todo.size()){
       graphs0++;
       f0.run();return;
    }
    auto &g=f0.g;if(g.N>M-8)return;
    int dep=todo[idx].depth,orq=todo[idx].head,st=todo[idx].at,d=dir[orq];
    vector<Action> h;
    for(auto&u:todo[idx].paths)if(u.inp[dep]==ch+48||u.inp[dep]=='?')h.push_back(u);
    int pos=idx+(ch+1==AZ),bit=(ch+1)%AZ;
    if(h.empty()){march(pos,bit,extra);return;}
    int fresh=g.N;
    int must=-1,stop=-1,turn=-1;
    bool simple=true,final=false;
    for(auto &u:h){
       int q=u.target,w=u.out[dep]-48,k=u.inp.size();
       final|=k==dep+1;
       if(dir[q]==d){
          if(must!=-1&&must!=w)return;
          must=w;simple=false;
          if(k==dep+1){
             if(stop!=-1&&q!=stop)return;
             stop=q;
          }
       }else{
          if((turn!=-1&&turn!=q*4+w)||u.out.substr(dep+1)!=u.inp.substr(dep+1)||u.out.substr(0,dep)!=h[0].out.substr(0,dep))
            simple=false;
          turn=q*4+w;
       }
    }
    if(stop!=-1){
       for(auto&u:h)if(dir[u.target]!=d||u.target!=stop||dep+1!=u.inp.size())return;
       g.set(st,ch,must,d,stop);march(pos,bit,extra);g.n[st].e[ch]=-1;return;
    }
    if(simple){
       int u=turn/4;
       for(int j=0;j<dep;j++){
         int v=g.add();g.set(v,todo[idx].history[j]-48,h[0].out[j]-48,!d,u);u=v;
       }
       g.set(st,ch,turn&3,!d,u);march(pos,bit,extra);g.N=fresh;g.n[st].e[ch]=-1;
       if(extra==0)return;
       --extra;
    }
    if(final)return;
    for(int w=0;w<AZ;w++){
       if(must>=0&&must!=w)continue;
       int j=g.add();g.set(st,ch,w,d,j);
       auto history=todo[idx].history+char(w+48);
       todo.push_back({j,orq,dep+1,history,h});
       march(pos,bit,extra);todo.pop_back();g.N=fresh;g.n[st].e[ch]=-1;
    }
  }
} engine;
}
