#include <algorithm>
#include <cstdint>
#include <chrono>
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#ifdef _MSC_VER
#include <intrin.h>
#endif
#include <unordered_set>
#include <string>
using namespace std;
using U=uint64_t;
using clk=chrono::steady_clock;
clk::time_point stop;
int t[40],base[40],ORDER[40],origcost[27],slack;
struct Case{int q,x,w,s,y,u,cost;U mask;};
Case cs[27];int perm[27];
#ifdef _MSC_VER
inline int pop(U z){return (int)__popcnt64(z);}
inline int bit(U z){unsigned long k;_BitScanForward64(&k,z);return k;}
#else
inline int pop(U z){return __builtin_popcountll(z);}
inline int bit(U z){return __builtin_ctzll(z);}
#endif
bool cut=false;
int maxstep=160;
inline int run(const Case& c,U& trav){
 int q=c.q,x=c.x,w=c.w;
 for(int i=1;i<=maxstep;i++){
    int k=2*q+((w>>(1-x))&1);int a=t[k];trav|=1ULL<<k;
    w^=((k&1)^(a>>1&1))<<(1-x);q=(a>>2)-1;x+=2*(a&1)-1;
    if(q<0||x<0||x>1){
      if(c.s==-1)return q==-1?i:-1;
      return q==c.s&&x==c.y&&w==c.u?i:-1;
    }
 }
 return -1;
}
U calls=0,passed=0,save=0;
int radius,skipfirst=0,skiplast=40;ofstream out;
unordered_set<string> done;
bool prescreen=false;
void accept(U changed,U used,int*s){
 string key;for(int j=0;j<40;j++)key+=char(used>>j&1?t[j]:0);
 if(!done.emplace(key).second)return;
 ++passed;
 if(prescreen){
    // Optional mode for deeper searches.
    for(int i=0;i<27;i++)if(s[i]<origcost[i])return;
 }
 out<<pop(changed)<<" "<<40-pop(used);
 for(int i=0;i<27;i++)out<<" "<<s[i]-origcost[i];
 for(int j=0;j<40;j++)out<<" "<<(used>>j&1?t[j]:-1);
 out<<"\n";if(++save>=800000)cut=true;
}
void go(U changed,U frozen,int rem){
 if(!(++calls&262143)&&(clk::now()>=stop||calls>=4000000000ULL)){cut=true;return;}
 U used=0,fail=0,disj=0;int nfail=0,nind=0;int timing[27];
 for(int v=0;v<27;v++){
    int i=perm[v];auto &c=cs[i];
    if(!(c.mask&changed)){used|=c.mask;timing[i]=c.cost;continue;}
    U a=0;int h=run(c,a);
    if(h>=0&&(!prescreen||h>=origcost[i])){used|=a;timing[i]=h;continue;}
    if(!rem)return;
    U z=a&~(frozen|changed);
    if(!z)return;
    if(!(z&disj)){disj|=z;if(++nind>rem)return;}
    if(!nfail)fail=z;
    else if(rem==1){fail&=z;if(!fail)return;}
    else if(pop(z)<pop(fail))fail=z;
    if(++nfail>=8)break;
 }
 if(!nfail){
    accept(changed,used,timing);if(!rem||cut)return;
    fail=used&~(frozen|changed);
 }
 while(fail&&!cut){
    int j=bit(fail);U b=1ULL<<j;fail-=b;
    int old=t[j];
    // A complete conventional table has just one transition to halt.
    for(int v=3;v<84&&!cut;v++)if(v!=old){
       t[j]=v;go(changed|b,frozen,rem-1);
    }
    t[j]=old;frozen|=b;
 }
}
int main(int argc,char **argv){
 if(argc<5)return 1;
 ifstream f(argv[1]);out.open(argv[2]);radius=atoi(argv[3]);
 stop=clk::now()+chrono::seconds(atoi(argv[4]));
 for(int &v:t)f>>v;
 for(int i=0;i<27;i++){
    auto&r=cs[i];f>>r.q>>r.x>>r.w>>r.s>>r.y>>r.u>>r.cost>>r.mask;
    origcost[i]=r.cost;perm[i]=i;
 }
 if(argc>=6)prescreen=atoi(argv[5]);
 if(argc>=7){ifstream newtab(argv[6]);for(int&v:t)newtab>>v;}
 for(auto&r:cs){r.mask=0;r.cost=run(r,r.mask);if(r.cost<0)return 4;}
 copy(t,t+40,base);
 sort(perm,perm+27,[](int i,int j){return cs[i].cost<cs[j].cost;});
 if(argc>=9){skipfirst=atoi(argv[7]);skiplast=atoi(argv[8]);}
 if(!skipfirst){
  int a[27];U mask=0;for(int i=0;i<27;i++){a[i]=cs[i].cost;mask|=cs[i].mask;}accept(0,mask,a);
 }
 for(int i=skipfirst;i<skiplast&&!cut;i++){
  for(int v=3;v<84&&!cut;v++)if(v!=base[i]){
   t[i]=v;go(1ULL<<i,(1ULL<<i)-1,radius-1);
  }t[i]=base[i];
 }
 cout<<"calls "<<calls<<" cores "<<passed<<" saved "<<save<<" stopped "<<int(cut)<<"\n";
}
