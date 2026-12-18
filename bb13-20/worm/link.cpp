// Search for a binary fixed-stride worm machine by finite window synthesis.
// A/B sweep right via C/D, E returns via F, G/H/I test residue modulo three.
#define EMBED
#include "../search/opt.cpp"
#include <bit>
#include <fstream>
#include <sstream>
#include <unordered_set>
using U64=unsigned long long;
namespace slots{
constexpr int a=0,b=1,j=8;
int revL=0,pay=0,pp=0,gap=0,select=0,var=0,half=0,pat=0,kpd=0,spc=0,offset=0;
int wig=0;int maxk=10,limit=20,level=0,required=-1;
U64 cap=0,nodes=0,exact=0,passed=0,admit=0,rooted=0,haltok=0,seeded=0,loops=0,fl[64]={},trial=0;
int mincost=64,mins=64;
string label;
ofstream results,boots;
unordered_set<string> seen;
struct Spot{
   unsigned w;
   int p,q;
   bool operator==(const Spot&t)const{return w==t.w&&p==t.p&&q==t.q;}
   int step(const Graph&g){
      int i=2*q+((w>>p)&1);
      int v=g.n[q].e[i&1];
      if(v<0)return i;
      w^=(((w>>p)^v)&1U)<<p;q=v>>2;p+=(v&2)-1;return -1;
   }
};
unsigned pack(string s){
   unsigned a=0;for(int i=0;i<(int)s.size();i++)a|=(s[i]-48)<<i;
   return a;
}
struct Test{
   int n,sz,budget;Spot input,output[8];
   Test& add(string s,int pos,int st){
      assert(s.size()==sz&&n<8);output[n++]={pack(s),pos,st};return *this;
   }
   int check(const Graph&g,Spot&p,int&steps) const{
      p=input;
      for(steps=0;steps<=budget&&steps<limit;steps++){
         for(int i=0;i<n;i++)if(p==output[i])return -1;
         if(p.p<0||p.p>=sz)return -2;
      bool ok=false;
      for(int h=0;h<n;h++){
        unsigned r=p.w^output[h].w;
        int left=min(min(p.p,output[h].p),int(countr_zero(r)));
        int right=max(max(p.p,output[h].p),int(bit_width(r))-1);
        if(2*(right-left)-abs(p.p-output[h].p)+steps<=budget)ok=true;
      }
      if(!ok||steps==budget)return -2;
         int k=p.step(g);if(k>=0)return k;
      }
      return -2;
   }
};
Test spec[64];int ns;
Test& test0(string s,int pos,int st){
  auto &t=spec[ns++];t.sz=(int)s.size();t.input={pack(s),pos,st};t.n=0;
  if(st==0||st==1)t.budget=3;
  else if(st==j)t.budget=3;
  else if(st==4&&pos+1==s.size())t.budget=2;
  else t.budget=pos+int(s.size());
  t.budget+=wig;return t;
}
int active(const Graph&g){
   int x=0;for(int i=0;i<g.N;i++)for(int e:g.n[i].e)x+=e>=0;return x;
}
string bit(int k){return string(1,k+48);}
void report(Graph&g,int free,int phase);
void solve(Graph&g,U64 jobs,int free,int phase){
 if(++nodes>cap&&cap)return;
 int k=-1,value=-1000,id=-1;Spot v{};U64 missing=0;
 for(U64 sub=jobs;sub;sub&=sub-1){
    int i=countr_zero(sub);Spot p;int steps=0;
    int t=spec[i].check(g,p,steps);
    if(t==-1){jobs^=1ull<<i;continue;}
    if(!free||t<0)return;
    missing|=1ull<<t;
    if(popcount(missing)>free)return;
    int z=24*int(p.p==0||p.p+1==spec[i].sz)-spec[i].sz*2+steps-int(spec[i].n);
    if(z>value){value=z;k=t;id=i;v=p;}
 }
 if(k<0){report(g,free,phase);return;}
 fl[id]++;auto&w=spec[id];
 int &e=g.n[k/2].e[k%2];int nn=g.N;
 for(int d:{-1,1}){
   int h=v.p+d;
   if(h<0||h>=w.sz){
      for(int i=0;i<w.n;i++){
         Spot r=w.output[i];
         if(r.p!=h||((r.w^v.w)&~(1u<<v.p)))continue;
         e=4*r.q+(d+1)+(r.w>>v.p&1);solve(g,jobs^(1ull<<id),free-1,phase);
      }
   }else{
      for(int q=0;q<nn+int(nn<targets);q++)for(int val=0;val<=1;val++){
        g.N=max(nn,q+1);e=4*q+d+1+val;
        solve(g,jobs,free-1,phase);
      }
      g.N=nn;
   }
 }
 e=-1;
}
void report(Graph&g,int free,int phase){
   exact++;int cost=active(g);
   if(mincost>cost||mins>g.N){
     mincost=min(mincost,cost);mins=min(mins,g.N);
     cout<<"core "<<label<<" "<<cost<<" "<<g.str()<<endl;
   }
   if(exact<=125000&&results.is_open())results<<label<<" "<<cost<<" "<<g.str()<<"\n";
}


string W(int x,int y=1){return bit(x)+bit(y);}
int W0=0;


int alt=0;
void raw(const string&x,int s,int st,const string&y,int t,int tt,int steps=10){
 auto&z=test0(x,s,st);z.add(y,t,tt);z.budget=steps+wig;
}
void setup(int v,int b,int ctr=0,int mo=0){
 ns=0;
 string ma[2]={"01","11"},mr[2]={W(ctr,v),W(!ctr,v)};
 // A, B, E, G, J
 for(int h:{0,1}){
    for(int k:{0,1}){
       string t=W(k^b,1-v);
       raw(ma[k],0,h,t,2,h,4);
       raw(mr[k]+ma[h],1,4,ma[k]+mr[h],4,h,7);
    }
    raw(W(h^b,1-v),1,4,ma[h],-1,4,4);
    raw("10",0,h,ma[h],-1,4,7);
    raw("00",0,h,h?"01":"00",-1,4,7);
 }
 if(!mo){
    raw("01",1,9,"10",-1,9,8);
    raw("11",1,9,"10",-1,6,8);
 }else{
    raw("0110",1,9,"1010",-1,9,10);
    raw("1110",1,9,"1010",-1,6,10);
 }
 auto&z=test0(mr[0]+"00",1,4);
 z.add("0110",1,9).add("0101",3,9).add("1010",-1,9).add("0100",1,9);
 z.budget=11+wig;
 for(int i:{0,1})for(int h:{0,1}){
    auto u=ma[i]+ma[h];
    raw("11"+u,5,6,"11"+u,-1,6,10);
    raw("01"+u,5,6,mr[0]+u,2,0,10);
 }
 if(mo){
    // For a fuel-free start a final neutral must first be added.
    raw("0100",1,9,"1000",-1,9,10);
 }
}
bool verify(Graph&g){
   for(int i=0;i<ns;i++){Spot p;int c;if(spec[i].check(g,p,c)!=-1)return false;}
   return true;
}
struct Frames{
 Graph g; int fixed=0,u=0;
};
int cancel[30],counted[30],post[30];
int ex0=0;
U64 score=0;
int stidx[64],pref=0;
bool inspect(Graph&g,int i,int &un,unsigned &track,int stop,int&pos,int&steps){
 auto&v=spec[i];Spot p=v.input;un=-1;track=0;
 for(steps=0;steps<=v.budget;steps++){
    for(int r=0;r<v.n;r++)if(p==v.output[r])return true;
    if(p.p<0||p.p>=v.sz||steps==v.budget)return false;
    int z=2*p.q+int(p.w>>p.p&1);
    if(g.n[z/2].e[z%2]<0){un=z;pos=p.p;return false;}
    track|=1u<<z;
    p.step(g);
 }
 return false;
}

int link=1,depth=3,frozen=0,mode=0;
const unsigned ON=(1u<<30)-1u;
int& ref(Graph&g,int e){return g.n[e/2].e[e&1];}
void rules(int v,int b,int opt){
 setup(v,b,0,0);
 string ma[2]={"01","11"},mr[2]={W(0,v),W(1,v)};
 if(opt&1){
   ns-=4;
   for(int i:{0,1})for(int h:{0,1}){
      auto u=ma[i]+ma[h];
      raw("11"+u+"1",5,6,"11"+u+"1",-1,6,14);
      raw("01"+u+"1",5,6,mr[0]+u+"1",2,0,14);
   }
 }
 if(opt&2){
   // J always starts at the y of a neutral with one unit of fuel to its right.
   ns-=0;
   for(int i=0;i<ns;i++)if(spec[i].input.q==9){
      int h=(spec[i].input.w&1);
      spec[i].sz=4;spec[i].input.w|=4;
      spec[i].output[0].w|=4;spec[i].budget+=4;
   }
   auto&z=spec[16]; // last queue letter
   if(z.input.q!=4||z.sz!=4)abort();
   z.n=0;z.add("0110",1,9).add("1010",-1,9);
 }
}
struct Tag{string name;Graph g;string code;int distance;};
vector<Tag>pool;
unsigned usedOn(Graph&g,int i){
   int e=-1,m=0,p=0;unsigned trial;
   bool ok=inspect(g,i,e,trial,0,p,m);
   if(!ok)return 0;return trial;
}
void push(Graph&g,int dist){
   string c=g.str();if(!seen.insert(c).second)return;
   int n=active(g);
   if(dist>0)results<<label<<" "<<n<<" "<<c<<"\n";
   pool.push_back({label,g,c,dist});
   if(n<mincost){mincost=n;cout<<"cost "<<n<<" "<<c<<endl;}
}
void fast(Graph&g,int dist){
   unsigned roles[30]={},used=0;
   for(int i=0;i<ns;i++){
     unsigned e=usedOn(g,i);used|=e;if(!e)return;
     for(;e;e&=e-1)roles[countr_zero(e)]|=1u<<i;
   }
   unsigned all=(1u<<ns)-1;
   for(int z=0;z<30;z++){
     if(z==18)continue;
     if(!roles[z]){
        if(ref(g,z)>=0){
           int e=ref(g,z);ref(g,z)=-1;push(g,dist);ref(g,z)=e;
        }
        continue;
     }
     int &w=ref(g,z),old=w;
     for(int e=0;e<60;e++){
       if(old==e)continue;
       w=e;unsigned sub=roles[z];
       unsigned repair=(ON&~(1u<<18))^(1u<<z);
       bool fail=false;
       nodes++;
       int failed=-1;
       for(;sub;sub&=sub-1){
          int i=countr_zero(sub),m,n,l;unsigned path;
          bool ok=inspect(g,i,m,path,0,n,l);
          if(ok)continue;
          if(!link){fail=true;repair=0;break;}
          fail=true;failed=i;
          if(m>=0)path|=1u<<m;
          repair&=path;
          if(!repair)break;
       }
       if(!fail){push(g,dist);continue;}
       for(;repair;repair&=repair-1){
           int y=countr_zero(repair);if(roles[y]&&y<z)continue;
           int&u=ref(g,y),old2=u;
           for(int e2=0;e2<60;e2++){
              if(e2==old2)continue;
              u=e2;nodes++;
              if(!usedOn(g,failed))continue;
              unsigned need=(roles[z]|roles[y])^(1u<<failed);
              for(;need;need&=need-1)if(!usedOn(g,countr_zero(need)))break;
              if(!need)push(g,dist);
           }
           u=old2;
       }
     }
     w=old;
   }
}
int execute(int argc,char**argv){
 ifstream f(argv[1]);results.open(argv[2]);depth=atoi(argv[3]);cap=atoll(argv[4])*1000000ull;
 if(argc>5)mode=atoi(argv[5]);if(argc>6)link=atoi(argv[6]);if(argc>7)wig=atoi(argv[7]);
 string line,t;
 while(getline(f,line)){
    istringstream in(line);in>>label;while(in>>t);
    if(t.size()<85||label[1]!='0'||label.back()!='0'||t.substr(63,3)!="---")continue;
    int d=label[0]-48;rules(d>>1,d&1,mode);
    Graph g;g.init(15);
    int n=(int(t.size())+1)/7;for(int i=0;i<n;i++)for(int j=0;j<2;j++){
       int p=7*i+3*j;if(t[p]!='-')g.set(i,j,t[p]-48,t[p+1]=='R',t[p+2]-65);
    }
    if(!verify(g))continue;
    push(g,0);trial++;
 }
 unsigned l=0;int prev=-1;
 for(;l<pool.size();l++){
    Tag t=pool[l];if(t.distance>=depth||nodes>=cap)break;
    if(prev<t.distance){prev=t.distance;cout<<prev<<" pool "<<pool.size()<<" nodes "<<nodes<<endl;}
    label=t.name;
    int d=label[0]-48;rules(d>>1,d&1,mode);
    fast(t.g,t.distance+1);
 }
 cout<<"tried "<<trial<<" walked "<<l<<" nodes "<<nodes<<" total "<<pool.size()<<endl;
 return 0;
}
}
void complete(Graph){}
int main(int argc,char**argv){return slots::execute(argc,argv);}
