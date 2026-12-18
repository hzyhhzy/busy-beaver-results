// Enumerate choices for an initial state and for open transitions reached on
// blank tape. A discovered state is named only when first entered.
#define EMBED
#include "../search/opt.cpp"
#include <bit>
#include <fstream>
#include <sstream>
#include <set>
#include <unordered_set>
#include <cstdint>
using u64=unsigned long long;
namespace wb{
int cap=4000,depth=512,mode=0,trim=9,off=0,ph=1,orient=0;
u64 calls=0,un=0,saved=0,slots=0,runs=0,checks=0,active[8]={},hi[4]={};
int peak=0,best=0,width=0,maxs=0;
string id;
ofstream dest;
int nc=0;
constexpr int size0=8192,center=size0/2;
int a[size0]={};
u64 salts[size0];
u64 mix(u64 x){
   x^=x>>30; x*=0xbf58476d1ce4e5b9ull;
   x^=x>>27; x*=0x94d049bb133111ebull;
   return x^(x>>31);
}
string word(int p,int q,int l,int h){
 string s;for(int i=l;i<=h;i++){
    if(i==p)s+=char(65+q);
    s+=char(48+a[i]);
 }return s;
}
struct Trace{int e=-1,t=0,why=0,l,h,p,q,used=0,turn=0,n=0,acts=0,stages=0,group=0;};
bool finalok(const Graph&g,int k){
   int p=256+2*k+1,q=4;
   int t[640]={};for(int i=0;i<k;i++)t[257+2*i]=1;
   t[256+2*k]=((id[3]-48)>>1);
   t[p]=(id[0]-48)>>1;
   for(int i=0;i<1600;i++){
      int e=g.n[q].e[t[p]];if(e<0)return true;
      t[p]=e&1;q=e>>2;p+=(e&2)-1;if(p<0||p>=640)return false;
   }
   return false;
}
int low=center,high=center;
u64 trail[128]={},seen[128]={};
Trace walk(const Graph&g,int start){
   calls++;
   memset(a+low,0,(high-low+1)*sizeof(int));
   int q=start,p=center,l=p,h=p,dir=0;
   int k=0;u64 hash=0;unsigned ar=0;int best=0;
   int counts[2][16]={};Trace d;
   for(;k<cap;k++){
      l=min(l,p);h=max(h,p);
      int b=a[p],s=2*q+b,v=g.n[q].e[b];
      if(v<0){d.e=s;d.why=1;break;}
      ar|=1u<<s;
      if(q==6&&p-l>=4&&p>=12&&p+6<size0&&a[p]&&a[p+1]&&!a[p+2]){
        int r=p+1;bool ok=true;
        if(a[r+3])ok=false;
        if(ok){
          int j=r+2;for(;j<=h&&a[j]&&!a[j+1];j+=2);
          int end=j;while(j<=h&&!a[j])j++;
          if(j<=h)ok=false;
          if(ok){
             int before=r-2;while(before>=l-1&&a[before+1])before-=2;
             string bits;for(int k=before+2;k<=r;k+=2)bits+=char(48+a[k]);
             auto pad=bits.rfind("000");int first=0;
             while(first<(int)bits.size()&&bits[first]=='0')first++;
             int high0=0;for(int i=0;i<(int)bits.size();i++)if(bits[i]=='1'){int w=i;while(w<(int)bits.size()&&bits[w]=='1')w++;high0=max(high0,w-i);i=w-1;}
             int W=(end-before-2)/2;
             if(W>=(mode&8?14:7)&&high0>=(mode&8?9:2)&&d.stages<5&&(!(mode&1)||first>=3)&&(!(mode&2)||finalok(g,13))){
                 string left="";for(int i=l;i<=before+1;i++)left+=char(48+a[i]);
                 auto p0=left.find("1");left=p0==string::npos?".":left.substr(p0);
                 if(high0>d.group||(!d.stages)){
                     d.stages++;d.group=high0;
                     dest<<id<<" "<<char(start+65)<<" "<<k<<" "<<W<<" "<<first<<" "<<high0<<" "<<left<<" "<<bits<<" "<<g.str()<<"\n";saved++;
                  }
                  if(first>=3&&high0>=13)break;
             }
          }
        }
      }
      if(false&&q==trim){
          d.n++;
          if(a[p+off]!=ph)d.acts++;
          if(p-l>=7&&p+8<size0){
             int j=p+off-2,nn=0;
             for(;j>=l+1&&a[j]==1-ph&&a[j+(orient?-1:1)]==1-ph;j-=2)nn++;
             if(j>=l+3&&a[j]==ph&&a[j-2]==ph&&a[j-4]==ph)best=max(best,nn);
          }
      }
      if((k&15)==15){
         auto x=hash^mix(p*19+q);
         int j=int(x&127);
         if(seen[j]==calls&&trail[j]==x){d.why=2;break;}
         seen[j]=calls;trail[j]=x;
      }
      if((v&1)!=b){a[p]^=1;hash^=salts[p];}
      int u=(v&2)-1;
      if(u!=dir){d.turn++;dir=u;}
      p+=u;q=v>>2;
      if(p<l||p>h){
         if(++counts[p>h][q]>depth||p<10||p>=size0-10){d.why=3;break;}
         // Repetition of a virgin state in a purely outward run.
         int r=q;unsigned seen0=0;
         for(;;){
            if((seen0>>r)&1){d.why=4;break;}
            int w=g.n[r].e[0];
            if(w<0||((w&2)-1)!=u)break;
            seen0|=1<<r;r=w>>2;
         }
         if(d.why)break;
      }
   }
   d.l=low=l;d.h=high=h;d.t=k;d.used=popcount(ar);d.p=p;d.q=q;d.group=best;
   return d;
}
void visit(Graph&g,int start,int remaining){
   if(remaining<=0)return;
   if((mode&1)&&remaining==1&&(!finalok(g,9)||!finalok(g,17)))return;
   active[min(7,remaining)]++;
   auto d=walk(g,start);
   if(d.t>maxs)maxs=d.t;
   peak=max(peak,d.used);width=max(width,d.h-d.l);
   if(d.e>=0)un++;
   if(d.why==0)runs++;
   if(d.e<0||remaining==1||d.e==18)return;

   int nn=g.N;int&v=g.n[d.e/2].e[d.e&1];
   for(int e=0;e<4*min(16,nn+1);e++){
     g.N=max(nn,1+(e>>2));v=e;
     visit(g,start,remaining-1);
   }
   g.N=nn;v=-1;
}
int main0(int argc,char**argv){
 for(int i=0;i<size0;i++)salts[i]=mix(257+i);
 ifstream f(argv[1]);
 dest.open(argv[2]);
 if(argc>3)cap=atoi(argv[3]);
 if(argc>4)depth=atoi(argv[4]);
 if(argc>5)mode=atoi(argv[5]);
 string line;
 unordered_set<string>seen;
 while(getline(f,line)){
    istringstream in(line);int cost;string t;
    if(!(in>>id>>cost>>t)||t.size()<60||id[1]!='0')continue;
    if(!seen.insert(t).second)continue;if(mode&4&&cost>27)continue;
    orient=(mode&1);ph=id[1]-48;
    off=(id.back()=='1'?0:-1);if(orient)off=off?0:1;
    if(mode&2)off=0;
    trim=9;
    int m=((int)t.size()+1)/7;
    Graph g;g.init(m);
    for(int h=0;h<m;h++)for(int b:{0,1}){
       int j=7*h+3*b;
       if(t[j]!='-')g.set(h,b,t[j]-48,t[j+1]=='R',t[j+2]-65);
    }
    nc++;checks+=32-cost;
    for(int i=0;i<min(16,m+1);i++){
       g.N=max(m,i+1);
       visit(g,i,32-cost);
    }
 }
 cout<<nc<<" tables "<<calls<<" runs "<<runs<<" unresolved "<<un<<" reached free "<<saved<<" saved peak used "<<peak<<" time "<<maxs<<" span "<<width<<" leading "<<best<<" remaining";
 for(auto u:active)cout<<" "<<u;cout<<endl;
 return 0;
}
}
void complete(Graph){}
int main(int argc,char**argv){return wb::main0(argc,argv);}
