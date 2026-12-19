#define RADIX 3
#include "blocks.hpp"
#include <unordered_set>
namespace tr {
using namespace var;
int best=100,mx=0,least=2,nb=0;
long long can=0,nend=0,nboot=0,nstart=0;
unordered_set<string> dedup;
ofstream hits;
int limit=750;
struct Tape{
 static const int N=360,Z=96;
 signed char w[N]={};
 int q=0,h=Z,lo=Z,hi=Z;
 void mv(int e){w[h]=e&3;h+=(e&4)?1:-1;q=e>>3;lo=min(h,lo);hi=max(h,hi);}
 int rd(int i){return w[i];}
 int get2(int i){return w[i-1]*3+w[i];}
 string str(){
    string s;
    for(int i=lo;i<=hi;i++){
        if(i==h)s+=char(q+65);
        s+=char(w[i]+48);
    }
    return s;
 }
};
int av,bv,xv,zv,ov,cv,fv;
string ident;
int test(Tape&t,int&gate,int&width){
 int j=t.h+1;
 if(t.rd(j)!=cv||t.rd(j+1)!=0)return 0;
 j+=2;
 while(t.rd(j)==fv)j++;
 int r=j;
 for(;j<=t.hi;j++)if(t.rd(j))return 0;
 int k=t.h,d=0,mn=0,mx=0;
 for(;k>=t.lo-2;){
   if(t.rd(k)==bv||t.rd(k)==zv){k--;d--;}
   else{
     int v=t.get2(k);
     if(v==xv){
        if(mx!=d)return 0;
        gate=k-1;width=r-k-2;return d-mn+1;
     }
     if(v!=av)return 0;
     k-=2;d++;
   }
   mn=min(mn,d);mx=max(mx,d);
 }
 return 0;
}
string standard(Graph&g,int start,int halt){
 auto tag=[&](int q){return q==0?start:q==start?0:q;};
 string s;
 for(int i=0;i<g.N;i++){
   if(i)s+='_';
   int q=tag(i);
   for(int ch=0;ch<AZ;ch++){
     if(q*AZ+ch==halt){s+="1RZ";continue;}
     int e=g.n[q].e[ch];
     if(e<0){s+="---";continue;}
     s+=char(48+(e&3));s+=(e&4?'R':'L');s+=char(65+tag(e>>3));
   }
 }
 return s;
}
void boot(Graph&g,const int *r,Tape t,int pos,int st,int stop,int fr){
 nboot++;
 for(int k=pos;k<limit&&t.h>12&&t.h<Tape::N-12;k++){
   if(t.q==r[S]){
      int l=-1,w=-1;
      int d=test(t,l,w);
      if(d>=2){
        nstart++;
        if(d>mx||d>=least){
          string s=standard(g,st,stop);
          if(!dedup.insert(s).second)return;
          string row=name+" "+ident+" "+to_string(st)+" "+to_string(d)+" "+to_string(w)+" "+to_string(k)+" "+to_string(l-Tape::Z)+" "+t.str()+" "+s;
          if(d>mx){cout<<"seed "<<row<<endl;mx=d;}
          hits<<row<<'\n';
        }
        return;
      }
   }
   int idx=t.q*AZ+t.w[t.h];if(idx==stop)return;
   int&e=g.n[t.q].e[t.w[t.h]];
   if(e<0){
     if(!fr)return;
     int nn=g.N;
     for(int i=0;i<nn+(nn<targets);i++)for(int j=0;j<8;j++)if((j&3)<AZ){
       e=8*i+j;g.N=max(nn,i+1);Tape u=t;u.mv(e);boot(g,r,u,k+1,st,stop,fr-1);
     }
     g.N=nn;e=-1;return;
   }
   t.mv(e);
 }
}
void analyze(Graph&g,const int*r,int free){
 Tape t;t.q=r[T];t.h=Tape::Z;t.w[t.h-1]=xv/3;t.w[t.h]=xv%3;
 for(int i=1;i<=28;i++)t.w[t.h+i]=fv;
 for(int i=0;i<100&&t.h>=Tape::Z-1&&t.h<=Tape::Z+20;i++){
   int idx=AZ*t.q+t.w[t.h];int e=g.n[t.q].e[t.w[t.h]];
   if(e<0){
      nend++;
      if(free>nb)return;
      int nn=g.N;
      for(int j=0;j<nn+(nn<targets);j++){
        g.N=max(nn,j+1);
        Tape u;u.q=j;boot(g,r,u,0,j,idx,free);
      }
      g.N=nn;return;
   }
   t.mv(e);
 }
}
void instance(int sh,int ret){
 auto&g=engine;
 g.init(7);
 g.dir[T]=0;int ra=R^rm;
 for(int t:{P,A}){
   g.rule(t,o,a,t^1);g.rule(t,c,b,t^1);
 }
 for(int t:{B,R}){
   g.rule(t,a,o,t^rm);g.rule(t,b,c,t^rm);
 }
 g.rule(P,f,c,B);
 for(auto tail:{f,p}){
   g.rule(P,p+tail,f+tail,T);
   for(auto start:{f,p})g.rule(A,start+tail,o,ra);
 }
 g.rule(K,o,x,P);g.rule(K,c,z,A);
 g.rule(B,x,o,S);g.rule(R,x,a,K);
 g.rule(B^rm,z,ret?z:b,K);
 g.rule(S,a,x,P);g.rule(S,b,f,S);g.rule(S,z,f,S);g.rule(S,x,x,A);
 g.rule(T,a,c+p,S);g.rule(T,b,f,T);
 name=to_string(rm)+to_string(ret)+":"+o+c+f+"."+a+b+x+z;
 if(!earlyPattern.empty()&&name.find(earlyPattern)==string::npos)return;
 if(!(flags&1))g.f0.roles=0;
 parts++;g.march(0,0,ext);
}
string s(int a){return string(1,char(a+48));}
void all(){
 p=s(0);
 for(cv=1;cv<=2;cv++){
    fv=3-cv;o=p+s(cv);c=s(cv);f=s(fv);
    for(bv=0;bv<3;bv++)for(zv=0;zv<3;zv++)if(zv!=bv){
      b=s(bv);z=s(zv);int m=3-bv-zv;
      for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
        a=s(i)+s(m);x=s(j)+s(m);av=3*i+m;xv=3*j+m;
        for(rm=0;rm<2;rm++)for(int ret=0;ret<2;ret++)instance(0,ret);
      }
    }
 }
}
}
void complete(Graph g,const int*r){
 using namespace tr;
 int live=AZ*g.N;
 for(int i=0;i<g.N;i++)for(int e:g.n[i].e)live-=e<0;
 valid++;
 if(live<best){best=live;cout<<name<<" "<<g.N<<" "<<live<<" "<<g.str()<<endl;}
 ident="";for(int j=0;j<7;j++)ident+=char(65+r[j]);
 if(out.is_open())out<<name<<" "<<ident<<" "<<live<<" "<<g.str()<<'\n';
 analyze(g,r,AZ*targets-1-live);
}
int main(int argc,char**argv){
 using namespace tr;
 if(argc<7){cerr<<"Usage: tern states extra free flags output min_depth [graphs] [pattern]\n";return 2;}
 targets=atoi(argv[1]);ext=atoi(argv[2]);nb=atoi(argv[3]);flags=atoi(argv[4])|256;
 hits.open(argv[5]);least=atoi(argv[6]);
 if(argc>7&&string(argv[7])!=".")out.open(argv[7]);
 if(argc>8)earlyPattern=argv[8];
 all();
 cout<<"patterns "<<parts<<" graphs "<<graphs<<" dfs "<<tries<<" candidates "<<valid<<" halted "<<nend<<" boots "<<nboot<<" seeds "<<nstart<<" unique "<<dedup.size()<<" mx "<<mx<<endl;
}
