// Shorter NW packet programs by sharing bare runs of address tokens.
// Input rows are source state, letter, destination, length, output.
#include <iostream>
#include <fstream>
#include <algorithm>
#include <vector>
#include <cmath>
#include <array>
#include <random>
#include <string>
using namespace std;
struct Rule{int q,a,t,n,b[3];};
int f[12],ct[8],nr=0;
Rule rules[128];int m;mt19937 engine(42);
int rnd(int n){return unsigned(engine())%n;}
struct Packet{int l=0,u[5]={};int direct=0;};
struct Design{
 int y[10],x[10]; // token places and emitted powers, measured in double addresses
 int a[6];
 Packet d[10];
};
int cost(Design& r,int penalty,bool print=false){
 int occ[2048]={},ov=0,sz=0,h=0,dd[12]={};bool bad=0;
 auto use=[&](int i,int w,int id){
  if(i<0||i+w>=2048){bad=1;return;}
  for(int j=i;j<i+w;j++){
    if(occ[j]&&(!id||occ[j]!=id*8+j-i))ov++;
    else occ[j]=id?id*8+j-i:1;
  }
  h=max(h,i+w);
 };
 for(int j=0;j<m;j++){use(r.y[j],1,0);sz+=2*r.x[j];}
 for(int j=0;j<6;j++){
    int i=r.a[j];use(i,2,0);sz+=(ct[j]+1)*(2*i+1)+2;
 }
 for(int j=0;j<10;j++){
   auto &p=r.d[j];int v=p.l?0:2*p.direct;
   for(int k=0;k<p.l;k++){dd[j]+=r.x[p.u[k]];v+=2*r.y[p.u[k]]+3;}
   if(!p.l)dd[j]=p.direct;
   sz+=f[j]*v;
 }
 // Overlap allowed if the text of an entire production agrees.
 int saved=0;
 for(int j=0;j<nr;j++){
    auto&e=rules[j];
    int v=e.n+1+r.d[e.t].l;
    int addr=dd[e.q]+r.a[e.a];
    int id=(e.n==1?2+6*e.t+e.b[0]:0);
    if(id&&addr<2048&&occ[addr]==id*8){
       int b=r.a[e.b[0]]*2+1+2;
       auto&p=r.d[e.t];b+=p.l?0:2*p.direct;
       for(int k=0;k<p.l;k++)b+=2*r.y[p.u[k]]+3;
       saved+=b;
    }
    use(addr,v,id);sz+=2*e.n;
 }
 if(bad)return 10000000;
 int stop=dd[9]+r.a[4];
 ov+=max(h-stop,0);
 int a=sz+2*stop+3-saved;
 // Input has C, #, and prefix offset of scan. n+63 letters o follow C.
 int init=2*dd[0]+2*r.a[3]+2*r.a[5]+5;
 if(print){
    cout<<"H "<<a<<" tape "<<(a+init)*2+252<<"  err "<<ov<<" frontier "<<h<<" stop "<<stop<<" saved "<<saved<<endl;
    for(int j=0;j<6;j++)cout<<2*r.a[j]+1<<" ";cout<<endl;
    for(int j=0;j<m;j++)cout<<2*r.y[j]+1<<":"<<2*r.x[j]<<" ";cout<<endl;
    for(int j=0;j<10;j++){
      auto&p=r.d[j];cout<<dd[j]*2<<":";
      for(int k=0;k<p.l;k++)cout<<2*r.y[p.u[k]]+1<<",";
      cout<<" ";
    }
    cout<<endl;
 }
 return (a+init)+penalty*ov;
}
void alter(Design &r){
   int k=rnd(16),j=rnd(10),t=rnd(m),l=rnd(5)+1;
   int delta=(rnd(2)?1:-1)*(rnd(5)?1:1+rnd(8));
   if(k<=2){r.x[t]=clamp(r.x[t]+delta,1,160);return;}
   if(k==3){
      if(rnd(4))swap(r.a[l],r.a[rnd(5)+1]);
      else swap(r.y[t],r.a[l]);
      return;
   }
   if(k==4){
      if(rnd(3))r.y[t]=clamp(r.y[t]+delta,2,45);
      else swap(r.y[t],r.y[rnd(m)]);
      return;
   }
   if(k<=7){
      if(k==7){int b=r.a[l];for(int h=1;h<6;h++)if(r.a[h]>=b)r.a[h]=clamp(r.a[h]+delta,2,60);}
      else r.a[l]=clamp(r.a[l]+delta,2,60);
      return;
   }
   if(k==8){swap(r.d[j],r.d[rnd(10)]);return;}
   Packet&p=r.d[j];
   if(k==9||(p.l==0&&rnd(4))){p.direct=clamp(p.direct+delta,2,215);return;}
   if(k==10||k==11){p.l=rnd(5);return;}
   if(k==12){p.l=1+rnd(3);for(int z=0;z<p.l;z++)p.u[z]=rnd(m);return;}
   if(!p.l)p.l=1;
   p.u[rnd(p.l)]=rnd(m);
}
int main(int argc,char**argv){
 ifstream in(argv[1]);int best=9999999;
 while(true){auto &e=rules[nr];if(!(in>>e.q>>e.a>>e.t>>e.n))break;
   f[e.t]++;for(int k=0;k<e.n;k++){in>>e.b[k];ct[e.b[k]]++;}
   nr++;
 }
 if(nr<5)return 2;
 engine.seed(atoi(argv[2]));int reps=atoi(argv[3]),steps=atoi(argv[4]);
 for(int ii=0;ii<reps;ii++){
   m=2+rnd(5);Design r{};
   for(int i=0;i<m;i++){r.x[i]=(i+1)*(18+rnd(16));r.y[i]=i+2;}
   for(int j=1;j<6;j++)r.a[j]=m+j*3+1;
   for(int j=0;j<10;j++){r.d[j].l=1+rnd(2);r.d[j].direct=18+18*j;for(int k=0;k<4;k++)r.d[j].u[k]=rnd(m);}
   r.d[9].l=0;
   if(ii%5){
     m=3;int a=28+rnd(5);
     for(int j=0;j<3;j++){r.y[j]=j+2;r.x[j]=a*(j==0?1:j+2);}
     int pos[]={0,6,16,11,21,26};copy(pos,pos+6,r.a);
     int vs[]={1,3,5,4,6,2,7,6,8,9};
     int ways[]={0,1,11,2,3,31,22,32,33,222};
     for(int j=0;j<10;j++){int t=ways[vs[j]];Packet&p=r.d[j];p.l=0;while(t){p.u[p.l++]=t%10-1;t/=10;}}
   }
   for(int st=0;st<steps;st++){
     double u=double(st)/steps;
     int pen=24+int(180*u*u);
     double T=27*exp(-4*u);
     auto z=r;alter(z); if(!rnd(12))alter(z);
     int sa=cost(r,pen),sb=cost(z,pen);
     if(sb<=sa||double(engine())/4294967296.<exp(double(sa-sb)/T))r=z;
     if(min(sa,sb)<best){
        int score=cost(r,20000);
        if(score<best&&score<19999){best=score;cout<<ii<<" "<<st<<" m="<<m<<endl;cost(r,pen,true);}
     }
   }
 }
}
