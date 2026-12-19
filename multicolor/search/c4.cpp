#include <algorithm>
#include <iostream>
#include <fstream>
#include <array>
#include <string>
#include <vector>
using namespace std;
namespace macros{
enum {P,Q,B,R,K,S,T};
int o,c,y,a,b,x,z,pm,rm;
int leftGate=0;
int table[28];
int steps=800, besth=0,best=0,minh=5,opts=0;
long long tries=0,total=0,success=0,depth[100]={},stage[600]={};
ofstream out;
int pack(int w,int r,int q){return w+4*r+8*q;}
void set(int q,int read,int w,int r,int nq){table[4*q+read]=pack(w,r,nq);}
string code(int start=-1){
 string s; if(start<0)start=0;
 auto tag=[start](int q){return q==0?start:q==start?0:q;};
 for(int i=0;i<7;i++){
  if(i)s+="_";
  for(int k=0;k<4;k++){
   int e=table[tag(i)*4+k];if(e<0){s+= e==-1?"---":"1RZ";continue;}
   s+=char(48+(e&3));s+=e&4?'R':'L';s+=char(65+tag(e>>3));
  }
 }
 return s;
}
string key;
struct Tape{
 static constexpr int W=260,Z=90;
 unsigned char t[W]={};
 int h=Z,q=0,l=Z,r=Z;
 int cycle=0;
 void move(int e){
   t[h]=e&3;h+=(e&4)?1:-1;
   q=e>>3;l=min(l,h);r=max(r,h);cycle++;
 }
 string str(){
   string s;
   for(int i=l;i<=r;i++){
     if(h==i)s+=char(65+q);
     s+=char(48+t[i]);
   }
   return s;
 }
 int gate,cur,width,pre;
 int seed(){
  if(q!=S)return 0;
  int i=h+1,dp=0,hi=0;
  while(i<=r){
   int v=t[i];
   if(v==o){dp++;hi=max(hi,dp);}
   else if(v==c){if(!dp)break;dp--;}
   else break;
   i++;
  }
  if(dp||t[i]!=c||t[i+1]!=0)return 0;
  pre=i-h-1;
  i+=2;
  while(t[i]==y)i++;
  for(int j=i;j<=r;j++)if(t[j])return 0;
  int cnt=0,mn=0,mx=0;
  for(int j=h;j>=l-1;j--){
    int v=t[j];
    if(v==x){
     if(cnt!=mx)return 0;
     gate=j;cur=cnt;width=i-j-2;
     return cnt+max(-mn,hi)+1;
    }
    if(v==a)cnt++;
    else if(v==b||v==z)cnt--;
    mn=min(mn,cnt);mx=max(mx,cnt);
  }
  return 0;
 }
};
void play(Tape t,int start){
 tries++;
 int st=0;
 for(;t.cycle<steps&&t.h>5&&t.h<Tape::W-7;){
  int dd=t.seed();
  if(dd>=2){
   ++success;depth[min(dd,99)]++;
   if(dd>best||dd==best&&t.width>besth||dd>=minh){
     string line=key+" "+to_string(dd)+" "+to_string(t.width)+" "+to_string(t.cycle)+" "+to_string(t.cur)+" "+to_string(t.pre)+" "+to_string(t.gate-t.l)+" "+char(start+65)+" "+t.str()+" "+code(start);
     if(dd>best||dd==best&&t.width>besth){best=dd;besth=t.width;cout<<line<<endl;}
     out<<line<<'\n';
   }
   return;
  }
  int &e=table[t.q*4+t.t[t.h]];
  if(e==-2)return;
  if(e==-1){
    for(int v=0;v<56;v++){e=v;Tape w=t;w.move(v);play(w,start);}
    e=-1;return;
  }
  t.move(e);
 }
}
void make(){
 array<int,4>m={0,1,2,3},v=m;
 do{if(m[3])continue;
   o=m[0];c=m[1];y=m[2];
   do{
     a=v[0];b=v[1];x=v[2];z=v[3];
     for(int u=0;u<3;u++)for(int rc:{b,z})for(int restart=0;restart<3;restart++){
       if(restart==2&&u==2)continue;
       rm=u==1;
       fill(table,table+28,-1);
       set(P,o,a,1,Q);set(P,c,b,1,Q);set(Q,o,a,1,P);set(Q,c,b,1,P);
       set(B,a,o,0,B^rm);set(B,b,c,0,B^rm);
       set(R,a,o,0,R^rm);set(R,b,c,0,R^rm);
       set(B,x,o,0,S);set(B^rm,z,rc,1,K);
       set(R,x,a,1,K);if(u==2)set(R,z,a,1,K);
       set(K,o,u==2?z:x,1,P);set(K,c,z,1,Q);
       set(S,a,x,1,P);set(S,b,y,0,S);set(S,z,y,0,S);set(S,x,x,1,Q);
       set(P,y,c,0,B);set(P,0,y,0,T);
       set(Q,0,o,0,R^rm);set(Q,y,o,0,R^rm);
       int w=restart?z:0, st=restart==0?K:restart==1?T:(R^rm);
       set(T,b,y,0,T);set(T,a,w,1,K);set(K,y,0,0,st);set(st,w,c,0,S);
       table[T*4+x]=-2;
       key=to_string(u)+to_string(rc)+to_string(restart)+":";
       for(int j:m)key+=char(j+48);key+=".";for(int j:v)key+=char(j+48);
       for(int i=0;i<7;i++){Tape t;t.q=i;play(t,i);}
       total++;
     }
   }while(next_permutation(v.begin(),v.end()));
 }while(next_permutation(m.begin(),m.end()));
}
}
int main(int argc,char**argv){
 using namespace macros;
 if(argc<2){cerr<<"Usage: c4 output [min_depth] [steps] [opts]\n";return 2;}
 out.open(argv[1]);if(argc>2)minh=atoi(argv[2]);if(argc>3)steps=atoi(argv[3]);if(argc>4)opts=atoi(argv[4]);
 make();cout<<"configs "<<total<<" tries "<<tries<<" good "<<success;
 for(int i=2;i<=min(best,99);i++)cout<<" "<<i<<"/"<<depth[i];cout<<endl;
}
