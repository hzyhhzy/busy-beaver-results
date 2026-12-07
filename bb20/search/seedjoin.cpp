#include <iostream>
#include <fstream>
#include <string>
#include <array>
#include <set>
#include <algorithm>
#include <chrono>
using namespace std;
using clk=chrono::steady_clock;
clk::time_point until;
const int L=40000,C=L/2;
unsigned char w[L]={};int a[40],p[40],d[27],R,tra=0,halts=0,seeds=0,parts=0;
int horizon=3000,ntab=0,signs=0,score0=0;
long long steps=0,limit=8000000000LL;
bool stopped=false;
ofstream dest;
set<string> seen;
int pairat(int h){return 2*w[h]+w[h+1];}
inline bool eq(int x){
 if(!w[x+3]||!w[x+5]||!w[x-2]||!w[x-3])return false;
 for(int j:{-13,-11,-9,-7,-5,-1}){
  if(w[x+j]+w[x+j+1]!=1)return false;
 }
 return true;
}
void bench(int init){
 int q=init,x=C,lo=x,hi=x,ones=0,t=0;
 tra++;
 for(;t<=horizon&&x>18&&x<L-18;t++){
    if(q<0){++halts;break;}
    if(q==12&&ones==10&&eq(x)){
      dest<<t<<" "<<init<<" "<<x-C<<" "<<R<<" ";
      for(int j=-13;j<=-1;j+=2)dest<<pairat(x+j);
      for(int v:d)dest<<" "<<v;
      for(int v:a)dest<<" "<<v;dest<<"\n";++seeds;
      bool ok=t>=232,up=t>232;
      for(int v:d){ok&=(v>=0);up|=(v>0);}
      if(ok&&up&&++signs<=12){
       cout<<"gain "<<t<<" q"<<init<<" codes ";for(int v:d)cout<<v<<",";cout<<endl;
      }
      break;
    }
    int b=w[x],v=a[2*q+b];w[x]=v>>1&1;ones+=w[x]-b;q=v/4-1;x+=2*(v&1)-1;
    lo=min(lo,x);hi=max(hi,x);
 }
 fill(w+lo,w+hi+1,0);steps+=t;
}
void plug(int i,int halt,int r){
 if(stopped||r<0||halt>1)return;
 for(;i<40;i++)if(a[i]<0){
  for(int v=3;v<=83&&!stopped;v++){
    a[i]=v;plug(i+1,halt+(v==3),r-(v!=p[i]));
  }
  a[i]=-1;return;
 }
 if(halt!=1)return;
 string key;for(auto v:a)key+=char(v);
 if(!seen.insert(key).second)return;
 if((++ntab&63)==0&&(steps>limit||clk::now()>=until||ntab>400000)){stopped=true;return;}
 for(int init=0;init<20;init++)bench(init);
}
int main(int c,char**v){
 if(c<7)return 2;
 ifstream basis(v[1]);for(auto &e:p)basis>>e;
 dest.open(v[2]);int rad=atoi(v[3]);horizon=min(18000,atoi(v[4]));
 until=clk::now()+chrono::seconds(atoi(v[5]));
 for(int j=6;j<c&&!stopped;j++){
  ifstream in(v[j]);int h;
  while(!stopped&&in>>R>>h){
   for(auto &z:d)in>>z;
   for(auto &z:a)in>>z;
   int r=rad;
   for(int i=0;i<40;i++)if(a[i]>=0&&p[i]!=a[i])r--;
   if(h>3)return 3;
   ++parts;plug(0,count(a,a+40,3),r);
  }
 }
 cout<<parts<<" partial, "<<ntab<<" distinct, "<<tra<<" starts, "<<halts<<" halts, "<<seeds<<" joins, "<<signs<<" dominate old, "<<steps<<" steps, stopped "<<(int)stopped<<endl;
}
