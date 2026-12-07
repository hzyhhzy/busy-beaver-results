#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <algorithm>
#include <array>
#include <chrono>
using namespace std;
using clk=chrono::steady_clock;
using ll=long long;
const int C=8192;
int a[40],b[40];
unsigned char w[2*C];
ll tested=0,hits=0,moves=0;
int H=0,oldheads[4]={2,14,18,0};
int popn[4]={10,19,29,0};
int tick[3]={232,618,2042};
string pattern[3]={"1212232022","122223133133102","21111313313313302222222"};
inline bool has(int x,int target){
 int y=x-11-oldheads[target];
 const auto &s=pattern[target];
 for(int j=0;j<s.size();j++,y+=2){
    int p=2*w[y]+w[y+1];
    int d=s[j]-48;
    if((d==1||d==2)?(p!=1&&p!=2):(p!=d))return false;
 }
 return true;
}
int run(int start,int target,int initial,int bound,bool exact=false){
 int x=C,q=initial,lo=C,hi=C,p=0;
 if(start!=-1){
   for(char c:pattern[start]){
      int r=c-48;
      w[hi++]=r>>1;w[hi++]=r&1;p+=(r>>1)+(r&1);
   }
   x=C+11+oldheads[start];q=12;
 }
 int ans=-1;
 for(int i=0;i<=bound&&x>600&&x<2*C-600&&q>=0;i++){
   if(q==12&&p==popn[target]&&!w[x+1]&&!w[x+2]&&w[x+3]&&has(x,target)){
     ans=i;break;
   }
   int z=w[x],e=a[2*q+z],y=e>>1&1;
   p+=y-z;w[x]=y;q=e/4-1;x+=2*(e&1)-1;lo=min(x,lo);hi=max(x,hi);++moves;
 }
 fill(w+lo,w+hi+1,0);
 return ans;
}
int main(int argc,char**argv){
 if(argc<5)return 1;
 ifstream f("lead1.in");for(int &v:a)f>>v;copy(a,a+40,b);
 ofstream out(argv[1]);
 int lo=atoi(argv[2]),hi=atoi(argv[3]);auto stop=clk::now()+chrono::seconds(atoi(argv[4]));
 int cnt=0,boost=0,success=0;
 for(int i=0;i<=2;i++){auto n=run(-1,i,17,2600);if(n!=tick[i]){cout<<"bad ref "<<i<<" "<<n<<endl;return 3;}}
 for(int j=lo;j<hi;j++)for(int k=j;k<40;k++){
    for(int u=3;u<=83;u++){
       if(u==b[j])continue;
       a[j]=u;
       for(int v=(k==j?u:3);v<=(k==j?u:83);v++){
          if(v==b[k])continue;
          a[k]=v;
          if((u==3)+(k!=j&&v==3)!=(j==18||k==18))continue;
          if(!(++tested&2047)&&(clk::now()>stop||moves>3100000000LL)){cout<<"interrupted "<<j<<" "<<k<<" "<<tested<<endl;return 2;}
          int first=run(0,1,12,1536);
          if(first<0)continue;
          ++cnt;
          int far=run(0,2,12,6000);
          if(far<0)continue;
          ++hits;
          int best=-1,s=-1;
          for(int q=0;q<20;q++){
             int cost=run(-1,0,q,2200);if(cost>best){best=cost;s=q;}
          }
          if(best<0)continue;
          ++success;
          if(best+far>2042||best>232||first>386||far>1810)boost++;
          out<<j<<" "<<u<<" "<<k<<" "<<v<<" "<<s<<" "<<best<<" "<<first<<" "<<far<<'\n';
       }
       a[k]=b[k];
    }
    a[j]=b[j];
 }
 cout<<lo<<".."<<hi<<" trials "<<tested<<" pass1 "<<cnt<<" pass2 "<<hits<<" joins "<<success<<" gain "<<boost<<" moves "<<moves<<"\n";
}
