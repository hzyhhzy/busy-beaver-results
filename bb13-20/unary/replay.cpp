// Replays unaccelerated 15x2 executions from cases provided by check.py.
// MSVC: cl /EHsc /O2 /std:c++20 unary\replay.cpp
// g++:  g++ -O3 -std=c++17 unary/replay.cpp -o replay
#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <cstdint>
#include <stdexcept>
using namespace std;
struct Edge{int write,dx,next;};
int main(int argc,char **argv){
 if(argc!=2){cerr<<"supply replay cases\n";return 1;}
 ifstream f(argv[1]);
 string m;f>>m;
 if(m.size()!=104)throw runtime_error("bad table");
 Edge tr[15][2];
 for(int q=0;q<15;q++)for(int x=0;x<2;x++){
    int i=q*7+x*3;
    tr[q][x]={m[i]-'0',m[i+1]=='R'?1:-1,m[i+2]-'A'};
 }
 string program;
 f>>program;
 string label,in,out;int gap,nextgap;
 int tests=0;uint64_t total=0;
 while(f>>label>>gap>>nextgap>>in>>out){
    string init=program+string(2*gap,'0')+"10"+in;
    string dest=program+string(2*max(nextgap,0),'0')+"10"+out;
    vector<unsigned char> t(max(init.size(),dest.size())+(nextgap<0?16384:16));
    for(int j=0;j<init.size();j++)t[j]=init[j]-48;
    int x=int(program.size())+2*gap+1,q=0,target=int(program.size())+2*nextgap+1;
    uint64_t steps=0;
    while(true){
       if(q==25)break;
       if(nextgap>=0&&q==0&&x==target&&t[x-1]==1&&t[x]==0&&t[x+1]==0){
          int i=0;
          for(;i<t.size();i++)if(t[i]!=(i<dest.size()?int(dest[i]-'0'):0))break;
          if(i==t.size())break;
       }
       if(x<0||x>=t.size()||q<0||q>=15||steps>500000000){
          cerr<<"invalid run "<<label<<" q="<<q<<" x="<<x<<" t="<<steps<<endl;return 1;
       }
       const auto &a=tr[q][t[x]];
       t[x]=a.write;x+=a.dx;q=a.next;++steps;
    }
    if((q==25)!=(nextgap<0)){cerr<<"bad halt "<<label<<" step="<<steps<<endl;return 2;}
    if(label=="n4"||label=="one"||nextgap<0)cout<<label<<" "<<steps<<" steps, head "<<x<<" final "<<char(q+'A')<<endl;
    total+=steps;++tests;
 }
 if(!tests)return 2;
 cout<<tests<<" trajectories, "<<total<<" individual transitions validated"<<endl;
}
