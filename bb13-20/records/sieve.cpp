// Search odd-width binary worms. Simulate only up to a verified entry candidate.
// The score heuristics and the simulation cutoffs have no role in a proof.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using u64=uint64_t;
constexpr int MAX=4096, MID=MAX/2;
int a[MAX], lo=MID, hi=MID;
int step_limit,span_limit,cap,mode,goal;
u64 calls,steps,hits,solved,term,walks,peak;
u64 salt[MAX],seen[128],key[128];
u64 mix(u64 x){
 x^=x>>30;x*=0xbf58476d1ce4e5b9ull;
 x^=x>>27;x*=0x94d049bb133111ebull;
 return x^(x>>31);
}
ofstream dest;
struct Table{
 int m[52],n,stride,minscore;
 string name;
 string code(){
    string s;
    for(int i=0;i<n*2;i++){
       if(i&&i%2==0)s+='_';int e=m[i];
       if(e<0)s+="---";
       else {s+=char(48+(e&1));s+="LR"[e>>1&1];s+=char(65+(e>>2));}
    }
    return s;
 }
 void read(string s){
    n=(s.size()+1)/7;memset(m,-1,sizeof(m));
    for(int i=0;i<n*2;i++){
      int b=7*(i/2)+3*(i%2);
      if(s[b]!='-')m[i]=4*(s[b+2]-65)+2*(s[b+1]=='R')+(s[b]-48);
    }
 }
 int observe(int st,int p,int l,int h,int t){
    // J on the right endpoint of an ordinary live bit.
    if(!a[p-1]||!a[p]||p-l<stride*2-1||!a[p+1]||a[p+2])return 0;
    int end=p+1;while(a[end]&&!a[end+1])end+=2;
    for(int i=end;i<=h;i++)if(a[i])return 0;
    int j=p-2;while(a[j])j-=2;
    int guard=0;while(j+2*guard<p&&!a[j+1+2*guard])guard++;
    if(guard<stride)return 0;
    if(!(mode&4))for(int i=l;i<=j;i++)if(a[i])return 0;
    int r=j+2*guard+1;
    int w=(end-r)/2, seq=0;for(;r+2*seq<p&&a[r+2*seq];seq++);
    if(w<goal+1||seq<goal)return 0;
    string word;
    for(int i=r;i<p;i+=2)word+=char('0'+a[i]);
    int valid=1;
    for(int i=1;i<word.size();i++)if(i%stride&&word[i]=='1'&&word[i-1]=='0')valid=0;
    if((mode&1)&&!valid)return 0;
    string left;
    for(int i=l;i<=j;i++)left+=char(48+a[i]);
    left=left.find("1")!=string::npos?left.substr(left.find("1")):".";
    dest<<name<<" "<<char(st+65)<<" "<<t<<" "<<w<<" "<<guard<<" "<<seq<<" "<<valid<<" "<<left<<" "<<word<<" "<<code()<<"\n";
    hits++;
    if((u64)seq>peak){
       peak=seq;
       cout<<"peak "<<peak<<" calls "<<calls<<" "<<name<<" "<<char(st+65)<<" "<<t<<" "<<w<<" "<<word.substr(0,110)<<endl;
       dest.flush();
    }
    return 1;
 }
 int run(int st){
    calls++;fill(a+lo,a+hi+1,0);
    int p=MID,q=st,l=MID,h=MID,r=-1,k=0;
    int moves[2][25]={};u64 hash=0;
    for(;k<step_limit;k++){
       int s=2*q+a[p],e=m[s];
       if(e<0){if(s!=18)r=s;else term++;break;}
       if(q==9&&p>=l+stride*2-1&&observe(st,p,l,h,k)){solved++;break;}
       if(k%32==31){
          u64 u=hash^mix(29*p+q);int z=u&127;
          if(seen[z]==calls&&key[z]==u)break;
          seen[z]=calls;key[z]=u;
       }
       if((e&1)!=a[p]){a[p]^=1;hash^=salt[p];}
       p+=(e&2)-1;q=e>>2;
       if(p<l||p>h){
          int b=p>h;
          if((b?++h:--l),++moves[b][q]>span_limit||p<12||p>MAX-15)break;
          // Strictly one-way infinite drift in virgin cells.
          int t=q;unsigned used=0;
          while(1){
            if((used>>t)&1){k+=1;goto done;}
            used|=1u<<t;int v=m[2*t];if(v<0||((v>>1)&1)!=b)break;t=v>>2;
          }
       }
    }
    done:
    lo=l;hi=h;steps+=k;return r;
 }
 void extend(int st){
    int s=run(st);if(s<0)return;
    int old=n;walks++;
    for(int j=0;j<4*min(cap,old+1);j++){
       m[s]=j;n=max(old,1+j/4);extend(st);
    }
    m[s]=-1;n=old;
 }
};
int main(int argc,char**argv){
 ifstream src(argv[1]);dest.open(argv[2]);cap=atoi(argv[3]);
 step_limit=atoi(argv[4]);span_limit=atoi(argv[5]);goal=atoi(argv[6]);mode=atoi(argv[7]);
 for(int i=0;i<MAX;i++)salt[i]=mix(3439+i);
 Table t;string s;int nr=0;
 while(src>>t.name>>t.stride>>s){
    nr++;
    t.read(s);int n=t.n;
    for(int i=0;i<min(cap,n+1);i++){
        t.n=max(n,i+1);
        if((mode&2)&&i+2<n)continue;
        t.extend(i);
    }
 }
 cout<<nr<<" inputs "<<calls<<" calls "<<steps<<" steps "<<walks<<" unresolved "<<term<<" halts "<<solved<<" seeds"<<endl;
}
