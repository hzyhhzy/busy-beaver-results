// Standard tape simulation of consecutive full configurations, counted from blank.
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
struct Step { int write,move,dest; };
bool trial(string name,string program,int M,int r) {
    Step table[26][10]={};
    // A negative flag -s-1 means state s scans the second cell of the goal.
    int q=0,i=0;int skip=M<0?1:0;if(skip)M=-M-1;
    for(size_t j=0;j<program.size();){
        if(program[j]=='_'){++q;i=0;++j;continue;}
        if(program[j]!='-'){
            assert(program[j]>='0'&&program[j]<='9'&&q<26&&i<10);
            table[q][i]={program[j]-'0',program[j+1]=='R'?1:-1,program[j+2]-'A'};
        }
        ++i;j+=3;
    }
    vector<string> goal(r);for(auto &x:goal) cin>>x;
    int head=0,s=0,ink=0,stage=0;
    constexpr int range=1<<20;
    vector<unsigned char> tape(2*range,0);
    auto left=tape.data()+range;
    long long j=0;
    for(string &w:goal){
        // For trials with retained stack history, @ marks the head inside the word.
        if (auto k=w.find('@'); k!=string::npos) {skip=int(k);w.erase(k,1);}
        int need=int(count_if(w.begin(),w.end(),[](char a){return a!='0';}));
        for(;;){
            if(head-skip < -range || head>=range-(int)w.size()||s<0||s>=25||j>=20000000000LL){
                cerr<<name<<" failed at "<<j<<" head "<<head<<" state "<<s<<endl;return false;
            }
            if(s==M&&ink==need){
                bool ok=true;
                for(int k=0;k<(int)w.size();++k)if(left[head+k-skip]!=w[k]-'0'){ok=false;break;}
                if(ok)break;
            }
            int a=left[head];
            Step rule=table[s][a];if(rule.move==0){cerr<<name<<" missing "<<s<<" "<<a<<" "<<j<<endl;return false;}
            ink+=(rule.write!=0)-(a!=0);
            left[head]=rule.write;
            head+=rule.move;
            s=rule.dest;++j;
        }
        cout<<name<<" stage "<<++stage<<" "<<w<<" "<<j<<" "<<head-skip<<endl;
    }
    return true;
}
int main(){
    string name,program;
    int M,r;
    while(cin>>name>>program>>M>>r){
        if(!trial(name,program,M,r))return 1;
    }
    return cin.eof() ? 0 : 1;
}
