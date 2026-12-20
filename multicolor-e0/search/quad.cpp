// Structural search for seven-state, four-symbol forest machines.
// C++17, no dependencies.  The table and the initial forest are unknown.
// Run: quad [step_limit=240] [minimum_depth=12] [max_free_boot_edges=2]
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>

namespace {
constexpr int N=7, M=4, Z=7;
constexpr int R=1, L=-1;
constexpr int P=3,Q=1,B=2,V=0,S=4,T=5,K=6; // just state names
constexpr int o=1,c=2,f=3;                    // nonzero symbol names
constexpr int max_limit=4096;
using Table=std::array<int,N*M>;

int encode(int w,int d,int next) { return next*8+(d==R?4:0)+w; }
int symbol(int r) { return r&3; }
int direction(int r) { return (r&4)?R:L; }
int target(int r) { return r>>3; }

std::string print_table(const Table& t,int start) {
    auto perm=[start](int i){ return i==0?start:i==start?0:i; };
    std::string s;
    for(int q=0;q<N;q++) {
        if(q) s+='_';
        for(int k=0;k<M;k++) {
            int e=t[M*perm(q)+k];
            if(e<0) { s+="---"; continue; }
            s+=char('0'+symbol(e));
            s+=direction(e)==R?'R':'L';
            s+=target(e)==Z?'Z':char('A'+perm(target(e)));
        }
    }
    return s;
}

struct Scan {
    int limit, minimum, free;
    int a,b,x,z,gate;
    bool alternating;
    int close,restore;
    Table t{};
    std::array<int,2*max_limit+16> tape{};
    std::set<std::string> unique;
    long long kernels=0,starts=0;
    int origin=max_limit+4;

    bool bind(int q,int k,int w,int d,int next) {
        int& ref=t[q*M+k];
        int want=encode(w,d,next);
        if(ref>=0) return ref==want;
        ref=want;
        return true;
    }

    bool kernel(int u,int v,int temp) {
        t.fill(-1);
        // One move per symbol on both sweeps.  The left sweep over an
        // odd number of symbols may swap B and V, just as in the proof.
        auto flip=[this](int q){return alternating?(q==V?B:V):q;};
        for(int q:{P,Q}) {
            int other=q==P?Q:P;
            bind(q,o,a,R,other);
            bind(q,c,b,R,other);
        }
        for(int q:{B,V}) {
            bind(q,a,o,L,flip(q));
            bind(q,b,c,L,flip(q));
        }
        // The pending close is also the fuel.  A successful match always
        // returns to B; this constrains which state can pop a marked C.
        if(!bind(P,f,c,L,B) || !bind(P,f,c,L,flip(close))) return false;
        bind(P,0,f,L,T);
        bind(Q,f,o,L,flip(V));
        bind(Q,0,o,L,flip(V));
        bind(S,a,x,R,P);
        bind(S,b,f,L,S);
        bind(S,z,f,L,S);
        bind(S,gate,gate,R,Q);
        if(!bind(B,x,o,L,S) || !bind(V,x,a,R,K) ||
           !bind(close,z,restore,R,K)) return false;
        bind(K,o,x,R,P);
        bind(K,c,z,R,Q);
        bind(T,b,f,L,T);
        bind(T,gate,1,R,Z);
        // Three steps to turn a f into c 0 with a left exit to S.
        return bind(T,a,temp,R,u) && bind(u,f,0,L,v) && bind(v,temp,c,L,S);
    }

    bool recognize(int head,int hi,int time,int start) {
        if(tape[head+1]!=c || tape[head+2]!=0) return false;
        int right=head+3;
        while(right<=hi && tape[right]==f) ++right;
        int last=right-1;
        while(right<=hi && !tape[right]) ++right;
        if(right<=hi) return false;
        int g=head;
        while(g>=0 && tape[g]!=gate) --g;
        if(g<0 || head-g<minimum) return false;
        int level=0, depth=0;
        for(int i=g+1;i<=head;i++) {
            if(tape[i]==a) depth=std::max(depth,++level);
            else if(--level<0) return false;
        }
        if(depth<minimum) return false;
        auto machine=print_table(t,start);
        if(unique.insert(machine).second) {
            std::cout<<depth<<'\t'<<time<<'\t'<<g+1-origin<<'\t'<<last-g-1
                     <<'\t'<<a<<b<<x<<z<<gate<<'\t'<<alternating<<'\t'
                     <<restore<<'\t'<<machine<<'\n';
        }
        return true;
    }

    // Search only edges actually requested on the blank-tape path.
    // Unroll sequentially and undo changed cells before the next branch.
    void launch(int start,int q,int h,int hi,int time,int remaining) {
        ++starts;
        std::array<int,max_limit+2> old;
        int count=0;
        while(time<=limit) {
            if(q==Z) break;
            if(q==S && recognize(h,hi,time,start)) break;
            if(time==limit) break;
            int& ref=t[M*q+tape[h]];
            if(ref<0) {
                if(remaining>0) {
                    for(int move=0;move<8*N;move++) {
                        ref=move;
                        launch(start,q,h,hi,time,remaining-1);
                    }
                    ref=-1;
                }
                break;
            }
            old[count++]=8*tape[h]+(direction(ref)==R?1:0);
            tape[h]=symbol(ref);
            h+=direction(ref);
            hi=std::max(hi,h);
            q=target(ref);
            ++time;
        }
        while(count) {
            int v=old[--count];
            h-=(v&1)?1:-1;
            tape[h]=v/8;
        }
    }

    void run() {
        std::array<int,4> p={0,1,2,3};
        do {
            a=p[0]; b=p[1]; z=p[2]; gate=p[3];
            for(x=0;x<M;x++) {
                if(x==a||x==b) continue;
                for(bool alt:{false,true}) {
                    alternating=alt;
                    close=alt?V:B;
                    for(int out:{b,z}) {
                        restore=out;
                        for(int u=0;u<N;u++) for(int v=0;v<N;v++)
                            for(int w=0;w<M;w++) if(kernel(u,v,w)) {
                                ++kernels;
                                for(int i=0;i<N;i++) launch(i,i,origin,origin,0,free);
                            }
                    }
                }
            }
        } while(std::next_permutation(p.begin(),p.end()));
    }
};
} // namespace

int main(int argc,char** argv) {
    int limit=argc>1?std::atoi(argv[1]):240;
    int minimum=argc>2?std::atoi(argv[2]):12;
    int edges=argc>3?std::atoi(argv[3]):2;
    if(limit<1||limit>max_limit||minimum<1||edges<0||edges>4) return 2;
    Scan scan{limit,minimum,edges};
    std::cout<<"depth\tsteps\tbase\twidth\tabxzg\tflip\tC_out\tmachine\n";
    scan.run();
    std::cerr<<scan.kernels<<" kernels, "<<scan.starts<<" startup branches, "
             <<scan.unique.size()<<" distinct hits\n";
}
