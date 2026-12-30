// Direct first-read and highway checks. No precomputed boards or turn words.
// Use the common unperturbed path once, branching only at each first read.
#include "Trace.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error enable assertions
#endif
using namespace std;

constexpr int R=1580, W=2*R+1;
using Grid=array<unsigned char,W*W>;
int at(int x,int y) {
    assert(-R<=x && x<=R && -R<=y && y<=R);
    return (y+R)*W+x+R;
}
Grid base,seen,b;
struct Pose{
    int x=0,y=0,h=0;
    void step(Grid& g,int mask=1){
        static const int dx[4]={0,1,0,-1},dy[4]={1,0,-1,0};
        auto& c=g[at(x,y)];
        h=(h+((c&1)?3:1))%4;
        c^=mask;
        x+=dx[h]; y+=dy[h];
    }
    bool follows(Pose a) const {return x==a.x-2 && y==a.y-2 && h==a.h;}
};
void check(Pose p,int L,int H,int c){
    int n=L+H,qx=4*L-1,qy=-4*n-24;
    int q=at(qx,qy);
    assert(p.x==qx && p.y==qy && !seen[q] && !base[q]);
    b=base;b[q]=1;
    int delay=3602*L+3774*H+149006;
    for(int i=0;i<delay-1;i++){
        if(i>=delay-trace124::length(L)-1)trace124::match(L,n,delay-i,p.x,p.y,p.h);
        p.step(b);
    }
    trace124::match(L,n,1,p.x,p.y,p.h);
    Pose preceding=p;p.step(b);
    if(p.x!=-11 || p.y!=-4*n-38 || p.h!=3) {
        fprintf(stderr,"mismatch at %d %d got %d %d %d\n",L,H,p.x,p.y,p.h);
        assert(false);
    }
    array<Pose,104> block;
    for(int i=0;i<104;i++){
        trace124::match(L,n,-i,p.x,p.y,p.h);
        block[i]=p;p.step(b,3);
    }
    trace124::match(L,n,-104,p.x,p.y,p.h);
    assert(p.follows(block.front()) && !block.back().follows(preceding));
    for(Pose a:block)
        for(int x=a.x,y=a.y;x>=-R && y>=-R;x-=2,y-=2){
            int now=b[at(x,y)];
            int before=(now&1)^(now>>1);
            int after=(x-2 < -R || y-2 < -R)?0:(b[at(x-2,y-2)]&1);
            assert(before==after);
        }
    printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",L,H,qx,qy,c,delay,c+delay,block[0].x,block[0].y,block[0].h);
}
int main(){
    const int marks[][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},
                 {-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
    for(auto &z:marks)base[at(z[0],z[1])]=1;
    vector<tuple<int,int,int>> jobs;
    auto add=[&](int L,int H){
        int n=L+H;
        jobs.emplace_back(256*n*n+3064*n+32*L+8729,L,H);
    };
    for(int L=30;L<146;L+=4)for(int H=29;H<127;H+=2)add(L,H);
    for(int L:{30,34,142,146,150})for(int H:{29,31,33,125,127,129,131,133})add(L,H);
    for(int h:{127,129})for(int L=30;L<=146;L+=4)add(L,h);
    for(int h=29;h<127;h+=2)add(146,h);
    for(int L:{30,146,218})for(int H:{29,31,143})add(L,H);
    sort(jobs.begin(),jobs.end());jobs.erase(unique(jobs.begin(),jobs.end()),jobs.end());
    puts("L,H,qx,qy,C,T,onset,x,y,heading");
    Pose p;int t=0,num=0;
    for(auto [c,L,H]:jobs){
        assert(c>=t);
        while(t<c){seen[at(p.x,p.y)]=1;p.step(base);++t;}
        check(p,L,H,c);
        if(++num%20==0)fflush(stdout);
    }
    fprintf(stderr,"PASS %d direct checks\n",num);
}
