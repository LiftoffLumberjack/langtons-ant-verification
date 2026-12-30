// Standalone finite checks for the 667 merger. C++17. MIT, Payden Miller, 2026.
// No tables, trace templates, or predicted times in the simulator.
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <initializer_list>
#include <vector>
#ifdef NDEBUG
#error Assertions must stay enabled
#endif

struct Pose {
    int x = 0, y = 0, u = 0, v = 1; // position, unit incoming direction
    bool operator==(Pose b) const {
        return x == b.x && y == b.y && u == b.u && v == b.v;
    }
    Pose plus(int a, int b) const { return {x+a,y+b,u,v}; }
};

struct Board {
    static constexpr int R=1650, W=2*R+1;
    std::vector<unsigned char> cells = std::vector<unsigned char>(W*W,0);
    static bool inside(int x,int y){ return std::abs(x)<=R && std::abs(y)<=R; }
    unsigned char& at(int x,int y){
        assert(inside(x,y));
        return cells[(y+R)*W+x+R];
    }
    void step(Pose& p){
        auto& c=at(p.x,p.y);
        int u=c ? -p.v : p.v;
        int v=c ? p.u : -p.u;
        c^=1;
        p={p.x+u,p.y+v,u,v};
    }
    // The low bit is the current board V, the high bit records the parity
    // of flips in this block. The board before the block is U = V xor parity.
    // Check U(z) = V(z+d) on all forward rays through the 104 reads.
    bool permanent(const Pose* block,int dx,int dy){
        for(int i=0;i<104;++i) at(block[i].x,block[i].y)^=2;
        bool ok=true;
        for(int i=0;i<104 && ok;++i){
            for(int x=block[i].x,y=block[i].y;inside(x,y);x+=dx,y+=dy){
                int bits=at(x,y);
                int before=(bits&1)^(bits>>1);
                int after=inside(x+dx,y+dy) ? at(x+dx,y+dy)&1 : 0;
                if(before!=after){ok=false;break;}
            }
        }
        for(int i=0;i<104;++i) at(block[i].x,block[i].y)^=2;
        return ok;
    }
};

struct Walk {
    int C=-1,T=-1,dx=0,dy=0;
    std::vector<Pose> path; // relative to first read
    int onset() const {return C+T;}
    Walk(int l,int h){
        Board board;
        int qx=4*l-1,qy=-4*(l+h)-24;
        const int marks[][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},
            {-7,-8},{-6,-7},{-6,-6},{4,1},{0,6},{qx,qy}};
        for(auto &z:marks){
            assert(!board.at(z[0],z[1]));
            board.at(z[0],z[1])=1;
        }
        Pose p;
        for(int t=0;t<30000000;++t){
            if(C<0 && p.x==qx && p.y==qy) C=t;
            if(C>=0){
                int k=t-C;
                path.push_back(p);
                // Sampling candidate blocks only saves time. The final
                // successful block and the backward walk determine onset.
                if(k>=104 && k%104==0){
                    Pose b=path[k-104];
                    dx=p.x-b.x;dy=p.y-b.y;
                    if(std::abs(dx)==2 && std::abs(dy)==2 && b.plus(dx,dy)==p &&
                       board.permanent(&path[k-104],dx,dy)){
                        T=k-104;
                        while(T>0 && path[T-1].plus(dx,dy)==path[T+103]) --T;
                        assert(T>669); // preceding failure is in the recorded path
                        return;
                    }
                }
            }
            board.step(p);
        }
        std::abort(); // no certificate within bounds
    }
    // Periodic continuation in both directions for phase comparison only.
    Pose highway(int t) const {
        int r=(t%104+104)%104,q=(t-r)/104;
        return path[T+r].plus(q*dx,q*dy);
    }
    Pose actual(int t) const {
        if(t>=0) return highway(t);
        assert(T+t>=0);
        return path[T+t];
    }
};

// Test ALL time shifts without a spatial shift. If E(s+phase)=W(s)
// eventually in coordinates relative to their onsets, the drifts must
// coincide. Each residue of phase modulo 104 has at most one candidate
// quotient, determined by the horizontal coordinate at relative time 0.
bool aligned(const Walk& w,const Walk& e,int& phase){
    if(w.dx!=e.dx || w.dy!=e.dy)return false;
    bool found=false;
    for(int j=0;j<104;++j){
        int x=w.highway(0).x-e.highway(j).x;
        if(x%w.dx) continue;
        int shift=j+104*(x/w.dx);
        int s=0;
        while(s<104 && w.highway(s)==e.highway(s+shift))++s;
        if(s==104){
            assert(!found);
            found=true;phase=shift;
        }
    }
    return found;
}

int contact(int n,int l){return 256*n*n+3064*n+32*l+8729;}

void test(const Walk& east,int b,int e,int l){
    int n=b+e,h=n-l;
    assert(l>=30 && l%4==2 && h>=29 && h%2==1 && l<b);
    Walk west(l,h);
    assert(west.C==contact(n,l) && east.C==contact(n,b));
    assert(west.T==3602*l+3774*h+149006);
    assert(west.dx==-2 && west.dy==-2);
    int phase=0;
    bool same=aligned(west,east,phase);
    bool target=(e==27 && b>=34) || (e==21 && b>=58);
    int leadW=0,leadE=0,x=0,y=0,d=0;
    if(same){
        // The infinite suffix from max(0,-phase) is already proved.
        int j=phase<0 ? -phase : 0;
        while(west.actual(j-1)==east.actual(j+phase-1)) --j;
        leadW=-j;leadE=-j-phase;
        Pose p=west.actual(j);
        assert(p==east.actual(j+phase));
        x=p.x;y=p.y;
        d=p.v==1 ? 0 : p.u==1 ? 1 : p.v==-1 ? 2 : 3;
        if(target){
            Pose priorW{-13,-4*n-30,-1,0},priorE{-13,-4*n-30,1,0};
            assert(west.actual(j-1)==priorW && east.actual(j+phase-1)==priorE);
            assert(x==-13 && y==-4*n-31 && d==2);
        }
    }
    if(target){
        assert(east.T==(e==27 ? 3208*b+277000 : 3736*b+423228));
        assert(same && phase==0 && leadW==667 && leadE==667);
    }else{
        assert(e==21 && b>=38 && b<58);
        if(b==42 || b==46){
            assert(!same && east.dx==2 && east.dy==-2);
        }else{
            assert(b==38 || b==50 || b==54);
            int lag=b==38 ? 108 : b==50 ? 104 : 4;
            assert(same && phase==-lag && leadW==-lag && leadE==0);
        }
    }
    std::printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
      b,e,l,h,west.C,east.C,west.onset(),east.onset(),east.dx,east.dy,
      int(same),phase,leadW,leadE,x,y,d);
}
// A is absolute onset. When match=1, phase is east minus west time
// relative to onset. Each lead is onset minus the first move of permanent
// agreement on that clock. Heading N,E,S,W = 0,1,2,3. When match=0,
// all columns after match are unused and printed as zero.
#ifndef USE_WALK_ONLY
int main(){
    std::puts("b,e,l,h,Cwest,Ceast,Awest,Aeast,dxE,dyE,match,phase,leadW,leadE,x,y,heading");
    for(int e:{27,21}){
        int first=e==27?34:38, base=e==27?74:78;
        for(int b=first;b<base;b+=4){
            Walk east(b,e);
            for(int l=30;l<=b+e-29;l+=4)test(east,b,e,l);
        }
        for(int b:{base,base+4,122,166,214}){
            Walk east(b,e);
            test(east,b,e,30);
            test(east,b,e,b-(e==27?4:8));
        }
    }
}
#endif
