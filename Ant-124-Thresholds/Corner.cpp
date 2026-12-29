// Independent finite diagnostic. No lap-state cache and no strip machinery.
// Build and run with c++ -std=c++17 -O3 Corner.cpp -o Corner && ./Corner
#include <array>
#include <unordered_map>
#include <cassert>
#include <cstdio>
#include <vector>
#ifdef NDEBUG
#error Compile with assertions enabled
#endif

struct Pose {
    int x = 0, y = 0, h = 0;  // headings N,E,S,W
    bool follows(Pose p) const {
        return x == p.x-2 && y == p.y-2 && h == p.h;
    }
};

static void check(int L, int H) {
    const int n = L+H;
    const int qx = 4*L-1, qy = -4*n-24;
    // End of double lap n, less its final row, plus L copies and offset 10.
    const int contact = 6076 + 256*(n+1)*(n+1) + 2584*(n+1)
                        - 32*(n+4) - 69 + 32*L + 10;
    const int delay = 4622*L + 5586*H + 436587;
    const int R = 4*n+384, width = 2*R+1;
    std::vector<unsigned char> board(width*width);
    std::unordered_map<long long,unsigned char> outside;
    auto cell = [&](int x,int y) -> unsigned char& {
        if (x < -R || x > R || y < -R || y > R) {
            assert(L<44 || H<37);
            return outside[1LL*x*100000000+y];
        }
        return board[(y+R)*width+(x+R)];
    };
    const int seed[][2] = {{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},
        {-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6},{qx,qy}};
    for (auto &p : seed) cell(p[0],p[1]) = 1;
    Pose ant;
    auto move = [&](int mask) {
        static const int dx[] = {0,1,0,-1}, dy[] = {1,0,-1,0};
        auto &b = cell(ant.x,ant.y);
        ant.h = (ant.h+((b&1) ? 3 : 1))%4;
        b ^= mask;
        ant.x += dx[ant.h];
        ant.y += dy[ant.h];
    };
    for (int t=0;t<contact;++t) {
        assert(ant.x!=qx || ant.y!=qy);
        move(1);
    }
    assert(ant.x==qx && ant.y==qy && cell(qx,qy)==1);
    for (int t=0;t<delay-1;++t) move(1);
    const Pose previous = ant;
    move(1);
    if (L<44 || H<37) {
        assert(ant.x!=-4*n-39 || ant.y!=123 || ant.h!=0);
        std::printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,miss\n",
                    L,H,qx,qy,contact,delay,contact+delay,ant.x,ant.y,ant.h);
        return;
    }
    assert(ant.x==-4*n-39 && ant.y==123 && ant.h==0);
    std::array<Pose,104> block;
    for (Pose &p : block) {
        p = ant;
        move(3);  // bit 0 is current color, bit 1 the block flip parity
    }
    assert(ant.follows(block.front()));
    assert(!block.back().follows(previous));  // translation fails one step earlier
    // For every read p and v=(-2,-2), test A(p+jv)=B(p+(j+1)v).
    // A and B are the pre- and post-block boards. Each finite ray exits
    // the storage square monotonically, with only untouched white cells beyond.
    // The translated rays are subsets of these rays, giving induction forever.
    for (Pose p : block) {
        for (int x=p.x,y=p.y; x>=-R && y>=-R; x-=2,y-=2) {
            const int b = cell(x,y);
            const int before = (b&1) ^ (b>>1);
            const int shifted = (x-2 < -R || y-2 < -R) ? 0 : cell(x-2,y-2)&1;
            assert(before==shifted);
        }
    }
    std::printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,pass\n",L,H,qx,qy,contact,
                delay,contact+delay,block[0].x,block[0].y,block[0].h);
}


int main() {
    std::puts("L,H,qx,qy,first_read,delay,predicted_time,x,y,heading,result");
    check(40,37);
    check(44,35);
    for (int L=44; L<144; L+=4) {
        for (int H=37; H<127; H+=2) check(L,H);
        std::fflush(stdout);
    }
    for (int L : {44,140,144,264})
        for (int H : {37,125,127,129,287}) {
            if (L>=144 || H>=127) check(L,H);
        }
}
