// SPDX-License-Identifier: MIT
// Additional finite diagnostic for the nine families of Langton's ant.
// Compile with c++ -std=c++17 -O3 Check-Samples.cpp -o check-samples
// No external data. The 15-cell board is credited to Not a chance and a friend.
// Family inputs come from the nine cases in the computational supplement.
// The Python proof checker is independent of this program.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using std::vector;
using std::max;

#define CHECK(x) do { if (!(x)) { \
    std::fprintf(stderr,"Check failed at line %d: %s\n",__LINE__,#x); \
    std::abort(); } } while (false)

struct Point {
    int x, y;
    Point operator+(Point b) const { return {x+b.x,y+b.y}; }
    Point operator*(int k) const { return {k*x,k*y}; }
    int dot(Point b) const { return x*b.x+y*b.y; }
    Point left() const { return {-y,x}; }
    bool operator==(Point b) const { return x==b.x && y==b.y; }
};
const Point E{1,0}, W{-1,0}, N{0,1}, S{0,-1};
const vector<Point> seed = {{1,3},{1,1},{2,0},{3,-1},{4,-1},{2,-2},{4,-2},
    {5,-2},{-1,-3},{2,-3},{3,-3},{1,-4},{2,-4},{1,-6},{0,-8}};

// One byte per cell. Bit 0 is color. Bit 1 records a baseline visit.
// Bit 2 temporarily stores the parity of visits in a proposed cycle.
constexpr int R = 4900, H = 2*R+1;
vector<unsigned char> grid(H*H,0);
unsigned char &cell(Point p) {
    CHECK(std::abs(p.x)<=R && std::abs(p.y)<=R);
    return grid[(p.x+R)*H+p.y+R];
}
struct State {
    Point p,h;
    void step(bool baseline=false) {
        auto &v = cell(p);
        h = h.left()*(2*(v&1)-1);
        v ^= 1;
        if (baseline) v |= 2;
        p = p+h;
    }
};

constexpr int a[] = {2,2,1,1,0,0,4,4,1,0,1,2};
constexpr int b[] = {2,2,1,1,1,1,2,2,1,1,1,1};
constexpr int len[] = {181,181,44,69,108,181,69,69,108,181,44,69};
struct Family { int block,m; Point normal; int u,v; Point exit; int D,L; };
const Family families[] = {
    {2,12,W,12,-4,S+W,14644,60}, {4,0,S,14,-5,S+W,11190,32},
    {4,12,S,16,-5,S+E,14488,60},{6,12,E,15,-9,N+E,14328,60},
    {7,0,N,11,-8,N+E,11030,32}, {7,12,N,13,-8,N+W,14328,60},
    {8,0,W,12,-6,N+W,11190,32}, {8,12,W,14,-6,S+W,14488,60},
    {10,12,S,18,-7,S+E,14644,60}
};

State base{{0,0},N};
int clock_time = 0, baseline_radius = 0;
int firsts = 0, samples = 0;
unsigned long long moves = 0;
vector<Point> undo;

void advance_to(int goal) {
    CHECK(clock_time<=goal);
    while (clock_time<goal) {
        baseline_radius = max({baseline_radius,std::abs(base.p.x),std::abs(base.p.y)});
        base.step(true);
        ++clock_time;
    }
}

void branch(const Family &z,int c,int d) {
    // The marked walk is identical to the baseline up to this virgin cell.
    const Point q = base.p, out = z.normal, shift = z.exit*2;
    const int delay = z.D + z.L*(c-100) + 76*(d-101);
    CHECK(delay>0 && shift.dot(out)==2);
    int before = max(baseline_radius,q.dot(out));
    State ant = base;
    undo.clear();
    cell(q) ^= 1;
    for (int l=0;l<delay;++l) {
        before = max(before,ant.p.dot(out));
        undo.push_back(ant.p);
        ant.step();
    }
    State start = ant;
    std::array<Point,104> reads;
    int after = before;
    for (Point &p: reads) {
        p = ant.p;
        undo.push_back(p);
        after = max(after,p.dot(out));
        ant.step();
    }
    CHECK(ant.h==start.h && ant.p==start.p+shift);

    // Compare the pre- and post-cycle boards on EVERY translated future
    // read of this path. Beyond both recorded bounds all cells are white.
    // This suffices for indefinite repetition by induction on cycles.
    for (Point p: reads) cell(p) ^= 5;
    for (Point p: reads) {
        for (Point v=p; v.dot(out)<=before || (v+shift).dot(out)<=after; v=v+shift) {
            auto w = cell(v+shift);
            CHECK((cell(v)&1)==((w^(w>>2))&1));
        }
    }
    for (Point p: reads) cell(p) ^= 5;
    for (Point p: undo) cell(p) ^= 1;
    cell(q) ^= 1;
    CHECK(cell(q)==0);
    ++samples;
    moves += delay+104;
}

int main() {
    for (Point p: seed) {
        cell(p) = 1;
        baseline_radius = max({baseline_radius,std::abs(p.x),std::abs(p.y)});
    }
    for (int n=0;n<=1100;++n) {
        int t = 2118+256*n*n+1624*n;
        advance_to(t);
        CHECK(base.p==(Point{11+4*n,-7-4*n}) && base.h==N);
        for (int i=0;i<12;++i) {
            const int count = a[i]+b[i]*n;
            for (int c=100;c<=count-102;++c) {
                int d = count-c-1;
                for (const auto &z: families) {
                    if (z.block!=i) continue;
                    advance_to(t+32*c+z.m);
                    Point q = z.normal*(4*n+z.u)+z.normal.left()*(-4*n+z.v+4*c);
                    CHECK(q==base.p && cell(q)==0);
                    ++firsts;
                    bool edge = c==100 || c==101 || d==101 || d==102 || c==d || c==d-1;
                    if (n<=220 || n==251 || n==501 || n==742 || n==1100 ||
                        (edge && n%11==0)) branch(z,c,d);
                }
            }
            t += 32*count+len[i];
        }
        CHECK(t==2118+256*(n+1)*(n+1)+1624*(n+1));
        if (n%100==0) {
            std::printf("Lap %4d | %d first contacts | %d highway checks\n",n,firsts,samples);
            std::fflush(stdout);
        }
    }
    CHECK(firsts==5442912 && samples==73383 && moves==3263339626ULL);
    std::printf("PASS | %d first contacts, %d highways, %llu branch moves\n",firsts,samples,moves);
}
