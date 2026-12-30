// Independent finite cross-check. No trajectory tables, strip or trace code.
// Start both twelve-square boards at time zero, align predicted arrival times,
// then record the LAST unequal pose. Also find the last failure of translation.
// MIT, Payden Miller, 2026.
#include <cassert>
#include <cstdio>
#include <array>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
struct State {
    int x=0,y=0,u=0,v=1;
    bool equal(State b) const {return x==b.x && y==b.y && u==b.u && v==b.v;}
};
struct Walk {
    static constexpr int radius=2400, width=2*radius+1;
    std::vector<unsigned char> grid;
    int qx,qy,t=0,contact=-1,lastFail=-1;
    State s;
    std::array<State,104> history{};
    unsigned char& cell(int x,int y){
        assert(-radius<=x&&x<=radius&&-radius<=y&&y<=radius);
        return grid[(y+radius)*width+x+radius];
    }
    Walk(int l,int n):grid(width*width),qx(4*l-1),qy(-4*n-24){
        int seed[][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},
          {-7,-8},{-6,-7},{-6,-6},{4,1},{0,6},{qx,qy}};
        for(auto &z:seed){assert(!cell(z[0],z[1]));cell(z[0],z[1])=1;}
    }
    void step(){
        if(contact<0&&s.x==qx&&s.y==qy)contact=t;
        auto &old=history[t%104];
        if(t>=104){
            State translated=old;translated.x-=2;translated.y-=2;
            if(!s.equal(translated))lastFail=t-104;
        }
        old=s;
        auto &c=cell(s.x,s.y);
        int a=c?-s.v:s.v,b=c?s.u:-s.u;
        c=1-c;s.u=a;s.v=b;s.x+=a;s.y+=b;
        ++t;
    }
};
void compare(int l,int h,int d){
    assert(l>=30&&l%4==2&&h%2==1&&d>0&&h-4*d>=29);
    int n=l+h,lag=560*d;
    Walk a(l,n),b(l+4*d,n);
    const int c=256*n*n+3064*n+32*l+8729;
    const int A=c+3602*l+3774*h+149006;
    for(int j=0;j<lag;j++)a.step();
    int last=-1;
    State left,right,first;
    while(a.t<=A+104*12){
        if(!a.s.equal(b.s)){last=a.t;left=a.s;right=b.s;}
        else if(last==a.t-1)first=a.s;
        a.step();b.step();
    }
    assert(a.contact==c && b.contact-c==128*d);
    assert(a.lastFail+1==A && b.lastFail+1==A-lag);
    assert(last+1==A-38*l-1604);
    assert(left.equal({-4*l-54,-4*n-22,0,-1}));
    assert(right.equal({-4*l-54,-4*n-22,0,1}));
    assert(first.equal({-4*l-53,-4*n-22,1,0}));
    std::printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",l,h,d,a.contact,b.contact,
        a.lastFail+1,b.lastFail+1,last+1,last+1-lag,first.x,first.y,A-last-1);
}
int main(){
    std::puts("L,H,d,Cwest,Ceast,Awest,Aeast,mergeWest,mergeEast,x,y,lead");
    int tests[][3]={{30,33,1},{30,37,2},{30,69,10},{34,35,1},{142,129,1},
        {146,131,1},{146,127,22},{30,161,33},{150,37,2},{166,155,4},
        {218,177,31},{30,365,84}};
    for(auto &r:tests)compare(r[0],r[1],r[2]);
}
