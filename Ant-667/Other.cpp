// Test all remaining candidate rows against one interior board per row.
// Their results extend to the entire row by the interior trace theorem.
// MIT, Payden Miller, 2026.
#define USE_WALK_ONLY
#include "PairCheck.cpp"
int main(){
    std::puts("b,e,m,C,T,innerOffset,outerOffset,x,y,h");
    int b,e,m;
    while(std::scanf("%d%d%d",&b,&e,&m)==3){
        assert(m>=59 && m%2 && m<300);
        Walk inner(30,m-30),outer(b,e);
        assert(inner.C==contact(m,30) && outer.C==contact(b+e,b));
        assert(inner.T==3602*30+3774*(m-30)+149006);
        int phase=0;
        bool ok=aligned(inner,outer,phase);
        assert(ok);
        int s=phase<0 ? -phase : 0;
        while(inner.actual(s-1)==outer.actual(s+phase-1))--s;
        auto p=inner.actual(s);
        assert(p==outer.actual(s+phase));
        int h=p.v==1 ? 0 : p.u==1 ? 1 : p.v==-1 ? 2 : 3;
        std::printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",b,e,m,outer.C,outer.T,s,s+phase,p.x,p.y,h);
        std::fflush(stdout);
    }
    assert(std::feof(stdin));
}
