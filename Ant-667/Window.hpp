// Additional checks for the 667-move theorem. MIT, Payden Miller, 2026.
#pragma once
#include "Ant-Merging-Paths/Trace.hpp"
#include <cstdio>
#include <cassert>
namespace window667 {
using P = trace124::P;
inline bool target(int b,int e) {
    return (e==27 && b>=34) || (e==21 && b>=58);
}
inline int delay(int b,int e){
    assert(target(b,e));return e==27 ? 3208*b+277000 : 3736*b+423228;
}
// get(r) returns the actual pose r moves BEFORE onset, without normalization.
template<class F>
void check(int b,int e,int C,int t,int dx,int dy,int stop,int suffix,
           int inc,int margin,int cuts,F get){
    int n=b+e;
    assert(C==256*n*n+3064*n+32*b+8729 && 0<t && stop>=t+104);
    assert(dx==-2 && dy==-2);
    int sum=0,reference=0;
    for(int i=0;i<104;i++){
        auto p=get(-i),w=trace124::at(-i);
        sum+=p.x-p.y-4*n;reference+=w.x-w.y;
    }
    int equal=0;
    if(target(b,e)){
        assert(t==delay(b,e) && t>=669 && suffix>=668);
        for(int r=-104;r<=668;r++){
            auto p=get(r),w=trace124::at(r);
            assert(p.x==w.x && p.y+4*n==w.y);
            if(r<=667){assert(p.h==w.h);++equal;}
            if(r==667)assert(p.x==-13 && p.y+4*n==-31 && p.h==2);
            if(r==668)assert(p.x==-13 && p.y+4*n==-30 && w.h==3 && p.h==1);
        }
        assert(equal==772 && sum==reference);
    }
    auto p=get(0);
    std::printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
      b,e,C,t,p.x,p.y,p.h,stop,suffix,inc,margin,cuts,equal,sum,reference,sum-reference);
}
inline void header(){
    std::puts("b,e,C,T,x,y,h,stop,available,dT,margin,cuts,equal,sum,reference,diff");
}
} // namespace window667
