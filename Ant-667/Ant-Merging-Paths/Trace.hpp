// The universal pose list, indexed backwards from first highway onset.
// These letters are witnesses, verified on the walks in both C++ checkers.
// MIT, Payden Miller, 2026.
#pragma once
#include <cassert>
#include <array>
#include <string_view>
#ifdef NDEBUG
#error assertions required
#endif
namespace trace124 {
struct P {int x,y,h;};
constexpr int start=1374, period=76;
constexpr int length(int L){return 38*L+1604;}
constexpr std::string_view H=
    // -104 through -1, then zero through 1373
    "WNENENWNENWSESWSESWNENWNENENWSESESWNENWSESENWSWSWNESENWSWSESENWSWNESESENWSWS"
    "WNWSENESENWSWNWNENWSESWSWSWN"
    "WSWNWNENWNWNESWSWNESENWSWSENWNWNENWSESWSWSESENESENWSWNWSWSWNESENWSWSENWNWSWN"
    "ESENESWNWSWSWSENWNWSENESWNWNWSWNWSWSWSESENWSWNESESENWSWNESESESWSENWNENWSESWS"
    "WSESENENENENESWNWNWNWNENENENWNWSWNESENENWNWNWSENENESWNWSENENWSESESWNENWSESES"
    "ESWSWNESENWSWSENWNWNESWSWNWSWSENWNWSWNESENESWNWSWSENWNWNENWSESWSWSWSESENWSWS"
    "ENWNESWSWSENWNWNWSWNWSENESENENESENWSWNWSENESESESENESWNWSWNESENENWSESENWSWNES"
    "ESWNENESWNWSENENWNESWSESESWSENWNENESWNWSENENWNWSENESWNWNWSENENESENWSWNWSENES"
    "ESWSENWNENESWNWSENENENESENWSWNWSENESESWNENESWNWSENENWSESESWNENESWNWSENENWSES"
    "ESWNENWSESENENWNENWSESWSESWNENWNENENWSESESWNENWSESENWSWSWNESENWSWSESENWSWNES"
    "ESENWSWSWNWSENESENWSWNWNENWSESWSWSESESWSWNWSENESESWNENWSESESWSESENWSWSESENEN"
    "WNESWSESESWNENWSESENENWSESWNENENENWNESWSESWNENWNWNESWSENWNWSWSWSESWNENWNWNEN"
    "ENWSESESENENWSESWNENENWSESESWSWNWSWSENWNESWSWNESESENWSWNESESWNENESESESESWSWN"
    "ESENWSWSWNESENWSWSENWNWSENESWNWNWSENENENENENESESWNENWSESESESESWSENWNENWSESWS"
    "WSENWNWNWNWSWNESENESWNWSWSWSESESWNENWSESENESESWSENWNENESWNWSENENESWNWSENENWN"
    "ENESWNWNWSWSESWSESWNENWNENWNESWSESWSESESESWSESWSWNESENWSWSENWNWNESWSENWNWSEN"
    "ENESWNWSENENENWSESESENENWNENENENESESENESESWNENESWNWSENENENESWNWSENENENWSESWN"
    "ENESWNWNWSWNWSENESENESWNWSWNWNESWSWSESWNENWNWSENESWNWNESWSWSENWNESWSWNESESEN"
    "WSWNESESWSESWNENWNENESESWSESESWSESWSWNESENWSWSENWNWNWNWSENENWSESWNENESESWSWS"
    "ENWNWSWSENWNESWSWSENWNWNENWSESWSWNESENWSWSENWNWNESWSENWNWSENENESWNWNWSENESWN"
    "WNWSWN"
    // 1374 through 1449 inclusive, repeated as needed
    "ESENENWNENWSESWSESWNENWNENENWSESENWSWNESESENWSWNESESWNENENWSESWNENENWSESESWS";
static_assert(H.size()==104+start+period);
inline int dir(int r) {
    assert(-104<=r && r<start+period);
    auto h=std::string_view("NESW").find(H[r+104]);
    assert(h<4);return int(h);
}
inline auto make_table(){
    constexpr int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
    std::array<P,104+start+period+1> a{};
    a[104]={-11,-38,dir(0)};
    for(int r=0;r<start+period;r++){
        auto p=a[r+104];
        a[r+105]={p.x-dx[p.h],p.y-dy[p.h],dir(r+1==start+period?start:r+1)};
    }
    for(int r=-1;r>=-104;r--){
        auto p=a[r+105];int h=dir(r);
        a[r+104]={p.x+dx[h],p.y+dy[h],h};
    }
    auto s=a[104+start],t=a.back();
    assert(t.x==s.x-8 && t.y==s.y && t.h==s.h);
    return a;
}
inline P at(int r){
    static const auto a=make_table();
    assert(r>=-104);
    int k=r<start?0:(r-start)/period;
    P p=a[104+r-k*period];p.x-=8*k;return p;
}
inline void match(int L,int n,int r,int x,int y,int h){
    assert(-104<=r && r<=length(L)+1);
    P p=at(r);
    if(r==length(L)){
        assert(p.x==-4*L-53 && p.y==-22 && p.h==1);
    }
    if(r==length(L)+1){
        assert(p.x==-4*L-54 && p.y==-22 && p.h==0);
        p.h=2; // The smaller walk's unique boundary exception to the common list.
    }
    assert(x==p.x && y+4*n==p.y && h==p.h);
}
} // namespace trace124
