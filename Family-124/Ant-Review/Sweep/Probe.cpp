// Direct, independent, single-placement check. No first-contact formulas required.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using i64=int64_t;
int main(int argc,char**argv){
 if(argc!=3&&argc!=4){cerr<<"Use Probe x y [max_moves]\n";return 2;}
 i64 ax=stoll(argv[1]),ay=stoll(argv[2]);
 if(ax < -24000||ax > 24000||ay < -24000||ay > 24000){cerr<<"Outside probe size limit\n";return 2;}
 i64 limit=argc==4?stoll(argv[3]):3000000000LL;
 if(limit<1||limit>50000000000LL){cerr<<"Bad move limit\n";return 2;}
 const i64 r=max(abs(ax),abs(ay))+2048,w=2*r+1,center=r*w+r;
 vector<uint64_t> b((w*w+63)/64);
 auto idx=[=](i64 x,i64 y){return center+x+w*y;};
 auto X=[=](i64 p){return p%w-r;};
 auto Y=[=](i64 p){return p/w-r;};
 auto rad=[=](i64 p){return max(abs(X(p)),abs(Y(p)));};
 auto flip=[&](i64 p){b[p>>6]^=uint64_t(1)<<(p&63);};
 auto read=[&](i64 p){return (b[p>>6]>>(p&63))&1;};
 int marks[11][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
 for(auto &q:marks)flip(idx(q[0],q[1]));
 const i64 marked=idx(ax,ay);
 if(read(marked)){cerr<<"Already occupied\n";return 2;}
 flip(marked);
 i64 p=center,t=0,contact=-1,delta[]={w,1,-w,-1};
 int heading=0;
 auto step=[&](){
    heading=(heading+1+2*read(p))&3;
    flip(p);p+=delta[heading];++t;
 };
 while(t<limit){
    // Neither coordinate can move more than 256 in these 512 steps.
    if(rad(p)>=r-260){cerr<<"Space limit, unresolved\n";return 1;}
    i64 end=min(t+512,limit);
    if(contact<0){
        while(t<end&&p!=marked)step();
        if(p==marked&&t<end)contact=t;
    }
    if(end-t<104){while(t<end)step();continue;}
    while(t<end-104)step();
    array<i64,104> reads{};
    int initial=heading;
    for(auto &z:reads){z=p;step();}
    i64 d=p-reads[0],dx=X(p)-X(reads[0]),dy=Y(p)-Y(reads[0]);
    if(initial!=heading||abs(dx)!=2||abs(dy)!=2)continue;
    // Compare pre-block colors to translated post-block colors on all forward rays.
    bool ok=true;
    for(auto z:reads){
       for(i64 q=z;rad(q)<r-2;q+=d){
          bool before=read(q);
          if(abs(X(q)-X(z))<=104)
             for(auto u:reads)before^=(q==u);
          if(before!=read(q+d)){ok=false;break;}
       }
       if(!ok)break;
    }
    if(ok){
       cout<<ax<<" "<<ay<<" first_read "<<contact<<" block_start "<<t-104
           <<" block_end "<<t<<" displacement "<<dx<<" "<<dy<<" permanent highway\n";
       return 0;
    }
 }
 cerr<<"Move limit, unresolved\n";return 1;
}
