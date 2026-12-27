// SPDX-License-Identifier: MIT
// Optional finite simulation. This tests the implementation on a large box.
#ifdef NDEBUG
#error Compile with assertions enabled.
#endif
#include <cstdlib>
#include <cstdio>
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <vector>
using namespace std;
struct XY{int x,y;}; 
XY seed[]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{-4,8},{2,9},{-2,8}};
constexpr int R=1300;
unsigned char hit[2*R+1][2*R+1],color[2*R+1][2*R+1];
int main(){
 for(XY p:seed){auto& b=color[p.x+R][p.y+R];assert(!b);b=1;}
 int x=0,y=0,dx=0,dy=1;
 int total=0,maxhit=0,minmissing=R;
 vector<int> gap;
 for(int i=0;i<20000000;i++){
   if(i==5972)assert(x==14&&y==-14&&dx==0&&dy==1);
   if(x==-10&&y==-2)gap.push_back(i);
   assert(abs(x)<=R&&abs(y)<=R);
   auto& c=color[x+R][y+R];
   auto& h=hit[x+R][y+R];
   total+=h==0;h++;maxhit=max<int>(maxhit,h);
   int tmp=dx;
   if(c){dx=-dy;dy=tmp;}else{dx=dy;dy=-tmp;}
   c=!c;x+=dx;y+=dy;
 }
 for(int a=-R;a<=R;a++)for(int b=-R;b<=R;b++)
    if(hit[a+R][b+R]==0)minmissing=min(minmissing,max(abs(a),abs(b)));
 assert(gap==vector<int>({960,964,972,980}));
 assert(hit[R][R]==8&&hit[R-1][R-4]==12&&hit[R-3][R+3]==1);
 assert(total==4981790 && minmissing==1112 && maxhit==12);
 printf("PASS t=20000000 distinct=%d max=%d full box radius=%d position=%d,%d\n",total,maxhit,minmissing-1,x,y);
}
