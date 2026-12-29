// SPDX-License-Identifier: MIT
// Independent, finite odd-anchor survey. Each output row passed the ray test.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions are required.
#endif
using namespace std;
constexpr int P=104, R=1610, W=2*R+1;
using Site=pair<int,int>;
const Site base[]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{-4,8},{2,9},{-2,8}};
static unsigned char board[W*W];
static int indexOf(int x,int y) {
  assert(abs(x)<=R && abs(y)<=R);
  return (y+R)*W+x+R;
}
struct Read {int x,y,vx,vy,color;};
// Board at time t and its support are inside [-bound,bound]^2.
// For every read p in [t,t+104), compare the pre-block board at p+kD
// to the post-block board at p+(k+1)D. After a ray leaves the square it
// cannot return. Undo the block by explicitly counting same-site flips.
bool rayTest(const vector<Read>& path,int t,int bound,int dx,int dy) {
  assert(bound+2<=R);
  for(int i=t;i<t+P;i++){
    int x=path[i].x,y=path[i].y;
    while(abs(x)<=bound && abs(y)<=bound){
      int old=board[indexOf(x,y)];
      for(int j=t;j<t+P;j++)old^=(x==path[j].x && y==path[j].y);
      if(old!=board[indexOf(x+dx,y+dy)])return false;
      x+=dx; y+=dy;
    }
  }
  return true;
}
void run(int a) {
  fill_n(board,W*W,0);
  array<Site,3> added={Site{a,a+54},Site{a+1,a+56},Site{a+5,a+59}};
  int B=9;
  for(auto [x,y]:base)board[indexOf(x,y)]=1;
  for(auto [x,y]:added){
    assert(!board[indexOf(x,y)]);
    board[indexOf(x,y)]=1;
    B=max({B,abs(x),abs(y)});
  }
  int x=0,y=0,vx=0,vy=1,c=-1,which=0,last=-1;
  vector<Read> history;
  history.reserve(5000000);
  for(int t=0;t<5000000;t++){
    B=max({B,abs(x),abs(y)});
    auto& b=board[indexOf(x,y)];
    if(c<0)for(int i=0;i<3;i++)if(added[i]==Site{x,y}){c=t;which=i+1;}
    if(t>=P){
      const auto& p=history[t-P];
      if(b!=p.color)last=t-P;
      int dx=x-p.x,dy=y-p.y;
      if(c>=0 && t%P==0 && last<t-2*P && p.vx==vx && p.vy==vy &&
         abs(dx)==2 && abs(dy)==2 && rayTest(history,t-P,B,dx,dy)){
        assert(last>=0);
        for(int k=last+1;k<t-P;k++){
          const auto& l=history[k];
          const auto& r=history[k+P];
          assert(l.x+dx==r.x && l.y+dy==r.y && l.vx==r.vx && l.vy==r.vy && l.color==r.color);
        }
        auto u=history[c];
        printf("%d,%d,%d,%d,%d,%d,%d,%d,%d\n",a,c,which,u.vx,u.vy,last+1,t-P,dx,dy);
        return;
      }
    }
    history.push_back({x,y,vx,vy,b});
    int old=vx;
    vx=b ? -vy:vy; vy=b ? old:-old;
    b^=1; x+=vx; y+=vy;
  }
  fprintf(stderr,"No certificate by cap, x=%d\n",a);
  abort();
}
int main(){
  puts("x,contact,mark,vx,vy,onset,ray_time,dx,dy");
  for(int x=-501;x<=203;x+=2)run(x);
}
