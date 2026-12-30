// Direct negative and sample cases from time zero. MIT, 2026 Payden Miller.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cassert>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error enable assertions
#endif
constexpr int R=1450,W=2*R+1;
int idx(int x,int y){assert(abs(x)<=R&&abs(y)<=R);return (y+R)*W+x+R;}
unsigned char g[W*W];
struct Pose{
 int x,y,d;
 bool shifted(Pose p,int u,int v)const{return x==p.x+u&&y==p.y+v&&d==p.d;}
 void step(){
  int dx[4]={0,1,0,-1},dy[4]={1,0,-1,0};
  auto &b=g[idx(x,y)];d=(d+(b?3:1))&3;b^=1;
  x+=dx[d];y+=dy[d];
 }
};
void run(int L,int H){
 const int marks[][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},
             {-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
 fill(g,g+W*W,0);
 for(auto &z:marks)g[idx(z[0],z[1])]=1;
 int n=L+H,qx=4*L-1,qy=-4*n-24;
 int expected=256*n*n+3064*n+32*L+8729;
 assert(!g[idx(qx,qy)]);
 g[idx(qx,qy)]=1;
 Pose p{0,0,0};int C=0;
 while(p.x!=qx||p.y!=qy){p.step();C++;assert(C<=expected);}
 static vector<Pose> ps;ps.clear();
 for(int j=0;j<=4000000;j++){
  ps.push_back(p);
  if(j>=104&&j%1024==0){
   Pose r=ps[j-104];int u=p.x-r.x,v=p.y-r.y;
   if(p.d==r.d&&abs(u)==2&&abs(v)==2){
    bool ok=true;
    for(int i=j-104;i<j;i++)g[idx(ps[i].x,ps[i].y)]^=2;
    for(int i=j-104;i<j&&ok;i++){
     for(int x=ps[i].x,y=ps[i].y;abs(x)<=R&&abs(y)<=R;x+=u,y+=v){
      int b=g[idx(x,y)],after=abs(x+u)>R||abs(y+v)>R?0:(g[idx(x+u,y+v)]&1);
      if(((b&1)^(b>>1))!=after){ok=false;break;}
     }
    }
    for(int i=j-104;i<j;i++)g[idx(ps[i].x,ps[i].y)]^=2;
    if(ok){
     int t=j-104;
     while(t>0&&ps[t+103].shifted(ps[t-1],u,v))--t;
     assert(t>0);
     auto z=ps[t];
     printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",L,H,C,t,z.x,z.y,z.d,u,v,j);
     return;
    }
   }
  }
  p.step();
 }
 assert(false);
}
int main(){
 puts("L,H,C,T,x,y,heading,dx,dy,stop");
 for(int l=2;l<=146;l+=4)for(int h=1;h<=161;h+=2)
  if(l<30||h<29)run(l,h);
}
