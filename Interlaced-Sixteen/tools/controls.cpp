// Reproduce the two placements and certify the nearby highways.
// c++ -O3 -std=c++17 controls.cpp -o controls && ./controls > controls.csv
#include <cassert>
#include <algorithm>
#include <cstdio>
#include <cstring>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
using namespace std;
using P=pair<int,int>;
constexpr int R=1800;
unsigned char grid[2*R+1][2*R+1];
int bound;
unsigned char& cell(int x,int y){
 assert(abs(x)<=R && abs(y)<=R);
 return grid[x+R][y+R];
}
struct Ant{
 int x=0,y=0,h=0;
 P pos()const{return {x,y};}
 void step(){
  bound=max({bound,abs(x),abs(y)});
  auto &b=cell(x,y);
  h=(h+1-2*b)&3;b^=1;
  x+=(h==1)-(h==3);y+=(h==0)-(h==2);
 }
};
// B' is the current board, B is the board before the last 104 moves.
// For each read p check B(p+kD) = B'(p+(k+1)D) for every k >= 0.
// Only the 104 reads can change colour. The square of radius bound
// contains the support of both boards. Each ray eventually leaves it.
// This equality plus the pose shift implies the same next period, and
// the translated equalities repeat by induction after the same toggles.
bool rays(P (&path)[104],int dx,int dy){
 for(auto [x,y]:path) {
  while(abs(x)<=bound && abs(y)<=bound) {
   int b=cell(x,y);
   for(P p:path) b^=(p==P{x,y});
   if(b!=cell(x+dx,y+dy))return false;
   x+=dx;y+=dy;
  }
 }
 return true;
}
void test(int i,int a,int b,int omit){
 int w=56+4*i;
 memset(grid,0,sizeof grid);bound=w+40;
 P pts[]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},
 {-6,-6},{4,1},{-4,8},{2,9},{-2,8},{w-26+a,w+28+b},{w-25+a,w+30+b},{w-21+a,w+33+b}};
 for(int k=0;k<16;k++)if(k!=12+omit||!omit)cell(pts[k].first,pts[k].second)=1;
 Ant u;
 int x=w+a;
 int T=16*x*x+994*x+15028+16*(x%4);
 bool family=!omit && a==b && (a==0||a==2);
 if(family){
  for(int t=0;t<T;t++){
   for(int k=13;k<16;k++) assert(u.pos()!=pts[k]);
   u.step();
  }
  assert(u.pos()==pts[13] && u.h==0 && cell(u.x,u.y)==1);
  printf("%d,%d,%d,%d,first_mark,%d,,\n",i,a,b,omit,T);
  return;
 }
 for(int t=0;t<3000000;t+=104){
  Ant v=u; P path[104];
  for(auto &p:path){p=u.pos();u.step();}
  int dx=u.x-v.x,dy=u.y-v.y;
  if(u.h==v.h && abs(dx)==2 && abs(dy)==2 && rays(path,dx,dy)){
    printf("%d,%d,%d,%d,highway,%d,%d,%d\n",i,a,b,omit,t,dx,dy);return;
  }
 }
 printf("%d,%d,%d,%d,unresolved,,,\n",i,a,b,omit);
}
int main(){
 puts("index,dx_initial,dy_initial,omitted,result,time,dx_period,dy_period");
 for(int i=0;i<=40;i++){
  for(int a=0;a<4;a++)for(int b=0;b<4;b++)test(i,a,b,0);
  for(int k=1;k<=3;k++)test(i,0,0,k);
 }
}
