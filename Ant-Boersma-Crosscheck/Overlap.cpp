// Compare all infinite family intersections using generalized CRT. MIT.
#include <array>
#include <numeric>
#include <algorithm>
#include <map>
#include <vector>
#include <cstdio>
#include <cassert>
#include <cstdlib>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
struct Line {int a,s;}; // a + i*s, s=0 for singleton
bool meet(Line f,Line g,Line &out){
 if(f.a>g.a)swap(f,g);
 if(f.s==0){out=f;return g.a==f.a;}
 if(!g.s){out=g;return (g.a-f.a)%f.s==0;}
 int h=gcd(f.s,g.s);
 if((g.a-f.a)%h)return false;
 int v=g.a;
 while((v-f.a)%f.s)v+=g.s;
 out={v,lcm(f.s,g.s)};return true;
}
using Lane=array<long long,4>;
struct Set {
 int id,t,w,ux,uy,vx,vy;
 Line a,b;bool back;
 Lane initial;
 Lane at(int p,int q)const{
  assert(p>=a.a && q>=b.a && (p-a.a)%w==0 && (q-b.a)%w==0);
  int i=(p-a.a)/w,j=(q-b.a)/w;
  assert((!i||(t&2))&&(!j||(t&1)));
  long long dx=i*vx+j*ux,dy=i*vy+j*uy;
  auto [u,v,l,h]=initial;
  long long shift=(dx*v-dy*u)/2;
  return {u,v,l+shift,h+shift};
 }
};
int main(){
 map<pair<int,int>,Lane> lane;
 FILE *f=fopen("walks.txt","r");assert(f);
 int x,y,c,e,u,v,l,h;
 while(fscanf(f,"%d%d%d%d%d%d%d%d",&x,&y,&c,&e,&u,&v,&l,&h)==8){
  assert(abs(u)==2&&abs(v)==2);
  assert(lane.emplace(make_pair(x,y),Lane{u,v,l,h}).second);
 }
 assert(feof(f)&&lane.size()==97390);fclose(f);
 f=fopen("families-replayed.txt","r");assert(f);
 vector<Set> oct[8];int count=0,bk=0;char kind;int k,d,o;
 Set g{};
 while(fscanf(f," %c%d%d%d%d%d%d%d",&kind,&k,&x,&y,&g.t,&g.w,&d,&o)==8){
  g.id=++count;
  bool vert=abs(y)>=abs(x);
  int group=4*vert+2*(x<0)+(y<0);
  g.a={min(abs(x),abs(y)),g.t&2?g.w:0};
  g.b={abs(abs(x)-abs(y)),g.t&1?g.w:0};
  assert((g.a.a||!g.a.s)&&(g.b.a||!g.b.s));
  g.back=kind=='B';
  if(!g.back){
   assert(kind=='F'&&fscanf(f,"%d%d%d%d",&g.ux,&g.uy,&g.vx,&g.vy)==4);
   g.initial=lane.at({x,y});
  }else bk++;
  oct[group].push_back(g);
 }
 assert(feof(f)&&count==22354&&bk==8);fclose(f);
 long long by[3]={};int involved=0;vector<bool> used(count+1);
 for(auto& group:oct)for(auto& a:group)for(auto& b:group){
  if(a.id>=b.id)continue;
  Line r,s;
  if(!meet(a.a,b.a,r)||!meet(a.b,b.b,s))continue;
  used[a.id]=used[b.id]=true;
  ++by[(r.s!=0)+(s.s!=0)];
  assert(a.back==b.back);
  if(a.back)continue;
  for(auto p:{make_pair(r.a,s.a),make_pair(r.a+r.s,s.a),make_pair(r.a,s.a+s.s)})
   if(a.at(p.first,p.second)!=b.at(p.first,p.second)){
    printf("Disagreement families %d %d at local coordinates %d %d\n",a.id,b.id,p.first,p.second);return 1;
   }
 }
 for(bool b:used)involved+=b;
 printf("Intersecting pairs at one point %lld, on a ray %lld, on a grid %lld. Families involved %d. No conflicting outcomes, drifts or projected lane limits.\n",by[0],by[1],by[2],involved);
}
