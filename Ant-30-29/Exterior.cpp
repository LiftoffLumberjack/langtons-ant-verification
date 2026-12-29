// Exact one-parameter checker for the exterior rays. MIT, 2026 Payden Miller.
// Candidate strips were located by Oliver Boersma's search. No search code
// is used by this verifier. All conclusions are checked from the ant rules.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdio>
#include <map>
#include <vector>
#include <set>
#include <tuple>
using namespace std;
#ifdef NDEBUG
#error Assertions must stay on
#endif
struct V{
 int x=0,y=0;
 bool operator==(V p)const{return x==p.x && y==p.y;}
 bool operator!=(V p)const{return !(*this==p);}
 bool operator<(V p)const{return tie(x,y)<tie(p.x,p.y);}
 V operator+(V p)const{return {x+p.x,y+p.y};}
 V operator-(V p)const{return {x-p.x,y-p.y};}
 V operator*(int k)const{return {x*k,y*k};}
 int norm()const{return max(abs(x),abs(y));}
 int dot(V p)const{return x*p.x+y*p.y;}
 int det(V p)const{return x*p.y-y*p.x;}
};
constexpr int R=1400,W=R*2+1;
int id(V p){assert(p.norm()<=R);return (p.x+R)+W*(p.y+R);}
unsigned char board[W*W];
int label[W*W];
V ds[4]={{0,1},{1,0},{0,-1},{-1,0}};
struct Pose{
 V p;int h;
 void step(){auto &c=board[id(p)];h=(h+1+2*c)%4;c^=1;p=p+ds[h];}
 bool after(Pose old,V delta)const{return old.h==h&&p==old.p+delta;}
};
V base[]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
struct Cut{
 int axis,sign,cross,lo,hi,s,width;
 V dir,low;int copies;
 int along(V p)const{return sign*(axis?p.y:p.x);}
 bool contains(V p)const{
  int a=along(p),b=axis?p.x-cross*p.y:p.y-cross*p.x;
  return s<=a && a<s+width && lo<b && b<hi;
 }
 V step()const{return dir*width;}
 V high()const{return low+step()*copies;}
};
struct Visit{int swap,p,q,f,g,w,a,b,r,fixed,o;};
vector<Visit> visits[4][4];
int edge,L,H,n,speed,dL;
struct A{
 int z,a,b; // value at the base, slopes at both extreme copy rates
 A operator+(A p)const{return {z+p.z,a+p.a,b+p.b};}
 A operator-(A p)const{return {z-p.z,a-p.a,b-p.b};}
 A operator*(int k)const{return {z*k,a*k,b*k};}
 int nn()const{
  if(z>=0&&a>=0&&b>=0)return 1;
  if(z<0&&a<=0&&b<=0)return 0;
  return -1;
 }
};
// An uncertain comparison must either be irrelevant (another test excludes
// this visit throughout), or the checker must stop.
int unknown=0;
void fixedColor(V p,V lo,V hi){
 assert(!(lo.x%4||lo.y%4||hi.x%4||hi.y%4));
 auto out=[](int z,int a,int b){return (z>edge&&a>=0&&b>=0)||(z< -edge&&a<=0&&b<=0);};
 assert((lo==V{}&&hi==V{})||out(p.x,lo.x,hi.x)||out(p.y,lo.y,hi.y));
 int a=(p.x+4*W)%4,b=(p.y+4*W)%4;
 A x={(p.x-a)/4,lo.x/4,hi.x/4},y={(p.y-b)/4,lo.y/4,hi.y/4};
 A N={n,speed,speed},C={L,dL,dL};
 for(auto t:visits[a][b]){
  A lap=((t.swap?y:x)-A{t.p,0,0})*t.f;
  A diff=(t.swap?x:y)-A{t.q,0,0}-lap*t.g;
  A c=diff*t.w;
  int g=lap.nn(),j=(N-lap).nn();
  if(!g||!j)continue;
  int e=(t.fixed?diff:c).nn();
  int f=(t.fixed?diff*(-1):A{t.a-1,0,0}+lap*t.b-c).nn();
  if(!e||!f)continue;
  int before=j;
  if(t.r==11){
   int earlier=(N-lap-A{1,0,0}).nn();
   int bycopy=t.fixed?0:(C-c-A{int(t.o>=10),0,0}).nn();
   if(earlier==1||bycopy==1)before=j;
   else if(!earlier&&!bycopy)before=0;
   else before=-1;
  }
  if(!before)continue;
  if(min({g,e,f,before})!=1){
   if(++unknown<=2)fprintf(stderr,"variable site %d %d lo %d %d hi %d %d row %d letter %d flags %d %d %d %d\n",p.x,p.y,lo.x,lo.y,hi.x,hi.y,t.r,t.o,g,e,f,before);
   return;
  }
 }
}
struct Group{V low,high,inc;vector<V> sites;};
void separate(vector<Group>& groups);
void ray(V q,int step,int type,int stop,vector<Cut>& cuts){
 L=(q.x+1)/4;n=(-q.y-24)/4;H=n-L;
 assert(step>0&&step<=64&&step%4==0&&(type==1||type==2));
 assert(q.x==4*L-1&&q.y==-4*n-24&&L>0&&H>0);
 speed=step/4;dL=type==2?speed:0;
 V shift={4*dL,-step};
 assert(0<n&&n<250&&stop>=104&&stop<3000000);
 int contact=256*n*n+3064*n+32*L+8729;
 fill(board,board+W*W,0);
 fill(label,label+W*W,-1);
 for(V z:base)board[id(z)]=1;
 Pose ant{{0,0},0};
 for(int k=0;k<contact;k++){assert(ant.p!=q);ant.step();}
 assert(ant.p==q&&board[id(q)]==0);
 board[id(q)]=1;
 vector<Pose> path;
 vector<int> band;
 vector<Group> groups;
 for(auto &c:cuts)groups.push_back({c.low,c.high(),c.step(),{}});
 map<V,int> ordinary;
 int nc=cuts.size();
 V velocity=shift;
 int active=-1;
 using Edge=pair<V,V>;
 vector<Edge> near,far;
 unknown=0;
 for(int i=0;i<=stop;i++){
  V p=ant.p;
  int &g=label[id(p)];
  int prev=i?band.back():-1;
  if(g<0){
   for(int r=0;r<nc;r++)if(cuts[r].contains(p)){assert(g<0);g=r;}
   if(g<0){
    if(prev>=0&&prev<nc){
     Cut c=cuts[prev];velocity=c.along(p)<c.s?c.low:c.high();
    }
    if(!ordinary.count(velocity)){
     ordinary[velocity]=groups.size();
     groups.push_back({velocity,velocity,{},{}});
    }
    g=ordinary[velocity];
   }
   auto &r=groups[g];
   r.sites.push_back(p);
   assert(r.low.norm()<=step && r.high.norm()<=step);
   fixedColor(p,r.low,r.high);
  }
  if(!i){assert(g>=nc&&groups[g].low==shift);}
  if(i&&prev!=g){
   assert((prev<nc)!=(g<nc));
   int k=min(prev,g);
   auto c=cuts[k];auto &z=groups[max(prev,g)];
   if(active!=k){assert(near==far);near.clear();far.clear();active=k;}
   V a=path.back().p;
   int v=min(c.along(a),c.along(p))+1;
   assert(abs(c.along(a)-c.along(p))==1);
   bool high=v==c.s+c.width;
   assert(high||v==c.s);
   assert(z.low==(high?c.high():c.low));
   (high?far:near).push_back({a-(high?c.step():V{}),p-a});
  }
  if(g>=nc)velocity=groups[g].low;
  band.push_back(g);path.push_back(ant);
  if(i<stop)ant.step();
 }
 assert(near==far&&band.back()>=nc);
 V delta=path.back().p-path[stop-104].p;
 assert(abs(delta.x)==2&&abs(delta.y)==2&&path.back().h==path[stop-104].h);
 for(int k=stop-104;k<stop;k++)board[id(path[k].p)]^=2;
 for(int k=stop-104;k<stop;k++){
  for(V z=path[k].p;z.norm()<=R;z=z+delta){
   int c=board[id(z)];
   int next=(z+delta).norm()>R?0:(board[id(z+delta)]&1);
   assert(((c&1)^(c>>1))==next);
  }
 }
 int t=stop-104;
 while(t>0 && path[t+103].after(path[t-1],delta))t--;
 assert(t>0);
 int bad=0,inc=0;
 for(int j=0;j<=stop;j++){
  if(j>=t-1&&band[j]!=band.back())bad++;
  if(j<t&&band[j]<nc)inc+=cuts[band[j]].copies;
 }
 V fin=groups[band.back()].low;
 int margin=-10000;
 for(V e:ds)if(e.dot(delta)>0&&e.dot(fin)==step){
  int wall=4*n+32;
  for(int j=0;j<stop;j++)if(band[j]!=band.back())wall=max(wall,e.dot(path[j].p));
  int low=100000;
  for(int j=stop-104;j<stop;j++)low=min(low,e.dot(path[j].p));
  margin=max(margin,low-wall);
 }
 assert(!bad&&!unknown&&margin>0);
 separate(groups);
 printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
      L,H,dL,speed-dL,t,inc,delta.x,delta.y,path[t].p.x,path[t].p.y,path[t].h,
      fin.x,fin.y,margin,stop,nc);
 fflush(stdout);
}
constexpr V normals[]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{-1,-1},{1,-1},{-1,1}};
struct Bounds{
 int peak[8];
 set<pair<int,int>> keys;
};
pair<int,int> residue(V p,V inc){
 int w=inc.norm();assert(w);
 V d{inc.x/w,inc.y/w};
 return {d.det(p),((d.x?p.x:p.y)%w+w)%w};
}
bool parallel(V v,V d){
 return d.det(v)==0 && v.x%d.norm()==0 && v.y%d.norm()==0;
}
void separate(vector<Group>& groups){
 vector<Bounds> bounds(groups.size());
 for(int i=0;i<(int)groups.size();++i){
  auto &a=groups[i];auto &r=bounds[i];
  for(int &v:r.peak)v=-100000;
  for(V p:a.sites){
   for(int e=0;e<8;e++)r.peak[e]=max(r.peak[e],p.dot(normals[e]));
   if(a.inc.norm())assert(r.keys.insert(residue(p,a.inc)).second);
  }
 }
 for(int i=0;i<(int)groups.size();++i)for(int j=0;j<(int)groups.size();++j){
  auto &a=groups[i],&b=groups[j];auto &r=bounds[i],&s=bounds[j];
  if(i==j||a.sites.empty()||b.sites.empty())continue;
  if(!b.inc.norm()){
   if(a.inc.norm()||j<i)continue;
   V d=a.low-b.low;assert(d.norm());
   for(V p:a.sites){
    for(V q=p+d;q.norm()<=R;q=q+d)assert(label[id(q)]!=j);
   }
   continue;
  }
  // Project each pair first. The group's relative displacement cannot
  // shrink a strict gap in any one of the qualifying projections.
  vector<int> ok;bool apart=false;
  for(int e=0;e<8;e++){
   V d=normals[e];
   if(min(a.low.dot(d),a.high.dot(d))<max(b.low.dot(d),b.high.dot(d)))continue;
   if(-r.peak[e^1]>s.peak[e]){apart=true;break;}
   ok.push_back(e);
  }
  if(apart)continue;
  bool aligned=parallel(a.low-b.low,b.inc)&&parallel(a.inc,b.inc);
  for(V p:a.sites){
   bool yes=false;
   for(int e:ok)if(p.dot(normals[e])>s.peak[e]){yes=true;break;}
   if(yes)continue;
   if(aligned&&!s.keys.count(residue(p,b.inc)))continue;
   fprintf(stderr,"separation fails at %d %d group %d -> %d shifts %d %d vs %d %d inc %d %d vs %d %d\n",p.x,p.y,i,j,a.low.x,a.low.y,b.low.x,b.low.y,a.inc.x,a.inc.y,b.inc.x,b.inc.y);
   assert(false);
  }
 }
}

int main(){
 FILE *file=fopen("templates.txt","r");assert(file);
 assert(fscanf(file,"%d",&edge)==1);
 int a,b;Visit t;
 while(fscanf(file,"%d%d",&a,&b)==2){
  assert(fscanf(file,"%d%d%d%d%d%d%d%d%d%d%d",&t.swap,&t.p,&t.q,&t.f,&t.g,&t.w,&t.a,&t.b,&t.r,&t.fixed,&t.o)==11);
  visits[a][b].push_back(t);
 }
 assert(feof(file));fclose(file);
 puts("L,H,dL,dH,T,dT,dx,dy,x,y,heading,sx,sy,margin,stop,cuts");
 int x,y,w,type,stop,nc;
 while(scanf("%d%d%d%d%d%d",&x,&y,&w,&type,&stop,&nc)==6){
  assert(nc>0&&nc<100&&abs(x)<R&&abs(y)<R);
  vector<Cut> cuts(nc);
  for(auto &c:cuts){
   assert(scanf("%d%d%d%d%d%d%d%d%d%d%d%d",&c.axis,&c.sign,&c.cross,&c.lo,&c.hi,&c.s,&c.width,&c.dir.x,&c.dir.y,&c.low.x,&c.low.y,&c.copies)==12);
   assert(c.axis==0||c.axis==1);
   assert(abs(c.sign)==1&&c.along(c.dir)==1&&c.dir.norm()==1);
   assert(abs(c.cross)<=1&&c.width<=64&&c.copies<=16&&c.low.norm()<=64);
   assert(c.width>0&&c.width%4==0&&c.copies>0);
  }
  ray({x,y},w,type,stop,cuts);
 }
 assert(feof(stdin));
}
