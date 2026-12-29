#include <algorithm>
#include <array>
#include <cassert>
#include <map>
#include <set>
#include <tuple>
#include <cstdio>
#include <cmath>
#include <vector>
#include <iostream>
using namespace std;
#ifdef NDEBUG
#error enable assertions
#endif
const int W=4096,O=W*2048+2048,D[]={W,1,-W,-1};
int X(int p){return p%W-2048;}
int Y(int p){return p/W-2048;}
int R(int p){return max(abs(X(p)),abs(Y(p)));}
int sign(int x){return (x>0)-(x<0);}
int cell(int x,int y){return O+x+y*W;}
const int S[][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
unsigned char blk[W*W];
vector<int> path,head;
int levels,Radius,anti;
int begins,finishes;
bool special;
int K=60,L=64,B=22;
struct Tag{
 int a,b,u,v;
 bool strip()const{return a!=u||b!=v;}
};
// The two velocities encode both ordinary pieces (equal velocities)
// and copied strips. Inside the diagonal region x controls both cuts.
Tag tag(int p){
 int x=X(p),y=Y(p),s=sign(x),r=sign(y);x=abs(x);y=abs(y);
 if(levels==2){
   int a=(x>=L)+(x>=Radius-K),u=(x>=K)+(x>=Radius-L);
   int b=(y>=L)+(y>=Radius-K),v=(y>=K)+(y>=Radius-L);
   if(abs(x-y)<=B)b=a,v=u;
   else if((!special||(s<0&&r>0))&&abs(x+y-Radius)<=anti)b=2-a,v=2-u;
   return {a*s,b*r,u*s,v*r};
 }
 bool diag=abs(x-y)<=B;
 if(diag)y=x;
 return {s*(x>=L),r*(y>=L),s*(x>=K),r*(y>=K)};
}
// The x mapping is independent of y. Check disjointness within
// a column at both endpoints of the copy index, or compare the
// ranges of vertical velocities if the x mapping is fixed.
vector<int> seed;
bool separation(int t){
 map<int,set<int>> cols;
 for(int p:seed)cols[X(p)].insert(Y(p));
 for(int j=0;j<=t;j++)if(j<=begins||j>=finishes)cols[X(path[j])].insert(Y(path[j]));
 for(auto& col:cols){
  int x=col.first;
  for(int y:col.second){
   Tag a=tag(cell(x,y));
   if(!(abs(a.a-a.u)<=1&&abs(a.b-a.v)<=1))return false;
   if(a.a!=a.u)if(!(a.u-a.a==sign(x)))return false;
   if(a.a==a.u&&a.b!=a.v)if(!(a.v-a.b==sign(y)))return false;
   for(int z:col.second){
    if(z>=y)break;
    Tag b=tag(cell(x,z));
    if(!(a.a==b.a&&a.u==b.u))return false;
    if(a.a!=a.u){if(!(a.b>=b.b&&a.v>=b.v))return false;}
    else if(!(min(a.b,a.v)>=max(b.b,b.v)||y-z<L-K))return false;
   }
  }
 }
 return true;
}
using Cross=array<int,3>;
// Split the list of interface crossings into maximal runs of one strip.
// No edge may change ordinary velocities without passing through a strip.
bool checkpath(int t){
 vector<Cross> low,high;
 Tag active{};
 auto good=[&](){
   if(low!=high)return false;
   low.clear();high.clear();return true;
 };
 int p=path[0];
 Tag a=tag(p);
 if(a.strip()||tag(path[t]).strip())return false;
 for(int i=1;i<=t;i++){
  if(i==begins+1){
   if(!good())return false;
   active={};i=finishes;p=path[i];a=tag(p);
   if(a.strip())return false;
   continue;
  }
  int q=path[i];
  Tag b=tag(q);
  if(a.a==b.a&&a.b==b.b&&a.u==b.u&&a.v==b.v){p=q;continue;}
  if(a.strip()==b.strip())return false;
  Tag band=a.strip()?a:b, side=a.strip()?b:a;
  int dx=band.u-band.a,dy=band.v-band.b;
  bool islow=side.a==band.a&&side.b==band.b;
  if(!islow&&(side.a!=band.u||side.b!=band.v))return false;
  int s=islow?K:L;
  if(levels==2&&abs(dx?band.a:band.b)==1)s+=Radius-K-L;
  auto z=[&](int m){return dx?X(m)*dx:Y(m)*dy;};
  if(min(z(p),z(q))!=s-1||max(z(p),z(q))!=s)return false;
  if(active.a!=band.a||active.b!=band.b||active.u!=band.u||active.v!=band.v){
   if(!good())return false;
   active=band;
  }
  (islow?low:high).push_back({X(p)-s*dx,Y(p)-s*dy,q-p});
  a=b;p=q;
 }
 return good();
}
struct Aff{
 int z,i,j; // z+i*u+j*v over independent u,v>=0
 Aff operator-(Aff b)const{return {z-b.z,i-b.i,j-b.j};}
 Aff operator+(Aff b)const{return {z+b.z,i+b.i,j+b.j};}
 Aff operator*(int a)const{return {z*a,i*a,j*a};}
 bool neg()const{return z<0&&i<=0&&j<=0;}
 bool ge()const{return z>=0&&i>=0&&j>=0;}
 bool zero()const{return z==0&&i==0&&j==0;}
};
struct Template{int sw,p,q,f,j,w,a,b,row,fixed,m,bit;};
vector<Template> templates[4][4];
using Event=array<Aff,5>;

void load(){
 int n;cin>>n;assert(n==1688);
 while(n--){
  int x,y;Template a;
  cin>>x>>y>>a.sw>>a.p>>a.q>>a.f>>a.j>>a.w>>a.a>>a.b>>a.row>>a.fixed>>a.m>>a.bit;
  assert(cin&&0<=x&&x<4&&0<=y&&y<4);templates[x][y].push_back(a);
 }
}
Event e;
int mag;
// In find mode, select the earliest event at the unshifted target.
// In proof mode require uniform membership and order against the target.
bool gevent(int p,Tag tag0,bool find){
 int x=X(p),y=Y(p);
 if(tag0.a||tag0.b||tag0.u||tag0.v)assert(R(p)>30);
 Aff A={(x+2048)/4-512,tag0.u*mag,tag0.a*mag};
 Aff B={(y+2048)/4-512,tag0.v*mag,tag0.b*mag};
 for(auto t:templates[(x+2048)%4][(y+2048)%4]){
  Aff n=((t.sw?B:A)-Aff{t.p,0,0})*t.f;
  Aff d=(t.sw?A:B)-Aff{t.q,0,0}-n*t.j;
  Aff c=d*t.w;
  Aff upper=Aff{t.a-1,0,0}+n*t.b-c;
  if(n.neg()||(t.fixed?(d.neg()||(d*(-1)).neg()):(c.neg()||upper.neg())))continue;
  if(!n.ge()|| (t.fixed?!d.zero():(!c.ge()||!upper.ge())))return false;
  Event u={n,Aff{t.row,0,0},Aff{t.fixed,0,0},c,Aff{t.m,0,0}};
  for(int k=0;k<5;k++){
   Aff diff=u[k]-e[k];
   if(find){
     if(diff.z==0)continue;
     if(diff.z<0)e=u;
   }else{
     if(diff.zero())continue;
     if(diff.neg()||(diff*(-1)).neg())break;
     return false;
   }
   break;
  }
 }
 return true;
}
int used[W*W],roundid;
bool contacts(){
 e[0]={1000000,0,0};
 Tag s=tag(path[0]);
 assert(!s.strip()&&s.u==levels*sign(X(path[0]))&&s.v==levels*sign(Y(path[0])));
 if(!gevent(path[0],s,true))return false;
 assert(e[0].z<1000&&e[0].i==levels*mag&&e[0].j==levels*mag);
 return gevent(path[0],s,false);
}
bool prior(int t){
 ++roundid;
 for(int i=0;i<t;i++){
  if(i>=begins&&i<finishes)continue;
  int p=path[i];
  if(used[p]==roundid)continue;
  used[p]=roundid;
  if(!gevent(p,tag(p),false))return false;
 }
 return true;
}
unsigned char col[W*W];
// Compare the two black sets in an outward half-plane. Its part used
// by the trace must lie entirely in one ordinary translation class.
bool exitblock(int t){
 int s=t-104;
 int dx=X(path[t])-X(path[s]),dy=Y(path[t])-Y(path[s]);
 if(head[t]!=head[s]||abs(dx)!=2||abs(dy)!=2)return false;
 Tag v=tag(path[s]);if(v.strip())return false;
 for(int j=s;j<=t;j++){
  Tag u=tag(path[j]);
  if(u.strip()||v.a!=u.a||v.b!=u.b)return false;
 }
 for(int axis=0;axis<2;axis++){
  int sense=axis?dy/2:dx/2;
  if((axis?v.b:v.a)!=levels*sense)continue;
  auto f=[&](int p){return sense*(axis?Y(p):X(p));};
  int low=1000000;
  for(int j=s;j<t;j++)low=min(low,f(path[j]));
  if(low<=max(30,4*e[0].z+28)||(special&&low<=Radius))continue;
  bool ok=true;
  for(int j=0;j<t;j++)if(f(path[j])>=low){
   Tag u=tag(path[j]);
   if(u.strip()||v.a!=u.a||v.b!=u.b){ok=false;break;}
  }
  if(!ok)continue;
  for(int j=0;j<t;j++)if(f(path[j])>=low)col[path[j]]^=(j<s?3:1);
  set<int>before,after;
  for(int j=0;j<t;j++)if(f(path[j])>=low){
   int p=path[j];
   if(col[p]&2)before.insert(p+dx+W*dy);
   if((col[p]&1)&&f(p)>=low+2)after.insert(p);
   col[p]=0;
  }
  if(before==after)return true;
 }
 return false;
}

bool sweep(int R,int t){
 int count=(R-44)/4;
 int len=count*(24*(8+count-1)+96);
 assert(2*(8+2*(count-1))==R-32);
 for(int i=0;i+len<t-104;i++){
  if(path[i]!=cell(-R+4,-R+26)||head[i]!=0)continue;
  if(path[i+len]!=cell(-R+4,-18)||head[i+len]!=0)continue;
  int j=i;
  auto word=[&](string w,int n=1){
   for(int a=0;a<n;a++)for(char c:w)if("NESW"[head[++j]]!=c)return false;
   return true;
  };
  bool ok=true;
  for(int k=8;k<=(R-32)/2&&ok;k+=2){
   ok=word("ENES",k)&&word("ENENWNESWSESWN")&&word("ENWNWNESWSWNESENWSWS",k)&&word("ENWNWSENESWNWNESWSWSESESWNENESWNWSENENWSESESWNENESWNWSENENESWNWNESWSENWNWSWNWNWSEN");
  }
  if(ok){assert(j==i+len);begins=i; finishes=j;return true;}
 }
 return false;
}

// Direct replay to the added mark. In a sweep proof, collect the black set
// at that time and compare it to the insertion formula for the next 25 cases.
int pre(int x,int y,int&h){
 fill(blk,blk+W*W,0);
 for(auto &s:S)blk[cell(s[0],s[1])]=1;
 int cur=O,n=0;
 h=0;
 while(cur!=cell(x,y)){
  assert(R(cur)<1900&&n<39000000);
  h=(h+1+2*blk[cur])&3;
  blk[cur]^=1;cur+=D[h];n++;
 }
 assert(blk[cur]==0);blk[cur]=1;
 return n;
}
void beforeScan(){
 int step=levels*mag;
 assert(step==4&&e[0].i==step&&e[0].j==step);
 assert(0<=e[1].z&&e[1].z<12);
 int b=(e[1].z==2||e[1].z==3||e[1].z==8||e[1].z==9)?2:1;
 assert(e[3].i==e[3].j&&e[3].i%step==0&&0<=e[3].i&&e[3].i<=b*step);
 for(int i=1;i<=25;i++){
  int h;
  pre(-Radius-4*step*i,0,h);
  assert(h==head[0]);
  for(int p:seed){
   Tag a=tag(p);
   for(int v=0;v<=(a.strip()?i:0);v++){
    int x=X(p)+4*mag*((i-v)*a.a+v*a.u);
    int y=Y(p)+4*mag*((i-v)*a.b+v*a.v);
    assert(abs(x)<1900&&abs(y)<1900);
    assert(blk[cell(x,y)]==1);
    blk[cell(x,y)]=0;
   }
  }
  assert(find(blk,blk+W*W,1)==blk+W*W);
 }
}
bool finite(int t,int radius){
 int s=t-104;
 int dx=X(path[t])-X(path[s]),dy=Y(path[t])-Y(path[s]);
 if(head[t]!=head[s]||abs(dx)!=2||abs(dy)!=2)return false;
 int d=dx+W*dy;
 for(int i=s;i<t;i++)blk[path[i]]^=2;
 bool ok=true;
 for(int i=s;i<t&&ok;i++)for(int p=path[i];R(p)<=radius;p+=d)
   if((blk[p]^(blk[p]>>1)^blk[p+d])&1){ok=false;break;}
 for(int i=s;i<t;i++)blk[path[i]]^=2;
 return ok;
}


void verify(int x,int y,int k,int width,int stride,int t,int jump){
 assert((x==0)!=(y==0));
 Radius=max(abs(x),abs(y));assert(300<=Radius&&Radius<=1500);
 if(!stride){
  assert(!k&&!width&&!jump&&!t);
  int h,p=cell(x,y),n=pre(x,y,h);
  path.clear();head.clear();
  for(int i=0;i<=6000000;i++){
   assert(R(p)<1900);
   path.push_back(p);head.push_back(h);
   if(i>=512&&i%128==0&&p-path[i-416]==4*(p-path[i-104])&&finite(i,1900)){
    printf("%d %d 0 %d -1 -1 %d %d %d\n",x,y,n,i,X(p)-X(path[i-104]),Y(p)-Y(path[i-104]));
    fflush(stdout);return;
   }
   h=(h+1+2*blk[p])&3;blk[p]^=1;p+=D[h];
  }
  assert(false);
 }
 assert(jump>=0&&jump<=6&&stride>0&&stride<=64);
 assert(104<=t&&t<=5000000);
 levels=width<0?2:1;
 assert(stride%levels==0);
 mag=stride/levels;K=k;B=abs(width);L=k+4*mag;
 assert(K>30&&K>B&&B>=4*mag&&L<Radius);
 if(levels==2)assert(2*L<Radius);
 special=jump==1;begins=finishes=-1;
 anti=jump==2?46:jump>=5?120:jump>=3?52:B;
 if(jump==3)Radius-=108;
 if(jump==5)Radius-=40;
 if(levels==2)assert(2*L<Radius);
 int h;int n=pre(x,y,h);
 seed.clear();
 if(special){
  assert(y==0&&x<0&&Radius%8==4&&levels==2&&stride==4);
  assert(K>B+32&&2*L<Radius-2*B&&B>=32);
  for(int i=0;i<W*W;i++)if(blk[i])seed.push_back(i);
 }
 path.clear();head.clear();
 int p=cell(x,y);
 for(int i=0;i<=t;i++){
  assert(R(p)<1900);
  path.push_back(p);head.push_back(h);
  if(i<t){h=(h+1+2*blk[p])&3;blk[p]^=1;p+=D[h];}
 }
 if(special)assert(sweep(Radius,t));
 assert(contacts());assert(prior(t));assert(checkpath(t));assert(separation(t));
 assert(exitblock(t));
 if(special)beforeScan();
 printf("%d %d %d %d %d %d %d %d %d\n",x,y,stride,n,begins,finishes,t,
   X(path[t])-X(path[t-104]),Y(path[t])-Y(path[t-104]));fflush(stdout);
}
int main(){
 load();
 int n;assert(cin>>n&&n>0);
 for(int i=0;i<n;i++){
  int x,y,k,width,r,t,j;assert(cin>>x>>y>>k>>width>>r>>t>>j);
  verify(x,y,k,width,r,t,j);
 }
 int extra;assert(!(cin>>extra));
 printf("PASS %d\n",n);
}
