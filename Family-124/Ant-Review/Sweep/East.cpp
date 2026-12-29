// One-parameter east-axis adaptation of the network proof for Langton's ant. Run with assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
#include <string>
using namespace std;
#ifdef NDEBUG
#error enable assertions
#endif
const int Z=3072,W=2*Z,O=Z*(W+1),D[]={W,1,-W,-1},T=8500000;
int X(int p){return p%W-Z;}int Y(int p){return p/W-Z;}
int R(int p){return max(abs(X(p)),abs(Y(p)));}
int I(int x,int y){return O+x+y*W;}
int sign(int x){return (x>0)-(x<0);}
struct Board{
 unsigned char b[W*W]{};
 vector<int> points;
 int p=O,h=0;
 void clear(){for(int z:points)b[z]=0;points.clear();}
 void flip(int z){if(!b[z])points.push_back(z);b[z]^=1;}
 void step(){assert(R(p)<Z-10);h=(h+1+2*b[p])&3;flip(p);p+=D[h];}
 void run(int t){for(int i=0;i<t;i++)step();}
 vector<int> get(){
    vector<int> result;
    for(int z:points)if(b[z]){result.push_back(z);b[z]=0;}
    points=result;for(int z:result)b[z]=1;
    return result;
 }
} ant;
int a[]={2,1,7,6,2,3,3,3,7,8,2,4},u[]={1,1,2,2,1,1,1,1,2,2,1,1},l[]={108,181,69,181,44,181,44,69,181,69,108,69};
int marks[11][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
map<int,vector<int>> lap;
void setup(int M){
 for(auto &z:marks)ant.flip(I(z[0],z[1]));
 ant.run(6076);
 for(int n=0;n<=M;n++){
  assert(ant.p==I(14+4*n,-14-4*n)&&ant.h==0);
  lap[n]=ant.get();ant.run(2840+512*n);
 }
 ant.clear();
}
int n0,c0,r[2],dc[2],row,m;
void sample(int i,int j){
 int n=n0+r[0]*i+r[1]*j,c=c0+dc[0]*i+dc[1]*j;
 assert(lap.count(n)&&0<=c&&c<=a[row]+u[row]*n);
 ant.clear();ant.p=I(14+4*n,-14-4*n);ant.h=0;
 for(int z:lap[n])ant.flip(z);
 for(int h=0;h<row;h++)ant.run(32*(a[h]+n*u[h])+l[h]);
 ant.run(32*c+m);ant.flip(ant.p);
}
#include <numeric>
#include <tuple>
#include <cstring>
using V=array<int,4>;
// A site has two translation vectors and optionally a repeated band.
struct Tag{
 int a,b; // complete velocities packed in lattice units
 int id,d,width,level;
 bool operator==(const Tag& y)const{return a==y.a&&b==y.b&&id==y.id&&d==y.d&&width==y.width&&level==y.level;}
 int get(int k)const{return k?b:a;}
};
int Xd(int d){return X(O+d);}int Yd(int d){return Y(O+d);}
int vx(V a){return a[0]+W*a[1];}int vy(V a){return a[2]+W*a[3];}
int per,lo,hi,method,offset;
int gx(V a){return (a[0]*lo+a[2]*hi)/per;}
int gy(V a){return (a[1]*lo+a[3]*hi)/per;}
struct Link{
 int x,y,n,dx,dy;
 int l,h,id1,id2;
 int len1,len2;
 int dir;
};
vector<Link> edges;
vector<Tag> tags;
int reg(Tag t){
 for(int i=0;i<int(tags.size());i++)if(t==tags[i])return i;
 tags.push_back(t);return tags.size()-1;
}
int plain(V a){return reg({vx(a),vy(a),-1,0,0,0});}
vector<pair<V,V>> graph;
unsigned char C[W*W];
vector<int> active;
// Decode graph edges into candidate tags. Proof checks below validate their effects.
void init(){
 tags.clear();edges.clear();
 for(int z:active)C[z]=0;
 active.clear();
 for(auto pair:graph){
  V a=pair.first,b=pair.second;
  int x=gx(a),y=gy(a),dx=gx(b)-x,dy=gy(b)-y;
  int n=max(abs(dx),abs(dy));
  assert(n>0);dx=sign(dx);dy=sign(dy);
  int d=dx+W*dy;
  int axis=dx?x*dx:y*dy;
  int L[2]={max(abs(a[0]-b[0]),abs(a[1]-b[1])),max(abs(a[2]-b[2]),abs(a[3]-b[3]))};
  int order=method%2;
  if(method&2)order^=(x*dx+y*dy<0);
  int u=order,v=1-u;
  if(!L[u])swap(u,v);
  assert(L[u]>0);
  int l=plain(a),h=-1;
  
  int cut=axis+(L[u]*(u?hi:lo))/per/2+offset;
  int t=reg({vx(a),vy(a),u,d,L[u],cut});
  for(int k=0;k<2;k++)a[2*u+k]=b[2*u+k];
  h=plain(a);
  int t2=-1,cut2=100000;
  if(L[v]){
   cut2=axis+n-(L[v]*(v?hi:lo))/per/2+offset;
   t2=reg({vx(a),vy(a),v,d,L[v],cut2});
  }
  edges.push_back({x,y,n,dx,dy,l,h,t,t2,cut-axis,cut2-axis,plain(b)});
 }
 assert(tags.size()<255);
}
int classify(int p){
 if(C[p])return C[p]-1;
 int x=X(p),y=Y(p),best=100000000,result=-1;
 for(auto &e:edges){
   int u=(x-e.x)*e.dx,v=(y-e.y)*e.dy;
   int s=e.dx?u:v;
   int t=(e.dx&&e.dy)?(u+v)/2:s;
   int h=clamp(t,0,e.n);
   int a=x-e.x-h*e.dx,b=y-e.y-h*e.dy;
   int score=a*a+b*b;
   if(score<best){
    best=score;
    result=s<e.len1?e.l:s<e.len1+tags[e.id1].width?e.id1:(e.id2<0||s<e.len2)?e.h:s<e.len2+tags[e.id2].width?e.id2:e.dir;
   }
 }
 assert(result>=0);active.push_back(p);C[p]=result+1;
 return result;
}
Tag tag(int p){return tags[classify(p)];}
vector<int> seed;
int q0,h0;
int path[T+1],hs[T+1],stop,side,drift;
bool travel(){
 sample(0,0);seed=ant.get();q0=ant.p;h0=ant.h;
 int maxX=0,minX=0,maxY=0,minY=0;
 for(int z:seed){
  maxX=max(maxX,X(z));minX=min(minX,X(z));
  maxY=max(maxY,Y(z));minY=min(minY,Y(z));
 }
 for(int t=0;t<T-5201;t++){
  int p=path[t]=ant.p;hs[t]=ant.h;
  if(R(p)>=Z-150)return false;
  if(t>=416&&t%64==0&&ant.h==hs[t-104]){
   int d=p-path[t-104];
   int dx=Xd(d),dy=Yd(d);
   if(abs(dx)==2&&abs(dy)==2&&p-path[t-416]==4*d){
    for(int s:{dx/2,W*(dy/2)}){
     auto U=[s](int z){return X(z)*Xd(s)+Y(z)*Yd(s);};
     int peak=s==1?maxX:s==-1?-minX:s==W?maxY:-minY;
     int low=Z;
     for(int i=t-104;i<t;i++)low=min(low,U(path[i]));
     if(low<=peak)continue;
     for(int i=0;i<t-104;i++)peak=max(peak,U(path[i]));
     if(low<=peak-10)continue;
     bool ok=true;
     for(int i=t-104;i<t;i++)ant.b[path[i]]^=2;
     for(int i=t-104;i<t&&ok;i++){
      for(int z=path[i];R(z)<Z-6;z+=d)if((ant.b[z]^(ant.b[z]>>1)^ant.b[z+d])&1){ok=false;break;}
     }
     for(int i=t-104;i<t;i++)ant.b[path[i]]^=2;
     if(ok){
       for(int k=0;k<50*104;k++){ant.step();path[t+k+1]=ant.p;hs[t+k+1]=ant.h;}
       stop=t+50*104;side=s;drift=d;return true;}
    }
   }
  }
  ant.step();
  if(ant.points.size()>500000)ant.get();
 }
 return false;
}
using Edge=array<int,3>;
// Ordered crossing lists and final forward half-plane.
int pump(){
 int t=stop;
 Tag first=tag(q0),last=tag(path[t]);
 if(first.id!=-1||last.id!=-1)return 1;
 auto U=[](int z){return X(z)*Xd(side)+Y(z)*Yd(side);};
 if(U(O+last.get(0))!=4*per)return 2;
 int low=Z;for(int k=t-104;k<t;k++)low=min(low,U(path[k]));
 for(int z:seed){if(U(z)>=low)return 3; classify(z);}
 int prev=classify(q0),act=-1;
 vector<Edge> L,H;
 for(int k=1;k<=t;k++){

  int p=path[k-1],q=path[k];int a=prev,b=classify(q);prev=b;
  if(U(q)>=low&&!(tags[b]==last))return 5;
  if(k>=t-104&&!(tags[b]==last))return 6;
  if(a==b)continue;
  if((tags[a].id<0)==(tags[b].id<0))return 7;
  int band=tags[a].id>=0?a:b;
  Tag strip=tags[band],f=tags[a==band?b:a];
  int i=strip.id,axis=strip.d;
  if(f.get(1-i)!=strip.get(1-i))return 8;
  bool far=(f.get(i)==strip.get(i)+axis*strip.width);
  if(!far&&f.get(i)!=strip.get(i))return 9;
  int s=strip.level+(far?strip.width:0);
  auto Zed=[&](int z){return Xd(axis)?X(z)*Xd(axis):Y(z)*Yd(axis);};
  if(min(Zed(p),Zed(q))!=s-1||max(Zed(p),Zed(q))!=s)return 10;
  if(band!=act){
   if(L!=H)return 11;
   L.clear();H.clear();act=band;
  }
  (far?H:L).push_back({X(p)-s*Xd(axis),Y(p)-s*Yd(axis),q-p});
 }
 return L==H?0:12;
}
using Dual=array<int,2>;
int proj(int z,Dual v){return X(z)*v[0]+Y(z)*v[1];}
int dot(int z,Dual v){return Xd(z)*v[0]+Yd(z)*v[1];}
int extra(Tag t,int i){return t.id==i?t.width*t.d:0;}
int high(Tag t,int i,Dual v){return dot(t.get(i),v)+max(0,dot(extra(t,i),v));}
int low(Tag t,int i,Dual v){return dot(t.get(i),v)+min(0,dot(extra(t,i),v));}
vector<Dual> normals;
struct Group{
 vector<int> pts;
 vector<int> lim;
};
// Recursively separate groups that cannot be separated all at once.
bool pairTest(vector<int> &a,int i,int j,vector<int> &b,int k,int l,const vector<Dual>&directions){
 for(auto v:directions){
   int d=-100000,e=100000;
   for(int t=i;t<j;t++)d=max(d,proj(a[t],v));
   for(int t=k;t<l;t++){e=min(e,proj(b[t],v));if(e<=d)break;}
   if(d<e)return true;
 }
 if(j-i==1&&l-k==1){

   return false;
 }
 if(j-i>=l-k){
   int m=(i+j)/2;
   return pairTest(a,i,m,b,k,l,directions)&&pairTest(a,m,j,b,k,l,directions);
 }
 int m=(k+l)/2;
 return pairTest(a,i,j,b,k,m,directions)&&pairTest(a,i,j,b,m,l,directions);
}
bool audit(){
 vector<Group> groups(tags.size());
 
 for(int z:active){
   auto k=C[z]-1; auto t=tags[k];
   groups[k].pts.push_back(z);
   assert(t.id!=1&&t.b==0);if(t.id>=0){
    int x=Xd(t.d)?X(z)*Xd(t.d):Y(z)*Yd(t.d);
    if(!(t.level<=x&&x<t.level+t.width))return false;
   }
   for(int a=0;a<2;a++){
    int b=t.get(a);
    for(int v:{b,b+extra(t,a)})if(max(abs(Xd(v)),abs(Yd(v)))>per*4)return false;
   }
 }
 for(auto &g:groups){
   if(g.pts.empty())continue;
   sort(g.pts.begin(),g.pts.end());
   for(auto v:normals){
     int m=-100000;
     for(int z:g.pts)m=max(m,proj(z,v));
     g.lim.push_back(m);
   }
 }
 for(int i=0;i<(int)groups.size();i++)if(!groups[i].pts.empty()){
  Tag a=tags[i];Group& g=groups[i];
  for(int j=i+1;j<(int)groups.size();j++)if(!groups[j].pts.empty()){
    Tag b=tags[j];Group& h=groups[j];
    bool pass=false;vector<Dual> dir;
    for(int k=0;k<(int)normals.size();k++){
     auto v=normals[k];
     if(high(a,0,v)>low(b,0,v)||high(a,1,v)>low(b,1,v))continue;
     if(g.lim[k]+h.lim[k^1]<0){pass=true;break;}
     dir.push_back(v);
    }
    if(!pass&&(dir.empty()||!pairTest(g.pts,0,g.pts.size(),h.pts,0,h.pts.size(),dir))){

     return false;
    }
  }
 }
 return true;
}
// Match the entire contact board. See Network.md for the recurrence.
bool prior(){
 Tag start=tag(q0);
 assert(start.id<0);
 set<int> vel[2];
 for(int i:{0,1})for(int x:{-4*per,0,4*per})for(int y:{-4*per,0,4*per})vel[i].insert(x+W*y);
 vector<Tag> tg;
 for(int z:seed){
  Tag t=tag(z);
  tg.push_back(t);
  for(int i:{0,1}){
   int b=t.get(i);
   vel[i].insert(b);vel[i].insert(b+extra(t,i));
  }
 }
 int na=vel[0].size(),nb=0;

 assert(n0+per*(na+nb)<=730);
 for(int z:seed)assert(R(z)+4*per*(na+nb)<Z-8);
 for(int i=0;i<=na;i++)for(int j=0;j<=nb;j++){
  if(!i&&!j)continue;
  sample(i,j);
  if(q0+start.a*i+start.b*j!=ant.p||ant.h!=h0)return false;
  for(int k=0;k<(int)seed.size();k++){
    auto t=tg[k];int z=seed[k]+t.a*i+t.b*j;
    int n=t.id<0?0:(t.id?j:i);
    for(int h=0;h<=n;h++){
     int v=z+t.d*h*t.width;
     if(!ant.b[v])return false;
     ant.b[v]=0;
    }
  }
  for(int v:ant.points)if(ant.b[v])return false;
 }
 return true;
}
void makeNormals(){
 for(int k=1;k<=4;k++)for(int x=0;x<=k;x++)for(int y=-k;y<=k;y++)
 if((x>0||y>0)&&max(x,abs(y))==k&&gcd(x,abs(y))==1){
   normals.push_back({x,y});normals.push_back({-x,-y});
 }
}


int main(){
 setup(730);makeNormals();
 per=24;r[0]=24;r[1]=0;dc[0]=24;dc[1]=0;
 row=0;m=88;hi=0;method=0;offset=-24;
 puts("x step first_read stop dx dy");
 int count=0,finite=0;
 for(int x:{1356,1372,1404,1420}){
   int key,num;assert(scanf("%d%d",&key,&num)==2&&key==x&&num>0&&num<=64);
   graph.resize(num);
   for(auto &g:graph)for(auto v:{&g.first,&g.second}){
     for(int &q:*v)assert(scanf("%d",&q)==1&&abs(q)<=96);
     assert((*v)[2]==0&&(*v)[3]==0);
   }
   for(int y=x;y>640;y-=96){
     lo=n0=y/4-4;c0=n0+2;
     assert(travel()&&q0==I(y,0));
     if(x==y){init();assert(pump()==0);assert(audit());assert(prior());count++;}
     else finite++;
     int first=6076+256*n0*n0+2584*n0+32*c0+m;
     printf("%d %d %d %d %d %d\n",y,x==y?96:0,first,stop,Xd(drift),Yd(drift));
     fflush(stdout);
   }
 }
 assert(count==4);
 printf("PASS %d rays %d finite\n",count,finite);
}
