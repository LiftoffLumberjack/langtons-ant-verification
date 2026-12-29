// Family 124 of Langton's ant. One- and two-parameter certificates.
// Derived from Half124.cpp in Payden Miller's langtons-ant-verification,
// commit 0e9b19f183463631fa918e6558894a25510a0cf6. MIT, see LICENSE.
// A positive w[i] enables the corresponding enlargement by four.
// The representative, its board and its path are obtained by exact replay.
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
const int Z=2048,W=2*Z,O=Z*(W+1),D[]={W,1,-W,-1},T=3000000;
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
  if(n>=171&&(n&1))lap[n]=ant.get();
  else if(n%20==0)ant.get();
  ant.run(2840+512*n);
 }
 ant.clear();
}
int n0,c0,r[2],dc[2],row,m,w[2],B;
void sample(int i,int j){
 int n=n0+r[0]*i+r[1]*j,c=c0+dc[0]*i+dc[1]*j;
 assert(lap.count(n)&&0<=c&&c<=a[row]+u[row]*n);
 ant.clear();ant.p=I(14+4*n,-14-4*n);ant.h=0;
 for(int z:lap[n])ant.flip(z);
 for(int h=0;h<row;h++)ant.run(32*(a[h]+n*u[h])+l[h]);
 ant.run(32*c+m);ant.flip(ant.p);
}
struct Tag{
 int base[2],axis,id,level;
 bool operator==(Tag y)const{return base[0]==y.base[0]&&base[1]==y.base[1]&&axis==y.axis&&id==y.id&&level==y.level;}
};

int lo,hi;
int offsetX(){return hi<=45?218:250;}
Tag tag(int p){
 int x=X(p),y=Y(p),sx=sign(x),sy=sign(y);x=abs(x);y=abs(y);
 int ex=sx,ey=sy*W;
 Tag t={{0,0},0,-1,0};
 bool diag=abs(x-y)<=B,cross=abs(y-x-4*hi)<=B;
 int kx[4]={lo,2*lo+hi,2*lo+3*hi,4*n0-offsetX()};
 int ky[4]={hi,3*hi,4*hi+lo,4*hi+3*lo};
 int ix[4]={0,1,1,0},iy[4]={1,1,0,0};
 int v=x+y-4*n0,u=x+y-4*hi;
 bool anti=sx<0?(v>=-(x>115?202:B)&&v<=(x>2*n0?205:B)):(u>=-B&&u<=138);
 if(sx<0&&x>4*n0-100)ky[0]=240;

 bool outer=sy<0&&y>4*hi+3*lo&&y>x+B;
 if(sx>=0){
    if(outer){
      int tx[4]={lo,3*lo,4*lo+hi,4*lo+3*hi};
      for(int k=0;k<4;k++){kx[k]=tx[k];ix[k]=(k>=2);}
    }else for(int k=0;k<4;k++)kx[k]=ky[k],ix[k]=iy[k];
 }
 auto add=[&](int k,int u,int z,int e,int level,int start){
  if(!w[u])return; // A fixed parameter contributes no cuts or translations.
  t.base[u]+=start+(z>=k+(abs(e)==2?2:1)*w[u]?e:0);
  if(k<=z&&z<k+(abs(e)==2?2:1)*w[u]&&e){
    if(t.id>=0){t.id=2;return;}
    t.id=u;t.axis=e;t.level=level;
  }
 };
 // Primary coordinate controls both displacements on tied sites.
 for(int k=0;k<4;k++){
   if(sx<0){
     int i=ix[k];
     if(diag)add(kx[k],i,x,ex+ey,2*kx[k],0);
     else if(anti)add(kx[k],i,x,ex-ey,2*kx[k],ey);
     else if(cross&&sy<0&&x<2*lo+hi){
       if(!i)add(kx[k],i,x,ex+ey,2*kx[k],0);
       else add(kx[k],i,x,ex,2*kx[k],ey);
     }else{
       add(kx[k],i,x,ex,2*kx[k],0);
       add(ky[k],iy[k],y,ey,2*ky[k]+1,0);
     }
   }else{
     int i=iy[k];
     if(diag)add(ky[k],i,y,ex+ey,2*ky[k]+1,0);
     else if(anti){
       if(i)add(ky[k],i,y,ey-ex,2*ky[k]+1,ex);
       else add(ky[k],i,y,ey,2*ky[k]+1,0);
     }else if(cross&&sy<0){
       if(!i)add(ky[k],i,y,ey+ex,2*ky[k]+1,0);
       else add(ky[k],i,y,ey,2*ky[k]+1,0);
     }else{
       if(!outer||ix[k])add(kx[k],ix[k],x,ex,2*kx[k],0);
       else if(!k)add(2*lo,0,x,2*ex,4*lo,0);
       add(ky[k],i,y,ey,2*ky[k]+1,0);
     }
   }
 }
 return t;
}
int Xd(int d){return X(O+d);}int Yd(int d){return Y(O+d);}
vector<int> seed;
int q0,h0;
bool prior(){
 // The true and proposed initial states satisfy scalar recurrences
 // of order at most 26 in each parameter.
 auto start=tag(q0); if(start.id!=-1)return false;
 vector<Tag> tg;
 for(int z:seed){assert(R(z)+50*(w[0]+w[1])<Z-8);auto t=tag(z);if(t.id==2)return false;tg.push_back(t);}
 for(int i=0;i<=(w[0]?25:0);i++)for(int j=0;j<=(w[1]?25:0);j++){
  if(!i&&!j)continue;
  sample(i,j);
  assert(ant.p==I(4*(lo+4*i)-1,-4*(n0+4*i+4*j)-24));
  assert(ant.b[ant.p]==1);
  if(q0+start.base[0]*w[0]*i+start.base[1]*w[1]*j!=ant.p||ant.h!=h0)return false;
  for(int k=0;k<(int)seed.size();k++){
    auto t=tg[k];int z=seed[k]+t.base[0]*w[0]*i+t.base[1]*w[1]*j;
    int n=t.id<0?0:(t.id?j:i);
    for(int h=0;h<=n;h++){
      int v=z+(t.id<0?0:t.axis*h*w[t.id]);
      if(!ant.b[v])return false;
      ant.b[v]=0;
    }
  }
  for(int v:ant.points)if(ant.b[v])return false;
 }
 return true;
}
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
int pump(){
 int t=stop;
 Tag first=tag(q0),last=tag(path[t]);
 assert(B>=max(w[0],w[1]));
 if(first.id!=-1||last.id!=-1)return 1;
 auto U=[](int z){return X(z)*Xd(side)+Y(z)*Yd(side);};
 for(int i=0;i<2;i++)if(w[i]&&U(O+last.base[i])!=2)return 2;
 int low=Z;for(int k=t-104;k<t;k++)low=min(low,U(path[k]));
 assert(U(q0)<low);
 for(int z:seed)if(U(z)>=low||tag(z).id==2)return 3;
 Tag prev=first,active={{0,0},0,-1,0};
 vector<Edge> L,H;
 for(int k=1;k<=t;k++){
  int p=path[k-1],q=path[k];Tag a=prev,b=tag(q);prev=b;
  if(b.id==2)return 4;
  if(U(q)>=low&&!(b==last))return 5;
  if(k>=t-104&&!(b==last))return 6;
  if(a==b)continue;
  if((a.id<0)==(b.id<0))return 7;
  Tag band=a.id>=0?a:b,f=a.id<0?a:b;
  int i=band.id,axis=band.axis;
  if(f.base[1-i]!=band.base[1-i])return 8;
  bool far=(f.base[i]==band.base[i]+axis);
  if(!far&&f.base[i]!=band.base[i])return 9;
  int s=band.level/2+(far?(abs(axis)==2?2:1)*w[i]:0);
  auto Zed=[&](int z){return band.level%2?Y(z)*Yd(axis):X(z)*sign(Xd(axis));};
  if(min(Zed(p),Zed(q))!=s-1||max(Zed(p),Zed(q))!=s)return 10;
  if(!(band==active)){
   if(L!=H)return 11;
   L.clear();H.clear();active=band;
  }
  (far?H:L).push_back({X(p)-s*sign(Xd(axis)),Y(p)-s*Yd(axis),q-p});
 }
 return L==H?0:12;
}


// Injective embedding of the footprint in the thicker board.
bool separate(bool flip){
 auto Ldir=[&](int d){return flip?Yd(d):Xd(d);};
 auto Hdir=[&](int d){return flip?Xd(d):Yd(d);};
 vector<pair<int,int>> pts;
 auto add=[&](int z){if(flip==(X(z)>=0))pts.emplace_back(Ldir(z-O),Hdir(z-O));};
 for(int p:seed)add(p);
 for(int t=0;t<=stop;t++)add(path[t]);
 sort(pts.begin(),pts.end());pts.erase(unique(pts.begin(),pts.end()),pts.end());
 // Primary cuts must be disjoint and must implement the claimed stretch,
 // independent of any secondary ties chosen by tag().
 vector<pair<int,int>> cuts;
 auto cut=[&](int k,int i){
   if(w[i]){
     assert(k>0 && (cuts.empty()||cuts.back().first+8<=k));
     cuts.emplace_back(k,i);
   }
 };
 if(!flip){cut(lo,0);cut(2*lo+hi,1);cut(2*lo+3*hi,1);cut(4*n0-offsetX(),0);}
 else {cut(hi,1);cut(3*hi,1);cut(4*hi+lo,0);cut(4*hi+3*lo,0);}
 int prev=Z+5;Tag last{};
 for(auto [x,y]:pts){
  Tag g=tag(flip?I(y,x):I(x,y));
  if(g.id==2)return false;
  int passed[2]={},inside=-1;
  for(auto [k,i]:cuts){
    if(abs(x)>=k+8)passed[i]++;
    else if(abs(x)>=k)inside=i;
  }
  for(int i=0;i<2;i++)assert(Ldir(g.base[i])==sign(x)*passed[i]);
  if(inside>=0)assert(g.id==inside && Ldir(g.axis)==sign(x));
  else assert(g.id==-1 || Ldir(g.axis)==0);
  if(g.id>=0)assert(w[g.id]==8);
  if(g.id>=0){
   int k=g.level/2;
   int z=(g.level%2)?(flip?x:y):(flip?y:x);
   int d=(g.level%2)?Yd(g.axis):Xd(g.axis);
   assert(abs(d)==(abs(g.axis)==2?2:1));
   assert(k<=z*sign(d)&&z*sign(d)<k+abs(d)*8);
   if(!Ldir(g.axis))assert((g.level%2)==!flip);
  }
  for(int i=0;i<2;i++)for(int h=0;h<=1;h++){
    int v=g.base[i]+(g.id==i?h*g.axis:0);
    assert(abs(Xd(v))<=2 && abs(Yd(v))<=2);
    assert(flip?Xd(v)>=0:Xd(v)<=0);
  }
  if(x==prev&&!(g==last)){
   for(int k=0;k<2;k++)for(int edge=0;edge<=1;edge++){
     auto score=[&](Tag a,bool high){
       int q=Hdir(a.base[k]);
       if(a.id==k){
         if(Ldir(a.axis))q+=edge*Hdir(a.axis);
         else if((Hdir(a.axis)>0)==high)q+=Hdir(a.axis);
       }
       return q;
     };
     if(score(last,true)>score(g,false))return false;
   }
  }
  prev=x;last=g;
 }
 return true;
}
// Earliest time, measured from contact, of a perpetually translated pose trace.
void onset(){
 assert(drift==I(-2,-2)-O && side==-1);
 int t=stop-104;
 while(t>0&&path[t-1]+drift==path[t+103]&&hs[t-1]==hs[t+103])--t;
 assert(t>0&&t==4622*lo+5586*hi+436587);
 assert(path[t]==I(-4*n0-39,123) && hs[t]==0);
 auto last=tag(path[stop]);
 assert(last.id==-1 && last.base[0]==-w[0]/4 && last.base[1]==-w[1]/4);
 for(int j=t-1;j<=stop;j++)assert(tag(path[j])==last);
 int extra[2]={};
 for(int j=0;j<t;j++)if(auto g=tag(path[j]);g.id>=0)extra[g.id]++;
 assert(extra[0]==w[0]/2*4622&&extra[1]==w[1]/2*5586);
 printf("%d %d %d %d %d %d %d %d %d %d %d %d\n",lo,hi,t,extra[0],extra[1],
        X(path[t]),Y(path[t]),hs[t],stop,B,offsetX(),(w[0]?26:1)*(w[1]?26:1));
 fflush(stdout);
}

int certified=0,boards=0;
void check(int L,int H,bool growL,bool growH){
 lo=L; hi=H; n0=L+H; c0=L;
 assert(L>=44 && L%4==0 && H>=37 && H%2==1 && (growL||growH));
 B=(hi<=45 || hi%4==3)?55:60;
 w[0]=growL?8:0; w[1]=growH?8:0;
 assert(travel());
 assert(q0==I(4*lo-1,-4*n0-24));
 assert(pump()==0);
 assert(separate(false)&&separate(true));
 assert(prior());
 onset();
 ++certified;
 boards+=(growL?26:1)*(growH?26:1);
}
int main(){
 setup(473);
 row=11;m=10;
 r[0]=r[1]=4;dc[0]=4;dc[1]=0;
 puts("L H delay addedL addedH x y heading stop tie offsetX boards");
 for(int h:{127,129})check(144,h,true,true);
 for(int l=44;l<144;l+=4)for(int h:{127,129})check(l,h,false,true);
 for(int h=37;h<127;h+=2)check(144,h,true,false);
 assert(certified==97 && boards==3822);
 puts("PASS 97 certificates, 3822 contact boards including bases");
}
