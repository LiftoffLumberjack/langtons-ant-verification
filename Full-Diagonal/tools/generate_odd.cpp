// SPDX-License-Identifier: MIT
// Propose affine post-contact visit lists for four odd diagonal progressions.
// Run in a scratch directory containing the 13-point file seed. Use C++17.
// Lean verifies the proposed schedules without trusting the generator.
#include <cstdlib>
#include <set>
#ifdef NDEBUG
#error Assertions are required
#endif
#include <string>
#include <cstdio>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <map>
using namespace std;
int s,t,g; int K;
const int anchor[]={0,175,177,-255,-257};
const int start[]={0,69417,55349,259309,82385};
const int grow[]={0,660,500,2712,752};
const int delta[]={0,4,4,-4,-4};
// Certify the half-plane in the direction of escape.
int edge(int a,int b){return K<=2?b:K==3?-b:-a;}
const int R=1500,N=2*R;
bool A[N][N];
struct E{int x,y,d,b;};
struct Run{vector<E> path;
 Run(int r,int h){
  for(int i=0;i<N;i++)fill_n(A[i],N,0);
  FILE*f=fopen("seed","r");
  assert(f);
  int x,y,n=0;
  while(fscanf(f,"%d%d",&x,&y)==2){
   assert(x>=-9&&x<=9&&y>=-9&&y<=9&&!A[x+R][y+R]);
   A[x+R][y+R]=true;
   ++n;
  }
  fclose(f);
  assert(n==13);
  int X=r,Y=54+r;A[X+R][Y+R]=A[X+R+1][Y+R+2]=A[X+R+5][Y+R+5]=true;
  x=y=0;int d=0;
  for(int i=0;i<10000000;i++){
   assert(-R<x&&x<R&&-R<y&&y<R);
   bool &b=A[x+R][y+R];
   // Record the first contact and every step from it through the exit.
   if(!path.empty()|| (x==X&&y==Y)||(x==X+1&&y==Y+2)||(x==X+5&&y==Y+5)){
    if(path.empty()){
     int h0=(r-anchor[K])/delta[K];
     assert(x==X+(K<=2?0:5)&&y==Y+(K<=2?0:5)&&d==(K<=2?0:2));
     const int init[]={0,868722,883670,983344,999236};
     const int lin[]={0,29832,30088,31752,32008};
     assert(i==init[K]+lin[K]*h0+256*h0*h0);
    }
    path.push_back({x,y,d,(int)b});
    if((int)path.size()>t+h*g)break;
   }
   d=(d+1-b*2)&3;b=!b;x+=(d==1)-(d==3);y+=(d==0)-(d==2);
  }
  assert((int)path.size()==t+h*g+1);
 }
};
int C,L,U;
// A label (x,y,p,q,u,v,m) denotes (x+p*h+q*z,y+u*h+v*z).
// For m=0 take z=0. For m=1 take z=0,...,h-1.

using Key=array<int,7>;
struct Label{Key k;int z;};
Label key(int x,int y,int h){
 int a=abs(x),b=abs(y),u=x<0?-s:s,v=y<0?-s:s;
 bool diag=L<=a&&a<=U+s*h&&L<=b&&b<=U+s*h;
 // Diagonal strips move both coordinates in lockstep.
 if(diag)b=a;
 int al=a>=C+s*h?u:0, be=C<=a&&a<C+s*h?u:0,ga=b>=C+s*h?v:0,de=C<=b&&b<C+s*h?v:0;
 int z=be?(a-C)/s:de?(b-C)/s:0;
 assert(diag||!(be&&de));
 return {{x-al*h-be*z,y-ga*h-de*z,al,be,ga,de,!!(be||de)},z};
}
using Obs=array<int,3>;
using Hist=map<pair<Key,int>,vector<Obs>>;

void make(int k,int H,int c,int l,int u,int reps){
 K=k; C=c; L=l; U=u;
 s=k==3 ? 8 : 4; t=start[k]+H*grow[k]+104*reps; g=(s/4)*grow[k];
 string suffix=to_string(k==3&&H%2?5:k);
 Hist hist[4];int ex=0,ey=0,ed=0,dx=0,dy=0;
 for(int h=0;h<4;h++){
   Run a(anchor[k]+(h*(s/4)+H)*delta[k],h);auto end=a.path.back();a.path.pop_back();
   if(h==0){
    ex=end.x;ey=end.y;ed=end.d;
    FILE*f=fopen(("H"+suffix).c_str(),"w");
    assert(f);
    for(int x=-R;x<R;x++)for(int y=-R;y<R;y++)if(A[x+R][y+R]&&edge(x-ex,y-ey)>=-12)
     fprintf(f,"%d,%d\n",x-ex,y-ey);
    fclose(f);
   }else if(h==1)dx=end.x-ex,dy=end.y-ey;
   assert(end.x==ex+h*dx&&end.y==ey+h*dy&&end.d==ed);
   int mx=-99999;
   for(int i=0;i<t+h*g;i++){
    auto e=a.path.at(i);
    auto [k,j]=key(e.x,e.y,h);
    hist[h][{k,j}].push_back({i,e.d,e.b});
    assert(e.x==k[0]+k[2]*h+k[3]*j&&e.y==k[1]+k[4]*h+k[5]*j);
    if(i<t+h*g-reps*104)mx=max(mx,edge(e.x-end.x,e.y-end.y));
   }
   printf("branch=%d j=%d last=(%d,%d,%d) ahead=%d\n",k,h,end.x,end.y,end.d,-mx);fflush(stdout);
   assert(mx < -12);
 }
 printf("fitted %d sites\n",int(hist[1].size()));fflush(stdout);
 FILE*f=fopen(("R"+suffix).c_str(),"w");
 assert(f);
 // Recover affine coefficients by finite differences and check all four samples.
 // Each event gives constant, h coefficient, z coefficient, direction, color.
 set<array<int,3>> ids;
 int cnt[2]={};
 for(auto& [keyz,events]:hist[1]){
  Key k=keyz.first;int m=k[6];assert(!keyz.second);
  assert(ids.insert({k[0],k[1],m}).second);
  auto &a=hist[m].at({k,0}),&b=hist[1+m].at({k,0}),&c=hist[2].at({k,m});
  assert(a.size()==b.size()&&b.size()==c.size());
  cnt[m]+=a.size();
  for(int i=0;i<7;i++)fprintf(f,i?",%d":"%d",k[i]);
  for(int i=0;i<int(a.size());i++){
   int dh=b[i][0]-a[i][0],dz=m*(c[i][0]-b[i][0]),base=a[i][0]-m*dh;
   for(int h=m;h<4;h++)for(int j=0;j<(m?h:1);j++){
    auto& rr=hist[h].at({k,j});auto q=rr.at(i);
    if(!(rr.size()==a.size()&&q[0]==base+h*dh+j*dz&&q[1]==a[i][1]&&q[2]==a[i][2])){
      printf("bad %d,%d h%d j%d\n",k[0],k[1],h,j);fflush(stdout);abort();
    }
   }
   fprintf(f,",%d,%d,%d,%d,%d",base,dh,dz,a[i][1],a[i][2]);
  }
  fprintf(f,"\n");
 }
 assert(cnt[0]==t&&cnt[1]==g);
 fclose(f);
 f=fopen(("S"+suffix).c_str(),"w");
 assert(f);
 fprintf(f,"%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",H,s,C,L,U,t,g,ex,ey,dx,dy,ed);
 fclose(f);
}
int main(){
 // Branch, first shift H, fold C, inner and outer limits, post-onset repeats.
 // Branch 3 uses h=H+2*j. It has one chart per parity.
 // All other branches use h=H+j. The Lean route proofs take j>=3.
 make(1,0,68,20,106,32);
 make(2,0,68,20,106,32);
 make(3,40,208,24,388,32);
 make(4,0,100,23,150,52);
 make(3,41,208,24,388,32);
 return 0;
}
