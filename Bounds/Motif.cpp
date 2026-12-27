// Recombine catalogue starts at arbitrary points of their first-read order.
#include <vector>
#include <set>
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
const int W=2048,O=(W+1)*1024,T=400000,D[]={W,1,-W,-1};
int X(int p){return p%W-1024;}
int Y(int p){return p/W-1024;}
int R(int p){return max(abs(X(p)),abs(Y(p)));}
using Board=vector<int>;
unsigned char black[W*W];
int path[T+1];
void ensure(bool b){if(!b)abort();}
long long steps=0;
int longest=0;
// Require translated equality of all sites ahead of the lowest forward
// coordinate in the last block. A and B are exactly the black sites
// in the two compared half-planes, since all other sites are untouched.
bool certify(int t,int dx,int dy,const Board& seed){
 int delta=dx+W*dy;
 auto u=[&](int p){return (dx*X(p)+dy*Y(p))/2;};
 int low=9999;
 for(int j=t-104;j<t;j++)low=min(low,u(path[j]));
 for(int j=t-104;j<t;j++)black[path[j]]^=2;
 set<int>A,B;
 auto add=[&](int p){
  if(u(p)>=low&&((black[p]^(black[p]>>1))&1))A.insert(p+delta);
  if(u(p)>=low+4&&(black[p]&1))B.insert(p);
 };
 for(auto p:seed)add(p);
 for(int j=0;j<t;j++)add(path[j]);
 for(int j=t-104;j<t;j++)black[path[j]]^=2;
 return A==B;
}
int trace(const Board& seed){
 for(int p:seed){ensure(R(p)<100);black[p]=1;}
 int p=O,h=0;path[0]=O;
 for(int t=0;t+104<=T;t+=104){
  int old=h;
  for(int j=t;j<t+104;j++){
   ensure(R(p)<1018);h=(h+1+2*black[p])&3;
   black[p]^=1;p+=D[h];path[j+1]=p;
  }
  int dx=X(p)-X(path[t]),dy=Y(p)-Y(path[t]);
  if(t<312||h!=old||abs(dx)!=2||abs(dy)!=2||p-path[t-312]!=4*(dx+W*dy))continue;
  if(certify(t+104,dx,dy,seed))return t+104;
 }
 return 0;
}
int main(){
 vector<Board> sources;set<Board> tested;
 int n;
 while(scanf("%d",&n)==1){
  Board a;
  for(int i=0;i<n;i++){
   int x,y;ensure(scanf("%d%d",&x,&y)==2&&abs(x)+abs(y)<=32);
   a.push_back(O+x+y*W);
  }
  sources.push_back(a);sort(a.begin(),a.end());tested.insert(a);
 }
 ensure(sources.size()==18);
 int total[13]={},surv[13]={};
 for(auto &a:sources){
  for(int k=5;k<int(a.size())&&k<=10;k++)
  for(auto &b:sources)for(int l=2;k+l<=12;l++){
   if(k+l<9)continue;
   for(int x=-7;x<=7;x++)for(int y=-7;y<=7;y++){
    Board q(a.begin(),a.begin()+k);
    for(int j=1;j<=l;j++)q.push_back(b[b.size()-j]+x+y*W);
    sort(q.begin(),q.end());
    if(adjacent_find(q.begin(),q.end())!=q.end()||!tested.insert(q).second)continue;
    total[k+l]++;
    int t=trace(q);
    if(!t){
     surv[k+l]++;
     printf("open %d",k+l);for(int p:q)printf(" %d %d",X(p),Y(p));printf("\n");fflush(stdout);
     t=T/104*104;
    }else longest=max(longest,t);
    for(int i=0;i<t;i++)black[path[i]]=0;
    for(int p:q)black[p]=0;
    steps+=t;
   }
  }
  fprintf(stderr,"tested %zu\n",tested.size()-sources.size());
 }
 for(int m=9;m<=12;m++)printf("size %d tested %d certified %d open %d\n",m,total[m],total[m]-surv[m],surv[m]);
 printf("longest certificate %d steps %lld\n",longest,steps);
}
