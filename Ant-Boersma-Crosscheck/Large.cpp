// Second implementation. No lanes or tile cache. Roll back every individual flip.
// Input is a subset of white sites. Output is a stream of independently found witnesses.
#include <cstdio>
#include <algorithm>
#include <cstdlib>
#include <vector>
using namespace std;
constexpr int N=6144,C=N/2;
unsigned char g[N*N], wanted[N*N];
int delta[]={1,N,-1,-N}; // E N W S
int at(int x,int y){return C*N+C+x+N*y;}
int X(int p){return p%N-C;}
int Y(int p){return p/N-C;}
int radius(int p){return max(abs(X(p)),abs(Y(p)));}
void require(bool b){if(!b)abort();}
void moveOne(int &p,int &h){
 h=(h+(g[p]?1:3))%4; g[p]^=1; p+=delta[h];
}
void attempt(int q,int h,int t,int bound){
 require(!g[q]);
 g[q]=1;
 int p=q;
 static vector<int> undo;
 undo.clear();
 for(int i=0;i<31000000;i+=1024){
  int a=0,d0=0;
  for(int j=0;j<1024;j++){
   if(j==920){a=p;d0=h;}
   if(j%128==0){bound=max(bound,radius(p)+64);require(bound<C-4);}
   undo.push_back(p);
   moveOne(p,h);
  }
  if(h!=d0||abs(X(p)-X(a))!=2||abs(Y(p)-Y(a))!=2)continue;
  int drift=p-a;bool good=true;
  // Turn the duplicate reads in the final block into parity bits.
  for(int j=i+920;j<i+1024;j++)g[undo[j]]^=2;
  for(int j=i+920;j<i+1024&&good;j++){
   for(int z=undo[j];radius(z)<=bound;z+=drift){
    int pre=(g[z]&1)^(g[z]>>1);
    if(pre!=(g[z+drift]&1)){good=false;break;}
   }
  }
  for(int j=i+920;j<i+1024;j++)g[undo[j]]^=2;
  if(!good)continue;
  printf("%d,%d,%d,%d,%d,%d\n",X(q),Y(q),t,i+1024,X(p)-X(a),Y(p)-Y(a));
  for(int u:undo)g[u]^=1;
  g[q]^=1;return;
 }
 abort();
}
int main(){
 int s[][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
 for(auto &z:s)g[at(z[0],z[1])]=1;
 int x,y,n=0;
 while(scanf("%d%d",&x,&y)==2){
  require(abs(x)<C-3&&abs(y)<C-3&&wanted[at(x,y)]==0);
  wanted[at(x,y)]=1;n++;
 }
 require(feof(stdin)&&n);
 int p=at(0,0),h=1,b=9;
 puts("x,y,first_read,elapsed_end,dx,dy");
 for(int t=0;n;t++){
  b=max(b,radius(p));require(t<95000000&&b<C-4);
  if(wanted[p]){attempt(p,h,t,b);wanted[p]=0;--n;}
  moveOne(p,h);
 }
}
