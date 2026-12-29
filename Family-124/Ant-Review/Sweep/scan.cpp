#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <cstdlib>
using namespace std;
constexpr int W=2048,Z=W/2,O=Z*(W+1),D[]={W,1,-W,-1},MAXT=8000000;
int X(int p){return p%W-Z;}int Y(int p){return p/W-Z;}
int R(int p){return max(abs(X(p)),abs(Y(p)));}
int I(int x,int y){return O+x+y*W;}
int base[MAXT],H[MAXT],first[W*W],q[MAXT];
uint8_t B[W*W],seed[W*W];
bool cert(int t,int p,int h,int rad){
 int s=t-104,v=p-q[s];
 if(p-q[t-312]!=3*v||q[s]-q[s-1]!=D[h]||abs(X(p)-X(q[s]))!=2||abs(Y(p)-Y(q[s]))!=2)return false;
 for(int j=0;j<t;j++)rad=max(rad,R(q[j]));
 for(int j=s;j<t;j++)B[q[j]]^=2;
 bool good=true;
 for(int j=s;j<t&&good;j++){
  for(int a=q[j];R(a)<=rad;a+=v){
   if((B[a]^(B[a]>>1)^B[a+v])&1){good=false;break;}
  }
 }
 for(int j=s;j<t;j++)B[q[j]]^=2;
 return good;
}
int A=I(-3,3),F=I(-2,9);
// Standard ant. 0,1,2,3 denote N,E,S,W. One trial per first visit.
// A missed highway check never proves a spiral. Check all exceptions separately.
int main(){
 constexpr int r=128, n=420000, limit=1600000;
 int marks[11][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
 for(auto &a:marks)B[I(a[0],a[1])]=seed[I(a[0],a[1])]=1;
 int count=0,closed=0;
 int p=O,h=0;
 for(int t=0;t<n;t++){
  if(R(p)>=Z-3)abort();base[t]=p;H[t]=h;
  if(!first[p])first[p]=t+1;
  h=(h+1+2*B[p])&3;B[p]^=1;p+=D[h];
 }
 for(int t=0;t<n;t++)B[base[t]]^=1;
 int bound=10;for(int i=0;i<n;i++){
  int m=base[i];bound=max(bound,R(m));
  if(first[m]==i+1&&R(m)<=r&&!seed[m]){
   count++;if(B[m])abort();
   B[m]=1;h=H[i];p=m;int t=0,hit=0,low=R(m),end=0;
   for(;t<limit;t++){
    if(R(p)>=Z-4)abort();
    if(t>=416&&t%128==0&&cert(t,p,h,bound)){end=1;break;}
    if(p==A)hit|=1;if(p==F)hit|=2;
    low=min(low,R(p));
    q[t]=p;
    h=(h+1+2*B[p])&3;
    B[p]^=1;p+=D[h];
   }
   closed+=end;
   printf("%d %d %d %d %d %d %d %d %d\n",X(m),Y(m),i,end,t,hit,low,X(p),Y(p));
   while(t>0)B[q[--t]]^=1;
   B[m]=0;
  }
  B[m]^=1;
 }

 if(first[A]||first[F]||count!=(2*r+1)*(2*r+1)-13)abort();
 fprintf(stderr,"tested %d highway %d to check %d unvisited 2\n",count,closed,count-closed);
}
