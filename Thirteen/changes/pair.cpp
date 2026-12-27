// SPDX-License-Identifier: MIT
// Delete two marks from the covering board, then add one anywhere.
// See Changes.md for the induction and credit.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using P=pair<int,int>;
P seed[]={{2,9},{-4,8},{-2,8},{-3,1},{4,1},{-5,-1},{-4,-2},{-3,-2},{-9,-6},{-6,-6},{-8,-7},{-6,-7},{-7,-8}};
constexpr int S=2048, R=104, C=8, Stop=400000;
// Leave a margin for translated points, including k + step in return_test.
int id(int x,int y) {
 if(abs(x)>=S/2-4 || abs(y)>=S/2-4)throw runtime_error("grid overflow");
 return (x+S/2)+(y+S/2)*S;
}
vector<unsigned char> A(S*S),seen(S*S);
struct Pos{
 int x=0,y=0,h=0;
 void step(bool c){
  h=(h+(c?3:1))&3;
  x+=(h==1)-(h==3);y+=(h==0)-(h==2);
 }
};
// Four projections (+x+y, +x-y, -x+y, -x-y).
struct Bounds{
 int mx[4]={-10000000,-10000000,-10000000,-10000000};
 void add(int x,int y) {
   mx[0]=max(mx[0],x+y);mx[1]=max(mx[1],x-y);
   mx[2]=max(mx[2],-x+y);mx[3]=max(mx[3],-x-y);
 }
};
constexpr int u(int d){return 1-(d&2);}
constexpr int v(int d){return 1-2*(d&1);}
int project(int x,int y,int d){return u(d)*x+v(d)*y;}
struct Block{
  Pos start;
  Bounds before;
  Bounds trace;
  array<unsigned char,R> bits;
};
vector<int> edits;
struct Cert{
 int end=0,d=-1,limit=0;
};
Cert test(Pos p,Bounds bounds,bool add) {
 // The argument bounds covers all earlier marks and reads.
 Block ring[C];
 edits.clear();
 if(add){bounds.add(p.x,p.y);A[id(p.x,p.y)]^=1;}
 Cert r;
 for(int i=0;i<Stop/R;i++){
   Block& b=ring[i%C];
   b.start=p;b.before=bounds;b.trace=Bounds{};
   for(int j=0;j<R;j++){
     int k=id(p.x,p.y);
     int c=A[k];A[k]^=1;
     edits.push_back(k);
     b.bits[j]=c;
     b.trace.add(p.x,p.y);
     p.step(c);
   }
   for(int d=0;d<4;d++)bounds.mx[d]=max(bounds.mx[d],b.trace.mx[d]);
   if(i<C-1 || p.h!=b.start.h)continue;
   int dx=p.x-b.start.x,dy=p.y-b.start.y;
   if(abs(dx)!=2||abs(dy)!=2)continue;
   const int d=2*(dx<0)+(dy<0);
   Block& f=ring[(i+1)%C];
   // Above limit, the state before the last block repeats under translation.
   int limit=max(f.before.mx[d],f.trace.mx[d]);
   if(-b.trace.mx[d^3]<=limit)continue;
   bool ok=true;
   for(int j=1;j<C;j++){
     const auto& a=ring[(i-j)%C];
     if(a.start.x+j*dx!=b.start.x||a.start.y+j*dy!=b.start.y||
        a.start.h!=b.start.h||a.bits!=b.bits){ok=false;break;}
   }
   if(!ok)continue;
   r={(i+1)*R,d,limit};break;
 }
 for(int k:edits)A[k]^=1;
 if(add)A[edits[0]]^=1;
 return r;
}

// Given the base direction d and a cell index, compute its projection.
int height(int k,int d){return project(k%S-S/2,k/S-S/2,d);}

// If a changed walk travels back, neighboring changes can still be linked
// by inserting one extra reverse block before resuming a common trajectory.
// edits[] is the changed trace. A[] still holds the unmodified base state.
vector<unsigned char> diff(S*S);
int return_test(Pos p,int d,int limit){
 int step=2*u(d)+S*2*v(d);
 int n=int(edits.size());
 vector<int> cells;
 auto put=[&](int k){cells.push_back(k);diff[k]^=1;};
 int k0=id(p.x,p.y);
 put(k0);put(k0+step);
 int k=k0;
 for(int j=0;j<R;j++){
    put(k);bool bit=A[k];A[k]^=1;p.step(bit);k=id(p.x,p.y);
 }
 for(int j=2;j<2+R;j++)A[cells[j]]^=1;
 if(k!=k0+step)throw runtime_error("base offset");
 int cut=-1;
 // At the start of iteration j, diff encodes the symmetric difference
 // after max(0,j-R) moves here, versus j moves in the shifted case.
 for(int j=0;j<n && height(edits[j],d)>limit;j++){
   int t=j-R;
   if(t>0 && t%R==0 && edits[t]==edits[j]+step && edits[t-1]==edits[j-1]+step){
     // Positions and incoming headings match. Check strict separation.
     int lo=9999999, hi=-9999999;
     for(int q:cells)if(diff[q])lo=min(lo,height(q,d));
     for(int i=t;i<n;i++)hi=max(hi,height(edits[i],d));
     if(hi<lo){cut=t;break;}
   }
   put(edits[j]+step);
   if(t>=0)put(edits[t]);
 }
 for(int q:cells)diff[q]=0;
 return cut;
}

int main(){
 int turns=0,finite=0,forward=0,backward=0,last=0,maxreach=0;
 cout<<"removedA,removedB,baseEnd,baseDirection,limit,baseFirstRead,x,y,changedEnd,changedDirection,kind,cut\n";
 for(int a=0;a<13;a++)for(int b=0;b<a;b++){
   fill(A.begin(),A.end(),0);
   fill(seen.begin(),seen.end(),0);
   Bounds bd;
   for(int i=0;i<13;i++)if(i!=a&&i!=b){
     auto [x,y]=seed[i];bd.add(x,y);A[id(x,y)]=1;seen[id(x,y)]=1;
   }
   Pos p{};
   auto base=test(p,bd,false);
   if(!base.end)throw runtime_error("missing base certificate");
   bool fresh[R]={},covered[R]={};
   // Fresh phases repeat forever from base.end. By period 32 all
   // of them must have a successful family induction.
   for(int i=0;i<base.end+32*R;i++){
     int k=id(p.x,p.y), phase=i%R;
     if(i>=base.end && i<base.end+R)fresh[phase]=!seen[k];
     if(i>=base.end && fresh[phase]!=(!seen[k]))throw runtime_error("fresh phase changed");
     if(!seen[k]&&!covered[phase]){
       auto z=test(p,bd,true);
       if(!z.end)throw runtime_error("missing changed certificate");
       last=max(last,z.end);
       int cut=-1;
       char kind='S';
       if(i>=base.end){
         int low=100000000;
         for(int w:edits)low=min(low,height(w,base.d));
         if(z.d!=(base.d^3)&&low>base.limit){
            kind='F';++forward;
         } else {
            if(z.d!=base.d)cut=return_test(p,base.d,base.limit);
            if(cut>=0){kind='B';++backward;}
         }
         // One family needs a second turn. Its induction is
         // certified separately by turn.py and cross-checked in replay.cpp.
         if(a==11 && b==3 && i==31168){
            if(kind!='S'||p.x!=-84||p.y!=94||z.d!=3||z.end!=62608)
              throw runtime_error("unexpected double turn");
            kind='T';cut=52520;++turns;
         }
         if(kind!='S'){
            covered[phase]=true;
            maxreach=max(maxreach,(i-base.end)/R);
         }
       }
       if(kind=='S')++finite;
       cout<<a<<","<<b<<","<<base.end<<","<<base.d<<","<<base.limit<<","<<i<<","
           <<p.x<<","<<p.y<<","<<z.end<<","<<z.d<<","<<kind<<","<<cut<<"\n";
     }
     seen[k]=1;
     bd.add(p.x,p.y);
     int bit=A[k];A[k]^=1;p.step(bit);
   }
   int rays=0;
   for(int j=0;j<R;j++){
     if(fresh[j]!=covered[j])throw runtime_error("missing infinite family");
     rays+=covered[j];
   }
   if(rays!=22)throw runtime_error("unexpected family count");
 }
 if(turns!=1)throw runtime_error("turn family missing");
 cerr<<"78 pairs, singletons "<<finite<<", forward rays "<<forward
     <<", return rays "<<backward<<", double turn "<<turns<<", latest changed certificate "<<last
     <<", last ray period index "<<maxreach<<". Run turn.py for the double turn.\n";
}
