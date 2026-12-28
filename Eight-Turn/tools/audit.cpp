// SPDX-License-Identifier: MIT
// Supplemental arithmetic audit. No Lean code or trajectory generator is called.
// Read the literal data in the phase table, evaluating timestamps by finite differences.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
using I=int64_t;
using Key=array<int,8>;
using Stamp=array<I,7>;
using Tile=array<vector<Stamp>,16>;
map<Key,int> indexOf;
vector<Tile> tiles;
vector<int> nums(string s){
 replace(s.begin(),s.end(),',',' ');
 istringstream in(s); vector<int> l;int q;
 while(in>>q)l.push_back(q);
 return l;
}
int offset;
void read(){
 ifstream f(offset==0?"DataEven.lean":"DataOdd.lean");string line;bool keys=false;
 while(getline(f,line)){
  if(line.find("def keyData ")==0)keys=true;
  if(line.find("  \"")!=0)continue;
  istringstream body(line.substr(3,line.rfind('"')-3));
  string r;
  while(getline(body,r,';')){
   if(keys){
    auto k=nums(r);assert(k.size()==9);Key a;
    copy_n(k.begin(),8,a.begin());assert(indexOf.emplace(a,k[8]).second);
   }else{
    istringstream row(r);Tile t;string s;
    for(auto &l:t){
     assert(getline(row,s,':'));auto v=nums(s);assert(v.size()%7==0);
     for(size_t i=0;i<v.size();i+=7){Stamp a;copy_n(v.begin()+i,7,a.begin());l.push_back(a);}
    }
    tiles.push_back(t);
   }
  }
 }
 cout<<"Read "<<indexOf.size()<<" keys and "<<tiles.size()<<" tiles."<<endl;
}
using Lin=array<int,4>; // value at 0, increments
Lin plusL(Lin a,Lin b){for(int i=0;i<4;i++)a[i]+=b[i];return a;}
Lin mul(Lin a,int k){for(int& i:a)i*=k;return a;}
Lin shift(Lin a,int k){a[0]+=k;return a;}
bool ge(Lin a,int k){return a[0]>=k&&*min_element(a.begin()+1,a.end())>=0;}
bool le(Lin a,int k){return a[0]<=k&&*max_element(a.begin()+1,a.end())<=0;}
bool constant(Lin a){return le(a,a[0])&&ge(a,a[0]);}
int code(Lin a,int k){
 assert(constant(a)||ge(a,k)||le(a,-k));return clamp(a[0],-k,k);
}
int residue(Lin a){return ((a[0]%4)+4)%4;}
Lin coarse(Lin a){a[0]-=residue(a);for(auto& v:a){assert(v%4==0);v/=4;}return a;}
using Poly=array<I,10>;
struct Event{Poly t;int d,out;bool b;};
using List=vector<Event>;
I value(Lin f,int u,int v,int w){return f[0]+u*f[1]+v*f[2]+w*f[3];}
List visits(Lin x,Lin y,Lin z){
 int r=4*residue(x)+residue(y);
 x=coarse(x);y=coarse(y);
 Lin m=mul(z,-1);
 Key k={code(x,6),code(y,6),code(plusL(x,y),6),code(plusL(x,mul(y,-1)),6),
   code(plusL(x,m),13),code(plusL(y,m),13),code(plusL(m,mul(x,-1)),13),code(plusL(m,mul(y,-1)),13)};
 List result;
 for(auto &s:tiles.at(indexOf.at(k))[r]){
  auto t=[&](int i,int j,int l){
   I X=value(x,i,j,l),Y=value(y,i,j,l),Z=value(z,i,j,l);
   return s[0]+s[1]*X+s[2]*Y+s[3]*X*X+s[4]*Y*Y+s[5]*Z;
  };
  // Coefficients in the Newton basis 1,u,v,w,binom(u,2),...,u*v,...
  I a=t(0,0,0),b=t(1,0,0),c=t(0,1,0),d=t(0,0,1);
  Poly p={a,b-a,c-a,d-a,t(2,0,0)-2*b+a,t(0,2,0)-2*c+a,t(0,0,2)-2*d+a,
    t(1,1,0)-b-c+a,t(1,0,1)-b-d+a,t(0,1,1)-c-d+a};
  assert(0<=s[6]&&s[6]<8);int h=s[6]%4;bool black=s[6]>=4;
  result.push_back({p,h,(h+(black?3:1))%4,black});
 }
 return result;
}
bool eq(Lin a,int v){if(constant(a))return a[0]==v;assert(le(a,v-1)||ge(a,v+1));return false;}
bool initial(Lin x,Lin y,Lin z){
 const int base[13][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{-4,8},{2,9},{-2,8}};
 for(auto &p:base)if(eq(x,p[0])&&eq(y,p[1]))return true;
 Lin a=shift(plusL(x,mul(z,-4)),-offset),b=shift(plusL(y,mul(z,-4)),-offset);
 return (eq(a,-26)&&eq(b,28))||(eq(a,-25)&&eq(b,30))||(eq(a,-21)&&eq(b,33));
}
bool near(Lin x,Lin y,Lin z){
 return le(plusL(y,mul(x,-1)),100)||le(plusL(y,x),100)||le(shift(plusL(y,mul(z,-4)),-offset),100);
}
void narrow(Lin x,Lin y,Lin z){assert(near(x,y,z)||(ge(x,-8)&&le(x,8)));}
int cases=0,events=0;
void test(Lin x,Lin y,Lin z){
 auto safe=[](Lin a){return constant(a)||le(a,-34)||ge(a,34);};
 assert(safe(x)&&safe(y)&&safe(shift(plusL(x,mul(z,-4)),-offset))&&safe(shift(plusL(y,mul(z,-4)),-offset)));
 List v=visits(x,y,z);assert(!v.empty()&&v.size()<=12);
 if(eq(x,-2)&&eq(y,2))assert(v.size()==1);
 if(eq(x,-1)&&eq(y,-4))assert(v.size()==12);
 cases++;events+=int(v.size());
 Lin delta=shift(plusL(x,mul(z,-4)),-offset);
 if(!near(x,y,z)){
  if(v.size()==9)assert(ge(x,-3)&&le(delta,-21));
  else { if(residue(y)==3)assert(!eq(x,-3)); if(residue(y)==3+offset)assert(!eq(delta,-21)); }
 }
 if(v.size()==9){narrow(y,x,z);narrow(x,mul(y,-1),z);narrow(y,mul(x,-1),z);}
 int dx[]={0,1,0,-1},dy[]={1,0,-1,0};List adj[4];
 for(int i=0;i<4;i++)adj[i]=visits(shift(x,dx[i]),shift(y,dy[i]),z);
 bool black=initial(x,y,z);Poly lo{};bool origin=eq(x,0)&&eq(y,0);
 if(origin)assert(v.front().t==Poly{});
 for(auto &e:v){
   assert(e.b==black);black=!black;
   for(int i=0;i<10;i++)assert(e.t[i]>=lo[i]);
   lo=e.t;lo[0]++;
   bool prev=origin&&e.t==Poly{}&&e.d==0,next=false;
   Poly t=e.t;t[0]--;
   for(auto &a:adj[(e.d+2)%4])if(a.out==e.d&&a.t==t)prev=true;
   for(auto &a:adj[e.out])if(a.d==e.out&&a.t==lo)next=true;
   assert(prev&&next);
 }
}
Lin gap(int a,int i){Lin l={a,0,0,0};l[i]=(a==14);return l;}
#ifndef ANT_WORD_AUDIT
int main(int argc,char **argv){
 assert(argc==2);string mode=argv[1];assert(mode=="Even"||mode=="Odd");offset=mode=="Even"?0:-2;
 read();
 for(int a=0;a<=14;a++)for(int b=0;b<=14;b++)for(int c=0;c<=14;c++){
  Lin l=gap(a,1),m=plusL(l,gap(b,2)),n=plusL(m,gap(c,3));
  Lin legs[]={l,m,n};int perm[]={0,1,2};
  do{
   Lin z=legs[perm[2]];
   if(z[0]<10){assert(constant(z));continue;}
   for(int sx:{-4,4})for(int sy:{-4,4})for(int i=0;i<4;i++)for(int j=0;j<4;j++)
    test(shift(mul(legs[perm[0]],sx),i),shift(mul(legs[perm[1]],sy),j),z);
  }while(next_permutation(perm,perm+3));
 }
 cout<<cases<<" site cases, "<<events<<" visit entries. All checks passed.\n";
}
#endif
