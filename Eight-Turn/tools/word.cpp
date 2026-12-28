// SPDX-License-Identifier: MIT
// Symbolic check of all occurrences of RLRLRRLL outside a finite box.
// Read the same integer tables used in the Lean proof.
#define ANT_WORD_AUDIT
#include "audit.cpp"

bool marker(Lin x,Lin y,Lin z,Event e){
 const int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
 const bool left[]={false,true,false,true,false,false,true,true};
 for(int i=0;i<8;i++){
   if(e.b!=left[i])return false;
   if(i==7)return true;
   x=shift(x,dx[e.out]); y=shift(y,dy[e.out]);
   Poly want=e.t;want[0]++;
   int heading=e.out,found=0;
   for(const auto &v:visits(x,y,z))if(v.d==heading&&v.t==want){e=v;found++;}
   assert(found==1);
 }
 abort();
}

// Newton coefficients for 256*k^2 + b*k + c + f*z.
Poly predicted(Lin k,Lin z,I b,I c,I f){
 Poly p{};
 I a=k[0];p[0]=256*a*a+b*a+c+f*z[0];
 for(int i=1;i<=3;i++){
   I u=k[i];p[i]=512*a*u+256*u*u+b*u+f*z[i];p[3+i]=512*u*u;
 }
 p[7]=512LL*k[1]*k[2];p[8]=512LL*k[1]*k[3];p[9]=512LL*k[2]*k[3];
 return p;
}
int locations=0,probes=0,sightings=0;
array<int,6> types{};
void classify(Lin x,Lin y,Lin z){
 ++locations;
 Lin X=coarse(x),Y=coarse(y),r=shift(plusL(x,mul(z,-4)),-offset);
 assert(ge(x,0)||le(x,-1));assert(ge(y,0)||le(y,-1));
 const bool odd=offset==-2;
 int n=0;Poly expected{};
 auto rule=[&](int code,Lin k,I b,I c,I f){
   assert(n==0);
   ++n;types[code]++;
   expected=predicted(k,z,b,c,f);
 };
 if(ge(y,0)){
   if(eq(x,-1)&&residue(y)==1)rule(0,Y,728,odd?-626:-682,-48);
   if(eq(x,7)&&residue(y)==3)rule(1,Y,984,odd?-354:-346,-48);
   if(residue(y)==1-offset){
     if(eq(r,-19))rule(2,Y,odd?984:728,odd?-122:-558,-80);
     if(eq(r,-25))rule(3,Y,odd?984:728,odd?-78:-514,-80);
   }
 }
 if(le(y,-1)&&eq(x,-10)&&residue(y)==2)rule(4,shift(mul(Y,-1),-2),856,odd?-492:-548,-48);
 if(ge(x,0)&&eq(y,-4)&&residue(x)==1)rule(5,X,920,odd?-331:-387,-48);
 auto v=visits(x,y,z);
 assert(!v.empty()&&v.size()<=12);
 for(const auto &e:v){
   ++probes;
   if(marker(x,y,z,e)){
     assert(n==1&&e.t==expected);
     n--;sightings++;
   }
 }
 assert(n==0);
}

int main(int argc,char **argv){
 assert(argc==2);string mode=argv[1];assert(mode=="Even"||mode=="Odd");
 offset=mode=="Even"?0:-2;read();
 for(int a=0;a<=14;a++)for(int b=0;b<=14;b++)for(int c=0;c<=14;c++){
  Lin l=gap(a,1),m=plusL(l,gap(b,2)),n=plusL(m,gap(c,3));
  Lin legs[]={l,m,n};int perm[]={0,1,2};
  do{
   Lin z=legs[perm[2]];
   if(z[0]<10){assert(constant(z));continue;}
   // Only the omitted interior could vary with z. For fixed z, it is finite.
   // n is the largest of |X|, |Y|, z. Any true n-z >= 28
   // retains at least 14 after each of the at most two gaps is capped.
   if(!ge(plusL(n,mul(z,-1)),14))continue;
   for(int sx:{-4,4})for(int sy:{-4,4})for(int i=0;i<4;i++)for(int j=0;j<4;j++)
    classify(shift(mul(legs[perm[0]],sx),i),shift(mul(legs[perm[1]],sy),j),z);
  }while(next_permutation(perm,perm+3));
 }
 assert(*min_element(types.begin(),types.end())>0);
 cout<<mode<<": "<<locations<<" symbolic sites, "<<probes<<" visit entries, "<<sightings<<" word starts. A B C D S E:";
 for(int n:types)cout<<" "<<n;
 cout<<". All symbolic checks passed.\n";
}
