// SPDX-License-Identifier: MIT
// Replay every CSV row from time zero and verify induction conditions
// by direct board comparison. See Changes.md.
#include <algorithm>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

void require(bool b){if(!b)throw runtime_error("certificate rejected");}
struct Point{
 int x,y;
 Point operator+(Point b)const{return {x+b.x,y+b.y};}
 Point operator-(Point b)const{return {x-b.x,y-b.y};}
 bool operator==(Point b)const{return x==b.x&&y==b.y;}
 int level(Point b)const{return (x*b.x+y*b.y)/2;}
};
Point direction(int i){
 const Point all[]={{2,2},{2,-2},{-2,2},{-2,-2}};
 require(i>=0&&i<4);return all[i];
}
vector<Point> original(){
 const string rows[]={
    "...........#..",
    ".....#.#......",
    "..............",
    "..............",
    "..............",
    "..............",
    "..............",
    "..............",
    "......#......#",
    "..............",
    "....#.........",
    ".....##.......",
    "..............",
    "..............",
    "..............",
    "#..#..........",
    ".#.#..........",
    "..#..........."};
 vector<Point> out;
 for(int i=0;i<18;i++)for(int j=0;j<14;j++)if(rows[i][j]=='#')out.push_back({j-9,9-i});
 require(out.size()==13);return out;
}
const vector<Point> marks=original();
struct State{
 // Low bit = black. Second bit = previously read or initially black.
 vector<unsigned char> board;
 vector<Point> used;
 Point p,v;
 State():board(1024*1024){}
 unsigned char &cell(Point a){
    require(a.x>=-512&&a.x<512&&a.y>=-512&&a.y<512);
    return board[(a.x+512)*1024+a.y+512];
 }
 void seed(int a,int b){
    for(auto q:used)cell(q)=0;
    used.clear();p={0,0};v={0,1};
    for(int i=0;i<13;i++)if(i!=a && i!=b)mark(marks[i]);
 }
 void mark(Point q){require(!cell(q));cell(q)=3;used.push_back(q);}
 void move(){
    unsigned char& c=cell(p);
    if(!c)used.push_back(p);
    v=(c&1)?Point{-v.y,v.x}:Point{v.y,-v.x};
    c=(c^1)|2;
    p=p+v;
 }
 void advance(int n){for(int i=0;i<n;i++)move();}
 void copy(State& s){
    for(auto q:used)cell(q)=0;
    used=s.used;
    for(auto q:used)cell(q)=s.cell(q);
    p=s.p;v=s.v;
 }
};
// Check one final block. Check exact translated state on the half-plane
// of future reads, using the union of both actual supports.
void highway(State& pre,State& post,Point d,int L=1000000){
 require(pre.p+d==post.p && pre.v==post.v);
 Point first=pre.p;
 int low=1000000;
 // Read the block separately, preserving pre for exact comparisons.
 static State q;q.copy(pre);
 for(int i=0;i<104;i++){low=min(low,q.p.level(d));q.move();}
 require(q.p==post.p&&q.v==post.v);
 require(first.level(d)>=low);
 bool checkSeen=L!=1000000;
 if(checkSeen)require(low>L);
 else L=low-1;
 auto check=[&](Point a){
    if(a.level(d)>L)require(((pre.cell(a)^post.cell(a+d))&(checkSeen?3:1))==0);
 };
 for(auto x:pre.used)check(x);
 for(auto x:post.used)check(x-d);
}
struct Row{
 int a,b,end,db,L,i,x,y,n,de,cut;
 char type;
 bool read(){
   string line;if(!getline(cin,line))return false;
   replace(line.begin(),line.end(),',',' ');
   istringstream in(line);
   if(!(in>>a>>b>>end>>db>>L>>i>>x>>y>>n>>de>>type>>cut))throw runtime_error("parse");
   string extra;require(!(in>>extra));
   require(end>=104&&end<400000&&end%104==0&&n>=104&&n<400000&&n%104==0);
   return true;
 }
};
int main(){
 State base,walk,pre,cut0,cut1;
 string header;getline(cin,header);
 Row r{};bool have=r.read();
 int turns=0,rows=0,forward=0,back=0;
 for(int a=1;a<13;a++)for(int b=0;b<a;b++){
   require(have&&a==r.a&&b==r.b);
   int end=r.end,L=r.L;
   Point d=direction(r.db);
   base.seed(a,b);base.advance(end-104);
   pre.copy(base);base.advance(104);
   highway(pre,base,d,L);
   base.seed(a,b);
   set<int> needed,proved;
   for(int i=0;i<end+104*32;i++){
     if(!base.cell(base.p)){
       if(i>=end&&i<end+104)needed.insert(i%104);
       if(!proved.count(i%104)){
         require(have&&a==r.a&&b==r.b&&r.i==i&&r.end==end&&direction(r.db)==d&&r.L==L);
         Point p={r.x,r.y},e=direction(r.de);
         require(p==base.p);
         bool F=r.type=='F',B=r.type=='B';
         bool T=r.type=='T';
         require(F||B||T||r.type=='S');
         if(F||B||T){
           require(i>=end&&needed.count(i%104));
           proved.insert(i%104);
         }
         if(B){
           require(r.cut>0&&r.cut<=r.n-104&&e.level(d)<=0);
           ++back;
         }else if(T){
           require(a==11&&b==3&&r.i==31168&&r.end==28080&&r.db==2&&r.L==46);
           require(r.x==-84&&r.y==94&&r.n==62608&&r.de==3&&r.cut==52520);
           ++turns;
         }else require(r.cut==-1);
         if(F){require(e.level(d)>=0);++forward;}
         walk.seed(a,b);walk.mark(p);walk.advance(i);
         require(walk.p==p&&walk.v==base.v);
         int hi=-1000000;
         for(int j=0;j<r.n;j++){
           if(j==r.n-104)pre.copy(walk);
           if(B&&j==r.cut)cut0.copy(walk);
           if(F||(B&&j<r.cut+104))require(walk.p.level(d)>L);
           if(B&&j>=r.cut)hi=max(hi,walk.p.level(d));
           walk.move();
         }
         highway(pre,walk,e);
         if(B){
           cut1.seed(a,b);cut1.mark(p+d);cut1.advance(i+104+r.cut+104);
           require(cut0.p==cut1.p&&cut0.v==cut1.v);
           auto agree=[&](Point q){
              if(q.level(d)<=hi)require(((cut0.cell(q)^cut1.cell(q))&1)==0);
           };
           for(auto q:cut0.used)agree(q);
           for(auto q:cut1.used)agree(q);
         }
         rows++;have=r.read();
       }
     }
     base.move();
   }
   require(needed.size()==22&&needed==proved);
 }
 require(!have&&turns==1);
 cout<<"Replayed "<<rows<<" rows, "<<forward<<" forward and "<<back<<" return families plus one double turn requiring turn.py\n";
}
