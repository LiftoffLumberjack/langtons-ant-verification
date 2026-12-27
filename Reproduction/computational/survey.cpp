// SPDX-License-Identifier: MIT
// Exhaustive central-square survey, independent of the turn grammar.
// For each extra mark on an originally WHITE square, certify drift by
// translating a trace after the prehistory is provably out of its way.
// Compile as C++17. Time limit is in steps after first reading the mark.
#include <vector>
#include <array>
#include <cmath>
#include <iostream>
#include <algorithm>
#include <stdexcept>
#include <cstdlib>
#include <string>
using namespace std;
constexpr int B=1200,S=2*B+1;
using bit=unsigned char;
int id(int x,int y){
    if(abs(x)>B || abs(y)>B)throw runtime_error("extend board");
    return (y+B)*S+x+B;
}
struct State{
    int x=0,y=0,u=0,v=1;
    void step(bool black){
        int a=black?-v:v;
        v=black?u:-u;
        u=a; x+=u;y+=v;
    }
};
struct Record{
    int x,y;
    bool bit;
    array<int,4> before;
};
vector<bit> initial(S*S),board(S*S),extra(S*S),seen(S*S);
vector<int> edits;
vector<bit> bits;
int onset;
array<int,4> inc(array<int,4> z,int x,int y){
    z[0]=max(z[0],x); z[1]=max(z[1],-x);
    z[2]=max(z[2],y); z[3]=max(z[3],-y);
    return z;
}
const char* name[]={"?","NE","SE","SW","NW"};
int experiment(State p,array<int,4> bounds,int cap,int &length){
    Record ring[1024];
    edits.clear();bits.clear();onset=-1;
    auto flip=[](int a){extra[a]^=1;edits.push_back(a);};
    flip(id(p.x,p.y));
    bounds=inc(bounds,p.x,p.y);
    for(int i=0;i<cap;i++){
        int a=id(p.x,p.y);
        bool col=board[a]^extra[a];flip(a);
        bits.push_back(col);
        ring[i%1024]={p.x,p.y,col,bounds};
        bounds=inc(bounds,p.x,p.y);
        p.step(col);
        if(i<831 || i%104!=103)continue;
        auto at=[&](int j)->const Record&{return ring[(i+1-832+j)%1024];};
        int dx=p.x-at(728).x,dy=p.y-at(728).y;
        if(abs(dx)!=2 || abs(dy)!=2 || at(0).x+dx!=at(104).x ||
              at(0).y+dy!=at(104).y || at(0).bit!=at(104).bit)continue;
        int low=1000000,high=-1000000,j=0,sign=dx/2;
        for(;j<728;j++){
            auto &b=at(j);auto &c=at(j+104);
            if(b.x+dx!=c.x || b.y+dy!=c.y || b.bit!=c.bit)break;
            if(j<104){low=min(low,sign*b.x);high=max(high,sign*b.x);}
        }
        // The last full block has already cleared every initially
        // marked and previously visited column, and the first copy.
        // All later reads see just the same translated predecessors.
        if(j==728 && low+14>max(high,at(0).before[dx<0])){
            for(int a:edits)extra[a]^=1;
            onset=i+1-832;
            while(onset>0 && bits[onset-1]==bits[onset-1+104])--onset;
            length=i+1;
            return dx==2?(dy==2?1:2):(dy==-2?3:4);
        }
    }
    for(int a:edits)extra[a]^=1;
    length=cap;return 0;
}
int main(int argc,char**argv){
    int R=argc>1?stoi(argv[1]):50, cap=argc>2?stoi(argv[2]):500000;
    if(R<8 || R>500 || cap<832 || cap>10000000)throw runtime_error("range");
    const char* rows[]={"..#....",".......","..#....","...#...","....##.",
                        "...#.##","#..##..","..##...",".......","..#....",".......",".#....."};
    array<int,4> ext{};
    for(int j=0;j<12;j++)for(int i=0;i<7;i++)if(rows[j][i]=='#'){
        board[id(i-1,3-j)]=initial[id(i-1,3-j)]=1;
        ext=inc(ext,i-1,3-j);
    }
    State p; int rem=(2*R+1)*(2*R+1)-15;
    int bins[5]={},largest=0;
    cerr<<"Testing "<<rem<<" possible added marks.\n";
    cout<<"x,y,first_read,exit,steps_tested_after_contact,periodic_offset\n";
    for(int t=0;rem>0;t++){
        if(t>32*(R+30)*(R+30))throw runtime_error("incomplete baseline");
        int a=id(p.x,p.y);
        if(abs(p.x)<=R && abs(p.y)<=R && !seen[a] && !initial[a]){
            int n,d=experiment(p,ext,cap,n);
            bins[d]++; rem--;
            if(d)largest=max(largest,n);
            cout<<p.x<<","<<p.y<<","<<t<<","<<name[d]<<","<<n<<","<<onset<<"\n";
        }
        ext=inc(ext,p.x,p.y);seen[a]=1;
        board[a]^=1; p.step(!board[a]);
    }
    for(int i=0;i<5;i++)cerr<<name[i]<<" "<<bins[i]<<"\n";
    cerr<<"Maximum steps to certificate among confirmed cases "<<largest<<"\n";
}
