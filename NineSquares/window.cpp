// Direct counterexample search over a finite interval. No input files or libraries.
// The only hard-coded input is each nine-mark seed. Axes are x east, y north.
#ifdef NDEBUG
#error assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Marks=vector<pair<int,int>>;
constexpr int W=512,C=(W/2)*(W+1),J=92,T=100000,L=1092;
const int step[4]={W,1,-W,-1};
int code(int x,int y){assert(-255<x&&x<255&&-255<y&&y<255);return C+x+W*y;}
void guard(int p){assert(abs(p%W-W/2)<253&&abs(p/W-W/2)<253);}
struct State{int p=C,h=0;};
using Color=signed char;
Color known[W*W],front[W*W];
vector<int> word;
int move(State& s){
    guard(s.p);
    int b=front[s.p];
    front[s.p]^=1;
    s.h=(s.h+(b?3:1))%4;
    s.p+=step[s.h];
    return b;
}
void load(const Marks& m){
    fill_n(front,W*W,0);
    for(auto [x,y]:m){auto q=code(x,y);assert(!front[q]);front[q]=1;}
}
State make_word(const Marks& m,int start,int end,int& count){
    fill_n(known,W*W,-1);load(m);
    State s,join;word.clear();count=0;
    for(int i=0;i<end;i++){
        if(i==start)join=s;
        int p=s.p,b=move(s);
        if(i>=start){
            word.push_back(b);
            if(known[p]<0){known[p]=b;count+=b;}
        }
    }
    return join;
}
long long states,branches,blocked;
int matched;
bool visit(int p,int h,int marks,int left,int length,int budget){
    guard(p);states++;
    // Sites not yet known may be assumed white if the opening stops here.
    if(marks<=budget){
        fill_n(front,W*W,0);int population=0;
        for(int i=0;i<W*W;i++)if(known[i]==1){front[i]=1;population++;}
        assert(population==marks);
        State test{p,h};
        matched=length-left;
        for(int i=0;i<matched;i++)move(test);
        for(int b:word)assert(move(test)==b);
        return true;
    }
    // One more inverse step can erase at most one currently forced mark.
    if(marks-budget>left){blocked++;return false;}
    int q=p-step[h];
    guard(q);
    int v=known[q];
    if(v<0)branches++;
    for(int now=1;now>=0;--now){
        if(v>=0 && now!=v)continue;
        int before=1-now;
        known[q]=before;
        // Undo the turn that would result from the restored color.
        bool yes=visit(q,(h+(before?1:3))%4,marks+before-(v==1),left-1,length,budget);
        known[q]=v;
        if(yes)return true;
    }
    return false;
}
bool search(const Marks&m,int start,int end,int length,int budget){
    states=branches=blocked=0;matched=-1;
    int count;auto z=make_word(m,start,end,count);
    bool yes=visit(z.p,z.h,count,length,length,budget);
    if(!yes)assert(blocked==branches+1);
    return yes;
}
int main(){
    for(int version=0;version<2;version++){
        string name=version?"9g":"9f";
        Marks seed={{-11,-3},{-8,-2},{-2,version?-6:-4},{-2,-2},{-1,1},{-1,3},{5,-8},{6,0},{9,2}};
        Marks near(seed.begin()+1,seed.end());
        load(seed);State z;vector<int> ref;
        for(int i=0;i<5000;i++)ref.push_back(move(z));
        load(near);z=State{};int d=0;
        while(d<5000){int q=z.p;if(move(z)!=ref[d]){assert(q==code(-11,-3));break;}++d;}
        assert(d==(version?4006:4014));
        cout<<name<<" matching turns after deletion "<<d<<", first different index "<<d<<"\n";
        assert(search(seed,0,d,0,8));
        assert(!search(seed,0,d+1,0,8));
        assert(!search(seed,J,d+1,J+200,8));
        assert(states==(version?1350:451)&&branches==(version?11:1));
        cout<<"  short test through index "<<d<<" closed "<<states<<" nodes. Decisions "<<branches<<endl;
        assert(search(seed,J,d,J,8)&&matched>0);
        cout<<"  positive control at budget 8, partial word, opening "<<matched<<"\n";
        assert(search(seed,J,T,J,9)&&matched>0);
        cout<<"  positive control at budget 9, extended word, opening "<<matched<<"\n";
        assert(!search(seed,J,T,L,8));
        cout<<"  no start with <=8 marks at j=92, length 99908, openings 0..1092.\n  nodes "
            <<states<<", free decisions "<<branches<<", terminal branches "<<blocked<<endl;
    }
}
