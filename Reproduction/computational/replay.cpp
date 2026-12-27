// SPDX-License-Identifier: MIT
// Replay the whole map from zero, without branching off the original
// trajectory. Check the decoded results shown in the HTML experiment.
// This finite cross-check does not depend on the turn-word certificate.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
static void test(bool b){if(!b)throw runtime_error("replay mismatch");}
constexpr int B=800,N=2*B+1;
const int dir[]={N,1,-N,-1};
const int ax[]={1,-1,1,-1},ay[]={-1,-1,1,1};
const int seed[]={1+N,1+3*N,2,3-N,4-N,2-2*N,4-2*N,5-2*N,
                 -1-3*N,2-3*N,3-3*N,1-4*N,2-4*N,1-6*N,-8*N};
const int center=N*B+B;
struct Event{int point,heading,bit;};
bool same(Event a,Event b,int offset){
    return a.point==b.point+offset && a.heading==b.heading && a.bit==b.bit;
}
vector<unsigned char> field(N*N);
vector<Event> run(int length,int add){
    for(int p:seed)field[center+p]=1;
    if(add>=0)field[add]=1;
    int q=center,h=0;
    vector<Event> out(length);
    for(auto &r:out){
        test(q>=N && q<N*(N-1) && q%N!=0 && q%N!=N-1);
        r={q,h,field[q]};
        h=(h+(field[q]?3:1))&3; field[q]^=1;q+=dir[h];
    }
    for(auto &r:out)field[r.point]=0;
    for(int p:seed)field[center+p]=0;
    if(add>=0)field[add]=0;
    return out;
}
int main(int argc,char**argv){
    ifstream file(argc>1?argv[1]:"Ant-Experiment.html",ios::binary);
    test(bool(file));
    string html((istreambuf_iterator<char>(file)),istreambuf_iterator<char>());
    string label="const atlasData='";
    auto i=html.find(label);
    test(i!=string::npos); i+=label.size();
    string alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
    auto read=[&](int n){
        int t=0;
        while(n--){auto v=alphabet.find(html.at(i++));test(v<64);t=64*t+int(v);}
        return t;
    };
    auto orig=run(100000,-1);
    int blocked=0,highways=0,returns=0;
    for(int y=50;y>=-50;y--)for(int x=-50;x<=50;x++){
        int code=read(1),t=read(3),delta=read(4);
        bool found=find(begin(seed),end(seed),x+N*y)!=end(seed);
        if(found){test(code==8);blocked++;continue;}
        test(code>=0 && code<8 && t<90000 && delta<300000);
        int q=center+x+N*y;
        const int start=t+delta;
        auto alt=run(start+104*20,q);
        for(int j=0;j<t;j++)test(same(alt[j],orig[j],0)&&alt[j].point!=q);
        test(alt[t].point==q && orig[t].point==q && alt[t].bit==1 && orig[t].bit==0);
        if(code<4){
            ++highways;
            int s=2*(ax[code]+ay[code]*N);
            test(delta>0 && alt[start-1].bit!=alt[start+103].bit);
            for(int j=start+104;j<int(alt.size());j++)test(same(alt[j],alt[j-104],s));
        }else{
            ++returns;
            int shifts[]={16,12,-28,4},shift=shifts[code-4];
            for(int j=start;j<int(alt.size());j++)test(same(alt[j],orig.at(j-shift),0));
        }
    }
    test(blocked==15 && highways==10098 && returns==88);
    cout<<"Map checked from move zero. "<<highways<<" highways, "<<returns
        <<" returns, "<<blocked<<" original black cells. PASS\n";
}
