// Standalone nine-mark exclusion, compiled with c++ -O3 -std=c++17.
// Assumes the two permanent-gap charts and the local strip inequalities.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <iterator>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using Point = pair<int,int>;
using Limits = array<int,4>;
using Cost = array<int,2>;
const int DX[] = {1,0,-1,0}, DY[] = {0,1,0,-1}; // E,N,W,S
struct Pose { int x,y,d; };
using Count = uint64_t;
void require(bool ok, const string &why) { if (!ok) throw runtime_error(why); }
bool inside(Point p, Limits l) {
    return p.first<=l[0] && p.second<=l[1] && -p.first<=l[2] && -p.second<=l[3];
}
int parity(int x) { return abs(x)%2; }
int sign(Point p) { return parity(p.first+p.second) ? -1 : 1; }
int coordinate(Point p,int a) { return a==0 ? p.first : p.second; }
int residue(int v) { return (v%4+4)%4; }
int correction(Pose p,int a,int k) {
    const int at[2][4] = {{0,-1,2,1},{-1,0,1,2}};
    int t=a==0?p.x:p.y;
    return k<t?2:k>t?0:at[a][p.d];
}
struct Data {
    Data()=default;
    string name;
    set<Point> black;
    vector<Point> gaps;
    vector<Limits> rays;
    Pose end{0,0,1};
    Data(string filename,int j) {
        ifstream in(filename);
        int n,m;
        require(bool(in>>name>>n>>m) && (name=="9f" || name=="9g") && n>0 && m>0,"chart header");
        auto addPoint=[&](){
            int x,y; require(bool(in>>x>>y),"coordinate missing");
            require(-1000<x && x<1000 && -1000<y && y<1000,"unexpected coordinate");
            return Point{x,y};
        };
        for (int i=0;i<9;i++) require(black.insert(addPoint()).second,"duplicate seed");
        for (int i=0;i<n;i++) gaps.push_back(addPoint());
        for (int i=0;i<m;i++) {
            auto [x,y]=addPoint(); auto [u,v]=addPoint();
            require(x*u>0 && y*v>0 && abs(u)==4 && abs(v)==4,"non-outward ray");
            rays.push_back({x,y,u,v});
        }
        string junk;
        require(!(in>>junk),"trailing data");
        require(j==0 || j==28,"index");
        for (int t=0;t<j;t++) {
            Point here{end.x,end.y};
            bool b=black.erase(here)!=0;
            if (!b) black.insert(here);
            end.d=(end.d+(b?1:3))%4;
            end.x+=DX[end.d]; end.y+=DY[end.d];
            if (t==27) require(here==Point{-2,-1} && !b && black.erase(here)==1,"last flip");
        }
        require(black.size()>8,"join too small");
        for (auto pt:black) require(inside(pt,{13,13,13,13}),"join not interior");
        require(inside({end.x,end.y},{13,13,13,13}),"ant not interior");
    }
    vector<Point> through(int k) const { // Every gap with at least one coordinate of magnitude <= k.
        vector<Point> points;
        for (auto [x,y]:gaps) if (min(abs(x),abs(y))<=k) points.push_back({x,y});
        for (auto [x,y,u,v]:rays)
            for (; min(abs(x),abs(y))<=k; x+=u,y+=v) points.push_back({x,y});
        sort(points.begin(),points.end());
        require(adjacent_find(points.begin(),points.end())==points.end(),"duplicate gap");
        for (auto pt:points) require(!black.count(pt),"gap on join black");
        return points;
    }
};

// Each node is a set of lines. Ports are the gaps shared with another set.
// Leaf alternatives enumerate all line incidences, including one-ended gaps.
// An internal alternative equates both children's decisions on shared gaps.
using IDs=vector<int>;
struct Edge { int left,right,out; };
struct Node {
    IDs ports;
    vector<Edge> links;
    int l=-1,r=-1;
    int axis=-1,k=0,base=0;
    IDs incidence;
    int size() const {return 1<<ports.size();}
};
int pick(int bits,const IDs& from,const IDs& to) {
    int v=0;
    for (int i=0;i<(int)to.size();i++) {
        auto at=find(from.begin(),from.end(),to[i]);
        require(at!=from.end(),"port not found");
        if (bits & (1<<(at-from.begin()))) v|=1<<i;
    }
    return v;
}
struct Network {
    vector<Point> points;
    vector<Node> nodes;
    int leaves;
    int peak=0;
    Network(const Data &data,Limits keep, Limits maxread) {
        for(auto p:data.through(*max_element(keep.begin(),keep.end()))) {
            if (!inside(p,maxread)) continue;
            if ((-keep[2]<=p.first && p.first<=keep[0]) ||
                (-keep[3]<=p.second && p.second<=keep[1])) points.push_back(p);
        }
        vector<int> degree(points.size());
        for(int a:{0,1}) for(int k=-keep[a+2];k<=keep[a];k++) {
            Node n;
            n.axis=a; n.k=k; n.base=correction(data.end,a,k);
            for(auto p:data.black) if(coordinate(p,a)==k) n.base+=sign(p);
            for(int i=0;i<(int)points.size();i++) if(coordinate(points[i],a)==k) {
                n.incidence.push_back(i);
                degree[i]++;
            }
            nodes.push_back(n);
        }
        leaves=(int)nodes.size();
        IDs active;
        for(int u=0;u<leaves;u++) {
            Node& n=nodes[u];
            active.push_back(u);
            require(n.incidence.size()<10,"too many incidences");
            for(int i:n.incidence) if(degree[i]==2) n.ports.push_back(i);
            for(int b=0;b<(1<<(int)n.incidence.size());b++) {
                int r=n.base;
                for(int i=0;i<(int)n.incidence.size();i++) if((b>>i)&1) r+=sign(points[n.incidence[i]]);
                n.links.push_back({b,r,pick(b,n.incidence,n.ports)});
            }
        }
        // Repeatedly join neighbors with the smallest combined frontier.
        // Keep isolated pieces apart until all components are closed.
        while(active.size()>1) {
            array<int,4> best={2,0,0,0};
            int s=-1,t=-1;
            for (int i=0;i<(int)active.size();i++) for(int j=0;j<i;j++) {
                auto& a=nodes[active[i]].ports; auto& b=nodes[active[j]].ports;
                int common=0;
                for(int x:a) common+=find(b.begin(),b.end(),x)!=b.end();
                if (!common && (!a.empty() || !b.empty())) continue;
                int width=(int)(a.size()+b.size())-2*common;
                array<int,4> score={common==0,width,width+common,active[i]};
                if (score<best) {best=score;s=i;t=j;}
            }
            require(s>t && t>=0,"no contraction");
            Node n;
            n.l=active[s]; n.r=active[t];
            active.erase(active.begin()+s); active.erase(active.begin()+t);
            auto& a=nodes[n.l]; auto& b=nodes[n.r];
            IDs total;
            set_union(a.ports.begin(),a.ports.end(),b.ports.begin(),b.ports.end(),back_inserter(total));
            set_symmetric_difference(a.ports.begin(),a.ports.end(),b.ports.begin(),b.ports.end(),back_inserter(n.ports));
            peak=max(peak,(int)total.size());
            require(peak<15,"frontier too wide");
            for(int h=0;h<(1<<(int)total.size());h++)
                n.links.push_back({pick(h,total,a.ports),pick(h,total,b.ports),pick(h,total,n.ports)});
            active.push_back((int)nodes.size());
            nodes.push_back(std::move(n));
        }
        require(nodes.back().ports.empty(),"unresolved ports");
    }
};

using Demand=uint64_t; // eight byte-sized counters (axis * 4 + x parity * 2 + y parity)
unsigned counter(Demand d,int i) {return (d>>(8*i))&255;}
struct Price;
bool within(Demand d,Cost cap,const Price& ext);

Demand entry(const Node &n,int howmany,int negative) {
    int p=parity(n.k), q=(p+negative)%2;
    int type=n.axis==0 ? 2*p+q : 4+2*q+p;
    return Demand(howmany)<<(8*type);
}
bool leq(Demand a,Demand b) {
    constexpr Demand high=0x8080808080808080ull;
    return (((b|high)-a)&high)==high;
}
using Bag=vector<Demand>;
void insert(Bag &out,Demand v,Cost cap,const Price& ext) {
    if(!within(v,cap,ext)) return;
    for(Demand w:out) if(leq(w,v)) return;
    out.erase(remove_if(out.begin(),out.end(),[&](Demand w){return leq(v,w);}),out.end());
    out.push_back(v);
}

struct Price {
    unsigned char y[9]; // minimum row charge for a given upper bound on column charge
    Price() {clear();}
    void clear() { fill(y,y+9,9); }
    void add(int a,int b) {
        for(int i=a;i<=8 && b<y[i];i++) y[i]=b;
    }
    bool valid(Cost cap) const {return y[cap[0]]<=cap[1];}
    void combine(const Price &a,const Price &b) {
        for(int i=0;i<=8;i++) if (a.y[i]<(i?a.y[i-1]:9))
            for(int j=0;j+i<=8;j++) if (b.y[j]<(j?b.y[j-1]:9))
                add(i+j,a.y[i]+b.y[j]);
    }
};
bool within(Demand d,Cost cap,const Price& ext) {
    int x=0,y=0,both=0;
    for(int i=0;i<4;i++) {
        int a=counter(d,i), b=counter(d,i+4);
        x+=a; y+=b;
        both+=max(a,b);
    }
    return x<=cap[0] && y<=cap[1] && both<=8 && ext.y[cap[0]-x]+y<=cap[1];
}
int fee(int r) { return min(residue(r),4-residue(r)); }
struct Tables {
    const Network &net;
    vector<vector<Price>> cost,ext;
    vector<vector<Bag>> demand;
    vector<int> adjust;
    Tables(const Network &net):net(net) {
        for(auto &n:net.nodes) {
            cost.emplace_back(n.size()); ext.emplace_back(n.size());
            demand.emplace_back(n.size());
            adjust.push_back(-77);
        }
    }
    bool cheap(Pose p,Cost cap) {
        for(int u=0;u<(int)net.nodes.size();u++) {
            auto& n=net.nodes[u];
            if (n.l<0) {
                int z=correction(p,n.axis,n.k);
                if(z==adjust[u]) continue;
                adjust[u]=z;
                for(auto& a:cost[u]) a.clear();
                for(auto [bits,r,k]:n.links) {
                    int f=fee(r-z);
                    cost[u][k].add(n.axis==0?f:0,n.axis?f:0);
                }
            } else {
                for(auto& a:cost[u]) a.clear();
                for(auto [i,j,k]:n.links) cost[u][k].combine(cost[n.l][i],cost[n.r][j]);
            }
        }
        return cost.back()[0].valid(cap);
    }
    bool detailed(Pose p,Cost cap) {
        for(auto& table:ext) for(auto& v:table) v.clear();
        ext.back()[0].add(0,0);
        for(int u=(int)net.nodes.size()-1;u>=net.leaves;u--) {
            auto& n=net.nodes[u];
            for(auto [i,j,k]:n.links) {
                ext[n.l][i].combine(ext[u][k],cost[n.r][j]);
                ext[n.r][j].combine(ext[u][k],cost[n.l][i]);
            }
        }
        for(int u=0;u<(int)net.nodes.size();u++) {
            auto& n=net.nodes[u];
            for(auto &a:demand[u]) a.clear();
            if (n.l<0) {
                int z=correction(p,n.axis,n.k);
                for(auto [bits,r,k]:n.links) {
                    int f=residue(r-z);
                    insert(demand[u][k],entry(n,f,0),cap,ext[u][k]);
                    if(f) insert(demand[u][k],entry(n,4-f,1),cap,ext[u][k]);
                }
            } else {
                for(auto [i,j,k]:n.links)
                    for(auto a:demand[n.l][i]) for(auto b:demand[n.r][j])
                        insert(demand[u][k],a+b,cap,ext[u][k]);
            }
        }
        return !demand.back()[0].empty();
    }
};

// A literal says that a gap may have the given color. Build monotone
// Boolean formulas by exact cost: OR over cases, AND over disjoint pieces.
struct Circuit {
    struct Gate {int a,b;bool join;};
    vector<Gate> gates;
    unordered_map<uint64_t,int> reuse;
    vector<vector<int>> followers;
    vector<int> remaining;
    vector<int> undo;
    int root=0;
    int high=0;
    explicit Circuit(int m):gates(2+2*m,Gate{-1,-1,false}) {}
    static int literal(int i,int value) {return 2+2*i+value;}
    int make(bool join,int a,int b) {
        if(a>b) swap(a,b);
        if(a==0) return join?0:b;
        if(a==1) return join?b:1;
        if(a==b) return a;
        uint64_t key=(uint64_t(a)<<32)+uint64_t(2)*b+join;
        auto r=reuse.emplace(key,(int)gates.size());
        if (r.second) gates.push_back({a,b,join});
        return r.first->second;
    }
    int either(int a,int b){return make(false,a,b);}
    int both(int a,int b){return make(true,a,b);}
    void connect() {
        remaining.assign(gates.size(),0);
        followers.resize(gates.size());
        if(root==0) return;
        remaining[root]=1;
        for(int i=(int)gates.size()-1;i>=0;i--) if(remaining[i]) {
            high++;
            auto [a,b,join]=gates[i];
            if (a<0) continue;
            followers[a].push_back(i);
            followers[b].push_back(i);
            remaining[a]=remaining[b]=1;
            remaining[i]=join?1:2;
        }
        reuse.clear();
    }
    // Counters hold the number of further lost inputs needed to kill a gate.
    // Only newly dead gates notify parents. Undo all changes on backtracking.
    bool forbid(int literal) {
        size_t pos=undo.size();
        if(remaining[literal]==0) return true; // literal outside the root expression
        --remaining[literal];
        undo.push_back(literal);
        while(pos<undo.size() && remaining[root]>0) {
            int u=undo[pos++];
            if(u<0) continue;
            for(int v:followers[u]) if(remaining[v]>0) {
                if(--remaining[v]==0) undo.push_back(v);
                else undo.push_back(~v); // logged decrement, no propagation
            }
        }
        return remaining[root]>0;
    }
    void restore(size_t pos) {
        while(undo.size()>pos) {
            int u=undo.back(); undo.pop_back();
            ++remaining[u>=0?u:~u];
        }
    }
};
// A fresh truth-table evaluation ignoring every mutable counter and parent link.
bool direct(const Circuit& c,const vector<int>& fixed) {
    vector<unsigned char> result(c.gates.size(),0);
    result[1]=1;
    for(int i=0;i<(int)fixed.size();i++) for(int b=0;b<=1;b++)
        result[Circuit::literal(i,b)]=(fixed[i]<0 || fixed[i]==b);
    for(int i=2+2*(int)fixed.size();i<(int)c.gates.size();i++) {
        auto [a,b,join]=c.gates[i];
        result[i]=join?(result[a]&&result[b]):(result[a]||result[b]);
    }
    return result[c.root]!=0;
}
Count exercise(Circuit c,int m) {
    if(c.root==0) return 0;
    mt19937 gen(151559u+unsigned(c.gates.size()));
    Count trials=0;
    vector<int> fixed(m,-1),order;
    vector<size_t> snapshots;
    auto verify=[&](bool fast) {
        require(direct(c,fixed)==fast && fast==bool(c.remaining[c.root]),"incremental circuit");
        ++trials;
    };
    auto restore=[&]() {
        c.restore(snapshots.back());
        fixed[order.back()]=-1;
        snapshots.pop_back();
        order.pop_back();
        verify(true);
    };
    verify(true);
    for(int round=0;round<4;round++) {
        vector<int> options;
        for(int i=0;i<m;i++) options.push_back(i);
        while(!options.empty()) {
            int k=int(gen()%options.size());
            int i=options[k];
            options[k]=options.back();
            options.pop_back();
            int b=gen()%2;
            for(int attempt=0;attempt<2;attempt++) {
                snapshots.push_back(c.undo.size()); order.push_back(i);
                fixed[i]=b;
                bool ok=c.forbid(Circuit::literal(i,1-b));
                verify(ok);
                if(ok) break;
                restore();
                b=1-b;
            }
            require(fixed[i]>=0,"both colors unsupported");
        }
        while(!order.empty()) restore();
    }
    return trials;
}

struct Exact {int x,y,formula;};
using Block=vector<Exact>;
void compile(Circuit& c,Tables& t,Cost cap) {
    const Network &net=t.net;
    vector<vector<Block>> blocks;
    for(int u=0;u<(int)net.nodes.size();u++) {
        auto& n=net.nodes[u];
        blocks.emplace_back(n.size());
        auto fits=[&](int k,int x,int y) {
            return x<=cap[0] && y+t.ext[u][k].y[cap[0]-x]<=cap[1];
        };
        auto add=[&](int k,int x,int y,int f) {
            auto& bag=blocks[u][k];
            for(auto& h:bag) if(h.x==x && h.y==y) {
                h.formula=c.either(f,h.formula); return;
            }
            bag.push_back({x,y,f});
        };
        if(n.l<0) {
            for(auto [bits,r,k]:n.links) {
                int w=fee(r-t.adjust[u]);
                int x=(n.axis==0?w:0), y=(n.axis?w:0);
                if (!fits(k,x,y)) continue;
                int f=1;
                for(int z=0;z<(int)n.incidence.size();z++)
                    f=c.both(f,Circuit::literal(n.incidence[z],(bits>>z)&1));
                add(k,x,y,f);
            }
        } else {
            for(auto [i,j,k]:n.links)
                for(auto a:blocks[n.l][i]) for(auto b:blocks[n.r][j]) {
                    int x=a.x+b.x, y=a.y+b.y;
                    if(fits(k,x,y)) add(k,x,y,c.both(a.formula,b.formula));
                }
        }
    }
    require(!blocks.back()[0].empty(),"lost viable formula");
    for(auto a:blocks.back()[0]) c.root=c.either(c.root,a.formula);
}

// Cases on a signed pair of opposite directions. INF means no upper bound.
constexpr int INF=numeric_limits<int>::max();
struct Axis {
    int first,last,keep1,keep2,cap;
};
vector<Axis> options(bool exception,bool small) {
    int lim=small?17:18;
    vector<Axis> list={{lim,exception?INF:lim,lim,exception?25:lim,8}};
    if(small) {
        list.push_back({18,exception?INF:17,14,exception?25:17,5});
        if(!exception) {
            list.push_back({17,18,17,14,5});
            list.push_back({18,18,14,14,2});
        }
    } else {
        for(auto [hi,k]:vector<Point>{{21,14},{24,17},{29,20},{INF,25}}) {
            list.push_back({hi,exception?INF:lim,k,exception?25:lim,4});
            if(!exception) list.push_back({lim,hi,lim,k,4});
        }
        if(!exception) list.push_back({INF,INF,14,14,0});
    }
    return list;
}
// Optional diagnostic. Repartition the uncharged western side at 18 (17
// for shallow jobs) and retain fewer lines. This is not used for PASS.
vector<Axis> diagnosticWest(bool small) {
    if(small) return {{17,17,17,17,8},{17,18,17,17,8},
                      {18,17,14,17,5},{18,18,14,17,5}};
    vector<Axis> list={{18,18,18,18,8},{18,INF,18,18,8}};
    for(auto [hi,k]:vector<Point>{{21,14},{24,17},{29,20},{INF,25}})
        list.push_back({hi,18,k,18,4});
    list.push_back({INF,INF,14,18,4});
    return list;
}
struct Stats {
    Count probes=0, decisions=0, stopped=0, maxdepth=0;
};
struct Search {
    static constexpr int R=150,N=2*R+1;
    // In any admissible opening here a revisited point is a decided cell.
    enum {WHITE=-1, BLACK=-2};
    vector<int> cell;
    vector<int> history;
    Circuit& c;
    Limits box;
    int region;
    Stats stats;
    int idx(int x,int y){return (x+R)*N+(y+R);}
    Search(const Data& d,const Network& n,Circuit& circ,Limits maxread,int region)
        :cell(N*N,WHITE),c(circ),box(maxread),region(region) {
        for(auto p:d.black) cell[idx(p.first,p.second)]=BLACK;
        int freeid=(int)n.points.size();
        for(auto p:d.through(29)) if(inside(p,box)) {
            require(inside(p,{R,R,R,R}),"gap too far for storage");
            int k=(int)(lower_bound(n.points.begin(),n.points.end(),p)-n.points.begin());
            int id=(k<freeid&&n.points[k]==p)?k:freeid;
            cell[idx(p.first,p.second)]=id;
        }
        history.reserve(200000);
        walk(d.end,(int)d.black.size(),false,false,freeid);
    }
    void walk(Pose p,int pop,bool largeX,bool largeY,int freeid) {
        size_t restore=history.size();
        while(true) {
            ++stats.probes;
            stats.maxdepth=max(stats.maxdepth,Count(history.size()));
            if(pop<=8) throw runtime_error("low population at depth "+to_string(history.size()));
            if(history.size()>5000000 || stats.probes>50000000000ULL) throw runtime_error("search guard");
            // p is always an actual forward pose, prior to the next undo.
            p.x-=DX[p.d]; p.y-=DY[p.d];
            if(!inside({p.x,p.y},box)) break;
            largeX|=abs(p.x)>=30;
            largeY|=abs(p.y)>=30;
            if((largeX && largeY) || (region==1&&largeY) || (region==2&&largeX)) break;
            if(abs(p.x)>R || abs(p.y)>R) throw runtime_error("storage guard");
            int i=idx(p.x,p.y),v=cell[i];
            if(v>=0) {
                ++stats.decisions;
                for(int b=0;b<=1;b++) {
                    size_t checkpoint=c.undo.size();
                    if(v==freeid || c.forbid(Circuit::literal(v,1-b))) {
                        cell[i]=b?WHITE:BLACK;
                        history.push_back(i);
                        Pose earlier{p.x,p.y,(p.d+(b?1:3))%4};
                        walk(earlier,pop+(b?0:1),largeX,largeY,freeid);
                        history.pop_back();
                        cell[i]=v;
                    } else ++stats.stopped;
                    c.restore(checkpoint);
                }
                break;
            }
            bool b=v==BLACK;
            cell[i]=b?WHITE:BLACK;
            history.push_back(i);
            pop+=b?-1:1;
            p.d=(p.d+(b?1:3))%4;
        }
        while(history.size()>restore) {
            int i=history.back(); history.pop_back();
            cell[i]=cell[i]==BLACK?WHITE:BLACK;
        }
    }
};
using Region=array<vector<Pose>,3>;
Region localize(const Data &data) {
    Network n(data,{25,25,25,25},{INF,INF,INF,INF});
    Tables t(n);
    Region poses;
    int examined=0;
    for(int x=-27;x<=27;x++) for(int y=-27;y<=27;y++) for(int r=0;r<4;r++) if(parity(x+y+r)==1) {
        Pose p{x,y,r};
        examined++;
        if(!t.cheap(p,{8,8}) || !t.detailed(p,{8,8})) continue;
        require(x<=14 && y<=14 && !(x< -14&&y< -14),"pose outside union");
        int reg=(x< -14)?1:(y< -14)?2:0;
        poses[reg].push_back(p);
        Cost cap={reg==1?8:4,reg==2?8:4};
        require(!t.cheap(p,cap)||!t.detailed(p,cap),"far reach survives");
    }
    cout<<"poses "<<examined;
    for(auto& s:poses) cout<<" "<<s.size();
    cout<<endl;
    return poses;
}
Stats runCase(const Data &data,const vector<Pose> &poses,int region,Axis a,Axis b) {
    Cost cap={a.cap,b.cap};
    Limits box={a.first,b.first,a.last,b.last};
    Limits keep={a.keep1,b.keep1,a.keep2,b.keep2};
    if(region==1) box[1]=min(box[1],29),box[3]=min(box[3],29);
    if(region==2) box[0]=min(box[0],29),box[2]=min(box[2],29);
    Network n(data,keep,box);
    Tables t(n);
    Circuit c((int)n.points.size());
    int survive=0;
    for(auto p:poses) if(t.cheap(p,cap) && t.detailed(p,cap)) {
        compile(c,t,cap); ++survive;
    }
    c.connect();
    Count tests=exercise(c,(int)n.points.size());
    cout<<"job "<<region;
    for(int k:box) cout<<" "<<(k==INF?"*":to_string(k));
    for(int k:keep) cout<<" "<<k;
    cout<<" "<<cap[0]<<" "<<cap[1]<<" | "<<survive<<" "<<c.high<<" "<<tests<<flush;
    Stats stat;
    if(survive) {
        require(c.root!=0,"empty formula");
        Search search(data,n,c,box,region);
        stat=search.stats;
    }
    cout<<" | "<<stat.probes<<" "<<stat.decisions<<" "<<stat.stopped<<" "<<stat.maxdepth<<endl;
    return stat;
}
#ifndef TOY
int main(int argc,char**argv) {
    try {
        bool west=argc==4 && string(argv[3])=="--west-18";
        require(argc==3 || west,"usage: check FILE.dat 0|28 [--west-18]");
        string arg=argv[2];
        require(arg=="0"||arg=="28","index");
        int j=stoi(arg);
        Data d(argv[1],j);
        cout<<"board "<<d.name<<" "<<j<<" "<<d.black.size()<<" "<<d.end.x<<" "<<d.end.y<<" "<<d.end.d<<endl;
        auto poses=localize(d);
        int count=0;
        Stats total;
        for(int reg=0;reg<3;reg++) if(!poses[reg].empty() && (!west || reg==1)) {
            for(int small=0;small<=(j==28);small++) {
                auto xs=options(reg==1,small),ys=options(reg==2,small);
                if(west) xs=diagnosticWest(small);
                for(auto x:xs) for(auto y:ys) {
                    if(west && !small && (y.keep1==25 || y.keep2==25)) continue;
                    if(!small && j==28 && x.cap==8 && y.cap==8 && (!west || x.last==18)) continue;
                    // For the all-uncharged job the exceptional side is
                    // unrestricted in both partitions, including the small one.
                    Stats s=runCase(d,poses[reg],reg,x,y);
                    count++;
                    total.probes+=s.probes; total.decisions+=s.decisions;
                    total.stopped+=s.stopped; total.maxdepth=max(total.maxdepth,s.maxdepth);
                }
            }
        }
        cout<<(west?"WEST-ONLY ":"PASS ")<<count<<" "<<total.probes<<" "<<total.decisions<<" "<<total.stopped<<" "<<total.maxdepth<<endl;
        return 0;
    } catch(const exception& e) {cerr<<"INCONCLUSIVE "<<e.what()<<endl; return 1;}
}
#endif
