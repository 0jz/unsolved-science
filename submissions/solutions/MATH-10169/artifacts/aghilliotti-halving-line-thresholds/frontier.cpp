#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <string>
#include <tuple>
#include <vector>

struct Point {
    double x;
    double y;
    Point operator +(Point b) const { return {x+b.x,y+b.y}; }
    Point operator -(Point b) const { return {x-b.x,y-b.y}; }
    Point operator *(double s) const { return {x*s,y*s}; }
};
double cross(Point a, Point b) { return a.x*b.y-a.y*b.x; }
double area(Point a, Point b, Point c) {
    return cross(b-a,c-a);
}

using Points = std::vector<Point>;
constexpr int max_n = 128;
struct State {
    Points p;
    int n;
    int left[max_n][max_n] = {};
    int h = 0;
    long long c = 0;
    int weight;

    explicit State(const Points &points, int w):p(points),n(points.size()),weight(w) {
        c=3LL*n*(n-1)*(n-2)*(n-3)/24;
        for (int i=0;i<n;i++) {
            for (int j=0;j<n;j++) {
                if (i==j) continue;
                for (int k=0;k<n;k++) {
                    if (k==i || k==j) continue;
                    double a=area(p[i],p[j],p[k]);
                    if (a==0) {h=-1; return;}
                    left[i][j] += a>0;
                }
                if (i<j) { h+=halve(left[i][j]); c-=left[i][j]*(n-2-left[i][j]); }
            }
        }
    }
    long long objective() const { return weight*static_cast<long long>(h)-c; }
    int halve(int l) const { return (n-2)/2<=l && l<=(n-1)/2; }

    struct Event {
        double value;
        int a;
        int b;
        int delta;
    };
    struct Result {
        long long score;
        double step;
    };

    std::vector<Event> events(int r, Point direction, int side, double limit) const {
        std::vector<Event> ev;
        for (int a=0;a<n;a++) {
            if (a==r) continue;
            for (int b=a+1;b<n;b++) {
                if (b==r) continue;
                double change=cross(p[b]-p[a],direction)*side;
                if (change==0) continue;
                double t=-area(p[a],p[b],p[r])/change;
                if (0<t && t<limit) ev.push_back({t,a,b,change>0?1:-1});
            }
        }
        std::sort(ev.begin(),ev.end(),[](const Event &a,const Event &b){return a.value<b.value;});
        return ev;
    }

    void flip(int r, const Event &e) {
        auto recalc=[&](int a,int b,int change) {
            c += 1 + change*(2*left[a][b]-(n-2));
            h -= halve(left[a][b]);
            left[a][b] += change;
            left[b][a] -= change;
            h += halve(left[a][b]);
        };
        recalc(e.a,e.b,e.delta);
        recalc(r,e.a,e.delta);
        recalc(r,e.b,-e.delta);
    }

    Result sweep(int r, Point direction, double limit, std::mt19937_64 &rng, bool walks) {
        Result best{objective(),0};
        int ties=1;
        for (int side : {-1,1}) {
            auto ev=events(r,direction,side,limit);
            for (size_t i=0;i<ev.size();i++) {
                flip(r,ev[i]);
                double lo=ev[i].value;
                double hi=(i+1<ev.size()) ? ev[i+1].value : limit;
                if (hi-lo < 1e-13) continue;
                if (objective()>best.score) {
                    best={objective(),side*((lo+hi)*0.5)};
                    ties=1;
                } else if (walks && objective()==best.score && rng()%++ties==0) {
                    best.step=side*((lo+hi)*0.5);
                }
            }
            for (auto it=ev.rbegin();it!=ev.rend();++it) {
                Event inverse=*it;
                inverse.delta=-inverse.delta;
                flip(r,inverse);
            }
        }
        return best;
    }
};

int main(int argc, char **argv) {
    if (argc!=7) {
        std::cerr<<"usage: sweep INPUT OUTPUT RNG_SEED ITERATIONS TEMPERATURE H_WEIGHT\n";
        return 2;
    }
    std::ifstream f(argv[1]);
    Points points;
    Point p;
    double min_x=std::numeric_limits<double>::infinity(), max_x=-min_x;
    double min_y=min_x,max_y=-min_x;
    while (f>>p.x>>p.y) {
        points.push_back(p);
        min_x=std::min(min_x,p.x); max_x=std::max(max_x,p.x);
        min_y=std::min(min_y,p.y); max_y=std::max(max_y,p.y);
    }
    for (auto &q:points) q={(q.x-min_x)/(max_x-min_x),(q.y-min_y)/(max_y-min_y)};
    int weight=std::stoi(argv[6]);
    State cur(points,weight);
    if(cur.h<0) {
        std::cerr<<"invalid starting set "<<argv[1]<<'\n';
        return 1;
    }
    Points best_points=points;
    long long best=cur.objective();
    std::mt19937_64 rng(std::stoull(argv[3]));
    std::uniform_real_distribution<double> unit(0,1);
    int rounds=std::stoi(argv[4]);
    double temperature=std::stod(argv[5]);
    std::cout<<argv[1]<<" start H="<<cur.h<<" C="<<cur.c<<std::endl;
    for (int iter=0;iter<rounds;iter++) {
        int r=rng()%cur.n;
        double phi=6.283185307179586*unit(rng);
        Point direction{std::cos(phi),std::sin(phi)};
        double limit=std::pow(10.0,-5.0*unit(rng)+0.25);
        State::Result result=cur.sweep(r,direction,limit,rng,true);
        if (result.step==0 && temperature>0 && rng()%5==0) {
            // Perturb a point to escape local maxima, then resume line sweeps.
            result.step=(unit(rng)-0.5)*limit;
            result.score=cur.objective();
        }
        if (result.step!=0) {
            Point old=cur.p[r];
            cur.p[r]=old+direction*result.step;
            State next(cur.p,weight);
            if((next.h>=0 && next.objective()>=cur.objective()) || (next.h>=0 && temperature>0 &&
                unit(rng)<std::exp((next.objective()-cur.objective())/temperature))) {
                cur=std::move(next);
            } else {
                cur.p[r]=old;
            }
        }
        if (cur.objective()>best) {
            best=cur.objective(); best_points=cur.p;
            std::ofstream out(argv[2]);
            for (const auto &q:best_points) {
                out<<std::fixed<<std::setprecision(0)<<std::round(q.x*1e13)<<' '
                    <<std::round(q.y*1e13)<<'\n';
            }
            std::cout<<argv[1]<<" iter "<<iter<<" H="<<cur.h<<" C="<<cur.c<<std::endl;
        }
        if (iter%500==499 && cur.objective()<best-10*weight) cur=State(best_points,weight);
    }
}
