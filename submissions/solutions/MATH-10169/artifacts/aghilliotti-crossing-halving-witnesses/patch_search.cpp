#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128_t;
constexpr auto grid = 1000000000000000LL;

struct Point {
    Integer x, y;
    Point operator-(Point other) const { return {x-other.x,y-other.y}; }
};
struct Direction {
    double x, y;
};
Wide cross(Point a, Point b) {
    return static_cast<Wide>(a.x)*b.y-static_cast<Wide>(a.y)*b.x;
}
struct Event {
    double parameter;
    int a, b, delta;
};
struct Objective {
    int minimum, penalty;
    long long operator()(int h, long long c) const {
        return c+static_cast<long long>(std::max(minimum-h,0))*penalty;
    }
};
class State {
    static constexpr int cap = 128;
    std::array<std::array<int, cap>, cap> left{};
    std::vector<Event> changes;
    std::vector<Event> events;
    int n;

public:
    std::vector<Point> points;
    int h = 0;
    long long c = 0;

    explicit State(const std::vector<Point> &p): n(p.size()), points(p) {
        if (n<4 || n>cap) throw std::runtime_error("invalid point count");
        c=3LL*n*(n-1)*(n-2)*(n-3)/24;
        for (int a=0;a<n;++a) for (int b=a+1;b<n;++b) {
            for (int k=0;k<n;++k) {
                if (k==a || k==b) continue;
                const auto sign=cross(points[b]-points[a],points[k]-points[a]);
                if (!sign) throw std::runtime_error("collinear seed");
                left[a][b]+=sign>0;
            }
            left[b][a]=n-2-left[a][b];
            h+=halving(left[a][b]);
            c-=left[a][b]*left[b][a];
        }
        changes.reserve(n*n/2);
        events.reserve(n*n/2);
    }

    bool halving(int k) const { return (n-2)/2<=k && k<=(n-1)/2; }

    void flip(int r, const Event &event, int sense) {
        auto delta=[&](int a,int b,int d) {
            int k=left[a][b];
            c+=1+d*(2*k-(n-2));
            h+=halving(k+d)-halving(k);
            left[a][b]+=d;
            left[b][a]-=d;
        };
        int d=event.delta*sense;
        delta(event.a,event.b,d);
        delta(r,event.a,d);
        delta(r,event.b,-d);
    }

    double sweep(int r, Direction direction, double limit, const Objective &cost, std::mt19937_64 &rng) {
        events.clear();
        for (int a=0;a<n;++a) {
            if (a==r) continue;
            for(int b=a+1;b<n;++b) {
                if (b==r) continue;
                Point edge=points[b]-points[a];
                double slope=edge.x*direction.y-edge.y*direction.x;
                if (slope==0) continue;
                double t=-static_cast<double>(cross(edge,points[r]-points[a]))/slope;
                if (std::abs(t)<limit) events.push_back({t,a,b,(t*slope)>0?1:-1});
            }
        }
        std::sort(events.begin(),events.end(),[](const Event &a,const Event &b){
            return a.parameter<b.parameter;
        });
        const int split=static_cast<int>(std::lower_bound(events.begin(),events.end(),0.0,
            [](const Event &e,double x){ return e.parameter<x; })-events.begin());
        long long best=cost(h,c);
        double best_t=0;
        unsigned ties=1;
        for(int sense : {-1,1}) {
            int start=(sense<0)?split-1:split;
            for(int i=start;i>=0 && i<static_cast<int>(events.size());i+=sense) {
                flip(r,events[i],1);
                const double near=events[i].parameter;
                const int next=i+sense;
                const double far=(next>=0 && next<static_cast<int>(events.size()))?
                    events[next].parameter:sense*limit;
                if (std::abs(near-far)<4) continue;
                const auto value=cost(h,c);
                if(value<best) {
                    best=value;
                    best_t=near+(far-near)*0.5;
                    ties=1;
                } else if(value==best && rng()%++ties==0) {
                    best_t=near+(far-near)*0.5;
                }
            }
            for(int i=start;i>=0 && i<static_cast<int>(events.size());i+=sense)
                flip(r,events[i],-1);
        }
        return best_t;
    }

    bool move(int r, Point next, const Objective &cost, double temperature, double random) {
        changes.clear();
        for (int a=0;a<n;++a) {
            if (a==r) continue;
            for(int b=a+1;b<n;++b) {
                if (b==r) continue;
                Point edge=points[b]-points[a];
                const auto after=cross(edge,next-points[a]);
                if (!after) return false;
                const auto before=cross(edge,points[r]-points[a]);
                if((before>0)!=(after>0)) changes.push_back({0,a,b,after>0?1:-1});
            }
        }
        auto const previous=cost(h,c);
        for(const auto &event:changes) flip(r,event,1);
        const auto increase=cost(h,c)-previous;
        if (increase<=0 || (temperature>0 && random<std::exp(-increase/temperature))) {
            points[r]=next;
            return true;
        }
        for(const auto &event:changes) flip(r,event,-1);
        return false;
    }
};

std::vector<Point> read(const std::string &file, bool rounded) {
    std::ifstream stream(file);
    std::vector<Point> points;
    Point p;
    while(stream>>p.x>>p.y) points.push_back(p);
    if(points.empty() || !stream.eof()) throw std::runtime_error("bad input file");
    Point min=points.front();
    Point max=points.front();
    for(const Point q:points) {
        min.x=std::min(min.x,q.x);
        min.y=std::min(min.y,q.y);
        max.x=std::max(max.x,q.x);
        max.y=std::max(max.y,q.y);
    }
    if(min.x==max.x || min.y==max.y) throw std::runtime_error("degenerate input");
    const Integer sx=std::max<Integer>(grid/(max.x-min.x),1);
    const Integer sy=std::max<Integer>(grid/(max.y-min.y),1);
    for(Point &q:points) {
        if (rounded) {
            q.x=std::llround((q.x-min.x)*static_cast<long double>(grid)/(max.x-min.x));
            q.y=std::llround((q.y-min.y)*static_cast<long double>(grid)/(max.y-min.y));
        } else {
            q.x=(q.x-min.x)*sx;
            q.y=(q.y-min.y)*sy;
        }
    }
    return points;
}

void write(const std::string &file,const std::vector<Point> &points) {
    std::ofstream out(file);
    for(Point p:points) out<<p.x<<' '<<p.y<<'\n';
}

int main(int argc,char **argv) {
    if (argc!=9) {
        std::cerr<<"usage: constrained INPUT OUTPUT SEED STEPS MIN_HALVING PENALTY MAX_TEMPERATURE SEED_SCALING\n";
        return 2;
    }
    const std::string scaling=argv[8];
    if(scaling!="rounded" && scaling!="exact") throw std::runtime_error("invalid seed scaling");
    auto const initial=read(argv[1],scaling=="rounded");
    State state(initial);
    const int size=initial.size();
    std::mt19937_64 rng(std::stoull(argv[3]));
    const int steps=std::stoi(argv[4]);
    const Objective cost{std::stoi(argv[5]),std::stoi(argv[6])};
    const double max_temperature=std::stod(argv[7]);
    std::uniform_real_distribution<double> unit(0,1);
    auto best_points=initial;
    long long best=std::numeric_limits<long long>::max();
    auto restart_points=initial;
    auto restart_cost=cost(state.h,state.c);
    int best_h=-1;
    if(state.h>=cost.minimum) {
        best=state.c;
        best_h=state.h;
    }
    std::cout<<"start C="<<state.c<<" H="<<state.h<<std::endl;
    const int cycle=20000;
    for (int iter=0;iter<steps;++iter) {
        int phase=iter%cycle;
        if(phase==0 && iter>0) state=State(best_h>=0?best_points:restart_points);
        double temperature=max_temperature*(1-static_cast<double>(phase)/cycle);
        const int r=rng()%size;
        const int target=rng()%size;
        double phi=6.283185307179586*unit(rng);
        Direction direction{std::cos(phi),std::sin(phi)};
        if(target!=r && rng()%3==0) {
            Point v=state.points[target]-state.points[r];
            double theta=std::atan2(static_cast<double>(v.y),static_cast<double>(v.x));
            theta+=(unit(rng)-0.5)*std::pow(10.0,-5.0*unit(rng));
            direction={std::cos(theta),std::sin(theta)};
        }
        const double limit=grid*std::pow(10.0,-7.0*unit(rng)+0.3);
        if(rng()%4==0) {
            int patch_size=2+(rng()%4);
            const Point centre=state.points[r];
            std::vector<int> nearest;
            for(int i=0;i<size;++i) if(i!=r) nearest.push_back(i);
            auto distance=[&](int i) {
                auto p=state.points[i]-centre;
                return std::hypot(static_cast<double>(p.x),static_cast<double>(p.y));
            };
            std::partial_sort(nearest.begin(),nearest.begin()+patch_size-1,nearest.end(),
                [&](int i,int j){ return distance(i)<distance(j); });
            nearest.resize(patch_size-1);
            double radius=distance(nearest.back());
            nearest.push_back(r);
            auto before=cost(state.h,state.c);
            double amount=radius*std::pow(10.0,-5.0*unit(rng)-0.2);
            const double angle=(unit(rng)-0.5)*std::pow(10.0,-4.0*unit(rng)-0.3);
            const double shear=(unit(rng)-0.5)*std::pow(10.0,-4.0*unit(rng)-0.3);
            const Objective noop{0,0};
            std::vector<std::pair<int,Point>> saved;
            bool geometry=true;
            for(int j:nearest) {
                const Point old=state.points[j];
                const Point local=old-centre;
                Point next{old.x+std::llround(amount*direction.x-angle*local.y+shear*local.x),
                           old.y+std::llround(amount*direction.y+angle*local.x-shear*local.y)};
                if(!state.move(j,next,noop,1e50,0.0)) { geometry=false; break; }
                saved.push_back({j,old});
            }
            const auto increase=cost(state.h,state.c)-before;
            if(!geometry || (increase>0 && (temperature<=0 || unit(rng)>=std::exp(-increase/temperature)))) {
                for(auto i=saved.rbegin();i!=saved.rend();++i)
                    if(!state.move(i->first,i->second,noop,1e50,0.0)) throw std::runtime_error("rollback failed");
            }
        } else {
            double t=state.sweep(r,direction,limit,cost,rng);
            if(rng()%12==0 && temperature>0.4) t=(unit(rng)-0.5)*limit;
            if(t!=0) {
                Point old=state.points[r];
                Point next={old.x+std::llround(direction.x*t),old.y+std::llround(direction.y*t)};
                state.move(r,next,cost,temperature,unit(rng));
            }
        }
        if(cost(state.h,state.c)<restart_cost) {
            restart_cost=cost(state.h,state.c);
            restart_points=state.points;
        }
        if(state.h>=cost.minimum && (state.c<best || (state.c==best && state.h>best_h))) {
            best=state.c;
            best_h=state.h;
            best_points=state.points;
            write(argv[2],best_points);
            std::cout<<"iter "<<iter<<" C="<<best<<" H="<<best_h<<std::endl;
        }
    }
}
