// Enumerate the two possible shield openings with one or two sparse sites.
// Each exterior matching stub is an endpoint of one of six interior paths.
// Ordering and orienting those paths determines the exterior corridors.
#define main nonsparse_layout_driver
#include "../sparse/all_portals.cpp"
#undef main
#include <map>

struct Local {
    int left,right,ext;
};
using Layout=std::array<Local,6>;

static int ones(int n){return __builtin_popcount(static_cast<unsigned>(n));}

// Solve the degree equations for the five rim edges with a prescribed set
// of active matching edges. Exterior ports are accounted for as matching stubs.
int rim_mask(int selected){
    for(int rim=0;rim<32;++rim){
        bool good=true;
        for(int j=0;j<5 && good;++j)
            good=((selected>>j&1)+(rim>>j&1)+(rim>>((j+4)%5)&1)==2);
        if(good)return rim;
    }
    return -1;
}

struct Pieces {
    std::array<Word,6> paths;
    bool good=false;
    Pieces(const Layout& marks,int sides){
        std::array<Mask,30> net{};
        Mask ports=0;
        auto edge=[&](int a,int b){net[a]|=bit(b);net[b]|=bit(a);};
        for(int j=0;j<6;++j){
            auto mark=marks[j];
            int selected=mark.ext;
            if(sides&(1<<((j+5)%6)))selected|=1<<mark.left;
            if(sides&(1<<j)){
                selected|=1<<mark.right;
                edge(5*j+mark.right,5*((j+1)%6)+marks[(j+1)%6].left);
            }
            int rim=rim_mask(selected);
            if(rim<0)return;
            for(int c=0;c<5;++c){
                if(rim&(1<<c))edge(5*j+c,5*j+(c+1)%5);
                if(mark.ext&(1<<c))ports|=bit(5*j+c);
            }
        }
        if(__builtin_popcountll(ports)!=12)return;
        Mask visited=0;
        int count=0;
        while(ports&~visited){
            int v=__builtin_ctzll(ports&~visited),last=-1;
            if(count==6)return;
            Word& run=paths[count++];
            for(;;){
                if(visited&bit(v))return;
                run.push_back(v);visited|=bit(v);
                Mask exits=net[v];
                if(last>=0)exits&=~bit(last);
                if(!exits)break;
                if(exits&(exits-1))return;
                last=v;v=__builtin_ctzll(exits);
            }
        }
        good=count==6 && visited==bit(30)-1;
    }
};

Graph skeleton(const Layout& marks) {
    Six tmp{1,2,3,4,5,0},left{},right{};
    Graph g(left,right,tmp);
    g.adj={};g.path.clear();g.sockets=bit(30)|bit(32);
    for(int j=0;j<6;++j){
        auto m=marks[j];
        for(int c=0;c<5;++c){
            g.edge(5*j+c,5*j+(c+1)%5);
            if(j && c!=m.left && c!=m.right && !(m.ext&(1<<c)))g.sockets|=bit(5*j+c);
        }
        g.edge(5*j+m.right,5*((j+1)%6)+marks[(j+1)%6].left);
    }
    return g;
}

bool other_cycle(const Pieces& other,const std::array<int,30>& mate){
    int partner[30]{};
    for(const auto& run:other.paths){partner[(int)run.front()]=run.back();partner[(int)run.back()]=run.front();}
    int v=2,steps=0;
    do {v=mate[partner[v]];++steps;}while(v!=2 && steps<7);
    return steps==6;
}

struct Search{
    long groups=0,closed=0,tried=0,retained=0;
    long filter[6]{},hits[3]{};
    std::ofstream output;
    int sparseCount,maxGroups;
    bool probe;
    Search(int count,int limit,bool probeMode,const std::string& file)
      :output(file),sparseCount(count),maxGroups(limit),probe(probeMode){}
    void run(const Layout& m,int sides) {
        if(maxGroups>0 && groups>=maxGroups)return;
        Pieces seg(m,sides),other(m,sides^63);
        if(!seg.good||!other.good)return;
        ++groups;
        // The zero-side shield run is its own piece, with endpoints 2 and 3.
        if(seg.paths[0].front()!=2 || seg.paths[0].back()!=3)std::abort();
        std::reverse(seg.paths[0].begin(),seg.paths[0].end());
        Graph base=skeleton(m);
        std::array<int,5> order{1,2,3,4,5};
        do{
            for(int orient=0;orient<32;++orient){
                Graph g=base;
                g.path={30,31,32};
                std::array<int,30> mate{};
                int previous=2;
                for(int i=0;i<6;++i){
                    Word part=seg.paths[i<5?order[i]:0];
                    if(i<5 && (orient&(1<<i)))std::reverse(part.begin(),part.end());
                    mate[previous]=part.front();mate[(int)part.front()]=previous;
                    previous=part.back();
                    g.path.push_back(33+i);g.path+=part;
                }
                ++tried;
                if(!other_cycle(other,mate))continue;
                ++closed;
                for(size_t i=0;i<g.path.size();++i)g.edge(g.path[i],g.path[(i+1)%g.path.size()]);
                int val=g.fixed_orbit();++filter[val];
                if(val<4)continue;
                ++retained;
                int result=2;
                if(probe){
                    // No use of D3 or any corridor socket. This suffices
                    // whenever it returns 0/1, for either gate opening.
                    result=g.solve();
                    if(result){std::rotate(g.path.begin(),g.path.begin()+2,g.path.end());result=std::min(result,g.solve());}
                    ++hits[result];
                }
                if(!probe || result==2){
                    for(int j=1;j<6;++j)output<<m[j].right<<','<<m[j].ext<<' ';
                    output<<sides<<' ';
                    for(int t:order)output<<t;
                    output<<' '<<orient<<' '<<val<<'\n';
                }
            }
        }while(std::next_permutation(order.begin(),order.end()));
    }
    void local(Layout& marks,int j,int sparse,int saturated,int sides){
        if(maxGroups>0 && groups>=maxGroups)return;
        if(j==6){run(marks,sides);return;}
        for(int r=1;r<=2;++r){
            int take=sparse&(1<<j)?1:saturated&(1<<j)?3:2;
            for(int ext=1;ext<32;++ext){
                if(ones(ext)!=take || (ext&1) || (ext&(1<<r)))continue;
                marks[j]={0,r,ext};
                local(marks,j+1,sparse,saturated,sides);
            }
        }
    }
    void enumerate(){
        Layout marks{};marks[0]={1,4,(1<<2)|(1<<3)};
        for(int sparse=2;sparse<64;sparse+=2)for(int sat=2;sat<64;sat+=2){
            if(ones(sparse)!=sparseCount || ones(sat)!=sparseCount || (sparse&sat))continue;
            for(int m=0;m<32;m+=2){
                int parity=m^(((m<<1)&63)|(m>>5));
                if(parity!=(sparse|sat))continue;
                local(marks,1,sparse,sat,m);
            }
        }
        std::cout<<"sparse "<<sparseCount<<" groups "<<groups<<" orderings "<<tried
            <<" both closed "<<closed<<" fixed filter";
        for(auto x:filter)std::cout<<" "<<x;
        std::cout<<" retained "<<retained<<" plain-core hits";
        for(auto x:hits)std::cout<<" "<<x;
        std::cout<<std::endl;
    }
};

#ifndef PENTAGON_SPARSE_LIBRARY_ONLY
int main(int argc,char**argv){
    if(argc!=5)return 64;
    Search work(std::atoi(argv[1]),std::atoi(argv[2]),std::atoi(argv[3]),argv[4]);
    work.enumerate();
}
#endif
