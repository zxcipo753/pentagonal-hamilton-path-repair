// Enumerate normalized nonsparse six-block layouts with arbitrary side labels.
// The coloured matching joins a right port to the next block's left port.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>

using Word = std::string;
using Mask = std::uint64_t;
using Six = std::array<int,6>;
constexpr Mask bit(int i) { return Mask{1} << i; }

struct Graph {
    std::array<Mask,39> adj{};
    Mask sockets = bit(30)|bit(31)|bit(32);
    Word path;
    void edge(int a,int b){adj[a]|=bit(b);adj[b]|=bit(a);}
    Graph(const Six& l,const Six& r,const Six& order) {
        path.push_back(30);path.push_back(31);path.push_back(32);
        for(int i=0;i<6;++i) {
            const int b=order[i];
            path.push_back(33+i);
            sockets |= bit(33+i);
            const int in=b?0:3, out=b?1:2;
            for(int j=0;j<5;++j) {
                path.push_back(5*b+(in+(in-out+5)*j)%5);
                edge(5*b+j,5*b+(j+1)%5);
                if(b && j!=l[b] && j!=r[b] && j!=in && j!=out) sockets |= bit(5*b+j);
            }
            edge(5*b+r[b],5*((b+1)%6)+l[(b+1)%6]);
        }
        for(int k=1;k<int(path.size());++k) edge(path[k-1],path[k]);
        edge(path.back(),path.front());
    }
    int fixed_orbit() const {
        std::vector<Word> states{path.substr(2)};
        std::unordered_set<Word> seen{states.front()};
        unsigned marks=0;
        for(size_t i=0;i<states.size();++i) {
            Word q=states[i];int a=q.back();
            if(a>=33)return 0;
            if(a==0)return 1;
            if(a>=30)return 3;
            if(sockets&bit(a))return 2;
            marks|=1u<<(a/5);
            for(Mask hops=adj[a];hops;hops&=hops-1) {
                int b=__builtin_ctzll(hops);
                const auto j=q.find(static_cast<char>(b));
                if(j>=q.size()-2)continue;
                Word next=q;std::reverse(next.begin()+j+1,next.end());
                if(seen.insert(next).second)states.push_back(std::move(next));
            }
        }
        return marks==63 ? 5 : 4;
    }
    bool orbit(const Word& s,std::unordered_set<Word>& seen,std::vector<Word>& states) const {
        states.clear();
        if(!seen.insert(s).second)return false;
        states.push_back(s);
        for(size_t i=0;i<states.size();++i) {
            Word q=states[i];
            int a=q.back();
            if(a==0)return true;
            if(sockets&bit(a)) {
                Word next(q.rbegin(),q.rend());
                if(seen.insert(next).second)states.push_back(std::move(next));
            }
            for(Mask hops=adj[a];hops;hops&=hops-1) {
                int b=__builtin_ctzll(hops);
                const auto j=q.find(static_cast<char>(b));
                if(j>=q.size()-2)continue;
                Word next=q;std::reverse(next.begin()+j+1,next.end());
                if(seen.insert(next).second)states.push_back(std::move(next));
            }
        }
        return false;
    }
    int solve() const {
        std::unordered_set<Word> seen;
        std::vector<Word> pre,post;
        if(orbit(path,seen,pre))return 0;
        for(const Word& q:pre) {
            int n=q.size();
            // If the root is inside a contracted corridor, its first connection
            // must stay fixed. No cut is allowed at the first arc in this case
            // unless its original neighbour is restored by reconnection.
            for(int i=0;i<n-2;++i) for(int j=i+2;j<n;++j) {
                int a=q[i], b=q[i+1],c=q[j-1],d=q[j],x=q.back();
                for(int sw=0;sw<2;++sw) {
                    std::array<int,2> u=sw?std::array<int,2>{d,x}:std::array<int,2>{b,c};
                    std::array<int,2> v=sw?std::array<int,2>{b,c}:std::array<int,2>{d,x};
                    for(int e=0;e<2;++e) {
                        if(!(adj[a]&bit(u[e])))continue;
                        if(q.front()>=33 && i==0 && u[e]!=q[1])continue;
                        for(int f=0;f<2;++f) {
                            if(!(adj[u[1-e]]&bit(v[f])))continue;
                            Word first=sw?q.substr(j):q.substr(i+1,j-i-1);
                            Word second=sw?q.substr(i+1,j-i-1):q.substr(j);
                            if(e)std::reverse(first.begin(),first.end());
                            if(f)std::reverse(second.begin(),second.end());
                            Word next=q.substr(0,i+1)+first+second;
                            if(orbit(next,seen,post))return 1;
                        }
                    }
                }
            }
        }
        return 2;
    }
};

int main(int argc,char**argv) {
    if(argc==2 && std::string(argv[1])=="--sample") {
        int mask; std::string ord;
        while(std::cin>>mask>>ord) {
            int code=mask; Six l{1},r{4},order{};
            for(int b=1;b<6;++b) {
                int d=code%6;code/=6;l[b]=2+d/2;r[b]=2+(l[b]-2+d%2+1)%3;
            }
            for(int i=0;i<6;++i)order[i]=ord[i]-'0';
            Graph g(l,r,order);
            std::cout<<g.fixed_orbit()<<" "<<g.solve()<<"\n";
        }
        return 0;
    }
    int start=argc>1?std::atoi(argv[1]):0;
    int stop=argc>2?std::atoi(argv[2]):7776;
    std::ofstream record;
    if(argc>3) {
        record.open(argv[3]);
        if(!record){std::cerr<<"Cannot open TSV output\n";return 1;}
        record<<"mask\torder\tfixed_tail_mark_count\tminimum_exchanges_in_model\n";
    }
    std::array<long,6> filter{};
    std::array<std::array<long,3>,2> results{};
    Six l{1},r{4};
    for(int mask=start;mask<stop;++mask) {
        int code=mask;
        for(int b=1;b<6;++b) {
            int d=code%6;code/=6;
            l[b]=2+d/2;
            r[b]=2+(l[b]-2+d%2+1)%3;
        }
        Six order{1,2,3,4,5,0};
        do {
            Graph g(l,r,order);
            const int k=g.fixed_orbit();++filter[k];
            if(k>=4) {
                int v=g.solve();
                if(record.is_open()){
                    record<<mask<<"\t";
                    for(int b:order)record<<b;
                    record<<(k==5?"\t6\t":"\t<6\t");
                    if(v<2)record<<v;else record<<"unrepaired";
                    record<<"\n";
                }
                if(v==2 && results[k-4][2]<4) {
                    std::cout<<"miss "<<k<<" "<<mask<<" ";
                    for(int x:order)std::cout<<x;
                    std::cout<<std::endl;
                }
                ++results[k-4][v];
            }
        }while(std::next_permutation(order.begin(),order.begin()+5));
    }
    std::cout<<"masks "<<start<<".."<<stop<<" filter(corridor,F0,private,D,fewer,all):";
    for(auto n:filter)std::cout<<" "<<n;
    for(int i=0;i<2;++i){
        std::cout<<(i?" all:":" fewer:");
        for(auto n:results[i])std::cout<<" "<<n;
    }
    std::cout<<std::endl;
    return 0;
}
