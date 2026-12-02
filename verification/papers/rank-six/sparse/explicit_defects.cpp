// Restricted two-opening search in six pentagons, with the exceptional
// real pentagon and its true D3 matching edge retained when requested.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

#ifndef PENTAGON_HAS_GRAPH
using Word = std::string;
using Mask = std::uint64_t;
using Six = std::array<int,6>;
constexpr Mask bit(int i) { return Mask{1} << i; }
#endif

struct Expanded {
    bool changeGateAtClosedCycle=false;
    bool exchangeGateBridges=false;
    std::array<Mask,48> edgeSet{};
    Mask sockets=bit(30)|bit(32),virtualSites=0;
    Word cycle;
    Expanded() = default;
    void edge(int a,int b){edgeSet[a]|=bit(b);edgeSet[b]|=bit(a);}
    void addVirtual(int v,bool socket) {
        cycle.push_back(v);virtualSites|=bit(v);
        if(socket)sockets|=bit(v);
    }
    Expanded(const Six& left,const Six& right,const Six& ord,
             int bad,int length=0,int special=0,bool pre=false,bool post=false) {
        cycle={30,31,32};
        for(int i=0;i<6;++i) {
            int b=ord[i];
            if(i!=bad||!length)addVirtual(33+i,i!=bad);
            else{
                if(pre)addVirtual(33+i,true);
                for(int j=0;j<length;++j) {
                    cycle.push_back(40+j);
                    if(j!=special && (length<5 || (j && j!=length-1)))sockets|=bit(40+j);
                }
                if(post)addVirtual(39,true);
                if(length==5)edge(40,44);
                edge(31,40+special);
            }
            int a=b?0:3,z=b?1:2;
            for(int c=0;c<5;++c) {
                cycle.push_back(5*b+(a+(a-z+5)*c)%5);
                edge(5*b+c,5*b+(c+1)%5);
                if(b && c!=left[b] && c!=right[b] && c!=a && c!=z)sockets|=bit(5*b+c);
            }
            edge(5*b+right[b],5*((b+1)%6)+left[(b+1)%6]);
        }
        for(size_t i=0;i<cycle.size();++i)edge(cycle[i],cycle[(i+1)%cycle.size()]);
    }
    using Set=std::unordered_set<Word>;
    bool expand(Set& seen,std::vector<Word>& queue)const {
        for(size_t i=0;i<queue.size();++i) {
            auto q=queue[i];
            int tip=q.back();
            if(!tip)return true;
            // The prefix openings at the two gate ports use adjacent physical
            // anchors. If the present tail closes, both circles survive a
            // rotation-only change of bridge, including after the exchange.
            if(changeGateAtClosedCycle && (q[0]==30 || q[0]==32)
                    && (edgeSet[tip]&bit(q[0]))){
                const auto gate=q.find(char(62-q[0]));
                Word next=q.substr(gate)+q.substr(0,gate);
                if(seen.insert(next).second)queue.push_back(std::move(next));
            }
            if(sockets&bit(tip)){
                Word next(q.rbegin(),q.rend());
                if(seen.insert(next).second)queue.push_back(std::move(next));
            }
            for(Mask hops=edgeSet[tip];hops;hops&=hops-1) {
                int v=__builtin_ctzll(hops);
                auto pos=q.find(char(v));if(pos>=q.size()-2)continue;
                Word next=q;std::reverse(next.begin()+pos+1,next.end());
                if(seen.insert(next).second)queue.push_back(std::move(next));
            }
        }return false;
    }
    int solve()const {
        Set seen;
        Word alternate=cycle.substr(2)+cycle.substr(0,2);
        std::vector<Word> pre{cycle,alternate},post;
        seen.insert(cycle);seen.insert(alternate);
        if(expand(seen,pre))return 0;
        for(const auto& q:pre) {
            const int n=q.size();
            if(exchangeGateBridges && (q[0]==30 || q[0]==32)){
                // Choose the missing edge of the helper at its two adjacent
                // gate ports. Its edge set now works with either bridge,
                // leaving one replacement available on the moving tail.
                int newHead=62-q[0];
                for(int i=1;i<n;++i){
                    Word a=q.substr(0,i),b=q.substr(i);
                    for(int k=0;k<2;++k){
                        if(k)std::swap(a,b);
                        for(int d=0;d<2;++d){
                            if(d)std::reverse(a.begin(),a.end());
                            if(a.front()==newHead){
                                for(int f=0;f<2;++f){
                                    if(f)std::reverse(b.begin(),b.end());
                                    if(edgeSet[a.back()]&bit(b.front())){
                                        Word next=a+b;
                                        if(seen.insert(next).second){
                                            post.clear();post.push_back(std::move(next));
                                            if(expand(seen,post))return 1;
                                        }
                                    }
                                    if(f)std::reverse(b.begin(),b.end());
                                }
                            }
                            if(d)std::reverse(a.begin(),a.end());
                        }
                    }
                }
            }
            for(int i=0;i<n-2;++i)for(int j=i+2;j<n;++j) {
                for(int sw=0;sw<2;++sw) {
                    int firstL=sw?j:i+1,firstR=sw?n-1:j-1;
                    int lastL=sw?i+1:j,lastR=sw?j-1:n-1;
                    for(int ds:{1,-1}) {
                        int u=ds>0?firstL:firstR,v=ds>0?firstR:firstL;
                        if(!(edgeSet[q[i]]&bit(q[u])))continue;
                        if(i==0 && (virtualSites&bit(q.front())) && q[u]!=q[1])continue;
                        for(int dt:{1,-1}) {
                            int w=dt>0?lastL:lastR,z=dt>0?lastR:lastL;
                            if(!(edgeSet[q[v]]&bit(q[w])))continue;
                            Word t=q.substr(0,i+1);
                            for(int m=u;m!=v+ds;m+=ds)t.push_back(q[m]);
                            for(int m=w;m!=z+dt;m+=dt)t.push_back(q[m]);
                            if(!seen.insert(t).second)continue;
                            post.clear();post.push_back(std::move(t));
                            if(expand(seen,post))return 1;
                        }
                    }
                }
            }
        }
        return 2;
    }
};

#ifndef PENTAGON_DEFECT_LIBRARY_ONLY
int main(int argc,char**argv) {
    if(argc!=6){std::cerr<<"usage: explicit_defects clean.tsv startmask endmask results.tsv summary.txt\n";return 64;}
    const int start=std::atoi(argv[2]),stop=std::atoi(argv[3]);
    std::ifstream input(argv[1]);std::ofstream out(argv[4]),summary(argv[5]);
    if(!input||!out||!summary)return 1;
    out<<"mask\torder\tcorridor\tlength\tport\tleft_virtual\tright_virtual\tminimum_exchanges\n";
    std::array<long,3> weak{},full{};
    std::array<long,6> bads{};
    std::string line;std::getline(input,line);
    while(std::getline(input,line)) {
        int mask;std::string ord;
        std::istringstream parse(line);parse>>mask>>ord;
        if(mask<start || mask>=stop)continue;
        Six l{1},r{4},order{};
        int digits=mask;
        for(int b=1;b<6;++b){int d=digits%6;digits/=6;l[b]=2+d/2;r[b]=2+(l[b]-2+d%2+1)%3;}
        for(int i=0;i<6;++i)order[i]=ord[i]-'0';
        for(int k=0;k<6;++k){
            int val=Expanded(l,r,order,k).solve();++weak[val];
            if(val<2)continue;
            ++bads[k];
            for(int len=3;len<=5;++len)for(int p=1;p+1<len;++p)
            for(int a=0;a<=1;++a)for(int b=0;b<=1;++b){
                if(k==0&&!a)continue;
                int v=Expanded(l,r,order,k,len,p,a,b).solve();++full[v];
                out<<mask<<'\t'<<ord<<'\t'<<k<<'\t'<<len<<'\t'<<p<<'\t'<<a<<'\t'<<b<<'\t'<<v<<'\n';
                if(v==2 && full[v]==1) {
                    std::cout<<"FIRST MISS "<<mask<<" "<<ord<<" "<<k<<" "<<len<<" "<<p<<" "<<a<<" "<<b<<std::endl;
                }
            }
        }
    }
    summary<<start<<" "<<stop<<" weak(rot/exc/miss) ";
    for(long n:weak)summary<<n<<" ";
    summary<<" weak misses by corridor ";for(long n:bads)summary<<n<<" ";
    summary<<" expanded(rot/exc/miss) ";for(long n:full)summary<<n<<" ";summary<<"\n";
}
#endif
