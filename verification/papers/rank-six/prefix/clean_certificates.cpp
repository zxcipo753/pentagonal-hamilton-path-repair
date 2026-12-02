// Produce replay words for every trapped normalized core already classified
// by all_portals.cpp. Graph coordinates and its protected-tail test are shared.
#define main portal_classification_main
#include "../sparse/all_portals.cpp"
#undef main
#include <sstream>

struct ReplayNode {
    Word path;
    int parent;
    int operation;
};

struct Generator {
    const Graph& g;
    std::unordered_set<Word> seen;
    std::vector<ReplayNode> nodes;

    int insert(const Word& q, int parent, int op) {
        if (!seen.insert(q).second) return -1;
        nodes.push_back({q,parent,op});
        return static_cast<int>(nodes.size())-1;
    }

    int orbit(int first) {
        if (first<0) return -1;
        for (int i=first;i<static_cast<int>(nodes.size());++i) {
            const Word q=nodes[i].path;
            const int last=q.back();
            if (last==0) return i;
            if (g.sockets&bit(last)) insert(Word(q.rbegin(),q.rend()),i,90);
            for (Mask hop=g.adj[last];hop;hop &= hop-1) {
                const int pivot=__builtin_ctzll(hop);
                const auto j=q.find(static_cast<char>(pivot));
                if (j>=q.size()-2) continue;
                Word next=q; std::reverse(next.begin()+j+1,next.end());
                insert(next,i,pivot);
            }
        }
        return -1;
    }

    int generate() {
        if(int end=orbit(insert(g.path,-1,-1));end>=0)return end;
        const int count=static_cast<int>(nodes.size());
        for(int id=0;id<count;++id) {
            const Word q=nodes[id].path;
            const int n=static_cast<int>(q.size());
            for(int i=0;i<n-2;++i) for(int j=i+2;j<n;++j) {
                for(int sw=0;sw<2;++sw) {
                    Word u=sw?q.substr(j):q.substr(i+1,j-i-1);
                    Word v=sw?q.substr(i+1,j-i-1):q.substr(j);
                    for(int rev_u=0;rev_u<2;++rev_u) {
                        if(rev_u)std::reverse(u.begin(),u.end());
                        if(!(g.adj[q[i]]&bit(u.front())))continue;
                        if(q.front()>=33 && i==0 && u.front()!=q[1])continue;
                        for(int rev_v=0;rev_v<2;++rev_v) {
                            const int lead=rev_v?v.back():v.front();
                            if(!(g.adj[u.back()]&bit(lead)))continue;
                            const auto tail=rev_v?Word(v.rbegin(),v.rend()):v;
                            const int op=1000+8*(64*i+j)+4*sw+2*rev_u+rev_v;
                            if(int end=orbit(insert(q.substr(0,i+1)+u+tail,id,op));end>=0)return end;
                        }
                    }
                }
            }
        }
        return -1;
    }
};

int main(int argc,char**argv) {
    if(argc!=3)return 2;
    std::ifstream list(argv[1]);
    std::ofstream out(argv[2]);
    if(!list||!out)return 2;
    std::string line;std::getline(list,line);
    unsigned ct=0,used=0,longest=0;
    while(std::getline(list,line)) {
        std::istringstream row(line);
        int mask,marks,expected;
        std::string ord;
        if(!(row>>mask>>ord>>marks>>expected) || ord.size()!=6 || marks!=6)return 3;
        Six l{1},r{4},order{};
        int code=mask;
        for(int b=1;b<6;++b) {
            const int h=code%6;code/=6;l[b]=2+h/2;r[b]=2+(l[b]-2+h%2+1)%3;
        }
        for(int i=0;i<6;++i)order[i]=ord[i]-'0';
        Graph g(l,r,order);
        if(g.fixed_orbit()!=5)return 4;
        Generator gen{g};int id=gen.generate();
        if(id<0)return 5;
        std::vector<int> ops;int swaps=0;
        while(gen.nodes[id].parent!=-1) {
            const int op=gen.nodes[id].operation;
            if(op>=1000)++swaps;
            ops.push_back(op);id=gen.nodes[id].parent;
        }
        if(swaps!=expected)return 6;
        out<<mask<<" "<<ord;
        for(auto it=ops.rbegin();it!=ops.rend();++it)out<<" "<<*it;
        out<<"\n";++ct;used+=swaps;longest=std::max(longest,static_cast<unsigned>(ops.size()));
    }
    std::cout<<ct<<" verified classifications, "<<used<<" exchanges, longest replay "<<longest<<"\n";
}
