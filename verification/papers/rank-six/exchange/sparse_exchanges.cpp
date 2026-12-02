// Finish the finite test on sparse cores surviving the opaque-corridor test.
#define PENTAGON_SPARSE_LIBRARY_ONLY
#include "sparse_layouts.cpp"
#define PENTAGON_HAS_GRAPH
#define PENTAGON_DEFECT_LIBRARY_ONLY
#include "../sparse/explicit_defects.cpp"

struct Case {
    Layout marks;
    std::array<Word,6> tail;
    explicit Case(std::string row){
        std::istringstream in(row);
        marks[0]={1,4,12};
        for(int i=1;i<6;++i){
            char comma;
            int right,exterior;
            in>>right>>comma>>exterior;
            if(comma!=',')std::abort();
            marks[i]={0,right,exterior};
        }
        int sides,orientation,classified;
        std::string order;
        in>>sides>>order>>orientation>>classified;
        Pieces seg(marks,sides);
        if(!in || !seg.good || order.size()!=5)std::abort();
        std::reverse(seg.paths[0].begin(),seg.paths[0].end());
        for(int i=0;i<6;++i){
            tail[i]=seg.paths[i<5?order[i]-'0':0];
            if(i<5 && (orientation&(1<<i)))std::reverse(tail[i].begin(),tail[i].end());
        }
    }
    Expanded graph(int bad,int length=0,int defect=0,bool left=false,bool right=false)const{
        Expanded g;
        if(bad<0)g.sockets|=bit(31);
        for(int j=0;j<6;++j){
            auto m=marks[j];
            for(int c=0;c<5;++c){
                g.edge(5*j+c,5*j+(c+1)%5);
                if(j && c!=m.left && c!=m.right && !(m.ext&(1<<c)))g.sockets|=bit(5*j+c);
            }
            g.edge(5*j+m.right,5*((j+1)%6)+marks[(j+1)%6].left);
        }
        g.cycle={30,31,32};
        for(int i=0;i<6;++i){
            if(i!=bad || !length)g.addVirtual(33+i,i!=bad);
            else{
                if(left)g.addVirtual(33+i,true);
                for(int j=0;j<length;++j){
                    g.cycle.push_back(40+j);
                    if(j!=defect && (length<5 || (j && j!=length-1)))g.sockets|=bit(40+j);
                }
                if(right)g.addVirtual(39,true);
                if(length==5)g.edge(40,44);
                g.edge(31,40+defect);
            }
            g.cycle+=tail[i];
        }
        for(size_t k=0;k<g.cycle.size();++k)g.edge(g.cycle[k],g.cycle[(k+1)%g.cycle.size()]);
        return g;
    }
};

#ifndef PENTAGON_SPARSE_BUDGET_LIBRARY_ONLY
int main(int argc,char**argv){
    if(argc!=4)return 64;
    std::ifstream file(argv[1]);std::ofstream misses(argv[2]);
    int limit=std::atoi(argv[3]),rows=0;
    long results[3][3]{};
    std::string line;
    while(std::getline(file,line) && (limit==0 || rows<limit)){
        ++rows;
        Case item(line);
        int clean=item.graph(-1).solve();++results[0][clean];
        if(clean==2)misses<<line<<" clean"<<std::endl;
        for(int k=0;k<6;++k){
            int weak=item.graph(k).solve();++results[1][weak];
            if(weak!=2)continue;
            for(int len=3;len<=5;++len)for(int port=1;port<len-1;++port)
                for(int left=0;left<=1;++left)for(int right=0;right<=1;++right){
                    if(k==0 && !left)continue;
                    int value=item.graph(k,len,port,left,right).solve();
                    ++results[2][value];
                    if(value==2)misses<<line<<" explicit "<<k<<" "<<len<<" "<<port<<" "<<left<<" "<<right<<std::endl;
                }
        }
    }
    std::cout<<"rows "<<rows;
    const char* names[]={"clean","weak","expanded"};
    for(int j=0;j<3;++j){
        std::cout<<" "<<names[j];
        for(long n:results[j])std::cout<<" "<<n;
    }
    std::cout<<std::endl;
}
#endif
