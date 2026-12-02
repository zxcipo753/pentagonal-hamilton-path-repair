"""Test remaining sparse layouts against prime Haar voltages and compulsory neighbours."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from functools import lru_cache
import json

here=Path(__file__).resolve().parent
src=here.parent/'exchange'

def cycle_pieces(marks,m):
    g=[set() for _ in range(30)]
    sockets=set()
    def link(a,b):g[a].add(b);g[b].add(a)
    for j,(left,right,ext) in enumerate(marks):
        used=ext
        if m&(1<<((j-1)%6)):used|=1<<left
        if m&(1<<j):
            used|=1<<right;link(5*j+right,5*((j+1)%6)+marks[(j+1)%6][0])
        rim=next(b for b in range(32) if all(((used>>c)&1)+((b>>c)&1)+((b>>((c-1)%5))&1)==2 for c in range(5)))
        for c in range(5):
            if rim>>c&1:link(5*j+c,5*j+(c+1)%5)
            if ext>>c&1:sockets.add(5*j+c)
    parts=[]
    while sockets:
        q=[min(sockets)];prev=-1;u=q[-1]
        while g[u]-{prev}:
            v,=g[u]-{prev};q.append(v);prev,u=u,v
        sockets.remove(q[0]);sockets.remove(q[-1]);parts.append(q)
    assert len(parts)==6 and parts[0][0]==2 and parts[0][-1]==3
    return parts

def parse(core):
    marks=[(1,4,12)]
    for v in core[:5]:
        a,b=map(int,v.split(','));marks.append((0,a,b))
    seg=cycle_pieces(marks,int(core[5]))
    order,orient=core[6],int(core[7])
    parts=[seg[int(y)][::-1 if orient&(1<<i) else 1] for i,y in enumerate(order)]+[seg[0][::-1]]
    pairs=[(parts[k-1][-1],parts[k][0]) for k in range(6)]
    return tuple(marks),pairs

def possible_words(marks):
    for sigma in product((1,-1),repeat=5):
        w=[4]
        for j,d in enumerate(sigma,1):
            w.append((w[-1]+d*marks[j][1])%5)
        if w[-1]==1:
            yield w,sigma

def check(marks,pairs,p,r,w,sigma,gate,detail,turn):
    def cross(b,c):return (b+pow(r,c,p))%p+p if b<p else (b-p-pow(r,c,p))%p
    def color(s):
        j,c=divmod(s,5)
        return c if j==0 else (w[j-1]+c*sigma[j-1])%5
    ring=[0]
    for c in w:ring.append(cross(ring[-1],c))
    if ring.pop()!=0 or len(set(ring))!=6:return 'not_hex'
    for j,b in enumerate(ring):
        if {cross(b,c) for c in range(5)}&set(ring)!={ring[j-1],ring[(j+1)%6]}:return 'chord'
    d=cross(0,2);y=cross(d,(2+2*gate)%5);hb=cross(0,0)
    allstubs={z for pair in pairs for z in pair}
    landing={s:cross(ring[s//5],color(s)) for s in allstubs}
    if y in ring or y==d:return 'Y_mark'
    occ=set(ring)|set(landing.values())|{y}
    expected={tuple(sorted(x)) for x in pairs}
    if any(s!=2 and b==d for s,b in landing.items()):return 'D_mark'
    if any(b in ring for b in landing.values()):return 'markmark'
    defectblock=None
    if detail[0]=='explicit':
        k,n,idx,left,right=map(int,detail[1:])
        x,z=pairs[k];c3=(2+gate)%5
        defectblock=cross(d,c3)
        if defectblock in {*ring,d,y,hb}:return 'defect_out'
        entering=(c3-turn*idx)%5;leaving=(c3+turn*(n-1-idx))%5
        near=cross(defectblock,entering);far=cross(defectblock,leaving)
        if not left and (landing[x]!=defectblock or near!=ring[x//5]):return 'left_contact'
        if not right and (landing[z]!=defectblock or far!=ring[z//5]):return 'right_contact'
        if left and (defectblock==(y if k==0 else landing[x]) or near in {*ring,d}):return 'left_space'
        if right and (defectblock==landing[z] or far in {*ring,d}):return 'right_space'
        occ.update([near,far,defectblock])
        expected.remove(tuple(sorted((x,z))))
        expected.update([tuple(sorted((x,30))),tuple(sorted((31,z)))])
    if hb in occ:return 'hole_in_O'
    cg={s:set() for s in allstubs}
    def vertex(b,c):
        if b in ring:
            j=ring.index(b)
            z=next((v for v in allstubs if v//5==j and color(v)==c),None)
            return z
        if b==defectblock:
            return 30 if c==entering else 31 if c==leaving else None
        return 50+b
    degree=Counter()
    for b in sorted(occ):
        for c in range(5):
            nb=cross(b,c)
            if nb not in occ or nb<=b:continue
            if d in (b,nb) and {b,nb} not in ({0,d},{d,y}):continue
            degree[b]+=1;degree[nb]+=1
            if b in ring and nb in ring:continue
            u,v=vertex(b,c),vertex(nb,c)
            if u is None or v is None:return 'port_extra'
            cg.setdefault(u,set()).add(v);cg.setdefault(v,set()).add(u)
    if any(degree[b]>2 for b in occ-set(ring)):return 'external_degree'
    endpoints=set(allstubs)|({30,31} if defectblock is not None else set())
    todo=set(cg)
    while todo:
        x=next(iter(todo));island={x};stack=[x]
        while stack:
            new=cg[stack.pop()]-island;island.update(new);stack.extend(new)
        todo-=island;ends=island&endpoints
        if len(ends)>2 or (len(ends)==2 and tuple(sorted(ends)) not in expected):return 'wrong_corridor'
        if not ends and all(len(cg[v])==2 for v in island):return 'orphan_cycle'
    return 'possible'

def main():
    report=[]; by_core={}
    for f in sorted(src.glob('sparse-*-unrepaired.txt')):
        for ln in f.read_text().splitlines():
            token=ln.split();core=tuple(token[:8]);detail=token[9:]
            marks,pairs=parse(core)
            words=list(possible_words(marks))
            generic=[w for w,d in words if w[:3]==w[3:]]
            assert not generic
            candidates=[]
            for p in (31,41,61):
                for r in range(2,p):
                    if pow(r,5,p)!=1:continue
                    for w,sigma in words:
                        for gate in (1,-1):
                            for turn in ((1,-1) if detail[0]=='explicit' else (1,)):
                                res=check(marks,pairs,p,r,w,sigma,gate,detail,turn)
                                if res=='possible':
                                    candidates.append((p,r,w,gate,turn))
            row={'core':' '.join(core),'detail':detail,'candidates':candidates}
            report.append(row)
            by_core.setdefault(core,[0,0,set()]); stat=by_core[core];stat[0]+=1;stat[1]+=bool(candidates);stat[2].update(c[0] for c in candidates)
    for c,(total,possible,primes) in by_core.items():print(' '.join(c),total,possible,sorted(primes))
    print('total',len(report),'passed',sum(bool(z['candidates']) for z in report))
    (here/'real-remaining-results.json').write_text(json.dumps(report,indent=1)+'\n')
if __name__=='__main__':main()
