"""Local lifting of a rotation whose pivot is a contracted first cell."""
from collections import deque


def local(length, full, contacts):
    # A,B are the two vertices just outside this cell. In the actual state
    # the A,B segment between them may be any list, in either orientation.
    A,B=length,length+1
    w=tuple(range(length))
    def adjacent(x,y):
        if y is None:return x in contacts
        return abs(x-y)==1 and x<length and y<length or set((x,y)) in ({A,0},{B,length-1},{A,B}) or full and set((x,y))=={0,length-1}
    def enc(out):
        if out==A:
            return w[::-1] if not full else w[1:]+(0,)
        return w if not full else w[-2::-1]+(length-1,)
    s=enc(A)+(A,B)
    goal=enc(B)+(B,A)
    if s[0] not in contacts or goal[0] not in contacts:
        return None,0
    q=deque([s]); pred={s:None}
    while q:
        u=q.popleft()
        if u==goal:
            ops=[]
            while pred[u] is not None:
                u0,p=pred[u]; ops.append(p); u=u0
            return ops[::-1],len(pred)
        for i,p in [(-1,None)]+list(enumerate(u[:-2])):
            if p in (A,B) or not adjacent(u[-1],p):continue
            v=u[:i+1]+u[i+1:][::-1]
            assert abs(v.index(A)-v.index(B))==1
            if v not in pred:
                pred[v]=(u,p);q.append(v)
    return None,len(pred)

if __name__=='__main__':
    for n in (2,3,4,5):
        ports=set(range(n)) if n<5 else {1,2,3}
        for no in [None,*sorted(ports)]:
            allowed=ports-{no}
            print(n,no,local(n,n==5,allowed))
