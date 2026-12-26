import re,sys
S=''  # outputs of: CHECKERS_SMT_TIME=1 ckc check --no-cache FILE > OUT 2>&1
def load(o):
    r=[]
    for l in open(S+o):
        m=re.match(r'smt +(\d+) ms +(\d+) bytes +(\S+) rlimit +(\d+) used +(\d+) (.*)',l)
        if m: r.append((m[6],int(m[5]),m[3],int(m[2])))
    return r
from collections import defaultdict
base=load(sys.argv[1])
def by(r):
    d=defaultdict(list)
    for g,u,a,b in r: d[g].append(u)
    return d
def tot(r): return len(r),sum(x[1] for x in r),max(x[1] for x in r),sum(x[2]=='unknown' for x in r),sum(x[3] for x in r)
print('%-14s %6s %12s %10s %5s %12s'%('','queries','work','dearest','unkn','bytes'))
print('%-14s %6d %12d %10d %5d %12d'%((sys.argv[1],)+tot(base)))
for o in sys.argv[2:]:
    r=load(o); print('%-14s %6d %12d %10d %5d %12d'%((o,)+tot(r)))
    a,b=by(base),by(r); ch=[]
    for g in set(a)|set(b):
        x,y=sorted(a.get(g,[])),sorted(b.get(g,[]))
        if x!=y: ch.append((sum(y)-sum(x),len(x),len(y),sum(x),sum(y),g))
    ch.sort()
    up=[c for c in ch if c[0]>0]; dn=[c for c in ch if c[0]<0]
    print('   dearer %d (+%d), cheaper %d (%d)'%(len(up),sum(c[0] for c in up),len(dn),sum(c[0] for c in dn)))
    for c in dn[:4]+up[-5:]: print('   %+9d  n %d→%d  %d→%d  %s'%(c[0],c[1],c[2],c[3],c[4],c[5][:110]))
