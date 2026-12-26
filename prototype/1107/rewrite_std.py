import re,os,shutil,sys
S=os.environ['OUT']  # where the rewritten copies of std go
SRC='stdlib'  # run from the repository's root
def fresh(n):
    d=f'{S}/std-{n}'
    if os.path.exists(d): shutil.rmtree(d)
    shutil.copytree(SRC,d, ignore=shutil.ignore_patterns('.checkers')); return d
def ed(d,f,pairs):
    p=f'{d}/{f}'; s=open(p).read()
    for a,b in pairs:
        assert s.count(a)==1,(f,s.count(a),a[:90]); s=s.replace(a,b)
    open(p,'w').write(s)
def cutlemma(d,f,names):
    p=f'{d}/{f}'; s=open(p).read()
    for n in names:
        m=re.search(r'\n(#[^\n]*\n)*(export |internal )?lemma '+n+r' [^\n]*\n([ ]+[^\n]*\n|\n(?=    ))*',s); assert m,n
        s=s[:m.start()]+'\n'+s[m.end():]
    open(p,'w').write(s)
def nohave(d,f,rx):
    "drop `have` lines; a block left empty gets `auto`"
    p=f'{d}/{f}'; L=open(p).read().split('\n'); out=[]; n=0
    for l in L:
        if re.match(r'\s*have '+rx+r'\b',l): n+=1; out.append(('X',l)); continue
        out.append(('',l))
    res=[]
    ind=lambda l: len(l)-len(l.lstrip())
    for k,(t,l) in enumerate(out):
        if t!='X': res.append(l); continue
        # first of its block and nothing else follows at its indentation
        i=ind(l); others=False
        for dr in (-1,1):
            j=k+dr
            while 0<=j<len(out) and out[j][1].strip() and ind(out[j][1])>=i:
                if ind(out[j][1])==i and out[j][0]!='X': others=True
                j+=dr
        if not others and not any(o[0]=='X' and ind(o[1])==i for o in out[k-1:k]): res.append(' '*i+'auto')
    open(p,'w').write('\n'.join(res)); return n
fresh('base')
d=fresh('slice')
ed(d,'collection/array.ck',[("export fn slice xs i j -> r : xs~Array a, i~Nat, j~Nat, i <= j, j <= len xs, r~Array a, len r == j - i","export fn slice xs i j -> r : xs~Array a, i~Nat, j~Nat, i <= j, j <= len xs, r~Array a, len r == j - i,\n                              forall k : k~Nat, k < j - i, r[k] == xs[i + k]")])
cutlemma(d,'collection/array.ck',['slice_at'])
print('slice',nohave(d,'collection/array.ck','slice_at'),nohave(d,'string.ck','array.slice_at'))
d=fresh('bytes')
ed(d,'bytes.ck',[("r~Bytes, len r == j - i\n","r~Bytes, len r == j - i, forall k : k~Nat, k < j - i, r[k] == src[i + k]\n")])
cutlemma(d,'bytes.ck',['slice_at'])
print('bytes',nohave(d,'bytes.ck','slice_at'))
d=fresh('fill')
ed(d,'collection/array.ck',[
("                      q~Array (Seq.Elem s), len q == len r\n","                      q~Array (Seq.Elem s), len q == len r,\n                      forall k : k~Nat, k < len r, q[k] == (if k < i then r[k] else at (list.from xs) (k - i))\n"),
("export fn from xs -> r : Seq s, xs~s, r~Array (Seq.Elem s), len r == Seq.len xs\n","export fn from xs -> r : Seq s, xs~s, r~Array (Seq.Elem s), len r == Seq.len xs,\n                         forall k : k~Nat, k < len r, r[k] == at (list.from xs) k\n"),
])
cutlemma(d,'collection/array.ck',['fill_at','from_at'])
ed(d,'collection/array.ck',[('\nfn at l k -> x','\nexport fn at l k -> x'),('if i > 0 then have from_at xs (i - 1) else auto','auto')])
print('fill',nohave(d,'collection/array.ck','fill_at'),nohave(d,'collection/array.ck','from_at'))
d=fresh('set')  # with CHECKERS_SET_FORALL=1
ed(d,'collection/array.ck',[("r~Array a, len r == len xs, r[i] == x\n","r~Array a, len r == len xs, r[i] == x,\n                            forall k : k~Nat, k < len xs, k != i, r[k] == xs[k]\n")])
d=fresh('elems')
ed(d,'collection/array.ck',[
("export fn repeat n x -> r : n~Nat, x~a, r~Array a, len r == n","export fn repeat n x -> r : n~Nat, x~a, r~Array a, len r == n, forall k : k~Nat, k < n, r[k] == x"),
("export fn reverse xs -> r : xs~Array a, r~Array a, len r == len xs","export fn reverse xs -> r : xs~Array a, r~Array a, len r == len xs, forall k : k~Nat, k < len xs, r[k] == xs[len xs - 1 - k]"),
("r~Array a, len r == n\n    __builtin\n\n# The signatures","r~Array a, len r == n, forall k : k~Nat, k < n, r[k] == f k\n    __builtin\n\n# The signatures"),
])
cutlemma(d,'collection/array.ck',['repeat_at','reverse_at','init_at'])
d=fresh('reverse')
ed(d,'collection/list.ck',[
("export transparent fn reverse xs -> ys : xs~List a, ys~List a, len ys == len xs\n    have len_rev_onto xs []\n","export transparent fn reverse xs -> ys : xs~List a, ys~List a, len ys == len xs, forall y : y~a, contains ys y == contains xs y\n    have len_rev_onto xs []\n    have contains_rev_all xs\n"),
("# Reversing doesn't change which","# Reversing doesn't change which elements a list has, as `reverse` promises.\nlemma contains_rev_all xs : xs~List a\n    ensures forall y : y~a, contains (reverse_onto xs []) y == contains xs y\n    proof\n        have contains_rev_onto xs [] y\n\n# Reversing doesn't change which"),
])
cutlemma(d,'collection/list.ck',['contains_reverse'])
print('reverse',nohave(d,'collection/set.ck','list.contains_reverse'),nohave(d,'json.ck','list.contains_reverse'))
# treap, set, map
d=fresh('keys')
ed(d,'collection/treap.ck',[
("internal fn insert x d t -> r : Ord k, Hash k, x~k, d~v, t~Tree k v, r~Tree k v\n    let u = root t\n    have root_ok t\n    have ins_ok x d u None None None\n",
 "internal fn insert x d t -> r : Ord k, Hash k, x~k, d~v, t~Tree k v, r~Tree k v,\n                                forall w : w~k, get w r == if w == x then Some d else get w t\n    let u = root t\n    have root_ok t\n    have ins_ok x d u None None None\n    have insert_get x d t\n"),
("internal fn remove x t -> r : Ord k, Hash k, x~k, t~Tree k v, r~Tree k v\n    if has x t\n        let u = root t\n        have root_ok t\n        have del_ok x u None None None\n",
 "internal fn remove x t -> r : Ord k, Hash k, x~k, t~Tree k v, r~Tree k v,\n                              forall w : w~k, get w r == if w == x then None else get w t\n    have has_get x t\n    if has x t\n        let u = root t\n        have root_ok t\n        have del_ok x u None None None\n        have remove_get x t\n"),
])
s=open(d+'/collection/treap.ck').read()
a=s.index("# `insert y d t` has `d` at `y`"); b=s.index("# Putting in a key that isn't there")
s=s[:a]+"""# What `insert` promises, of the tree it makes.
lemma insert_get y d t : Ord k, Hash k, y~k, d~v, t~Tree k v, ok (ins y d (hash y) (root t)) None None None
    ensures forall x : x~k, get x (make (ins y d (hash y) (root t))) == if x == y then Some d else get x t
    proof
        have root_ok t
        have get_root x t
        have get_make x (ins y d (hash y) (root t))
        have ins_get x y d (root t) None None None

# What `remove` promises, of the tree it makes.
lemma remove_get y t : Ord k, Hash k, y~k, t~Tree k v, ok (del y (root t)) None None None
    ensures forall x : x~k, get x (make (del y (root t))) == if x == y then None else get x t
    proof
        have root_ok t
        have get_root x t
        have get_make x (del y (root t))
        have del_get x y (root t) None None None

"""+s[b:]
open(d+'/collection/treap.ck','w').write(s)
print('get_insert',nohave(d,'collection/treap.ck','get_insert'),nohave(d,'collection/set.ck',r'treap\.get_(insert|remove)'),nohave(d,'collection/map.ck',r'treap\.get_(insert|remove)'))
d2=f'{S}/std-treap'
if os.path.exists(d2): shutil.rmtree(d2)
shutil.copytree(d,d2)
ed(d,'collection/map.ck',[
("export fn insert key d m -> r : Ord k, Hash k, key~k, d~v, m~Map k v, r~Map k v\n","export fn insert key d m -> r : Ord k, Hash k, key~k, d~v, m~Map k v, r~Map k v,\n                                forall j : j~k, lookup j r == if j == key then Some d else lookup j m\n"),
("export fn remove key m -> r : Ord k, Hash k, key~k, m~Map k v, r~Map k v\n","export fn remove key m -> r : Ord k, Hash k, key~k, m~Map k v, r~Map k v,\n                              forall j : j~k, lookup j r == if j == key then None else lookup j m\n"),
])
cutlemma(d,'collection/map.ck',['lookup_insert','lookup_remove'])
ed(d,'collection/map.ck',[('Some d -> have lookup_insert j key d m','Some d -> auto'),('None   -> have lookup_remove j key m','None   -> auto')])
print('map',nohave(d,'collection/map.ck','lookup_insert'),nohave(d,'collection/map.ck','lookup_remove'))

# set too
ed(d,'collection/set.ck',[
("export fn insert x s -> r : Ord a, Hash a, x~a, s~Set a, r~Set a\n    if","export fn insert x s -> r : Ord a, Hash a, x~a, s~Set a, r~Set a,\n                            forall w : w~a, member w r == (w == x or member w s)\n    have inserted x s\n    if"),
("export fn remove x s -> r : Ord a, Hash a, x~a, s~Set a, r~Set a\n","export fn remove x s -> r : Ord a, Hash a, x~a, s~Set a, r~Set a,\n                            forall w : w~a, member w r == (w != x and member w s)\n    have removed x s\n"),
("# `insert y s` has the elements of `s` and `y`.\n","""# What `insert` promises, of its tree.
lemma inserted x s : Ord a, Hash a, x~a, s~Set a
    ensures forall w : w~a, treap.has w (treap.insert x () (tree s)) == (w == x or treap.has w (tree s))
    proof
        have treap.has_get w (tree s)
        have treap.has_get w (treap.insert x () (tree s))

# What `remove` promises, of its tree.
lemma removed x s : Ord a, Hash a, x~a, s~Set a
    ensures forall w : w~a, treap.has w (treap.remove x (tree s)) == (w != x and treap.has w (tree s))
    proof
        have treap.has_get w (tree s)
        have treap.has_get w (treap.remove x (tree s))

# `insert y s` has the elements of `s` and `y`.
"""),
])
cutlemma(d,'collection/set.ck',['member_insert','member_remove'])
