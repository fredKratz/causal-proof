"""Discovery tool, not part of the trusted proof: exact support realizability
for the Figure 32 panels via SAT (CaDiCaL, bundled with the Lean toolchain).
A result found here is a lead; only a Lean proof counts.

Encoding justified by Figure32a.Restrict.panelA_restrict / panelC_restrict:
Edges A->B, B->C, B->D, C->D. A support S is realizable iff deterministic responses
and finite latent domains exist with image(product of latent domains) == S.
WLOG each latent has |S| values: restrict to one witness per event (image stays in S),
and padding by duplicating a value leaves the image unchanged."""
import itertools, subprocess, os, tempfile
CADICAL=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical")
VIS={'A':[],'B':['A'],'C':['B'],'D':['B','C']}
ORDER='ABCD'
# latent hyperedges, verified against the 2026 figure and Khanna Table II
PANELS={
 'a':[('A','D'),('A','C'),('B','C')],
 'b':[('A','D'),('A','C'),('B','C'),('C','D')],
 'c':[('A','D'),('A','C'),('B','D')],
 'd':[('A','D'),('A','C'),('B','D'),('C','D')],
 'e':[('A','D'),('A','C'),('B','C'),('B','D')],
 'f':[('A','D'),('A','C'),('B','C'),('B','D'),('C','D')],
 'g':[('A','D'),('A','C'),('B','C','D')],
 'sat':[('A','B','C','D')],
}
def check_input(S, panel, card):
    """Reject inputs outside the domain instead of encoding them."""
    if panel not in PANELS: raise ValueError(f"unknown panel {panel!r}")
    card=tuple(card)
    if len(card)!=4 or not all(isinstance(c,int) and c>=1 for c in card):
        raise ValueError(f"need four positive cardinalities, got {card!r}")
    for e in S:
        e=tuple(e)
        if len(e)!=4: raise ValueError(f"event {e!r} needs exactly four entries")
        if not all(isinstance(x,int) and 0<=x<c for x,c in zip(e,card)):
            raise ValueError(f"event {e!r} lies outside cardinalities {card!r}")
    return card

def realizable(S, panel, card=(3,2,2,2)):
    card=check_input(S, panel, card)
    S=sorted(set(tuple(e) for e in S))
    # No normalized distribution has empty support. With k=0 the encoding
    # would be an empty conjunction and report True, so answer directly.
    if not S: return False
    k=len(S); lat=PANELS[panel]
    card=dict(zip(ORDER,card)); n=[0]; cls=[]
    def new(): n[0]+=1; return n[0]
    latpar={v:[i for i,L in enumerate(lat) if v in L] for v in ORDER}
    f={}
    def fv(v,key,val):
        if (v,key) not in f:
            vs=[new() for _ in range(card[v])]; f[(v,key)]=vs
            cls.append(vs)
            for x,y in itertools.combinations(vs,2): cls.append([-x,-y])
        return f[(v,key)][val]
    cover={e:[] for e in S}
    for t in itertools.product(range(k),repeat=len(lat)):
        xs=[]
        for e in S:
            x=new(); xs.append(x); cover[e].append(x)
            val=dict(zip(ORDER,e))
            for v in ORDER:
                key=(tuple(val[p] for p in VIS[v]),tuple(t[i] for i in latpar[v]))
                cls.append([-x,fv(v,key,val[v])])
        cls.append(xs)
    # WLOG value i of every latent is the witness of event S[i]: the diagonal tuple (i,...,i)
    # realizes S[i]. Restricting each latent to witness values keeps image within S.
    for i,e in enumerate(S): cls.append([cover[e][sum(i*k**j for j in range(len(lat)))]])
    with tempfile.NamedTemporaryFile('w',suffix='.cnf',delete=False) as fh:
        fh.write(f"p cnf {n[0]} {len(cls)}\n"); fh.writelines(" ".join(map(str,c))+" 0\n" for c in cls)
    r=subprocess.run([CADICAL,"-q",fh.name],capture_output=True,text=True); os.unlink(fh.name)
    return {10:True,20:False}[r.returncode]
PRINTED=[(0,0,0,0),(0,0,1,0),(0,1,0,0),(1,0,0,0),(1,1,0,0),(2,0,0,1),(2,1,1,0)]
SECOND=[(0,0,0,0),(0,0,1,0),(0,1,0,0),(1,0,0,1),(1,1,1,0),(2,0,1,1),(2,1,1,1)]
