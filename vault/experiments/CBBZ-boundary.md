# Where the two binary sources stop working

[[CBBZ-binary-w-and-z-via-compatible-rows]] · [[C06-panelE-general-binary]]

The 106 examples admit two binary schedules. The C11 twelve-event target below tests whether even unrestricted binary W and Z tables suffice. This is solver evidence, outside Lean.

Choose a latent witness for every event i. For each unrestricted source independently, map index i to its coordinate in that witness. Every combination still maps into the old Cartesian product, so no extra event appears. Each event survives on its diagonal indices. Repetitions are allowed. Leave bounded sources free to choose their witness values, duplicating states to pad smaller domains.

1. Restrict U,V this way. Even with 12 rows and 12 columns the binary W,Z instance is UNSAT.
2. With U,V,W,Z sizes 5,4,2,3 the model produces exactly the target on all 120 inputs.
3. Restrict U,W,Z instead. With V of size three the instance is UNSAT.

Thus the computations point to minimum V of four and minimum max(|W|,|Z|) of three on this example. They give no minimum for U and no exclusion from panel (e). Investigate growing Z with binary W. Require a proof before imposing a universal bound.

Run python3 boundary.py "$(which cadical)" with assertions enabled. CaDiCaL checks its proofs internally. Python replays the positive witness.
~~~text
(12, 12, 2, 2) (0, 1) 8536 31636 s UNSATISFIABLE
(5, 4, 2, 3) () 2098 7226 s SATISFIABLE
(12, 3, 12, 12) (0, 2, 3) 68364 265656 s UNSATISFIABLE
~~~
~~~python
"""Python 3; pass path to CaDiCaL as argument. Full unknown A and D tables."""
import itertools,subprocess,sys,tempfile,os
S=[x+(x[0],) for x in ((0,1,2),(1,0,1),(2,0,2),(2,1,0),(2,1,2),(3,0,0),(3,0,1),(3,0,2),(3,1,2),(4,0,2),(4,1,1),(4,1,2))]
def solve(dims,pin):
    n=0;clauses=[];response={}
    def new():
        nonlocal n
        n+=1
        return n
    def node(name,inputs,val):
        key=(name,inputs)
        if key not in response:
            xs=[new() for _ in range(dict(A=5,B=2,C=3,D=5)[name])]
            clauses.append(xs)
            clauses.extend([-a,-b]for a,b in itertools.combinations(xs,2))
            response[key]=xs
        return response[key][val]
    hits=[[]for _ in S]
    for t in itertools.product(*map(range,dims)):
        u,v,w,z=t
        choices=[]
        for i,(a,b,c,d) in enumerate(S):
            k=new()
            choices.append(k)
            for lit in (node('A',(u,v),a),node('B',(a,w,z),b),node('C',(b,v,w),c),node('D',(b,c,u,z),d)):
                clauses.append([-k,lit])
            if all(t[j]==i for j in pin):hits[i].append(k)
        clauses.append(choices)
    assert all(hits)
    clauses.extend(hits)
    with tempfile.TemporaryDirectory() as td:
        f=td+'/test.cnf'
        with open(f,'w') as h:
            print('p cnf',n,len(clauses),file=h)
            for c in clauses:print(*c,0,file=h)
        r=subprocess.run([sys.argv[1],'-q','--check','--checkproof=3',f],capture_output=True,text=True,timeout=90)
        assert r.returncode in (10,20)
        if r.returncode==10:
            sol={int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:]}
            def val(name,*args):return next(i for i,t in enumerate(response[name,args]) if t in sol)
            got=set()
            for u,v,w,z in itertools.product(*map(range,dims)):
                a=val('A',u,v);b=val('B',a,w,z);c=val('C',b,v,w);d=val('D',b,c,u,z)
                got.add((a,b,c,d))
            assert got==set(S)
        print(dims,pin,n,len(clauses),r.stdout.splitlines()[0],flush=True)
for d,p in [((12,12,2,2),(0,1)),((5,4,2,3),()),((12,3,12,12),(0,2,3))]:solve(d,p)
~~~
