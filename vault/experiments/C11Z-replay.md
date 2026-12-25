# Growing Z on twelve events

[[C11Z-growing-z-by-propagating-binary-decoder-constraints-across-bc-pairs]]

For the fixed rows and emissions, eight of 1024 plans are safe. Exhaustive Python checks all 160 base and seed combinations and shows the minimum cover size is three. The standalone Lean check proves sufficiency for all 120 inputs and all twelve events. The minimum is a Python result.

~~~lean
import Figure32a
namespace Check12
open Figure32a.GrowingZ
abbrev A := Fin 5
abbrev V := Fin 4
abbrev Z := Fin 3
def row (u : A) (v : V) : A :=
  match v.val with
  | 0 => 2
  | 1 => 4
  | 2 => if u = 2 then 3 else 1
  | _ => match u.val with
    | 0 => 4
    | 1 => 0
    | 4 => 2
    | _ => 3
def emit (b : Bool) (v : V) (w : Bool) : Nat :=
  if b then min v.val 2 else if w then (if v = 3 then 0 else 1) else
    if v = 2 then 1 else 2
def owner (z : Z) : A := ⟨z.val + 2,by omega⟩
def plan (z : Z) (i : A × Bool) : Bool :=
  if i.1 = 0 then true else if i.1 = 1 then false else
    if i.2 then decide (i.1 ≠ 3) else decide (i.1 ≠ owner z)
def decode (u : A) (z : Z) (b : Bool) (c : Nat) : A :=
  if b then (if c = 0 then 2 else if c = 1 then 4 else row u 3)
  else if c = 0 then 3 else if c = 1 then row u 2 else owner z
def target : List (A × Bool × Nat) :=
  [(0,true,2),(1,false,1),(2,false,2),(2,true,0),(2,true,2),(3,false,0),
   (3,false,1),(3,false,2),(3,true,2),(4,false,2),(4,true,1),(4,true,2)]
set_option maxHeartbeats 4000000 in
theorem check : Feasible row emit (fun a b c => (a,b,c) ∈ target) := by
  refine ⟨Z,plan,decode,?_,?_⟩
  · decide +kernel
  · have hit : ∀ t ∈ target, ∃ u v w z,
        row u v = t.1 ∧ plan z (t.1,w) = t.2.1 ∧ emit t.2.1 v w = t.2.2 := by
      decide +kernel
    exact fun a b c h => hit (a,b,c) h
#print axioms check
end Check12

~~~
~~~python
"""Replay fixed A and C tables from the C11 boundary witness. Python 3."""
from itertools import product, combinations
target = {(0,1,2),(1,0,1),(2,0,2),(2,1,0),(2,1,2),(3,0,0),
          (3,0,1),(3,0,2),(3,1,2),(4,0,2),(4,1,1),(4,1,2)}
rows = [[2,4,1,4],[2,4,1,0],[2,4,3,3],[2,4,1,3],[2,4,1,2]]
C = [[[2,1],[2,1],[1,1],[2,0]],[[0,0],[1,1],[2,2],[2,2]]]
cells = [(u,v,w,a,2*a+w) for u,r in enumerate(rows)
         for v,a in enumerate(r) for w in range(2)]
def replay(p):
    decoder, events = {}, set()
    for u,v,w,a,i in cells:
        b = p[i]
        c = C[b][v][w]
        if (a,b,c) not in target or decoder.setdefault((u,b,c),a)!=a:
            return None
        events.add((a,b,c))
    return events
safe = {p:e for p in product(range(2),repeat=10) if (e:=replay(p))}
edges = {(i,b): set() for i,b in product(range(10),range(2))}
for u,v,w,a,i in cells:
    for b in range(2):
        c = C[b][v][w]
        if (a,b,c) not in target:
            edges[i,b].add((i,1-b))
        for t,x,y,d,j in cells:
            if t==u and d!=a and C[b][x][y]==c:
                edges[i,b].add((j,1-b))
def close(seed,base):
    todo = [seed]
    forced = {}
    while todo:
        i,b = todo.pop()
        if i in forced:
            if forced[i]!=b:
                return None
        else:
            forced[i]=b
            todo.extend(edges[i,b])
    return tuple(forced.get(i,x) for i,x in enumerate(base))
assert safe
for base in safe:
    family=set()
    for seed in edges:
        q=close(seed,base)
        i,b=seed
        assert (q is not None)==any(p[i]==b for p in safe)
        if q is not None:
            assert q in safe and q[i]==b
            family.add(q)
    assert set.union(*(safe[p] for p in family))==target
best = next(plans for n in range(1,len(safe)+1) for plans in combinations(safe,n)
            if set.union(*(safe[p] for p in plans))==target)
print(len(safe),'safe plans among 1024,',20*len(safe),'seed/base checks')
print('Minimum states for these rows and columns:',len(best))
for p in best:
    print(''.join(map(str,p)),sorted(safe[p]))

~~~
