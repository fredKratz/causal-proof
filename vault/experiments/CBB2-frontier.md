# Binary B after the two-column theorem

Explorer calculation for [[CBB2-panel-e-support-with-at-most-two-c-outputs-per-b]]. This is a filter for further investigation, not evidence of nonrealizability.

A remaining support must have at least three distinct C neighborhoods on one side, and at least two on the other. With only one on the other side, either there is no forced label there or its single output is anchored and Request applies after compression. Both sides need forced labels and there must be at least three distinct flexible neighborhoods. A two-colorable overlap graph is already covered.

Consider five distinct A neighborhoods, three p columns and two q columns, all used and distinct within each side. With five A labels, after the above tests exactly three labels are flexible, and each pair of these must intersect. Enumerate all such triples, plus one nonempty forced neighborhood per side. Filter out Request in both directions and the Routed anchor criterion. Modulo label permutations within each side and row reorderings, 106 candidates remain. Five have ten ABC events, the smallest count in this particular enumeration.

One candidate has A neighborhoods {p0}, {q0}, {p1,q0}, {p1,p2,q0}, {p0,p1,q1}. Here p1 means B=p and C=1. Check whether a witness with a non-anchored alternative on the other side can substitute for the missing forced anchor. The search only tests listed sufficient conditions.

~~~python
from itertools import combinations,product,permutations
from collections import Counter
P,Q=7,24
def bits(m):return [1<<i for i in range(5) if m>>i&1]
def both(m):return m&P and m&Q
def normalized(S):
 for side in [P,Q]:
  ns=[tuple(i for i,row in enumerate(S) if row&x) for x in bits(side)]
  if not all(ns) or len(set(ns))!=len(ns):return False
 return True
def request(S,p,q,A,B):
 return all(any(k&x and not k&B for k in S)for x in bits(p))
def routed(F,A,B):
 return any(all((not (f&P&~x) or f&y)and(not(f&Q&~y)or f&x)for f in F)for x,y in product(bits(A),bits(B)))
def canon(S):
 return min(tuple(sorted(sum(t[j] for j in range(5) if r&(1<<j))for r in S))for t1 in permutations(bits(P))for t2 in permutations(bits(Q))for t in [t1+t2])
seen=set();stats=Counter()
for F in combinations([f for f in range(1,32) if both(f)],3):
 if not all(f&g for f,g in combinations(F,2)):continue
 for A,B in product(range(1,8),[8,16,24]):
  S=(A,B)+F
  if not normalized(S):continue
  if request(S,P,Q,A,B) or request(S,Q,P,B,A) or routed(F,A,B):continue
  key=canon(S)
  if key not in seen:
   seen.add(key);stats[sum(bin(r).count('1')for r in S)]+=1
print(stats)
for S in sorted(seen,key=lambda s:sum(bin(r).count('1')for r in s))[:5]:
 print([[('p' if j<3 else 'q')+str(j if j<3 else j-3)for j in range(5)if r>>j&1]for r in S])
~~~
