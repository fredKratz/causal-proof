# Arbitrary prescriptions for the three BC pairs of parent 3

Explorer · Codex GPT · 2026-12-21 · L-3b01857f · [[C06UZP-arbitrary-child-bc-supports-for-label-3-in-the-overlap-example]]

## Statement and scope

Write P=(0,0), Q=(1,0), R=(1,1). Keep exactly the seven other ABC supports from the 14-event example. Replace label 3 by any finite family of distinct children. Give each child any nonempty subset of {P,Q,R}, including a singleton or a repeated subset. Require the union to cover the original three pairs for an exact refinement. The scratch theorem actually uses only the existence of an R witness. D can take any supported set of values at each allowed ABC. The target is a finite list with precisely this ABC image. This does not treat arbitrary parent alphabets, simultaneous refinements of the other labels, or probability weights.

## Construction

Choose a child h supporting R. Take one U row per child plus three core rows. W is constant. V chooses one of five columns. Z requests a label or requests none. A is the table entry.

| U | normal | extra | sixC | special | last |
|---|---|---|---|---|---|
| base | 1 | 0 | 6 | 5 | 5 |
| second | 2 | h | 6 | 2 | 7 |
| fourth | 4 | h | 6 | 5 | 5 |
| child i | i if Q is allowed or P is the only pair, otherwise 1 | i if R is allowed or P is the only pair, otherwise h | 6 | 5 | 5 |
| C if B=0 | 0 | 0 | 0 | 1 | 1 |
| C if B=1 | 0 | 1 | 2 | 0 | 3 |

Forced labels send their only B. A flexible label sends 0 exactly when Z requests it. Thus the child can use a requested switch on either ordinary column without creating a forbidden Q or R. The substitute 1 is forced to Q. The substitute h always permits R, and can switch to P only when P is also permitted.

## Why D can decode A

* On (0,0), base means 0. A P-only child row means that child, since it fills both first columns. In every other row the output must be the flexible label requested by Z.
* On (0,1), the second row yields 7 if it is requested, otherwise 2. All other rows yield 5.
* On (1,0), use the normal entry for that U. The only possible ambiguity is special, where B=1 requires the second row and the same label 2. On (1,1) use the extra entry. The remaining pairs (1,2) and (1,3) identify 6 and 7.
* To hit any child's Q or R, use its own row and corresponding column with no request. For P, request the child in extra if R is available, otherwise normal. P-only children work in either. The seven core labels retain their witnesses.

Figure32a.Prescribed.good certifies safety and decoding. reaches constructs witnesses for all allowed pairs. prescribed_realizes applies RowSplit.realizes for D=A and then Refine.lift_support with identity label maps to select any allowed D variant using U. It requires no equality between the children's BC supports.

## Finite cross-check

The independent Python enumeration checked 109 covering sets of distinct support types (40,810 source inputs). For ordered families of size one through five it checked 1, 25, 265, 2,161, 16,081 covering assignments, respectively, totaling 18,533 families and 8,636,150 inputs. Those two counts overlap. The parametric Lean argument has no bound on the number of children.

## Reproduction

The experiment uses the exact parent b141b64 on proof/e-row-split. Direct Lean with warnings as errors passed. Direct reports for good use propext and Quot.sound. reaches and prescribed_realizes add Classical.choice. The scratch file exactly matches commit 89cab85. Kernel replay and negative tests passed. No human sign-off.

### Reproducible enumeration

~~~python
"""Exhaustive finite checks for the panel E label-3 construction. Python 3."""
from itertools import product, combinations
from collections import defaultdict
from math import prod
P,Q,R=(0,0),(1,0),(1,1)
pairs=P,Q,R
core={0:{P},1:{Q},2:{P,Q,(0,1)},4:{P,Q},5:{(0,1)},6:{(1,2)},7:{(0,1),(1,3)}}
def check(subsets):
    children=dict(enumerate(subsets,8))
    target=core|children
    fallback=next(i for i in children if R in children[i])
    rows={0:[1,0,6,5,5],2:[2,fallback,6,2,7],4:[4,fallback,6,5,5]}
    for i,S in children.items():
        rows[i]=[i if Q in S or S=={P} else 1,i if R in S or S=={P} else fallback,6,5,5]
    def B(a,z):
        choices={b for b,c in target[a]}
        return next(iter(choices)) if len(choices)==1 else int(a!=z)
    def C(b,v):
        return [[0,0,0,1,1],[0,1,2,0,3]][b][v]
    def D(u,z,b,c):
        if b==1:
            return rows[u][[0,1,2,4][c]]
        if c==0:
            return u if u==0 or children.get(u)=={P} else z
        return (7 if z==7 else 2) if u==2 else 5
    seen=defaultdict(set)
    count=0
    for u,v,z in product(rows,range(5),target):
        a=rows[u][v]
        b=B(a,z)
        c=C(b,v)
        assert D(u,z,b,c)==a,(rows,u,v,z,a,b,c)
        seen[a].add((b,c))
        count+=1
    assert seen==target,(seen,target)
    return count
if __name__=='__main__':
    types=[set(t) for n in (1,2,3) for t in combinations(pairs,n)]
    covers=[ss for n in range(1,8) for ss in combinations(types,n) if set.union(*ss)==set(pairs)]
    print('Distinct-type families:',len(covers),'inputs:',sum(map(check,covers)))
    for n in range(1,6):
        cases=[ss for ss in product(types,repeat=n) if set.union(*ss)==set(pairs)]
        print('Labelled children:',n,'families:',len(cases),'inputs:',sum(map(check,cases)))
~~~
