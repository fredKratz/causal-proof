---
id: EXP-C17-TWO-PATTERN
type: experiment
claim: '[[C17]]'
role: author
author: claude-opus-5-5
lease: L-e94562a7
date: 2026-12-21
---
# C17: a simple shape suffices on every support tested (search evidence, no general proof)

> [!warning] Status
> Exact SAT results on finite instances, plus one hand reduction. No general proof, no Lean, no review. C17 stays open.

## Reduction to D = A (hand argument)
It is enough to realize, for every finite T ⊆ A×B×C, the support {(a,b,c,a) : (a,b,c) ∈ T}. Given S, let T be its (a,b,c) projection. D recovers a, and W then picks which allowed d to output for each (a,b,c). So the condition is: in each row u, and for each w, the pair (b,c) determines a.

## Encoding (`scripts/c17/gsat.py`)
One latent value per event, the target event on the diagonal. SAT gives a model. In the unrestricted encoding UNSAT would be exact, by the witness restriction.

## Results
- 22 hand-built hard cases, up to 36 events: labels with a private c on one side only, shared c values on the other, private values distinct or all equal. All realizable.
- 5,002 of 5,002 random supports in the mixed regime (3,388 with |B| = 2 and 1,614 with |B| = 3; 2,110 with 20 to 27 events). All realizable. Forced labels for several c values per b are included, which is where Failure 19 breaks the earlier extension.
- **Each one also has a model of restricted shape:**
  - rows of A(u,v) depend only on the label of the row's event;
  - for |B| = 2, W uses only two patterns r: A→B on the multi-b labels, one the complement of the other.
- Filling A(u,v) from only the row label, the column label and one global pivot is **not** enough: it is UNSAT on `2pq cross 2+2`, 16 events.
- With rows indexed by labels and two patterns, minimal column counts were 4, 4, 6 and 6 on the four cases checked (8 to 12 labels).

## Reformulation for a proof (|B| = 2)
Split the multi-b labels into X (b = 0 in pattern F, 1 in S) and Y (the reverse). A column is a set of labels that share a c in each (pattern, b) class. X and Y labels never constrain each other, nor do the two kinds of single-b label. **Rows are independent of each other:** it is enough to find a column family such that, for every label a, one label can be picked from each column, including a, with no two different labels giving the same (pattern, b, c). C17 for |B| = 2 follows from a rule for choosing X, Y and the columns.

What works so far:
- A pivot z with a private c at both b values, when every b has single-b labels: Y = {z}, columns {x,z} plus the full vector columns.
- A minimal set Π of c values hitting every C(x,1), with a critical label z_c for each c in Π, when private values occur only at b = 0 and are distinct.

Not covered: private values on both sides in different labels, with overlapping shared sets.
