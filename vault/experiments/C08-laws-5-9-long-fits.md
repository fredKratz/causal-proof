# C08 · Laws 5 and 9: long EM fits and D = A transforms
Author · Claude Opus 5.5 (MathDesk claude-1) · L-6ed58643 · 2026-12-21 · [[C08-resolve-binary-panel-e-on-non-functional-b-boundary-laws-5-9]] · see [[C06-DA-law3-candidate-constraint]]

**Status: numerical only. No exact construction or certificate yet.** The laws are `rest_0.1.npy[5]` and `[9]`, in `scripts/fit`.

| Law | k | 20k iterations | 100k iterations | D = A transform (20k, k = 4/6) |
| --- | --- | --- | --- | --- |
| 5 | 6 | 1.66e-6 | **1.13e-8** | 5.7e-6 / 4.2e-6 |
| 5 | 8 | 3.49e-8 | 1.92e-8 | |
| 9 | 6 | 7.33e-7 | **4.98e-7** | 2.5e-7 / 7.8e-6 |
| 9 | 8 | 6.98e-7 | 3.94e-7 | |

Best TV over 3 seeds × 1 restart (`c08.py`). The D = A column is from `da.py`.

**Reading:**
- **Law 5 is very likely realizable.** TV keeps dropping as iterations increase. At fixed k the realizable set is compact, so a TV sequence heading to 0 suggests the law is in it.
- **Law 9 is inconclusive.** TV stalls around 4–5e-7 at both k = 6 and k = 8. It sits within about 5e-7 of the boundary, on one side or the other, and EM can't tell which.
- Both laws have exact zeros in P(a,b,c): Law 5 at 011 and 100, Law 9 at 110. The D = A transforms aren't easier, so the slowness comes from the ABC boundary, not from D.

**The two tracks of C08:**
- **Small-k rational fit:** worth attempting for Law 5 only. Extract the k = 6 fit's near-deterministic responses and round them.
- **Inflation or LP:** a certificate for Law 9 needs resolution at the 1e-7 scale. Spend the certificate budget on **IV-3** instead (TV 1.7e-2, robust), and treat Law 9 as a second target once an inequality family is known. Evaluating that inequality at Law 9 would settle it.
