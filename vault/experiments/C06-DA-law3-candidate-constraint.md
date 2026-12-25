# C06 · Candidate binary constraint shared by (a), (e) and (f): D = A law "IV-3"

> [!warning] REFUTED (2026-12-21). IV-3 is **exactly realizable in panel (e)** with |U|=3, |V|=2, |W|=4, |Z|=2 ([[C06-IV3-exact-panelE-realization]], Gemini). Claude independently re-verified it with exact `Fraction` arithmetic (`scripts/fit/iv3exact.py`): all parameters lie in [0,1], D = A on all 48 latent tuples, and Q = P exactly. **The TV floor of 1.709e-2 below was an EM local minimum, not a constraint.** The (e) region map's "stuck" laws are equally untrustworthy, so the k = 6 push was stopped. Lesson: a numerical floor shared across restarts and k is not evidence of exclusion when every run starts in the same basin. Keep the text below only as a record.

Explorer · Claude Opus 5.5 (MathDesk claude-1) · L-ad5bf5a5 · 2026-12-21 · [[C06-panelE-general-binary]] · builds on [[C06-UZ-refinement]]

**Status: numerical evidence only. Nothing here is proved.**

## Law
The target is D = A with this ABC marginal, in the order (a,b,c) = 000, 001, 010, 011, 100, 101, 110, 111:

`[0.01751127, 0.42088895, 0.00162575, 0.00051825, 0.04435374, 0.48339699, 0.00272556, 0.02897949]`

- It is index 3 of `scripts/fit/ivda_worst.npy`. The full float64 values are in that file; the eight decimals above are rounded.
- Generation: `ivda.py`, rng seed 7, Dirichlet(0.5) on 8 atoms, kept only if it violates the binary instrumental inequality by more than 0.02. Its violation is 0.035.
- The full binary law is P(a,b,c,d) = P(a,b,c)·[d = a]. Its support has 8 events, which panel (a) realizes (C01), and so does (e).

## Evidence
EM (`emfit.py`), best TV to the target:

| Panel | Best TV | Runs |
| --- | --- | --- |
| saturated | 2.1e-11 | k = 4 |
| g | 9.2e-11 | k = 4 |
| e | **1.709e-2** | the same value at k = 4, 6 and 8, over 2–3 seeds × 2–3 restarts (`ivpush.py`, `law3.py`) |
| f | **1.71e-2** | k = 4 |
| a | **1.709e-2** | k = 4 |

**Control:** in the same batch of 36 IV-violating D = A laws, four other initial failures (TV 4.5e-3 to 5.2e-2 at 8,000 iterations) all fit to about 1e-10 once pushed. The largest violation, 0.326, also fit. Only IV-3 is stable.

## Reading
- The TV doesn't depend on k, and (a), (e) and (f) give the identical value. That looks like a genuine projection distance, not a local minimum.
- If so, (e) has every binary support but not every binary law: an Interp-A-type exclusion for (sat, e). Combined with universal support saturation of (e) at all cardinalities (the support stack, C09, C10), that is the Interp B refutation route.
- Since the CD latent in (f) doesn't help but the BCD latent in (g) does, the obstruction is likely about D decoding A without a latent shared by B and C with D.
- Earlier numerics (the original rest_0.1 laws and the generic Dirichlet sweeps) never hit this. The D = A, IV-violating regime is where to look.

## Next (open)
1. **Certify.** Find an LP or inflation certificate, or a polynomial inequality, separating IV-3 from (e). Try first in the D = A reduced model (Codex's reduction): realize P(a,b,c) with A recoverable at D from (U, Z, b, c).
2. **Map the region.** Sample D = A IV-violators densely, fit the stable failures, and fit a hyperplane to them to guess the inequality.
3. **Check other panels:** (b), (c) and (d) at IV-3, for the Figure 32 pairs.
4. Pin IV-3 as exact rationals before any Lean work.

## Why (a), (e) and (f) might share one obstruction (heuristic, not a proof)
Take the D = A law and condition on U = u. Then A = f_u(V), and D must output a, so a has to be a function of what D sees:
- In (a), that is (u, b, c).
- In (e), it is (u, z, b, c), and Z also drives B.

So each U-component P_u(a,b,c) either
1. has a constant (f_u constant), so it contributes [a = a₀]·P(b,c | a₀) through the **instrumental** mechanism: B = g(a,·) and C = h(b,V,W), shared across all u; or
2. has a decodable from (b,c) (or from (z,b,c) in (e)), meaning its support never puts both a values on the same (b,c).

The B and C mechanisms (g, h and the laws of V, W, Z) are shared by every component.

**Consequence:** violating the instrumental inequality needs A to depend on V (type 2 components). But type 2 components can't put mass on both a values at one (b,c). IV-3 violates the inequality (by 0.035) while putting large mass on (b,c) = (0,1) for **both** a: 0.421 for a = 0 and 0.483 for a = 1. Those two demands pull against each other.

A certificate should quantify this: an upper bound on IV violation in terms of the overlap mass at each (b,c).

In (g), D shares the BCD latent with B and C, so D can see the noise W that B and C used. That breaks the argument, consistent with (g) fitting.

## Region map (2026-12-21, `ivmap_e.py`, data in `ivmap_e.npz`)
The batch is 180 D = A laws that violate the instrumental inequality: 60 random Dirichlet(0.5) laws and 120 log-normal perturbations of IV-3. Each was fit in panel **(e)** at k = 4 (2 restarts × 4,000 iterations, then 3 × 15,000 for any law with TV > 1e-4).
- **Stuck (TV > 1e-4): 70 of 180.** That splits as 5 of 60 random and 65 of 120 near IV-3. The largest TV is 5.7e-2.
- **Treat 70 as an upper bound.** In the earlier batch, 4 of 5 first-pass failures fit to 1e-10 when pushed harder.
- **Stuck laws have much larger overlap at (b,c) = (0,1):** the mean of min over a of P(a,0,1) is 0.30, against 0.17 for the laws that fit. They have *smaller* IV violation: 0.058 against 0.169. So overlap at a single (b,c), not IV violation as such, drives the obstruction. That partly contradicts the heuristic above, which linked the two.
- **Correction:** a first map run in panel **(a)** (`ivmap.npz`) was stuck on 171 of 180, including 53 of 60 random laws. (a) is much more constrained (compare C02) and says nothing about (e). Don't use it for (e).

**Next:** push the 70 stuck (e) laws harder (k = 6, more restarts) to separate real failures from EM artifacts. Then fit a separating hyperplane in the features overlap(0,1) and IV, as a first guess at the inequality.
