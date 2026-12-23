import Std

/-!
Draft standalone Lean 4 proof for Conjecture 1 (Panel (g) binary saturation).

Status: DRAFT — prepared as a follow-up to Conjecture 3 (C17/C17EQ).
Before claiming a refutation of Conjecture 1 of Maciel Ansanelli, Wolfe &
Spekkens (2026), verify the exact wording of Conjecture 1 in arXiv:2502.07891
and combine `panelG_binary_saturated` below with `Conjecture3.star_excluded`
(which proves Panel (g) is nonalgebraic at cardinalities (3, 2, 3, 3)).

What this file proves (over any ordered field `K`, zero `sorry`):
- `panelG_binary_saturated`: every normalized probability distribution
  `p : Bool × Bool × Bool × Bool → K` is realized by Definition 5 of
  Figure 32(g) (`PanelG`), with finite latent sources.
- `panelG_binary_saturated_rat`: concrete instantiation over `Rat`.
-/

namespace Conjecture1
open Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-! === 1. Finite probability sources === -/

section Sources
variable {X Y : Type}

def cross (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
def weighted (p : X → K) : List X → (X → K) → K
  | [], _ => 0
  | x :: xs, f => p x * f x + weighted p xs f

structure Source (K X : Type) [Field K] [LE K] where
  states : List X
  prob : X → K
  nn : ∀ x, 0 ≤ prob x
  total : weighted prob states (fun _ => 1) = 1

def Source.sum (s : Source K X) (f : X → K) : K :=
  weighted s.prob s.states f

def unitSource : Source K Unit :=
  ⟨[()], fun _ => 1, by intro; grind, by simp only [weighted]; grind⟩

theorem unit_sum (f : Unit → K) : (unitSource (K := K)).sum f = f () := by
  simp only [Source.sum, unitSource, weighted]; grind

def bools : List Bool := [false, true]
def pairs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_append (p : X → K) (xs ys : List X) (f : X → K) :
    weighted p (xs ++ ys) f = weighted p xs f + weighted p ys f := by
  induction xs with
  | nil => simp only [List.nil_append, weighted]; grind
  | cons x xs ih => simp only [List.cons_append, weighted, ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_map (p : X → K) (q : Y → K) (x : X) (ys : List Y) (f : X × Y → K) :
    weighted (fun z : X × Y => p z.1 * q z.2) (ys.map (Prod.mk x)) f =
      p x * weighted q ys (fun y => f (x, y)) := by
  induction ys with
  | nil => simp only [List.map_nil, weighted]; grind
  | cons y ys ih => simp only [List.map_cons, weighted, ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_cross (p : X → K) (q : Y → K) (xs : List X) (ys : List Y) (f : X × Y → K) :
    weighted (fun z : X × Y => p z.1 * q z.2) (cross xs ys) f =
      weighted p xs (fun x => weighted q ys (fun y => f (x, y))) := by
  induction xs with
  | nil => simp only [cross, List.flatMap_nil, weighted]
  | cons x xs ih =>
    simp only [cross, List.flatMap_cons, weighted_append, weighted_map, weighted]
    exact congrArg (p x * weighted q ys (fun y => f (x, y)) + ·) ih

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_cross_dep (p : X → K) (q : X → Y → K) (xs : List X) (ys : List Y) (f : X × Y → K) :
    weighted (fun z : X × Y => p z.1 * q z.1 z.2) (cross xs ys) f =
      weighted p xs (fun x => weighted (q x) ys (fun y => f (x, y))) := by
  induction xs with
  | nil => simp only [cross, List.flatMap_nil, weighted]
  | cons x xs ih =>
    simp only [cross, List.flatMap_cons, weighted_append, weighted]
    have hmap : ∀ (ys' : List Y),
        weighted (fun z : X × Y => p z.1 * q z.1 z.2) (ys'.map (Prod.mk x)) f =
          p x * weighted (q x) ys' (fun y => f (x, y)) := by
      intro ys'
      induction ys' with
      | nil => simp only [List.map_nil, weighted]; grind
      | cons y ys' ih' => simp only [List.map_cons, weighted, ih']; grind
    rw [hmap ys]
    exact congrArg (p x * weighted (q x) ys (fun y => f (x, y)) + ·) ih

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_zero (p : X → K) (xs : List X) :
    weighted p xs (fun _ => (0 : K)) = 0 := by
  induction xs with
  | nil => simp only [weighted]
  | cons _ xs ih => simp only [weighted, ih]; grind

end Sources

/-! === 2. Definition 5 for Panel (g) of Figure 32 === -/

structure PanelG (K α β γ δ : Type) [Field K] [LE K] where
  U : Type
  V : Type
  W : Type
  EA : Type
  EB : Type
  EC : Type
  ED : Type
  u : Source K U
  v : Source K V
  w : Source K W
  ea : Source K EA
  eb : Source K EB
  ec : Source K EC
  ed : Source K ED
  A : U → V → EA → α
  B : α → W → EB → β
  C : β → V → W → EC → γ
  D : β → γ → U → W → ED → δ

def PanelG.out {α β γ δ : Type} (m : PanelG K α β γ δ)
    (w : m.W) (j : m.EB) (u : m.U) (i : m.EA) (l : m.ED) (v : m.V) (k : m.EC) :
    α × β × γ × δ :=
  let a := m.A u v i
  let b := m.B a w j
  let c := m.C b v w k
  (a, b, c, m.D b c u w l)

def PanelG.law {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (m : PanelG K α β γ δ) (x : α × β × γ × δ) : K :=
  m.w.sum fun w => m.eb.sum fun j => m.u.sum fun u => m.ea.sum fun i => m.ed.sum fun l =>
    m.v.sum fun v => m.ec.sum fun k => if m.out w j u i l v k = x then 1 else 0

/-! === 3. Binary probabilistic saturation of Panel (g) (Claim 3) === -/

section BinarySat

variable (p : Bool × Bool × Bool × Bool → K)

def sumCD (a b : Bool) : K :=
  p (a, b, false, false) + p (a, b, false, true) + p (a, b, true, false) + p (a, b, true, true)

def sumBCD (a : Bool) : K :=
  sumCD p a false + sumCD p a true

/-- Normalized binary distribution on `Bool × Bool × Bool × Bool`. -/
def Normalized : Prop :=
  (∀ x, 0 ≤ p x) ∧ sumBCD p false + sumBCD p true = 1

/-- Conditional law `P(B = b | A = a)`, defaulting to `false` when `P(A = a) = 0`. -/
noncomputable def pB (a b : Bool) : K :=
  open Classical in
  if sumBCD p a = 0 then (if b = false then 1 else 0)
  else sumCD p a b / sumBCD p a

/-- Conditional law `P(C = c, D = d | A = a, B = b)`, defaulting to `(false, false)` on mass 0. -/
noncomputable def pCD (a b c d : Bool) : K :=
  open Classical in
  if sumCD p a b = 0 then (if c = false ∧ d = false then 1 else 0)
  else p (a, b, c, d) / sumCD p a b

theorem div_nonneg_of_nonneg {x y : K} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y := by
  have hne : y ≠ 0 := by grind
  have hinv : 0 < y⁻¹ := by
    apply Classical.byContradiction
    intro no
    have hle : y⁻¹ ≤ 0 := by grind
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left hle (by grind : (0 : K) ≤ y)
    have h1 : y * y⁻¹ = 1 := Field.mul_inv_cancel hne
    rw [h1] at hmul; grind
  have hdiv : x / y = x * y⁻¹ := Field.div_eq_mul_inv x y
  rw [hdiv]
  exact OrderedRing.mul_nonneg hx (by grind)

theorem sumCD_nonneg (hp : Normalized p) (a b : Bool) : 0 ≤ sumCD p a b := by
  have h1 := hp.1 (a, b, false, false)
  have h2 := hp.1 (a, b, false, true)
  have h3 := hp.1 (a, b, true, false)
  have h4 := hp.1 (a, b, true, true)
  unfold sumCD; grind

theorem sumBCD_nonneg (hp : Normalized p) (a : Bool) : 0 ≤ sumBCD p a := by
  have h0 := sumCD_nonneg p hp a false
  have h1 := sumCD_nonneg p hp a true
  unfold sumBCD; grind

theorem pB_nonneg (hp : Normalized p) (a b : Bool) : 0 ≤ pB p a b := by
  unfold pB
  split
  · split <;> grind
  · next hne =>
    have hpos : 0 < sumBCD p a := by have := sumBCD_nonneg p hp a; grind
    exact div_nonneg_of_nonneg (sumCD_nonneg p hp a b) hpos

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pB_sum (a : Bool) : pB p a false + pB p a true = 1 := by
  unfold pB
  split
  · simp; grind
  · next hne =>
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have h1 : sumCD p a false * (sumBCD p a)⁻¹ + sumCD p a true * (sumBCD p a)⁻¹ =
        (sumCD p a false + sumCD p a true) * (sumBCD p a)⁻¹ := by grind
    rw [h1]
    exact Field.mul_inv_cancel hne

theorem pB_mul (hp : Normalized p) (a b : Bool) : sumBCD p a * pB p a b = sumCD p a b := by
  unfold pB
  split
  · next hz =>
    have h0 := sumCD_nonneg p hp a false
    have h1 := sumCD_nonneg p hp a true
    have hsum : sumCD p a false + sumCD p a true = 0 := hz
    cases b <;> grind
  · next hne =>
    rw [Field.div_eq_mul_inv]
    have hmul : sumBCD p a * (sumCD p a b * (sumBCD p a)⁻¹) =
        sumCD p a b * (sumBCD p a * (sumBCD p a)⁻¹) := by grind
    rw [hmul, Field.mul_inv_cancel hne]; grind

theorem pCD_nonneg (hp : Normalized p) (a b c d : Bool) : 0 ≤ pCD p a b c d := by
  unfold pCD
  split
  · split <;> grind
  · next hne =>
    have hpos : 0 < sumCD p a b := by have := sumCD_nonneg p hp a b; grind
    exact div_nonneg_of_nonneg (hp.1 (a, b, c, d)) hpos

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pCD_sum (a b : Bool) :
    pCD p a b false false + pCD p a b false true +
    pCD p a b true false + pCD p a b true true = 1 := by
  unfold pCD
  split
  · simp; grind
  · next hne =>
    simp only [Field.div_eq_mul_inv]
    have h1 : p (a, b, false, false) * (sumCD p a b)⁻¹ + p (a, b, false, true) * (sumCD p a b)⁻¹ +
        p (a, b, true, false) * (sumCD p a b)⁻¹ + p (a, b, true, true) * (sumCD p a b)⁻¹ =
        sumCD p a b * (sumCD p a b)⁻¹ := by unfold sumCD; grind
    rw [h1, Field.mul_inv_cancel hne]

theorem pCD_mul (hp : Normalized p) (a b c d : Bool) :
    sumCD p a b * pCD p a b c d = p (a, b, c, d) := by
  unfold pCD
  split
  · next hz =>
    have h1 := hp.1 (a, b, false, false)
    have h2 := hp.1 (a, b, false, true)
    have h3 := hp.1 (a, b, true, false)
    have h4 := hp.1 (a, b, true, true)
    unfold sumCD at hz ⊢
    cases c <;> cases d <;> grind
  · next hne =>
    rw [Field.div_eq_mul_inv]
    have hmul : sumCD p a b * (p (a, b, c, d) * (sumCD p a b)⁻¹) =
        p (a, b, c, d) * (sumCD p a b * (sumCD p a b)⁻¹) := by grind
    rw [hmul, Field.mul_inv_cancel hne]; grind

/-- Maximal off-diagonal coupling of `pB false` and `pB true`:
at most one diagonal pair `(bStar, bStar)` has positive weight. -/
noncomputable def bStar : Bool :=
  open Classical in
  if pB p false false + pB p true false ≤ 1 then true else false

noncomputable def coupleProb (b0 b1 : Bool) : K :=
  open Classical in
  if pB p false false + pB p true false ≤ 1 then
    match b0, b1 with
    | false, false => 0
    | false, true  => pB p false false
    | true,  false => pB p true false
    | true,  true  => 1 - pB p false false - pB p true false
  else
    match b0, b1 with
    | false, false => pB p false false + pB p true false - 1
    | false, true  => 1 - pB p true false
    | true,  false => 1 - pB p false false
    | true,  true  => 0

theorem coupleProb_nonneg (hp : Normalized p) (b0 b1 : Bool) : 0 ≤ coupleProb p b0 b1 := by
  have h00 := pB_nonneg p hp false false
  have h01 := pB_nonneg p hp false true
  have h10 := pB_nonneg p hp true false
  have h11 := pB_nonneg p hp true true
  have hs0 := pB_sum p false
  have hs1 := pB_sum p true
  unfold coupleProb
  split <;> cases b0 <;> cases b1 <;> grind

theorem coupleProb_marg0 (b : Bool) :
    coupleProb p b false + coupleProb p b true = pB p false b := by
  have hs0 := pB_sum p false
  unfold coupleProb
  split <;> cases b <;> grind

theorem coupleProb_marg1 (b : Bool) :
    coupleProb p false b + coupleProb p true b = pB p true b := by
  have hs1 := pB_sum p true
  unfold coupleProb
  split <;> cases b <;> grind

theorem coupleProb_sum :
    coupleProb p false false + coupleProb p false true +
    coupleProb p true false + coupleProb p true true = 1 := by
  have h0 := coupleProb_marg0 p false
  have h1 := coupleProb_marg0 p true
  have hs0 := pB_sum p false
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem coupleProb_diag_zero (b : Bool) (hne : b ≠ bStar p) : coupleProb p b b = 0 := by
  unfold coupleProb bStar at *
  split at hne <;> split <;> cases b <;> simp_all

/-- Auxiliary 3-node distribution `Q(a, c, d) = P(A = a) * P(C = c, D = d | A = a, B = bStar)`. -/
noncomputable def Q (a c d : Bool) : K :=
  sumBCD p a * pCD p a (bStar p) c d

noncomputable def QC (c : Bool) : K :=
  Q p false c false + Q p false c true + Q p true c false + Q p true c true

noncomputable def QAD (c a d : Bool) : K :=
  open Classical in
  if QC p c = 0 then (if a = false ∧ d = false then 1 else 0)
  else Q p a c d / QC p c

theorem Q_nonneg (hp : Normalized p) (a c d : Bool) : 0 ≤ Q p a c d :=
  OrderedRing.mul_nonneg (sumBCD_nonneg p hp a) (pCD_nonneg p hp a (bStar p) c d)

theorem QC_nonneg (hp : Normalized p) (c : Bool) : 0 ≤ QC p c := by
  have h1 := Q_nonneg p hp false c false
  have h2 := Q_nonneg p hp false c true
  have h3 := Q_nonneg p hp true c false
  have h4 := Q_nonneg p hp true c true
  unfold QC; grind

theorem QC_sum (hp : Normalized p) : QC p false + QC p true = 1 := by
  have hs0 := pCD_sum p false (bStar p)
  have hs1 := pCD_sum p true (bStar p)
  have hnorm := hp.2
  unfold QC Q
  have hfac0 : sumBCD p false * pCD p false (bStar p) false false +
      sumBCD p false * pCD p false (bStar p) false true +
      sumBCD p false * pCD p false (bStar p) true false +
      sumBCD p false * pCD p false (bStar p) true true =
      sumBCD p false * (pCD p false (bStar p) false false + pCD p false (bStar p) false true +
      pCD p false (bStar p) true false + pCD p false (bStar p) true true) := by grind
  have hfac1 : sumBCD p true * pCD p true (bStar p) false false +
      sumBCD p true * pCD p true (bStar p) false true +
      sumBCD p true * pCD p true (bStar p) true false +
      sumBCD p true * pCD p true (bStar p) true true =
      sumBCD p true * (pCD p true (bStar p) false false + pCD p true (bStar p) false true +
      pCD p true (bStar p) true false + pCD p true (bStar p) true true) := by grind
  rw [hs0] at hfac0; rw [hs1] at hfac1; grind

theorem QAD_nonneg (hp : Normalized p) (c a d : Bool) : 0 ≤ QAD p c a d := by
  unfold QAD
  split
  · split <;> grind
  · next hne =>
    have hpos : 0 < QC p c := by have := QC_nonneg p hp c; grind
    exact div_nonneg_of_nonneg (Q_nonneg p hp a c d) hpos

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem QAD_sum (c : Bool) :
    QAD p c false false + QAD p c false true + QAD p c true false + QAD p c true true = 1 := by
  unfold QAD
  split
  · simp; grind
  · next hne =>
    simp only [Field.div_eq_mul_inv]
    have h1 : Q p false c false * (QC p c)⁻¹ + Q p false c true * (QC p c)⁻¹ +
        Q p true c false * (QC p c)⁻¹ + Q p true c true * (QC p c)⁻¹ =
        QC p c * (QC p c)⁻¹ := by unfold QC; grind
    rw [h1, Field.mul_inv_cancel hne]

theorem QAD_mul (hp : Normalized p) (c a d : Bool) : QC p c * QAD p c a d = Q p a c d := by
  unfold QAD
  split
  · next hz =>
    have h1 := Q_nonneg p hp false c false
    have h2 := Q_nonneg p hp false c true
    have h3 := Q_nonneg p hp true c false
    have h4 := Q_nonneg p hp true c true
    unfold QC at hz ⊢
    cases a <;> cases d <;> grind
  · next hne =>
    rw [Field.div_eq_mul_inv]
    have hmul : QC p c * (Q p a c d * (QC p c)⁻¹) = Q p a c d * (QC p c * (QC p c)⁻¹) := by grind
    rw [hmul, Field.mul_inv_cancel hne]; grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Q_margA (a : Bool) :
    Q p a false false + Q p a false true + Q p a true false + Q p a true true = sumBCD p a := by
  have hs := pCD_sum p a (bStar p)
  unfold Q
  have hfac : sumBCD p a * pCD p a (bStar p) false false +
      sumBCD p a * pCD p a (bStar p) false true +
      sumBCD p a * pCD p a (bStar p) true false +
      sumBCD p a * pCD p a (bStar p) true true =
      sumBCD p a * (pCD p a (bStar p) false false + pCD p a (bStar p) false true +
      pCD p a (bStar p) true false + pCD p a (bStar p) true true) := by grind
  rw [hs] at hfac; grind

/-- Explicit `PanelG` model realizing any normalized binary distribution `p`. -/
noncomputable def srcV (hp : Normalized p) : Source K Bool :=
  ⟨bools, QC p, QC_nonneg p hp, by simp only [bools, weighted]; have := QC_sum p hp; grind⟩

noncomputable def srcU (hp : Normalized p) : Source K ((Bool × Bool) × (Bool × Bool)) :=
  ⟨cross pairs pairs,
   fun u => QAD p false u.1.1 u.1.2 * QAD p true u.2.1 u.2.2,
   fun u => OrderedRing.mul_nonneg (QAD_nonneg p hp false u.1.1 u.1.2)
     (QAD_nonneg p hp true u.2.1 u.2.2),
   by
     have h := weighted_cross (p := fun u1 : Bool × Bool => QAD p false u1.1 u1.2)
       (q := fun u2 : Bool × Bool => QAD p true u2.1 u2.2) pairs pairs (fun _ => (1 : K))
     rw [h]
     simp only [pairs, weighted]
     have s0 := QAD_sum p false
     have s1 := QAD_sum p true
     grind⟩

noncomputable def srcW (hp : Normalized p) : Source K ((Bool × Bool) × (Bool × Bool) × (Bool × Bool)) :=
  ⟨cross pairs (cross pairs pairs),
   fun w => coupleProb p w.1.1 w.1.2 *
     (pCD p false w.1.1 w.2.1.1 w.2.1.2 * pCD p true w.1.2 w.2.2.1 w.2.2.2),
   fun w => OrderedRing.mul_nonneg (coupleProb_nonneg p hp w.1.1 w.1.2)
     (OrderedRing.mul_nonneg (pCD_nonneg p hp false w.1.1 w.2.1.1 w.2.1.2)
       (pCD_nonneg p hp true w.1.2 w.2.2.1 w.2.2.2)),
   by
     have h := weighted_cross_dep (p := fun b : Bool × Bool => coupleProb p b.1 b.2)
       (q := fun (b : Bool × Bool) (cd : (Bool × Bool) × (Bool × Bool)) =>
         pCD p false b.1 cd.1.1 cd.1.2 * pCD p true b.2 cd.2.1 cd.2.2)
       pairs (cross pairs pairs) (fun _ => (1 : K))
     rw [h]
     have hinner : ∀ b : Bool × Bool,
         weighted (fun cd : (Bool × Bool) × (Bool × Bool) =>
           pCD p false b.1 cd.1.1 cd.1.2 * pCD p true b.2 cd.2.1 cd.2.2)
           (cross pairs pairs) (fun _ => (1 : K)) = 1 := by
       intro ⟨b0, b1⟩
       have hc2 := weighted_cross (p := fun cd0 : Bool × Bool => pCD p false b0 cd0.1 cd0.2)
         (q := fun cd1 : Bool × Bool => pCD p true b1 cd1.1 cd1.2) pairs pairs (fun _ => (1 : K))
       rw [hc2]
       simp only [pairs, weighted]
       have h0 := pCD_sum p false b0
       have h1 := pCD_sum p true b1
       grind
     simp only [hinner]
     simp only [pairs, weighted]
     have hc := coupleProb_sum p
     grind⟩

noncomputable def binaryModel (hp : Normalized p) : PanelG K Bool Bool Bool Bool where
  U := (Bool × Bool) × (Bool × Bool)
  V := Bool
  W := (Bool × Bool) × (Bool × Bool) × (Bool × Bool)
  EA := Unit
  EB := Unit
  EC := Unit
  ED := Unit
  u := srcU p hp
  v := srcV p hp
  w := srcW p hp
  ea := unitSource
  eb := unitSource
  ec := unitSource
  ed := unitSource
  A u v _ := if v then u.2.1 else u.1.1
  B a w _ := if a then w.1.2 else w.1.1
  C b v w _ :=
    if w.1.1 = w.1.2 then v
    else if b = w.1.1 then w.2.1.1 else w.2.2.1
  D b c u w _ :=
    if w.1.1 = w.1.2 then (if c then u.2.2 else u.1.2)
    else if b = w.1.1 then w.2.1.2 else w.2.2.2

/-- Exact UV marginal of `(A, C, D)` in the diagonal (`b₀ = b₁`) regime is `Q(a, c, d)`. -/
theorem uv_diag (hp : Normalized p) (a c d : Bool) :
    (srcU p hp).sum (fun u => (srcV p hp).sum fun v =>
      if ((if v then u.2.1 else u.1.1) = a ∧ v = c ∧ (if v then u.2.2 else u.1.2) = d)
      then (1 : K) else 0) = Q p a c d := by
  simp only [Source.sum, srcU, srcV]
  have h := weighted_cross (p := fun u1 : Bool × Bool => QAD p false u1.1 u1.2)
    (q := fun u2 : Bool × Bool => QAD p true u2.1 u2.2) pairs pairs
    (fun u => weighted (QC p) bools fun v =>
      if ((if v then u.2.1 else u.1.1) = a ∧ v = c ∧ (if v then u.2.2 else u.1.2) = d)
      then (1 : K) else 0)
  rw [h]
  simp only [pairs, bools, weighted]
  have s0 := QAD_sum p false
  have s1 := QAD_sum p true
  have m0 := QAD_mul p hp false a d
  have m1 := QAD_mul p hp true a d
  cases a <;> cases c <;> cases d <;> simp <;> grind

/-- Exact UV marginal of `A` alone is `P(A = a)`. -/
theorem uv_margA (hp : Normalized p) (a : Bool) :
    (srcU p hp).sum (fun u => (srcV p hp).sum fun v =>
      if (if v then u.2.1 else u.1.1) = a then (1 : K) else 0) = sumBCD p a := by
  simp only [Source.sum, srcU, srcV]
  have h := weighted_cross (p := fun u1 : Bool × Bool => QAD p false u1.1 u1.2)
    (q := fun u2 : Bool × Bool => QAD p true u2.1 u2.2) pairs pairs
    (fun u => weighted (QC p) bools fun v =>
      if (if v then u.2.1 else u.1.1) = a then (1 : K) else 0)
  rw [h]
  simp only [pairs, bools, weighted]
  have s0 := QAD_sum p false
  have s1 := QAD_sum p true
  have m00 := QAD_mul p hp false a false
  have m01 := QAD_mul p hp false a true
  have m10 := QAD_mul p hp true a false
  have m11 := QAD_mul p hp true a true
  have hQ := Q_margA p a
  cases a <;> simp <;> grind

def binOut (w : (Bool × Bool) × (Bool × Bool) × (Bool × Bool))
    (u : (Bool × Bool) × (Bool × Bool)) (v : Bool) : Bool × Bool × Bool × Bool :=
  let a := if v then u.2.1 else u.1.1
  let b := if a then w.1.2 else w.1.1
  let c := if w.1.1 = w.1.2 then v else if b = w.1.1 then w.2.1.1 else w.2.2.1
  let d := if w.1.1 = w.1.2 then (if c then u.2.2 else u.1.2)
           else if b = w.1.1 then w.2.1.2 else w.2.2.2
  (a, b, c, d)

/-- Every normalized binary probability distribution is realized by Panel `(g)`. -/
theorem panelG_binary_saturated (hp : Normalized p) :
    ∀ x : Bool × Bool × Bool × Bool, (binaryModel p hp).law x = p x := by
  rintro ⟨a, b, c, d⟩
  have hlaw : (binaryModel p hp).law (a, b, c, d) =
      (srcW p hp).sum fun w => (srcU p hp).sum fun u => (srcV p hp).sum fun v =>
        if binOut w u v = (a, b, c, d) then (1 : K) else 0 := by
    simp only [PanelG.law, binaryModel, PanelG.out, binOut, unit_sum]
    rfl
  rw [hlaw]
  have hinner : ∀ w : (Bool × Bool) × (Bool × Bool) × (Bool × Bool),
      ((srcU p hp).sum fun u => (srcV p hp).sum fun v =>
        if binOut w u v = (a, b, c, d) then (1 : K) else 0) =
      if w.1.1 = w.1.2 then
        (if (if a then w.1.2 else w.1.1) = b then Q p a c d else 0)
      else
        (if (if a then w.1.2 else w.1.1) = b ∧
            (if a then w.2.2 else w.2.1) = (c, d) then sumBCD p a else 0) := by
    intro ⟨⟨b0, b1⟩, ⟨c0, d0⟩, ⟨c1, d1⟩⟩
    by_cases heq : b0 = b1
    · subst heq
      by_cases hb : b0 = b
      · subst hb
        have hrew : ∀ u v,
            (if binOut ((b0, b0), (c0, d0), (c1, d1)) u v = (a, b0, c, d) then (1 : K) else 0) =
            (if ((if v then u.2.1 else u.1.1) = a ∧ v = c ∧ (if v then u.2.2 else u.1.2) = d)
             then (1 : K) else 0) := by
          intro u v
          simp only [binOut, ite_true]
          cases (if v then u.2.1 else u.1.1) <;> cases a <;> simp
        have hsum1 : ((srcU p hp).sum fun u => (srcV p hp).sum fun v =>
            if binOut ((b0, b0), (c0, d0), (c1, d1)) u v = (a, b0, c, d) then (1 : K) else 0) =
            ((srcU p hp).sum fun u => (srcV p hp).sum fun v =>
            if ((if v then u.2.1 else u.1.1) = a ∧ v = c ∧ (if v then u.2.2 else u.1.2) = d)
            then (1 : K) else 0) := by
          congr 1; funext u; congr 1; funext v; exact hrew u v
        rw [hsum1, uv_diag p hp a c d]
        cases a <;> simp
      · have hrew : ∀ u v,
            (if binOut ((b0, b0), (c0, d0), (c1, d1)) u v = (a, b, c, d) then (1 : K) else 0) = 0 := by
          intro u v
          simp only [binOut, ite_true]
          cases (if v then u.2.1 else u.1.1) <;> simp [hb]
        have hsum1 : ((srcU p hp).sum fun u => (srcV p hp).sum fun v =>
            if binOut ((b0, b0), (c0, d0), (c1, d1)) u v = (a, b, c, d) then (1 : K) else 0) =
            ((srcU p hp).sum fun _ => (srcV p hp).sum fun _ => (0 : K)) := by
          congr 1; funext u; congr 1; funext v; exact hrew u v
        rw [hsum1]
        simp only [Source.sum, weighted_zero]
        cases a <;> simp [hb]
    · by_cases hhit : (if a then b1 else b0) = b ∧ (if a then (c1, d1) else (c0, d0)) = (c, d)
      · have hrew : ∀ u v,
            (if binOut ((b0, b1), (c0, d0), (c1, d1)) u v = (a, b, c, d) then (1 : K) else 0) =
            (if (if v then u.2.1 else u.1.1) = a then (1 : K) else 0) := by
          intro u v
          simp only [binOut, heq, ite_false]
          by_cases ha : (if v then u.2.1 else u.1.1) = a
          · rw [ha]
            rcases hhit with ⟨hb, hcd⟩
            cases a with
            | false =>
              simp only [Bool.false_eq_true, ite_false] at hb hcd ⊢
              rw [hb]; simp only [ite_true]
              have hc : c0 = c := congrArg Prod.fst hcd
              have hd : d0 = d := congrArg Prod.snd hcd
              simp [hc, hd]
            | true =>
              simp only [ite_true] at hb hcd ⊢
              have hne' : ¬ b1 = b0 := Ne.symm heq
              simp only [hne', ite_false]
              rw [hb]
              have hc : c1 = c := congrArg Prod.fst hcd
              have hd : d1 = d := congrArg Prod.snd hcd
              simp [hc, hd]
          · simp [ha]
        have hsum1 : ((srcU p hp).sum fun u => (srcV p hp).sum fun v =>
            if binOut ((b0, b1), (c0, d0), (c1, d1)) u v = (a, b, c, d) then (1 : K) else 0) =
            ((srcU p hp).sum fun u => (srcV p hp).sum fun v =>
            if (if v then u.2.1 else u.1.1) = a then (1 : K) else 0) := by
          congr 1; funext u; congr 1; funext v; exact hrew u v
        rw [hsum1, uv_margA p hp a]
        simp [heq, hhit]
      · have hrew : ∀ u v,
            (if binOut ((b0, b1), (c0, d0), (c1, d1)) u v = (a, b, c, d) then (1 : K) else 0) = 0 := by
          intro u v
          simp only [binOut, heq, ite_false]
          by_cases ha : (if v then u.2.1 else u.1.1) = a
          · rw [ha]
            cases a with
            | false =>
              simp only [Bool.false_eq_true, ite_false] at hhit ⊢
              by_cases hb : b0 = b
              · rw [hb]; simp only [ite_true]
                rw [if_neg]; intro hpair; apply hhit
                exact ⟨hb, Prod.ext (congrArg (fun t => t.2.2.1) hpair) (congrArg (fun t => t.2.2.2) hpair)⟩
              · simp [hb]
            | true =>
              simp only [ite_true] at hhit ⊢
              by_cases hb : b1 = b
              · have hne' : ¬ b1 = b0 := Ne.symm heq
                simp only [hne', ite_false]; rw [hb]
                rw [if_neg]; intro hpair; apply hhit
                exact ⟨hb, Prod.ext (congrArg (fun t => t.2.2.1) hpair) (congrArg (fun t => t.2.2.2) hpair)⟩
              · simp [hb]
          · simp [ha]
        have hsum1 : ((srcU p hp).sum fun u => (srcV p hp).sum fun v =>
            if binOut ((b0, b1), (c0, d0), (c1, d1)) u v = (a, b, c, d) then (1 : K) else 0) =
            ((srcU p hp).sum fun _ => (srcV p hp).sum fun _ => (0 : K)) := by
          congr 1; funext u; congr 1; funext v; exact hrew u v
        rw [hsum1]
        simp only [Source.sum, weighted_zero]
        simp [heq, hhit]
  have hsum : (srcW p hp).sum (fun w => (srcU p hp).sum fun u => (srcV p hp).sum fun v =>
      if binOut w u v = (a, b, c, d) then (1 : K) else 0) =
    (srcW p hp).sum (fun w =>
      if w.1.1 = w.1.2 then
        (if (if a then w.1.2 else w.1.1) = b then Q p a c d else 0)
      else
        (if (if a then w.1.2 else w.1.1) = b ∧
            (if a then w.2.2 else w.2.1) = (c, d) then sumBCD p a else 0)) := by
    congr 1; funext w; exact hinner w
  rw [hsum]
  simp only [Source.sum, srcW]
  have hwc := weighted_cross_dep (p := fun b : Bool × Bool => coupleProb p b.1 b.2)
    (q := fun (b : Bool × Bool) (cd : (Bool × Bool) × (Bool × Bool)) =>
      pCD p false b.1 cd.1.1 cd.1.2 * pCD p true b.2 cd.2.1 cd.2.2)
    pairs (cross pairs pairs)
    (fun w =>
      if w.1.1 = w.1.2 then
        (if (if a then w.1.2 else w.1.1) = b then Q p a c d else 0)
      else
        (if (if a then w.1.2 else w.1.1) = b ∧
            (if a then w.2.2 else w.2.1) = (c, d) then sumBCD p a else 0))
  rw [hwc]
  have hcd_sum : ∀ b0 b1 : Bool,
      weighted (fun cd : (Bool × Bool) × (Bool × Bool) =>
        pCD p false b0 cd.1.1 cd.1.2 * pCD p true b1 cd.2.1 cd.2.2)
        (cross pairs pairs)
        (fun cd =>
          if b0 = b1 then
            (if (if a then b1 else b0) = b then Q p a c d else 0)
          else
            (if (if a then b1 else b0) = b ∧
                (if a then cd.2 else cd.1) = (c, d) then sumBCD p a else 0)) =
      if b0 = b1 then
        (if (if a then b1 else b0) = b then Q p a c d else 0)
      else
        (if (if a then b1 else b0) = b then sumBCD p a * pCD p a b c d else 0) := by
    intro b0 b1
    have hc2 := weighted_cross (p := fun cd0 : Bool × Bool => pCD p false b0 cd0.1 cd0.2)
      (q := fun cd1 : Bool × Bool => pCD p true b1 cd1.1 cd1.2) pairs pairs
      (fun cd =>
        if b0 = b1 then
          (if (if a then b1 else b0) = b then Q p a c d else 0)
        else
          (if (if a then b1 else b0) = b ∧
              (if a then cd.2 else cd.1) = (c, d) then sumBCD p a else 0))
    rw [hc2]
    simp only [pairs, weighted]
    have h0 := pCD_sum p false b0
    have h1 := pCD_sum p true b1
    cases a <;> cases b0 <;> cases b1 <;> cases b <;> cases c <;> cases d <;> simp <;> grind
  have hcd_sum' : ∀ x : Bool × Bool,
      weighted (fun cd : (Bool × Bool) × (Bool × Bool) =>
        pCD p false x.1 cd.1.1 cd.1.2 * pCD p true x.2 cd.2.1 cd.2.2)
        (cross pairs pairs)
        (fun y =>
          if x.1 = x.2 then
            (if (if a then x.2 else x.1) = b then Q p a c d else 0)
          else
            (if (if a then x.2 else x.1) = b ∧
                (if a then y.2 else y.1) = (c, d) then sumBCD p a else 0)) =
      if x.1 = x.2 then
        (if (if a then x.2 else x.1) = b then Q p a c d else 0)
      else
        (if (if a then x.2 else x.1) = b then sumBCD p a * pCD p a b c d else 0) :=
    fun ⟨b0, b1⟩ => hcd_sum b0 b1
  simp only [hcd_sum']
  simp only [pairs, weighted]
  have hm0 := coupleProb_marg0 p b
  have hm1 := coupleProb_marg1 p b
  have hbm := pB_mul p hp a b
  have hcm := pCD_mul p hp a b c d
  have hdiag : coupleProb p b b * Q p a c d = coupleProb p b b * (sumBCD p a * pCD p a b c d) := by
    by_cases hbb : b = bStar p
    · rw [hbb]; rfl
    · rw [coupleProb_diag_zero p b hbb]; grind
  cases a <;> cases b <;> simp <;> grind

/-- Concrete instantiation over `Rat`. -/
theorem panelG_binary_saturated_rat (p : Bool × Bool × Bool × Bool → Rat) (hp : Normalized p) :
    ∀ x : Bool × Bool × Bool × Bool, (binaryModel p hp).law x = p x :=
  panelG_binary_saturated p hp

end BinarySat

end Conjecture1
