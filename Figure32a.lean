import Std
namespace Figure32a
abbrev Bit := Bool
abbrev Pair := Bit × Bit
abbrev Outcome := Bit × Bit × Bit × Bit
abbrev Plans := Bit → Pair

-- U = (row, coin), V = column, W = a permitted response plan.
-- The subtype constrains W alone. Every combination of U,V,W is used.
structure Model where
  allow : Plans → Prop
  A : (Bit × Bit) → Bit → Bit
  B : Bit → Subtype allow → Bit
  C : Bit → Bit → Subtype allow → Bit
  D : Bit → Bit → (Bit × Bit) → Bit

def generate (m : Model) (u : Bit × Bit) (v : Bit) (w : Subtype m.allow) : Outcome :=
  let a := m.A u v
  let b := m.B a w
  let c := m.C b v w
  (a,b,c,m.D b c u)

def support (m : Model) (x : Outcome) : Prop :=
  ∃ u v w, generate m u v w = x

def BinarySaturation : Prop :=
  ∀ S : Outcome → Prop, (∃ x, S x) → ∃ m : Model, ∀ x, support m x ↔ S x

-- A triple generator also returns a decoder for A using only R,B,C.
structure Core (T : Bit → Pair → Prop) where
  allow : Plans → Prop
  A : Bit → Bit → Bit
  B : Bit → Subtype allow → Bit
  C : Bit → Bit → Subtype allow → Bit
  readA : Bit → Pair → Bit
  sound : ∀ r v w, let a := A r v; let b := B a w; let p := (b,C b v w)
                   T a p ∧ readA r p = a
  cover : ∀ a p, T a p → ∃ r v w, A r v = a ∧ B a w = p.1 ∧ C p.1 v w = p.2

open Classical
variable {T : Bit → Pair → Prop}

theorem disjointCase (h : ∀ a p, T a p → ¬ T (!a) p)
    (a₀ : Bit) (p₀ : Pair) (h₀ : T a₀ p₀) : Nonempty (Core T) := by
  let act := fun a => ∃ p, T a p
  let sel := fun v => if act v then v else a₀
  have live (v) : act (sel v) := by
    unfold sel
    split
    · assumption
    · exact ⟨_,h₀⟩
  refine ⟨{ allow := fun w => ∀ a, act a → T a (w a)
            A := fun _ v => sel v
            B := fun a w => (w.val a).1
            C := fun _ v w => (w.val (sel v)).2
            readA := fun _ p => decide (T true p)
            sound := ?_
            cover := ?_ }⟩
  · intro r v w
    have ht := w.property _ (live v)
    refine ⟨ht, ?_⟩
    change decide (T true (w.val (sel v))) = sel v
    generalize sel v = a at *
    cases a
    · exact decide_eq_false (h _ _ ht)
    · exact decide_eq_true ht
  · intro a p hp
    let w := fun x => if x = a then p else
      if hx : act x then Classical.choose hx else p
    have ok (x) (hx : act x) : T x (w x) := by
      by_cases e : x = a
      · subst x; simpa [w] using hp
      · simpa [w,e,hx] using Classical.choose_spec hx
    have ha : act a := ⟨_,hp⟩
    exact ⟨false,a,⟨w,ok⟩,by simp [sel,ha,w]⟩

def Fits (p q : Pair) := p.1 = q.1 → p.2 = q.2

theorem compatibleCase (h : ∀ a p, T a p → ∃ q, T (!a) q ∧ Fits p q) :
    Nonempty (Core T) := by
  refine ⟨{ allow := fun w => (∀ a, T a (w a)) ∧ Fits (w false) (w true)
            A := fun r _ => r
            B := fun a w => (w.val a).1
            C := fun b _ w => if b = (w.val false).1 then (w.val false).2 else (w.val true).2
            readA := fun r _ => r
            sound := ?_
            cover := ?_ }⟩
  · intro r v w
    have ht := w.property.1 r
    have hf := w.property.2
    cases r
    · simpa using ht
    · dsimp
      split
      · next e => rw [hf e.symm]; exact ⟨ht,rfl⟩
      · exact ⟨ht,rfl⟩
  · intro a p hp
    obtain ⟨q,hq,hf⟩ := h a p hp
    cases a
    · exact ⟨false,false,⟨fun x => if x then q else p,
        (by intro x; cases x; exact hp; exact hq),hf⟩,by simp⟩
    · refine ⟨true,false,⟨fun x => if x then p else q,
        (by intro x; cases x; exact hq; exact hp),fun e => (hf e.symm).symm⟩,?_⟩
      simp; intro e; exact (hf e).symm

theorem conflictCase (a k l : Bit) (hit : T a (k,l))
    (shared : T a (k,!l)) (other : T (!a) (k,!l))
    (only : ∀ q, T (!a) q → q = (k,!l)) : Nonempty (Core T) := by
  refine ⟨{ allow := fun w => T a (w false)
            A := fun r v => if r || v then a else !a
            B := fun x w => if x = a then (w.val false).1 else k
            C := fun b v w => if b = k then (if v then l else !l) else (w.val false).2
            readA := fun r p => if r = false ∧ p = (k,!l) then !a else a
            sound := ?_
            cover := ?_ }⟩
  · intro r v w
    have hw := w.property
    have ne : (!a) ≠ a := by cases a <;> decide
    have nl : l ≠ (!l) := by cases l <;> decide
    cases r <;> cases v <;> by_cases e : (w.val false).1 = k <;>
      simp [e,ne,nl,other,hit,shared,hw]
  · intro x p hp
    by_cases e : x = a
    · subst x
      refine ⟨true,decide (p.2 = l),⟨fun _ => p,hp⟩,?_⟩
      rcases p with ⟨b,c⟩
      cases c <;> cases l <;> simp
    · have ex : x = (!a) := by cases x <;> cases a <;> simp_all
      subst x
      rw [only p hp]
      have ne : (!a) ≠ a := by cases a <;> decide
      exact ⟨false,false,⟨fun _ => (k,l),hit⟩,by simp [ne]⟩

theorem triples (a₀ : Bit) (p₀ : Pair) (h₀ : T a₀ p₀) : Nonempty (Core T) := by
  by_cases hd : ∀ a p, T a p → ¬ T (!a) p
  · exact disjointCase hd a₀ p₀ h₀
  by_cases hc : ∀ a p, T a p → ∃ q, T (!a) q ∧ Fits p q
  · exact compatibleCase hc
  simp only [not_forall,not_exists,not_and,not_not] at hd hc
  obtain ⟨x,p,hx,hn⟩ := hd
  obtain ⟨a,⟨k,l⟩,hit,bad⟩ := hc
  have only (q) (hq : T (!a) q) : q = (k,!l) := by
    have h := bad q hq
    unfold Fits at h
    rcases q with ⟨b,c⟩
    cases b <;> cases c <;> cases k <;> cases l <;> simp_all
  have both : T a p ∧ T (!a) p := by cases x <;> cases a <;> simp_all
  rw [only p both.2] at both
  exact conflictCase a k l hit both.1 both.2 only

def project (S : Outcome → Prop) (a : Bit) (p : Pair) : Prop :=
  ∃ d, S (a,p.1,p.2,d)

-- Keep the proposed bit whenever possible. Otherwise its complement is forced.
noncomputable def finish (S : Outcome → Prop) (a b c i : Bit) : Bit :=
  if S (a,b,c,i) then i else !i

theorem finish_ok (S : Outcome → Prop) (a b c i : Bit)
    (h : project S a (b,c)) : S (a,b,c,finish S a b c i) := by
  obtain ⟨d,hd⟩ := h
  change S (a,b,c,d) at hd
  unfold finish
  split
  · assumption
  · next hn =>
      have ne : d ≠ i := by intro e; exact hn (e ▸ hd)
      have eq : (!i) = d := by cases d <;> cases i <;> simp_all
      rw [eq]; exact hd

noncomputable def liftCore (S : Outcome → Prop) (g : Core (project S)) : Model where
  allow := g.allow
  A u v := g.A u.1 v
  B := g.B
  C := g.C
  D b c u := finish S (g.readA u.1 (b,c)) b c u.2

theorem lift_exact (S : Outcome → Prop) (g : Core (project S)) (x : Outcome) :
    support (liftCore S g) x ↔ S x := by
  constructor
  · rintro ⟨⟨r,i⟩,v,w,rfl⟩
    obtain ⟨ht,ha⟩ := g.sound r v w
    dsimp [generate,liftCore]
    rw [ha]
    exact finish_ok S _ _ _ i ht
  · rcases x with ⟨a,b,c,d⟩
    intro hx
    obtain ⟨r,v,w,ha,hb,hc⟩ := g.cover a (b,c) ⟨d,hx⟩
    have hr := (g.sound r v w).2
    change g.B a w = b at hb
    change g.C b v w = c at hc
    rw [ha,hb,hc] at hr
    exact ⟨(r,d),v,w,by simp [generate,liftCore,ha,hb,hc,hr,finish,hx]⟩

theorem figure32a_saturation : BinarySaturation := by
  intro S hs
  obtain ⟨⟨a,b,c,d⟩,hx⟩ := hs
  obtain ⟨g⟩ := triples (T := project S) a (b,c) ⟨d,hx⟩
  exact ⟨liftCore S g, lift_exact S g⟩

#print axioms figure32a_saturation
end Figure32a

namespace Figure32a
open Classical

def pairs : List Pair := [(false,false),(false,true),(true,false),(true,true)]

theorem allPairs (p : Pair) : p ∈ pairs := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

-- A plan is uniquely specified by its responses to false and true.
def plan (p q : Pair) : Plans := fun a => if a then q else p

noncomputable def plansFor (m : Model) : List (Subtype m.allow) :=
  let all := pairs.flatMap fun p => pairs.map (plan p)
  let ok := all.filter fun w => decide (m.allow w)
  ok.pmap (fun w h => (⟨w,h⟩ : Subtype m.allow))
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem allPlans (m : Model) (w : Subtype m.allow) : w ∈ plansFor m := by
  apply List.mem_pmap.mpr
  refine ⟨w.val,List.mem_filter.mpr ⟨?_,decide_eq_true w.property⟩,rfl⟩
  exact List.mem_flatMap.mpr ⟨_,allPairs (w.val false),List.mem_map.mpr
    ⟨_,allPairs (w.val true),by funext a; cases a <;> rfl⟩⟩

-- Each entry is one equally likely latent draw. Keep repeated outcomes.
noncomputable def draws (m : Model) : List Outcome :=
  pairs.flatMap fun u => [false,true].flatMap fun v =>
    (plansFor m).map (generate m u v)

theorem draws_support (m : Model) (x : Outcome) : x ∈ draws m ↔ support m x := by
  simp only [draws,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨u,_,v,_,w,_,h⟩
    exact ⟨u,v,w,h⟩
  · rintro ⟨u,v,w,h⟩
    exact ⟨u,allPairs u,v,by cases v <;> decide,w,allPlans m w,h⟩

def mass (xs : List Outcome) (x : Outcome) : Rat :=
  (xs.count x : Rat) / (xs.length : Rat)

theorem positive_mass (xs : List Outcome) (x : Outcome) :
    0 < mass xs x ↔ x ∈ xs := by
  rw [mass,Rat.div_def]
  constructor
  · intro h
    apply List.count_pos_iff.mp
    cases hz : xs.count x with
    | zero => simp [hz,Rat.zero_mul] at h
    | succ => exact Nat.succ_pos _
  · intro h
    exact Rat.mul_pos (Rat.natCast_pos.mpr (List.count_pos_iff.mpr h))
      (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (List.length_pos_of_mem h)))

def outcomes : List Outcome :=
  pairs.flatMap fun ab => pairs.map fun cd => (ab.1,ab.2,cd)

theorem oneSlot (x : Outcome) : outcomes.count x = 1 := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem addDraw (xs labels : List Outcome) (x : Outcome) :
    (labels.map fun y => (x :: xs).count y).sum =
    (labels.map fun y => xs.count y).sum + labels.count x := by
  induction labels with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [List.count_cons,beq_iff_eq]
    by_cases h : x = y
    · subst y; simp; omega
    · simp [h,Ne.symm h]; omega

theorem totalCount (xs : List Outcome) :
    (outcomes.map fun y => xs.count y).sum = xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih => rw [addDraw,ih,oneSlot,List.length_cons]

theorem scaleCounts (xs labels : List Outcome) :
    (labels.map (mass xs)).sum =
      (((labels.map fun y => xs.count y).sum : Nat) : Rat) * (xs.length : Rat)⁻¹ := by
  induction labels with
  | nil => simp [Rat.zero_mul]
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,
        Rat.natCast_add,Rat.add_mul]
    rfl

theorem normalized (xs : List Outcome) (h : 0 < xs.length) :
    (outcomes.map (mass xs)).sum = 1 := by
  rw [scaleCounts,totalCount]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr h))

theorem uniform_support (S : Outcome → Prop) (hs : ∃ x, S x) :
    ∃ m : Model, 0 < (draws m).length ∧
      (outcomes.map (mass (draws m))).sum = 1 ∧
      (∀ x, 0 ≤ mass (draws m) x) ∧
      ∀ x, 0 < mass (draws m) x ↔ S x := by
  obtain ⟨m,hm⟩ := figure32a_saturation S hs
  obtain ⟨x,hx⟩ := hs
  have hp := List.length_pos_of_mem ((draws_support m x).mpr ((hm x).mpr hx))
  refine ⟨m,hp,normalized _ hp,?_,fun y =>
    (positive_mass _ y).trans ((draws_support m y).trans (hm y))⟩

  intro y
  exact Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hp)))
end Figure32a

namespace Figure32a

-- Distinguish plans by the ordered pair of their two responses.
theorem plans_once (m : Model) : (plansFor m).Nodup := by
  unfold plansFor List.Nodup
  apply (List.pairwise_pmap _).mpr
  apply List.Pairwise.imp (R := fun f g : Plans => f ≠ g)
  · intro f g h _ _ e
    exact h (congrArg Subtype.val e)
  apply List.Pairwise.filter
  apply List.Pairwise.imp (R := fun f g : Plans =>
    (f false, f true) ≠ (g false, g true))
  · intro f g h e
    exact h (by rw [e])
  apply (List.pairwise_map (f := fun f : Plans => (f false, f true))
    (R := fun a b => a ≠ b)).mp
  decide

def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

theorem cross_length {α β : Type} (xs : List α) (ys : List β) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    unfold cross at *
    simp [ih,Nat.add_mul,Nat.add_comm]

theorem cross_count {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → Bool) :
    (cross xs ys).countP (fun z => p z.1 && q z.2) = xs.countP p * ys.countP q := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    unfold cross at *
    rw [List.flatMap_cons,List.countP_append,List.countP_map,ih,List.countP_cons]
    cases e : p x <;> simp [Function.comp_def,e,Nat.add_mul,Nat.add_comm]


def freq {α : Type} (xs : List α) (p : α → Bool) : Rat :=
  (xs.countP p : Rat) / (xs.length : Rat)

theorem cross_freq {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → Bool) :
    freq (cross xs ys) (fun z => p z.1 && q z.2) = freq xs p * freq ys q := by
  unfold freq
  rw [cross_count,cross_length,Rat.natCast_mul,Rat.natCast_mul]
  have swap (a b c : Rat) : a * (b * c) = b * (a * c) := by
    rw [← Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]
  simp only [Rat.div_def,Rat.inv_mul_rev,Rat.mul_assoc,Rat.mul_comm,swap]

noncomputable def latent (m : Model) :=
  cross pairs (cross [false,true] (plansFor m))

theorem latent_draws (m : Model) :
    (latent m).map (fun z => generate m z.1 z.2.1 z.2.2) = draws m := by
  simp only [latent,cross,List.map_flatMap,List.map_map,Function.comp_def,draws]

def Independent (m : Model) : Prop :=
  ∀ (p : Pair → Bool) (q : Bit → Bool) (r : Subtype m.allow → Bool),
    freq (latent m) (fun z => p z.1 && (q z.2.1 && r z.2.2)) =
      freq pairs p * (freq [false,true] q * freq (plansFor m) r)

theorem latent_independent (m : Model) : Independent m := by
  intro p q r
  rw [latent,cross_freq pairs (cross [false,true] (plansFor m)) p (fun z => q z.1 && r z.2),cross_freq]


-- Use the actual product sample space for the visible distribution.
noncomputable def observed (m : Model) :=
  (latent m).map (fun z => generate m z.1 z.2.1 z.2.2)

theorem independent_support (S : Outcome → Prop) (hs : ∃ x, S x) :
    ∃ m : Model, 0 < (latent m).length ∧
      (plansFor m).Nodup ∧ (∀ w : Subtype m.allow, w ∈ plansFor m) ∧
      Independent m ∧
      (outcomes.map (mass (observed m))).sum = 1 ∧
      (∀ x, 0 ≤ mass (observed m) x) ∧
      ∀ x, 0 < mass (observed m) x ↔ S x := by
  obtain ⟨m,hpos,hnorm,hzero,hS⟩ := uniform_support S hs
  have size : (draws m).length = (latent m).length := by
    rw [← latent_draws,List.length_map]
  rw [size] at hpos
  refine ⟨m,hpos,plans_once m,allPlans m,latent_independent m,?_⟩
  unfold observed
  rw [latent_draws]
  exact ⟨hnorm,hzero,hS⟩

end Figure32a

namespace Figure32a.Weighted

-- A binary probability table, including rows for unreachable histories.
structure Row where
  prob : Bit → Rat
  nn : ∀ i, 0 ≤ prob i
  total : prob false + prob true = 1

def sum2 (f : Bit → Rat) := f false + f true

theorem splitRow (f : Bit → Rat) (h : ∀ i, 0 ≤ f i) :
    ∃ r : Row, ∀ i, sum2 f * r.prob i = f i := by
  unfold sum2
  by_cases e : f false + f true = 0
  · have hf : f false ≤ f false + f true := by
      simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := f false)).mpr (h true)
    have ht : f true ≤ f false + f true := by
      simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := f true)).mpr (h false)
    rw [e] at hf ht
    refine ⟨⟨fun i => if i then 0 else 1,by intro i; cases i <;> decide,by simp [Rat.add_zero]⟩,?_⟩
    intro i
    rw [e,Rat.zero_mul]
    cases i
    · exact Rat.le_antisymm (h false) hf
    · exact Rat.le_antisymm (h true) ht
  · have pos := Rat.lt_of_le_of_ne (Rat.add_nonneg (h false) (h true)) (Ne.symm e)
    refine ⟨⟨fun i => f i / (f false + f true),?_,?_⟩,?_⟩
    · intro i
      exact Rat.mul_nonneg (h i) (Rat.le_of_lt (Rat.inv_pos.mpr pos))
    · rw [Rat.div_def,Rat.div_def,← Rat.add_mul,Rat.mul_inv_cancel _ e]
    · intro i
      exact (Rat.mul_comm _ _).trans (Rat.div_mul_cancel e)

abbrev Law := Bit → Bit → Bit → Bit → Rat

def abc (p : Law) (a b c : Bit) := sum2 (p a b c)
def ab (p : Law) (a b : Bit) := sum2 (abc p a b)
def marginal (p : Law) (a : Bit) := sum2 (ab p a)

structure Distribution (p : Law) : Prop where
  nn : ∀ a b c d, 0 ≤ p a b c d
  total : sum2 (marginal p) = 1

-- V is copied to A. U and W each have one state. B,C,D use local stochastic rows.
-- C can read V and B, while D can only read B and C.
structure CopyModel where
  V : Row
  B : Bit → Row
  C : Bit → Bit → Row
  D : Bit → Bit → Row

def output (m : CopyModel) : Law := fun a b c d =>
  m.V.prob a * (m.B a).prob b * (m.C b a).prob c * (m.D b c).prob d


-- A single conditional row for D works across both values of A.
def SharedD (p : Law) : Prop :=
  ∀ b c, ∃ r : Row, ∀ a d, abc p a b c * r.prob d = p a b c d

theorem copy_iff (p : Law) (hp : Distribution p) :
    (∃ m : CopyModel, output m = p) ↔ SharedD p := by
  constructor
  · rintro ⟨m,rfl⟩ b c
    refine ⟨m.D b c,?_⟩
    intro a d
    simp only [abc,sum2,output,← Rat.mul_add,(m.D b c).total,Rat.mul_one]
  · intro hd
    have hc (a b c) : 0 ≤ abc p a b c :=
      Rat.add_nonneg (hp.nn a b c false) (hp.nn a b c true)
    have hb (a b) : 0 ≤ ab p a b :=
      Rat.add_nonneg (hc a b false) (hc a b true)
    have ha (a) : 0 ≤ marginal p a :=
      Rat.add_nonneg (hb a false) (hb a true)
    have bs (a) := splitRow (ab p a) (hb a)
    have cs (b a) := splitRow (abc p a b) (hc a b)
    refine ⟨⟨⟨marginal p,ha,hp.total⟩,fun a => Classical.choose (bs a),
      fun b a => Classical.choose (cs b a),fun b c => Classical.choose (hd b c)⟩,?_⟩
    funext a b c d
    dsimp only [output]
    rw [marginal,Classical.choose_spec (bs a) b,ab,Classical.choose_spec (cs b a) c]
    exact Classical.choose_spec (hd b c) a d

-- If a BC pair appears with one A value, it cannot appear with the other.
def DisjointSlices (p : Law) : Prop :=
  ∀ b c, abc p false b c = 0 ∨ abc p true b c = 0

theorem disjoint_exact (p : Law) (hp : Distribution p) (hd : DisjointSlices p) :
    ∃ m : CopyModel, output m = p := by
  apply (copy_iff p hp).mpr
  intro b c
  have rows (a) : ∃ r : Row, ∀ d, abc p a b c * r.prob d = p a b c d :=
    splitRow _ (hp.nn a b c)
  have zero (a) (h : abc p a b c = 0) (r : Row) (d : Bit) :
      abc p a b c * r.prob d = p a b c d := by
    obtain ⟨s,hs⟩ := rows a
    rw [← hs d,h,Rat.zero_mul,Rat.zero_mul]
  rcases hd b c with h | h
  · obtain ⟨r,hr⟩ := rows true
    refine ⟨r,?_⟩
    intro a
    cases a
    · exact zero false h r
    · exact hr
  · obtain ⟨r,hr⟩ := rows false
    refine ⟨r,?_⟩
    intro a
    cases a
    · exact hr
    · exact zero true h r

end Figure32a.Weighted

namespace Figure32a.Weighted

-- Explicit stochastic submodel of the graph. U and W have one state each,
-- so only V needs to be summed out. The C kernel never reads A directly.
structure OneSource where
  V : Row
  A : Bit → Row
  B : Bit → Row
  C : Bit → Bit → Row
  D : Bit → Bit → Row

def visible (g : OneSource) : Law := fun a b c d =>
  sum2 fun v => g.V.prob v * (g.A v).prob a * (g.B a).prob b *
    (g.C b v).prob c * (g.D b c).prob d

def point (v : Bit) : Row where
  prob i := if v = i then 1 else 0
  nn := by intro i; split <;> decide
  total := by cases v <;> simp [Rat.add_zero,Rat.zero_add]

def embed (m : CopyModel) : OneSource :=
  ⟨m.V,point,m.B,m.C,m.D⟩

theorem marginalize (m : CopyModel) : visible (embed m) = output m := by
  funext a b c d
  cases a <;> simp [visible,embed,point,sum2,output,Rat.mul_zero,
    Rat.zero_mul,Rat.add_zero,Rat.zero_add]

theorem weighted_disjoint (p : Law) (hp : Distribution p) (hd : DisjointSlices p) :
    ∃ g : OneSource, visible g = p := by
  obtain ⟨m,hm⟩ := disjoint_exact p hp hd
  exact ⟨embed m,(marginalize m).trans hm⟩

end Figure32a.Weighted

namespace Figure32a.Weighted

-- U and W are independent bits. V has one state. A copies U.
-- C sees B,W. D sees B,C,U. Neither sees the other source.
structure UModel where
  U : Row
  W : Row
  B : Bit → Bit → Row
  C : Bit → Bit → Row
  D : Bit → Bit → Bit → Row

def viaU (g : UModel) : Law := fun a b c d =>
  sum2 fun u => sum2 fun w =>
    g.U.prob u * g.W.prob w * (point u).prob a *
      (g.B a w).prob b * (g.C b w).prob c * (g.D b c u).prob d

-- D is unrestricted after U=A, so it suffices to match the ABC marginal.
def prefixMass (g : UModel) (a b c : Bit) :=
  sum2 fun w => g.U.prob a * g.W.prob w * (g.B a w).prob b * (g.C b w).prob c

theorem revealA (g : UModel) (a b c d : Bit) :
    viaU g a b c d = prefixMass g a b c * (g.D b c a).prob d := by
  cases a <;> simp only [viaU,prefixMass,sum2,point,if_true,Bool.false_eq_true,
    Bool.true_eq_false,if_false,Rat.mul_zero,Rat.zero_mul,Rat.zero_add,
    Rat.add_zero,Rat.mul_one,Rat.add_mul]

theorem extendD (p : Law) (hp : Distribution p) (g : UModel)
    (h : ∀ a b c, prefixMass g a b c = abc p a b c) :
    ∃ model : UModel, viaU model = p := by
  have rows (b c u) := splitRow (p u b c) (hp.nn u b c)
  let model := { g with D := fun b c u => Classical.choose (rows b c u) }
  refine ⟨model,?_⟩
  funext a b c d
  rw [revealA]
  change prefixMass g a b c * (Classical.choose (rows b c a)).prob d = _
  rw [h]
  exact Classical.choose_spec (rows b c a) d

-- W records whether B differs from A. C recovers A as B xor W.
def FlipLaw (p : Law) : Prop :=
  ∃ w : Row, ∀ a b, ab p a b = marginal p a * w.prob (a ^^ b)


theorem abc_nn (p : Law) (hp : Distribution p) (a b c : Bit) :
    0 ≤ abc p a b c := Rat.add_nonneg (hp.nn a b c false) (hp.nn a b c true)

theorem ab_nn (p : Law) (hp : Distribution p) (a b : Bit) :
    0 ≤ ab p a b := Rat.add_nonneg (abc_nn p hp a b false) (abc_nn p hp a b true)

def sourceA (p : Law) (hp : Distribution p) : Row :=
  ⟨marginal p,fun a => Rat.add_nonneg (ab_nn p hp a false) (ab_nn p hp a true),hp.total⟩

theorem flip_exact (p : Law) (hp : Distribution p) (hf : FlipLaw p) :
    ∃ g : UModel, viaU g = p := by
  obtain ⟨w,hw⟩ := hf
  have rows (a b) := splitRow (abc p a b) (abc_nn p hp a b)
  let g : UModel := ⟨sourceA p hp,w,fun a x => point (a ^^ x),
    fun b x => Classical.choose (rows (b ^^ x) b),fun _ _ _ => point false⟩
  apply extendD p hp g
  intro a b c
  have step : prefixMass g a b c = marginal p a * w.prob (a ^^ b) *
      (Classical.choose (rows a b)).prob c := by
    cases a <;> cases b <;> simp [prefixMass,g,sum2,point,sourceA,
      Rat.mul_zero,Rat.zero_mul,Rat.zero_add,Rat.add_zero]
  rw [step,← hw]
  exact Classical.choose_spec (rows a b) c

-- Even without a common flip rate, a C row depending on B alone suffices.
def SharedC (p : Law) : Prop :=
  ∀ b, ∃ r : Row, ∀ a c, ab p a b * r.prob c = abc p a b c

theorem sharedC_exact (p : Law) (hp : Distribution p) (hc : SharedC p) :
    ∃ g : UModel, viaU g = p := by
  have rows (a) := splitRow (ab p a) (ab_nn p hp a)
  let g : UModel := ⟨sourceA p hp,point false,fun a _ => Classical.choose (rows a),
    fun b _ => Classical.choose (hc b),fun _ _ _ => point false⟩
  apply extendD p hp g
  intro a b c
  simp only [prefixMass,g,sum2,point,sourceA,if_true,Bool.false_eq_true,
    if_false,Rat.mul_zero,Rat.zero_mul,Rat.add_zero,Rat.mul_one]
  exact (congrArg (fun t => t * (Classical.choose (hc b)).prob c)
    (Classical.choose_spec (rows a) b)).trans (Classical.choose_spec (hc b) a c)

end Figure32a.Weighted

namespace Figure32a.Weighted

-- Both A slices use every BC pair. C agrees with A three quarters of
-- the time, and D always equals A. B is fair independently of A.
def overlapExample : Law := fun a _ c d =>
  if d = a then (if c = a then 3/16 else 1/16) else 0

theorem example_valid : Distribution overlapExample := by
  constructor
  · intro a b c d
    unfold overlapExample
    split
    · split <;> decide +kernel
    · decide +kernel
  · decide +kernel

theorem example_flip : FlipLaw overlapExample := by
  refine ⟨⟨fun _ => 1/2,by intro; decide +kernel,by decide +kernel⟩,?_⟩
  intro a b
  cases a <;> cases b <;> decide +kernel

theorem overlap_separation :
    (∃ g : UModel, viaU g = overlapExample) ∧
    ¬ (∃ m : CopyModel, output m = overlapExample) := by
  refine ⟨flip_exact _ example_valid example_flip,?_⟩
  intro h
  obtain ⟨r,hr⟩ := (copy_iff _ example_valid).mp h false false
  have hz := hr true false
  rw [show overlapExample true false false false = 0 by rfl] at hz
  have z := (Rat.mul_eq_zero.mp hz).resolve_left (by decide +kernel)
  have he := hr false false
  rw [z,Rat.mul_zero] at he
  exact (by decide +kernel : (0 : Rat) ≠ overlapExample false false false false) he

end Figure32a.Weighted

namespace Figure32a.Weighted

theorem example_all_pairs (a b c : Bit) : 0 < abc overlapExample a b c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem example_needs_more_than_sharedC : ¬ SharedC overlapExample := by
  intro h
  obtain ⟨r,hr⟩ := h false
  have same : ab overlapExample false false = ab overlapExample true false := by
    decide +kernel
  have e := hr false false
  rw [same,hr true false] at e
  exact (by decide +kernel :
    abc overlapExample true false false ≠ abc overlapExample false false false) e

end Figure32a.Weighted

namespace Figure32a.Weighted

-- Stochastic submodel of Figure 32(a). U = (s,t) has a product law.
-- A sees U,V. B sees A,W. C sees B,V,W. D sees B,C,U.
-- In rescueModel only U and V carry randomness. W is fixed to false,
-- and both B and C ignore W.
structure FullModel where
  S : Row
  T : Row
  V : Row
  W : Row
  A : Bit → Bit → Bit → Row
  B : Bit → Bit → Row
  C : Bit → Bit → Bit → Row
  D : Bit → Bit → Bit → Bit → Row

def fullLaw (g : FullModel) : Law := fun a b c d =>
  sum2 fun s => sum2 fun t => sum2 fun v => sum2 fun w =>
    g.S.prob s * g.T.prob t * g.V.prob v * g.W.prob w *
      (g.A s t v).prob a * (g.B a w).prob b * (g.C b v w).prob c *
      (g.D b c s t).prob d

-- A is fair, B = 0, D = A and C agrees with A with probability 3/5.
def rescue : Law := fun a b c d =>
  if b = false ∧ d = a then (if c = a then 3/10 else 2/10) else 0

theorem rescue_valid : Distribution rescue := by
  constructor
  · intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  · decide +kernel

-- Both A values use both BC cells with B = 0.
theorem rescue_overlap (a c : Bit) : 0 < abc rescue a false c := by
  cases a <;> cases c <;> decide +kernel

-- The conditional BC tables L (A = 0) and R (A = 1) satisfy
-- L(0,0) + R(0,1) = 6/5 > 1, the inequality a plan model needs.
theorem rescue_violates :
    1 < abc rescue false false false / marginal rescue false +
      abc rescue true false true / marginal rescue true := by
  decide +kernel

def bias : Row where
  prob i := if i then 4/5 else 1/5
  nn := by intro i; cases i <;> decide +kernel
  total := by decide +kernel

def fair : Row where
  prob _ := 1/2
  nn := by intro; decide +kernel
  total := by decide +kernel

-- s = 0: A = V, C = V and D reads C. s = 1: A = t and D reads t.
def rescueModel : FullModel where
  S := bias
  T := fair
  V := fair
  W := point false
  A s t v := point (if s then t else v)
  B _ _ := point false
  C _ v _ := point v
  D _ c s t := point (if s then t else c)

theorem rescue_realized : fullLaw rescueModel = rescue := by
  funext a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem rescue_full : ∃ g : FullModel, fullLaw g = rescue :=
  ⟨rescueModel, rescue_realized⟩

end Figure32a.Weighted

namespace Figure32a.Weighted

def readBit (c s t : Bit) := if c then t else s

def fixed (k : Bit) (v : Row) (f : Bit → Row) (h : Bit → Bit → Row) : FullModel where
  S := f false
  T := f true
  V := v
  W := point false
  A s t c := point (readBit c s t)
  B _ _ := point k
  C _ c _ := point c
  D _ c s t := h (readBit c s t) c

theorem reduce_fixed (k : Bit) (v : Row) (f : Bit → Row) (h : Bit → Bit → Row)
    (a b c d : Bit) :
    fullLaw (fixed k v f h) a b c d =
      if k = b then v.prob c * (f c).prob a * (h a c).prob d else 0 := by
  have l := (f false).total
  have r := (f true).total
  by_cases e : k = b
  · cases a <;> cases c <;> simp [fullLaw,fixed,point,sum2,readBit,e,
      Rat.zero_add,Rat.add_zero] <;> grind
  · simp [fullLaw,fixed,point,sum2,e,Rat.zero_add]

theorem fixed_exact (p : Law) (hp : Distribution p) (k : Bit)
    (hk : ∀ a b c d, k ≠ b → p a b c d = 0) :
    ∃ g : FullModel, fullLaw g = p := by
  let ac := fun c a => abc p a k c
  have hn (c a) : 0 ≤ ac c a := abc_nn p hp a k c
  have ht : sum2 (fun c => sum2 (ac c)) = 1 := by
    have h := hp.total
    have zero (a c d) := hk a (!k) c d (by cases k <;> decide)
    cases k <;> simp only [Bool.not_true,Bool.not_false] at zero <;>
      simp only [ac,marginal,ab,abc,sum2,zero] at h ⊢ <;> grind
  let v : Row := ⟨fun c => sum2 (ac c),fun c => Rat.add_nonneg (hn c false) (hn c true),ht⟩
  have f (c) := splitRow (ac c) (hn c)
  have h (a c) := splitRow (p a k c) (hp.nn a k c)
  refine ⟨fixed k v (fun c => Classical.choose (f c))
    (fun a c => Classical.choose (h a c)),?_⟩
  funext a b c d
  rw [reduce_fixed]
  split
  · next e =>
    subst b
    dsimp only [v]
    rw [Classical.choose_spec (f c) a]
    exact Classical.choose_spec (h a c) d
  · next e => exact (hk a b c d e).symm

end Figure32a.Weighted

namespace Figure32a.Both
open Lean.Grind

-- A source is restricted to its positive states. Use expectation so that
-- neither the number of states nor a rational grid is fixed in the proof.
structure Mean (K X : Type) [Field K] [LE K] where
  avg : (X → K) → K
  const : ∀ c, avg (fun _ => c) = c
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  mono : ∀ f g, (∀ x, f x ≤ g x) → avg f ≤ avg g
  faithful : ∀ f, (∀ x, 0 ≤ f x) → avg f = 0 → ∀ x, f x = 0

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {X : Type}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Mean.nonneg (m : Mean K X) (f : X → K) (h : ∀ x, 0 ≤ f x) :
    0 ≤ m.avg f := by
  have e := m.mono (fun _ => 0) f h
  rw [m.const] at e
  exact e

def prodMean {Y : Type} (m : Mean K X) (n : Mean K Y) : Mean K (X × Y) where
  avg f := m.avg fun x => n.avg fun y => f (x,y)
  const c := by simp only [n.const,m.const]
  add f g := by simp only [n.add,m.add]
  mono f g h := m.mono _ _ (fun x => n.mono _ _ (fun y => h (x,y)))
  faithful f h e := by
    have hx := m.faithful _ (fun x => n.nonneg (fun y => f (x,y)) (fun y => h (x,y))) e
    rintro ⟨x,y⟩
    exact n.faithful _ (fun z => h (x,z)) (hx x) y

structure Graph (K : Type) [Field K] [LE K] where
  U : Type
  V : Type
  W : Type
  mu : Mean K U
  mv : Mean K V
  mw : Mean K W
  A : U → V → Bit
  B : Bit → W → Bit
  C : Bit → V → W → Bit
  D : Bit → Bit → U → Bit

def draw (g : Graph K) (z : g.W × g.U × g.V) : Outcome :=
  let (w,u,v) := z
  let a := g.A u v
  let b := g.B a w
  let c := g.C b v w
  (a,b,c,g.D b c u)

def joint (g : Graph K) := prodMean g.mw (prodMean g.mu g.mv)

def atom (g : Graph K) (x : Outcome) : K :=
  (joint g).avg fun z => if draw g z = x then 1 else 0

def target (a b : Bit) : Outcome := (a,b,if b then false else a,a)

def ticks (x : Outcome) : K :=
  if target x.1 x.2.1 = x then (if x.2.1 then 1 else 3) else 0

def Matches (g : Graph K) := ∀ x, 8 * atom g x = (ticks x : K)


variable {g : Graph K}

theorem rigid (h : Matches g) (w : g.W) (u : g.U) (v : g.V) :
    let a := g.A u v
    let b := g.B a w
    let c := g.C b v w
    c = (if b then false else a) ∧ g.D b c u = a := by
  let z := (w,u,v)
  have eq : target (draw g z).1 (draw g z).2.1 = draw g z := by
    by_cases e : target (draw g z).1 (draw g z).2.1 = draw g z
    · exact e
    have he := h (draw g z)
    rw [ticks,if_neg e] at he
    have hz : atom g (draw g z) = 0 := by grind
    have h0 := (joint g).faithful (fun t => if draw g t = draw g z then 1 else 0)
      (by intro t; split <;> grind) hz z
    rw [if_pos rfl] at h0
    grind
  simp only [target,draw,z,Prod.mk.injEq,true_and] at eq
  exact ⟨eq.1.symm,eq.2.symm⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weights (h : Matches g) (a b : Bit) :
    8 * atom g (target a b) = if b then 1 else 3 := by
  simpa only [ticks,show (target a b).1 = a from rfl,
    show (target a b).2.1 = b from rfl,if_true] using h (target a b)

theorem hit (h : Matches g) (a b : Bit) :
    ∃ w u v, g.A u v = a ∧ g.B a w = b := by
  apply Classical.byContradiction
  intro hn
  have zero : atom g (target a b) = 0 := by
    unfold atom
    have e : (fun t => if draw g t = target a b then (1:K) else 0) =
        (fun _ => 0) := by
      funext t
      split
      · next he =>
        exact False.elim (hn ⟨t.1,t.2.1,t.2.2,congrArg Prod.fst he,
          by rw [← show g.A t.2.1 t.2.2 = a from congrArg Prod.fst he]
             exact congrArg (fun x : Outcome => x.2.1) he⟩)
      · rfl
    rw [e,Mean.const]
  have w := weights h a b
  grind


-- On B=1, D sees (1,0,U). Both A values can reach B=1.
theorem decode (h : Matches g) (u : g.U) (v : g.V) :
    g.D true false u = g.A u v := by
  obtain ⟨w,_,_,_,hw⟩ := hit h (g.A u v) true
  have e := rigid h w u v
  dsimp only at e
  rw [hw] at e
  rw [e.1] at e
  exact e.2

-- Every w must send at least one value of A to B=1.
theorem no_common_zero (h : Matches g) (w : g.W) :
    ¬ (g.B false w = false ∧ g.B true w = false) := by
  rintro ⟨b0,b1⟩
  obtain ⟨_,u,v,ha,_⟩ := hit h false false
  obtain ⟨_,u',v',ha',_⟩ := hit h true false
  have ha'' : g.A u' v = true := (decode h u' v).symm.trans ((decode h u' v').trans ha')
  have e := (rigid h w u v).1
  have f := (rigid h w u' v).1
  rw [ha,b0] at e
  rw [ha'',b1] at f
  exact Bool.false_ne_true (e.symm.trans f)


def aMass (g : Graph K) (a : Bit) :=
  (prodMean g.mu g.mv).avg fun z => if g.A z.1 z.2 = a then 1 else 0

-- W is independent of the pair (U,V), hence of A.
theorem separate (h : Matches g) (a b : Bit) :
    atom g (target a b) = g.mw.avg (fun w => if g.B a w = b then aMass g a else 0) := by
  unfold atom
  change g.mw.avg (fun w => (prodMean g.mu g.mv).avg
    (fun z => if draw g (w,z) = target a b then 1 else 0)) = _
  apply congrArg g.mw.avg
  funext w
  have eq (u : g.U) (v : g.V) :
      draw g (w,u,v) = target a b ↔ g.A u v = a ∧ g.B a w = b := by
    have e := rigid h w u v
    dsimp only at e
    constructor
    · intro he
      have ha : g.A u v = a := congrArg Prod.fst he
      exact ⟨ha,by rw [← ha]; exact congrArg (fun x : Outcome => x.2.1) he⟩
    · rintro ⟨ha,hb⟩
      simp only [draw,target]
      rw [e.2,e.1,ha,hb]
  by_cases hb : g.B a w = b
  · simp only [eq,hb,and_true,if_true,aMass]
  · simp only [eq,hb,and_false,if_false,Mean.const]

theorem fairA (h : Matches g) (a : Bit) : 8 * aMass g a = 4 := by
  have e : atom g (target a false) + atom g (target a true) = aMass g a := by
    rw [separate h,separate h,← g.mw.add]
    have f : (fun w => (if g.B a w = false then aMass g a else 0) +
        (if g.B a w = true then aMass g a else 0)) = fun _ => aMass g a := by
      funext w
      cases g.B a w <;> simp <;> grind
    rw [f,g.mw.const]
  have e0 := weights h a false
  have e1 := weights h a true
  simp only [Bool.false_eq_true,if_false,if_true] at e0 e1
  grind

theorem impossible (g : Graph K) : ¬ Matches g := by
  intro h
  have bound : atom g (target false false) ≤ atom g (target true true) := by
    rw [separate h,separate h]
    apply g.mw.mono
    intro w
    have e := no_common_zero h w
    have l := fairA h false
    have r := fairA h true
    cases h0 : g.B false w <;> cases h1 : g.B true w <;> grind
  have large := weights h false false
  have small := weights h true true
  simp only [Bool.false_eq_true,if_false,if_true] at large small
  grind

end Figure32a.Both

namespace Figure32a.Both
open Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {X : Type}

-- Concrete finite source with any positive normalized weights.
def weighted (p : X → K) : List X → (X → K) → K
  | [], _ => 0
  | x :: xs, f => p x * f x + weighted p xs f

theorem weighted_mono (p : X → K) (pos : ∀ x, 0 < p x) (xs : List X)
    (f g : X → K) (h : ∀ x, f x ≤ g x) : weighted p xs f ≤ weighted p xs g := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have le := OrderedRing.mul_le_mul_of_nonneg_left (h x) (Std.le_of_lt (pos x))
    simp only [weighted]
    grind

theorem weighted_nonneg (p : X → K) (pos : ∀ x, 0 < p x) (xs : List X)
    (f : X → K) (h : ∀ x, 0 ≤ f x) : 0 ≤ weighted p xs f := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have le := OrderedRing.mul_nonneg (Std.le_of_lt (pos x)) (h x)
    simp only [weighted]
    grind

theorem weighted_zero (p : X → K) (pos : ∀ x, 0 < p x) (xs : List X)
    (f : X → K) (h : ∀ x, 0 ≤ f x) (e : weighted p xs f = 0) :
    ∀ x, x ∈ xs → f x = 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have le := OrderedRing.mul_nonneg (Std.le_of_lt (pos y)) (h y)
    have rest := weighted_nonneg p pos ys f h
    rw [weighted] at e
    have hy : f y = 0 := by
      by_cases z : 0 < f y
      · have := OrderedRing.mul_pos (pos y) z
        grind
      · have := h y; grind
    intro x hx
    rcases List.mem_cons.mp hx with rfl | t
    · exact hy
    · exact ih (by grind) x t

def finiteMean (xs : List X) (cover : ∀ x, x ∈ xs)
    (p : X → K) (pos : ∀ x, 0 < p x) (total : weighted p xs (fun _ => 1) = 1) :
    Mean K X where
  avg := weighted p xs
  const c := by
    have e (ys : List X) :
        weighted p ys (fun _ => c) = weighted p ys (fun _ => 1) * c := by
      induction ys with
      | nil => simp [weighted]; grind
      | cons y ys ih => simp only [weighted,ih]; grind
    rw [e,total]; grind
  add f g := by
    clear cover total
    induction xs with
    | nil => simp [weighted]; grind
    | cons x xs ih => simp only [weighted,ih]; grind
  mono := weighted_mono p pos xs
  faithful f h e x := weighted_zero p pos xs f h e x (cover x)


def candidate (a b c d : Bit) : Rat := ticks (a,b,c,d) / 8

theorem candidate_valid : Weighted.Distribution candidate := by
  constructor
  · intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  · decide +kernel

def coin : Mean Rat Bit :=
  finiteMean [false,true] (by intro x; cases x <;> decide)
    (fun _ => 1/2) (by intro; decide +kernel) (by decide +kernel)

def witness : Graph Rat where
  U := Bit
  V := Bit
  W := Bit
  mu := coin
  mv := coin
  mw := coin
  A u _ := u
  B a w := a ^^ w
  C b _ w := if b then false else w
  D _ _ u := u

theorem same_support (a b c d : Bit) :
    0 < atom witness (a,b,c,d) ↔ 0 < candidate a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem candidate_excluded (g : Graph Rat) :
    ¬ ∀ a b c d, atom g (a,b,c,d) = candidate a b c d := by
  intro h
  apply impossible g
  rintro ⟨a,b,c,d⟩
  rw [h,candidate,Rat.mul_comm,Rat.div_mul_cancel (by decide +kernel)]

end Figure32a.Both

namespace Figure32a.Both

def uniform {X : Type} (xs : List X) (cover : ∀ x, x ∈ xs) (pos : 0 < xs.length) :
    Mean Rat X :=
  finiteMean xs cover (fun _ => (xs.length : Rat)⁻¹)
    (fun _ => Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos)) (by
      have e (ys : List X) : weighted (fun _ => (xs.length : Rat)⁻¹) ys (fun _ => 1) =
          (ys.length : Rat) * (xs.length : Rat)⁻¹ := by
        induction ys with
        | nil => simp [weighted,Rat.zero_mul]
        | cons y ys ih =>
          rw [weighted,ih,List.length_cons,Rat.natCast_add,Rat.add_mul]
          simp [Rat.add_comm]
      rw [e,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))])

theorem atom_pos (g : Graph Rat) (x : Outcome) :
    0 < atom g x ↔ ∃ z, draw g z = x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have e : (fun z => if draw g z = x then (1:Rat) else 0) = fun _ => 0 := by
      funext z
      exact if_neg (fun he => hn ⟨z,he⟩)
    rw [atom,e,Mean.const] at h
    exact (by decide : ¬ (0:Rat) < 0) h
  · rintro ⟨z,hz⟩
    have nn (t) : (0:Rat) ≤ if draw g t = x then 1 else 0 := by split <;> decide
    apply Rat.lt_of_le_of_ne ((joint g).nonneg _ nn)
    intro eq
    have h := (joint g).faithful _ nn eq.symm z
    rw [if_pos hz] at h
    exact (by decide : (1:Rat) ≠ 0) h

theorem every_support (S : Outcome → Prop) (hs : ∃ x, S x) :
    ∃ g : Graph Rat, ∀ x, 0 < atom g x ↔ S x := by
  obtain ⟨m,hm⟩ := figure32a_saturation S hs
  obtain ⟨x,hx⟩ := hs
  obtain ⟨_,_,w,_⟩ := (hm x).mpr hx
  let g : Graph Rat := {
    U := Pair, V := Bit, W := Subtype m.allow
    mu := uniform pairs allPairs (by decide)
    mv := coin
    mw := uniform (plansFor m) (allPlans m) (List.length_pos_of_mem (allPlans m w))
    A := m.A, B := m.B, C := m.C, D := m.D }
  refine ⟨g,fun y => ?_⟩
  rw [atom_pos,← hm y]
  constructor
  · rintro ⟨⟨w,u,v⟩,e⟩
    exact ⟨u,v,w,e⟩
  · rintro ⟨u,v,w,e⟩
    exact ⟨(w,u,v),e⟩

theorem separation :
    (∀ S : Outcome → Prop, (∃ x, S x) → ∃ g : Graph Rat, ∀ x, 0 < atom g x ↔ S x) ∧
    (∃ p : Weighted.Law, Weighted.Distribution p ∧
      ¬ ∃ g : Graph Rat, ∀ a b c d, atom g (a,b,c,d) = p a b c d) := by
  refine ⟨every_support,candidate,candidate_valid,?_⟩
  rintro ⟨g,h⟩
  exact candidate_excluded g h

end Figure32a.Both

namespace Figure32a.Paper
open Lean.Grind Both Classical

-- A finite weighted list describes a source. Repetitions just split mass.
-- Only listed states contribute, and listed weights may be zero.
structure Source (K X : Type) [Field K] [LE K] where
  states : List X
  prob : X → K
  nn : ∀ x, 0 ≤ prob x
  total : weighted prob states (fun _ => 1) = 1

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {X Y : Type}

def Source.sum (s : Source K X) (f : X → K) := weighted s.prob s.states f

abbrev Live (s : Source K X) := {x : X // x ∈ s.states ∧ 0 < s.prob x}

noncomputable def trim (s : Source K X) (xs : List X)
    (sub : ∀ x, x ∈ xs → x ∈ s.states) : List (Live s) :=
  match xs with
  | [] => []
  | x :: ys =>
    let rest := trim s ys (fun y hy => sub y (List.mem_cons_of_mem _ hy))
    if h : 0 < s.prob x then ⟨x,sub x List.mem_cons_self,h⟩ :: rest else rest

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trim_cover (s : Source K X) (xs : List X)
    (sub : ∀ x, x ∈ xs → x ∈ s.states) (x : Live s) (hx : x.val ∈ xs) :
    x ∈ trim s xs sub := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [trim]
    rcases List.mem_cons.mp hx with e | e
    · subst y
      rw [dif_pos x.property.2]
      exact List.mem_cons_self
    · split
      · exact List.mem_cons_of_mem _ (ih _ e)
      · exact ih _ e

theorem trim_sum (s : Source K X) (xs : List X)
    (sub : ∀ x, x ∈ xs → x ∈ s.states) (f : X → K) :
    weighted (fun x : Live s => s.prob x.val) (trim s xs sub) (fun x => f x.val) =
      weighted s.prob xs f := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [trim]
    split
    · rw [weighted,weighted,ih]
    · next h =>
      rw [ih,weighted]
      have hn := s.nn y
      have zero : s.prob y = 0 := by grind
      rw [zero]; grind

noncomputable def liveMean (s : Source K X) : Mean K (Live s) :=
  finiteMean (trim s s.states (fun _ h => h))
    (fun x => trim_cover s _ _ x x.property.1)
    (fun x => s.prob x.val) (fun x => x.property.2)
    ((trim_sum s _ _ (fun _ => 1)).trans s.total)

theorem live_sum (s : Source K X) (f : X → K) :
    (liveMean s).avg (fun x => f x.val) = s.sum f :=
  trim_sum s _ _ f


-- Explicit finite representation, since Both.Graph also permits abstract means.
def Listed (m : Mean K X) : Prop :=
  ∃ s : Source K X, ∀ f, m.avg f = s.sum f

theorem listed_live (s : Source K X) : Listed (liveMean s) := by
  let xs := trim s s.states (fun _ h => h)
  let p := fun x : Live s => s.prob x.val
  exact ⟨⟨xs,p,fun x => s.nn x.val,(liveMean s).const 1⟩,fun _ => rfl⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_cross (p : X → K) (q : Y → K) (xs : List X) (ys : List Y)
    (f : X × Y → K) :
    weighted (fun z => p z.1 * q z.2) (cross xs ys) f =
      weighted p xs (fun x => weighted q ys (fun y => f (x,y))) := by
  have step (x : X) (zs : List Y) (tail : List (X × Y)) :
      weighted (fun z : X × Y => p z.1 * q z.2) (zs.map (Prod.mk x) ++ tail) f =
      p x * weighted q zs (fun y => f (x,y)) +
        weighted (fun z : X × Y => p z.1 * q z.2) tail f := by
    induction zs with
    | nil => simp only [List.map_nil,List.nil_append,weighted]; grind
    | cons y zs ih =>
      rw [List.map_cons,List.cons_append,weighted,ih,weighted]
      dsimp only
      grind
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold cross at *
    rw [List.flatMap_cons,step,ih,weighted]

theorem listed_prod (m : Mean K X) (n : Mean K Y) (hm : Listed m) (hn : Listed n) :
    Listed (prodMean m n) := by
  obtain ⟨s,hs⟩ := hm
  obtain ⟨t,ht⟩ := hn
  have eq (f : X × Y → K) : (prodMean m n).avg f =
      weighted (fun z => s.prob z.1 * t.prob z.2) (cross s.states t.states) f := by
    rw [weighted_cross]
    simp only [prodMean,hs,ht,Source.sum]
  exact ⟨⟨_,_,fun z => OrderedRing.mul_nonneg (s.nn z.1) (t.nn z.2),
    (eq (fun _ => 1)).symm.trans ((prodMean m n).const 1)⟩,eq⟩


-- Definition 5 specialized to the canonical pDAG of Figure 32(a).
-- Each root is a function of its own error. Each visible node has
-- its own separate error as well. State labels need not be injective.
structure Noise (K : Type) [Field K] [LE K] where
  X : Type
  law : Source K X

structure Mechanism (K : Type) [Field K] [LE K] where
  eu : Noise K
  ev : Noise K
  ew : Noise K
  ea : Noise K
  eb : Noise K
  ec : Noise K
  ed : Noise K
  U : Type
  V : Type
  W : Type
  u : eu.X → U
  v : ev.X → V
  w : ew.X → W
  A : U → V → ea.X → Bit
  B : Bit → W → eb.X → Bit
  C : Bit → V → W → ec.X → Bit
  D : Bit → Bit → U → ed.X → Bit

-- After substituting the unique three root values, the four visible
-- Kronecker factors use the observed parent bits in the tested atom.
def delta (x y : Bit) : K := if x = y then 1 else 0

def integrand (m : Mechanism K) (x : Outcome)
    (w : m.ew.X) (j : m.eb.X) (u : m.eu.X) (i : m.ea.X) (l : m.ed.X)
    (v : m.ev.X) (k : m.ec.X) : K :=
  let (a,b,c,d) := x
  delta a (m.A (m.u u) (m.v v) i) *
  delta b (m.B a (m.w w) j) *
  delta c (m.C b (m.v v) (m.w w) k) *
  delta d (m.D b c (m.u u) l)

def observed (m : Mechanism K) (x : Outcome) : K :=
  m.ew.law.sum fun w => m.eb.law.sum fun j =>
  m.eu.law.sum fun u => m.ea.law.sum fun i => m.ed.law.sum fun l =>
  m.ev.law.sum fun v => m.ec.law.sum fun k => integrand m x w j u i l v k

-- Regroup the errors. Each new coordinate is consumed only by its owner.
noncomputable def pack (m : Mechanism K) : Graph K where
  U := Live m.eu.law × Live m.ea.law × Live m.ed.law
  V := Live m.ev.law × Live m.ec.law
  W := Live m.ew.law × Live m.eb.law
  mu := prodMean (liveMean m.eu.law) (prodMean (liveMean m.ea.law) (liveMean m.ed.law))
  mv := prodMean (liveMean m.ev.law) (liveMean m.ec.law)
  mw := prodMean (liveMean m.ew.law) (liveMean m.eb.law)
  A u v := m.A (m.u u.1.val) (m.v v.1.val) u.2.1.val
  B a w := m.B a (m.w w.1.val) w.2.val
  C b v w := m.C b (m.v v.1.val) (m.w w.1.val) v.2.val
  D b c u := m.D b c (m.u u.1.val) u.2.2.val

def FiniteSources (g : Graph K) : Prop := Listed g.mu ∧ Listed g.mv ∧ Listed g.mw

theorem pack_finite (m : Mechanism K) : FiniteSources (pack m) :=
  ⟨listed_prod _ _ (listed_live m.eu.law)
      (listed_prod _ _ (listed_live m.ea.law) (listed_live m.ed.law)),
    listed_prod _ _ (listed_live m.ev.law) (listed_live m.ec.law),
    listed_prod _ _ (listed_live m.ew.law) (listed_live m.eb.law)⟩

-- Evaluate the four deltas one parent at a time.
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem indicator (a : Bit) (b : Bit → Bit) (c : Bit → Bit) (d : Bit → Bit → Bit)
    (x : Outcome) :
    (if (a,b a,c (b a),d (b a) (c (b a))) = x then (1 : K) else 0) =
    delta x.1 a * delta x.2.1 (b x.1) * delta x.2.2.1 (c x.2.1) *
      delta x.2.2.2 (d x.2.1 x.2.2.1) := by
  rcases x with ⟨i,j,k,l⟩
  simp only [delta,Prod.mk.injEq]
  grind


theorem pack_atom (m : Mechanism K) (x : Outcome) :
    atom (pack m) x = observed m x := by
  simp only [observed,← live_sum]
  simp only [atom,joint,pack,prodMean]
  apply congrArg (liveMean m.ew.law).avg; funext w
  apply congrArg (liveMean m.eb.law).avg; funext j
  apply congrArg (liveMean m.eu.law).avg; funext u
  apply congrArg (liveMean m.ea.law).avg; funext i
  apply congrArg (liveMean m.ed.law).avg; funext l
  apply congrArg (liveMean m.ev.law).avg; funext v
  apply congrArg (liveMean m.ec.law).avg; funext k
  exact indicator (m.A (m.u u.val) (m.v v.val) i.val)
    (fun a => m.B a (m.w w.val) j.val)
    (fun b => m.C b (m.v v.val) (m.w w.val) k.val)
    (fun b c => m.D b c (m.u u.val) l.val) x

theorem paper_exclusion (m : Mechanism K) :
    ¬ ∀ x, 8 * observed m x = ticks x := by
  intro h
  apply impossible (pack m)
  intro x
  rw [pack_atom,h]


-- Reverse translation: use the three given sources as root errors and
-- one-point private errors. Listed is needed only for this direction.
def trivialNoise (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] : Noise K :=
  ⟨Unit,⟨[()],fun _ => 1,by intro; grind,by simp only [weighted]; grind⟩⟩

def expand (g : Graph K) (u : Source K g.U) (v : Source K g.V) (w : Source K g.W) :
    Mechanism K where
  eu := ⟨_,u⟩
  ev := ⟨_,v⟩
  ew := ⟨_,w⟩
  ea := trivialNoise K
  eb := trivialNoise K
  ec := trivialNoise K
  ed := trivialNoise K
  U := g.U
  V := g.V
  W := g.W
  u := id
  v := id
  w := id
  A a b _ := g.A a b
  B a w _ := g.B a w
  C b v w _ := g.C b v w
  D b c u _ := g.D b c u

theorem trivial_sum (f : (trivialNoise K).X → K) :
    (trivialNoise K).law.sum f = f () := by
  change 1 * f () + 0 = _
  grind

theorem unpack (g : Graph K) (h : FiniteSources g) :
    ∃ m : Mechanism K, ∀ x, observed m x = atom g x := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := h
  refine ⟨expand g u v w,?_⟩
  intro x
  simp only [observed,expand,trivial_sum,atom,joint,prodMean,hu,hv,hw]
  apply congrArg w.sum; funext z
  apply congrArg u.sum; funext i
  apply congrArg v.sum; funext j
  exact (indicator (g.A i j) (fun a => g.B a z) (fun b => g.C b j z)
    (fun b c => g.D b c i) x).symm

theorem correspondence (p : Outcome → K) :
    (∃ m : Mechanism K, ∀ x, observed m x = p x) ↔
    (∃ g : Graph K, FiniteSources g ∧ ∀ x, atom g x = p x) := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨pack m,pack_finite m,fun x => (pack_atom m x).trans (h x)⟩
  · rintro ⟨g,hf,h⟩
    obtain ⟨m,hm⟩ := unpack g hf
    exact ⟨m,fun x => (hm x).trans (h x)⟩


-- Explicit latent summation in Eq. (3). Each summand includes the
-- three root indicators (combined as a tuple equality) and the
-- four visible indicators evaluated at the proposed latent values.
abbrev Roots (m : Mechanism K) := m.U × m.V × m.W
abbrev Errors (m : Mechanism K) :=
  (m.ew.X × m.eb.X) × (m.eu.X × m.ea.X × m.ed.X) × (m.ev.X × m.ec.X)

def roots (m : Mechanism K) (z : Errors m) : Roots m :=
  (m.u z.2.1.1,m.v z.2.2.1,m.w z.1.1)

def evalAt (m : Mechanism K) (x : Outcome) (r : Roots m) (z : Errors m) : K :=
  let (a,b,c,d) := x
  let (u,v,w) := r
  delta a (m.A u v z.2.1.2.1) * delta b (m.B a w z.1.2) *
    delta c (m.C b v w z.2.2.2) * delta d (m.D b c u z.2.1.2.2)

def expect (m : Mechanism K) (f : Errors m → K) : K :=
  m.ew.law.sum fun w => m.eb.law.sum fun j =>
  m.eu.law.sum fun u => m.ea.law.sum fun i => m.ed.law.sum fun l =>
  m.ev.law.sum fun v => m.ec.law.sum fun k => f ((w,j),(u,i,l),(v,k))

def forget (m : Mechanism K) (z : (pack m).W × (pack m).U × (pack m).V) : Errors m :=
  ((z.1.1.val,z.1.2.val),(z.2.1.1.val,z.2.1.2.1.val,z.2.1.2.2.val),
    (z.2.2.1.val,z.2.2.2.val))

theorem expect_joint (m : Mechanism K) (f : Errors m → K) :
    expect m f = (joint (pack m)).avg (fun z => f (forget m z)) := by
  simp only [expect,← live_sum]
  rfl

noncomputable def eq3 (m : Mechanism K) (rs : List (Roots m)) (x : Outcome) : K :=
  weighted (fun _ => 1) rs (fun r =>
    expect m fun z => if r = roots m z then evalAt m x r z else 0)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_exchange {Z R : Type} (n : Mean K Z) (rs : List R) (f : R → Z → K) :
    weighted (fun _ => 1) rs (fun r => n.avg (f r)) =
      n.avg (fun z => weighted (fun _ => 1) rs (fun r => f r z)) := by
  induction rs with
  | nil => exact (n.const 0).symm
  | cons r rs ih =>
    simp only [weighted,ih]
    have one (t : K) : 1 * t = t := by grind
    simp only [one,n.add]

theorem single_root {R : Type} [DecidableEq R] (rs : List R) (r : R)
    (f : R → K) (h : rs.Nodup) :
    weighted (fun _ => 1) rs (fun i => if i = r then f i else 0) =
      if r ∈ rs then f r else 0 := by
  induction rs with
  | nil => simp [weighted]
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    rw [weighted,ih hd]
    simp only [List.mem_cons]
    grind


def Enumerates (m : Mechanism K) (rs : List (Roots m)) : Prop :=
  rs.Nodup ∧ ∀ z, roots m (forget m z) ∈ rs

theorem eq3_atom (m : Mechanism K) (rs : List (Roots m)) (h : Enumerates m rs)
    (x : Outcome) : eq3 m rs x = atom (pack m) x := by
  rw [pack_atom]
  change eq3 m rs x = expect m (fun z => evalAt m x (roots m z) z)
  simp only [eq3,expect_joint]
  rw [sum_exchange (joint (pack m)) rs (fun r z =>
    if r = roots m (forget m z) then evalAt m x r (forget m z) else 0)]
  apply congrArg (joint (pack m)).avg
  funext z
  rw [single_root rs _ (fun r => evalAt m x r (forget m z)) h.1,if_pos (h.2 z)]

theorem distinct_cover {R : Type} (xs : List R) :
    ∃ ys : List R, ys.Nodup ∧ ∀ x, x ∈ xs → x ∈ ys := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,hn,h⟩ := ih
    by_cases e : x ∈ ys
    · exact ⟨ys,hn,by intro z hz; rcases List.mem_cons.mp hz with rfl|hz; exact e; exact h _ hz⟩
    · refine ⟨x::ys,List.nodup_cons.mpr ⟨e,hn⟩,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h _ hz)

theorem enumeration (m : Mechanism K) : ∃ rs, Enumerates m rs := by
  let xs := m.eu.law.states.flatMap fun u =>
    m.ev.law.states.flatMap fun v =>
      m.ew.law.states.map fun w => (m.u u,m.v v,m.w w)
  obtain ⟨ys,hn,h⟩ := distinct_cover xs
  refine ⟨ys,hn,fun z => h _ ?_⟩
  exact List.mem_flatMap.mpr ⟨_,z.2.1.1.property.1,List.mem_flatMap.mpr
    ⟨_,z.2.2.1.property.1,List.mem_map.mpr ⟨_,z.1.1.property.1,rfl⟩⟩⟩


-- Definition 5 for the binary visible variables of Figure 32(a).
def Realizes (p : Outcome → K) : Prop :=
  ∃ (m : Mechanism K) (rs : List (Roots m)), Enumerates m rs ∧ ∀ x, eq3 m rs x = p x

theorem eq3_iff (p : Outcome → K) :
    Realizes p ↔ ∃ g : Graph K, FiniteSources g ∧ ∀ x, atom g x = p x := by
  rw [← correspondence]
  constructor
  · rintro ⟨m,rs,h,e⟩
    exact ⟨m,fun x => (pack_atom m x).symm.trans ((eq3_atom m rs h x).symm.trans (e x))⟩
  · rintro ⟨m,e⟩
    obtain ⟨rs,h⟩ := enumeration m
    exact ⟨m,rs,h,fun x => (eq3_atom m rs h x).trans ((pack_atom m x).trans (e x))⟩

theorem eq3_excludes (p : Outcome → K) (h : ∀ x, 8 * p x = ticks x) : ¬ Realizes p := by
  intro hr
  obtain ⟨g,_,e⟩ := (eq3_iff p).mp hr
  apply impossible g
  intro x
  rw [e,h]


-- Uniform positive finite weights over the same ordered field as the exclusion.
theorem finite_uniform (xs : List X) (cover : ∀ x, x ∈ xs) (pos : 0 < xs.length) :
    ∃ n : Mean K X, Listed n := by
  let count := fun ys : List X => weighted (fun _ => (1:K)) ys (fun _ => 1)
  have hn : 0 < count xs := by
    cases xs with
    | nil => simp at pos
    | cons y ys =>
      have h := weighted_nonneg (fun _ => (1:K)) (by intro; grind) ys
        (fun _ => 1) (by intro; grind)
      unfold count
      rw [weighted]
      grind
  have cancel := Field.mul_inv_cancel (a := count xs) (by grind)
  have hi : 0 < (count xs)⁻¹ := by
    by_cases e : (count xs)⁻¹ ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_left e (Std.le_of_lt hn)
      grind
    · grind
  let p := fun _ : X => (count xs)⁻¹
  have scale (ys : List X) :
      weighted p ys (fun _ => 1) = count ys * (count xs)⁻¹ := by
    induction ys with
    | nil => unfold count; rw [weighted,weighted]; grind
    | cons y ys ih =>
      have e : count (y :: ys) = 1 * 1 + count ys := rfl
      rw [weighted,ih,e]
      unfold p
      grind
  have ht := (scale xs).trans cancel
  exact ⟨finiteMean xs cover p (fun _ => hi) ht,
    ⟨xs,p,fun _ => Std.le_of_lt hi,ht⟩,fun _ => rfl⟩

theorem positive_atom (g : Graph K) (x : Outcome) :
    0 < atom g x ↔ ∃ z, draw g z = x := by
  have nn (t) : (0:K) ≤ if draw g t = x then 1 else 0 := by split <;> grind
  have hn : 0 ≤ atom g x := (joint g).nonneg _ nn
  constructor
  · intro h
    apply Classical.byContradiction
    intro he
    have e : (fun z => if draw g z = x then (1:K) else 0) = fun _ => 0 := by
      funext z
      exact if_neg (fun hz => he ⟨z,hz⟩)
    rw [atom,e,Mean.const] at h
    grind
  · rintro ⟨z,hz⟩
    have ne : atom g x ≠ 0 := by
      intro eq
      have h := (joint g).faithful _ nn eq z
      rw [if_pos hz] at h
      grind
    grind

theorem eq3_support (S : Outcome → Prop) (hs : ∃ x, S x) :
    ∃ p : Outcome → K, Realizes p ∧ ∀ x, 0 < p x ↔ S x := by
  obtain ⟨m,hm⟩ := figure32a_saturation S hs
  obtain ⟨x,hx⟩ := hs
  obtain ⟨_,_,w,_⟩ := (hm x).mpr hx
  obtain ⟨u,hu⟩ := finite_uniform (K := K) pairs allPairs (by decide)
  obtain ⟨v,hv⟩ := finite_uniform (K := K) [false,true] (by intro i; cases i <;> decide) (by decide)
  obtain ⟨s,hw⟩ := finite_uniform (K := K) (plansFor m) (allPlans m)
    (List.length_pos_of_mem (allPlans m w))
  let g : Graph K := {
    U := Pair, V := Bit, W := Subtype m.allow
    mu := u, mv := v, mw := s
    A := m.A, B := m.B, C := m.C, D := m.D }
  refine ⟨atom g,(eq3_iff _).mpr ⟨g,⟨hu,hv,hw⟩,fun _ => rfl⟩,fun y => ?_⟩
  rw [positive_atom,← hm y]
  constructor
  · rintro ⟨⟨w,u,v⟩,e⟩
    exact ⟨u,v,w,e⟩
  · rintro ⟨u,v,w,e⟩
    exact ⟨(w,u,v),e⟩


-- Comparator: one finite hidden parent can send a separate bit to each
-- visible node. The tuple of those four deterministic response functions
-- is written as one function. Private errors are unnecessary.
def Common (p : Outcome → K) : Prop :=
  ∃ (X : Type) (s : Source K X) (out : X → Outcome),
    ∀ x, s.sum (fun z => if out z = x then 1 else 0) = p x

theorem to_common (p : Outcome → K) (h : Realizes p) : Common p := by
  obtain ⟨g,⟨hu,hv,hw⟩,e⟩ := (eq3_iff p).mp h
  have listed : Listed (joint g) := listed_prod _ _ hw (listed_prod _ _ hu hv)
  obtain ⟨s,hs⟩ := listed
  exact ⟨_,s,draw g,fun x => (hs _).symm.trans (e x)⟩

theorem common_nonempty (p : Outcome → K) (h : Common p) : ∃ x, 0 < p x := by
  obtain ⟨X,s,f,hf⟩ := h
  have hne : ∃ z : Live s, True := by
    apply Classical.byContradiction
    intro hn
    have e : (fun _ : Live s => (0:K)) = fun _ => 1 := by
      funext z
      exact False.elim (hn ⟨z,trivial⟩)
    have a := (liveMean s).const 0
    rw [e,Mean.const] at a
    grind
  obtain ⟨z,_⟩ := hne
  refine ⟨f z.val,?_⟩
  rw [← hf,← live_sum]
  let q := fun y : Live s => if f y.val = f z.val then (1:K) else 0
  have nn (y) : 0 ≤ q y := by unfold q; split <;> grind
  have lower := (liveMean s).nonneg q nn
  change 0 < (liveMean s).avg q
  have ne : (liveMean s).avg q ≠ 0 := by
    intro e
    have he := (liveMean s).faithful q nn e z
    unfold q at he
    rw [if_pos rfl] at he
    grind
  grind

def HasSupport (model : (Outcome → K) → Prop) (S : Outcome → Prop) : Prop :=
  ∃ p, model p ∧ ∀ x, 0 < p x ↔ S x

theorem same_binary_supports (S : Outcome → Prop) :
    HasSupport (Realizes (K := K)) S ↔ HasSupport (Common (K := K)) S := by
  constructor
  · rintro ⟨p,h,e⟩
    exact ⟨p,to_common p h,e⟩
  · rintro ⟨p,h,e⟩
    obtain ⟨x,hx⟩ := common_nonempty p h
    exact eq3_support S ⟨x,(e x).mp hx⟩

def fourAtoms (x : Outcome) : K := ticks x * (8:K)⁻¹

theorem scaled (x : Outcome) : 8 * fourAtoms x = (ticks x : K) := by
  unfold fourAtoms
  have e : (8:K) * (8:K)⁻¹ = 1 := by grind
  grind

theorem common_target : Common (fourAtoms (K := K)) := by
  let t : List Outcome := [target false false,target false true,
    target true false,target true true]
  have nn (x : Outcome) : (0:K) ≤ fourAtoms x := by
    unfold fourAtoms ticks
    split
    · split <;> grind
    · grind
  have ht : weighted (fourAtoms (K := K)) t (fun _ => 1) = 1 := by
    simp [t,weighted,fourAtoms,ticks,target]
    grind
  refine ⟨Outcome,⟨t,fourAtoms,nn,ht⟩,id,?_⟩
  rintro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Source.sum,t,weighted,fourAtoms,ticks,target] <;> grind

theorem eq3_separation :
    (∀ S : Outcome → Prop,
      HasSupport (Realizes (K := K)) S ↔ HasSupport (Common (K := K)) S) ∧
    Common (fourAtoms (K := K)) ∧ ¬ Realizes (fourAtoms (K := K)) :=
  ⟨same_binary_supports,common_target,eq3_excludes _ scaled⟩

end Figure32a.Paper

namespace Figure32a.Profile

abbrev TernaryOutcome := Fin 3 × Bit × Bit × Bit

def printed : List TernaryOutcome :=
  [(0,false,false,false),(0,false,true,false),(0,true,false,false),
   (1,false,false,false),(1,true,false,false),(2,false,false,true),(2,true,true,false)]

def aA (u : Bit) (v : Fin 3) : Fin 3 := if u then 2 else if v = 2 then 1 else 0
def aB (a : Fin 3) (w : Bit) : Bit := xor w (a == 2)
def aC (b : Bit) (v : Fin 3) (w : Bit) : Bit := !w && (b || v == 0)
def aD (b _c u : Bit) : Bit := u && !b

def outputA (u : Bit) (v : Fin 3) (w : Bit) : TernaryOutcome :=
  let a := aA u v
  let b := aB a w
  let c := aC b v w
  (a,b,c,aD b c u)

def generatedA : List TernaryOutcome :=
  [false,true].flatMap fun u => [0,1,2].flatMap fun v =>
    [false,true].map (outputA u v)

theorem printed_exact :
    (∀ x ∈ printed, x ∈ generatedA) ∧ (∀ x ∈ generatedA, x ∈ printed) := by
  decide +kernel

-- In panel (c), U is unused and W is a pair of fair bits.
def cB (a : Bit) (w : Pair) : Bit := !w.1 && (a == w.2)
def cC (b v : Bit) : Bit := !b && v
def cD (b c : Bit) (w : Pair) : Bit := if b then w.2 else c

def outputC (v : Bit) (w : Pair) : Outcome :=
  let a := v
  let b := cB a w
  let c := cC b v
  (a,b,c,cD b c w)

def lawC (x : Outcome) : Rat :=
  (([false,true].flatMap fun v => pairs.map (outputC v)).count x : Rat) / 8

theorem lawC_exact (a b c d : Bit) : lawC (a,b,c,d) = Both.candidate a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem lawC_excluded : ¬ Paper.Realizes lawC := by
  apply Paper.eq3_excludes
  rintro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

end Figure32a.Profile

namespace Figure32a.Transfer

variable {A B C D U V W : Type}

structure PanelC (A B C D U V W : Type) where
  a : U → V → A
  b : A → W → B
  c : B → V → C
  d : B → C → U → W → D

structure PanelA (A B C D U V W : Type) where
  a : U → V → A
  b : A → W → B
  c : B → V → W → C
  d : B → C → U → D

def PanelC.out (g : PanelC A B C D U V W) (u : U) (v : V) (w : W) : A × B × C × D :=
  let a := g.a u v
  let b := g.b a w
  let c := g.c b v
  (a,b,c,g.d b c u w)

def PanelA.out (g : PanelA A B C D U V W) (u : U) (v : V) (w : W) : A × B × C × D :=
  let a := g.a u v
  let b := g.b a w
  let c := g.c b v w
  (a,b,c,g.d b c u)

def reaches {X : Type} (f : U → V → W → X) (x : X) : Prop :=
  ∃ u v w, f u v w = x

variable (g : PanelC A B C D U V W)

-- At fixed u,b,c, which a values can occur?
def active (u : U) (b : B) (c : C) (a : A) : Prop :=
  ∃ v w, g.a u v = a ∧ g.b a w = b ∧ g.c b v = c

-- Every d obtainable in this cell can accompany each active a in the full support.
def Mixing : Prop :=
  ∀ u b c a a' w, active g u b c a → active g u b c a' →
    g.b a' w = b → reaches g.out (a,b,c,g.d b c u w)

def usable (u : U) (b : B) (c : C) (r : W) : Prop :=
  ∃ a, active g u b c a ∧ g.b a r = b

noncomputable def selectW (u : U) (b : B) (c : C) (r : W) : W := by
  classical
  exact if usable g u b c r then r else
    if h : ∃ s, usable g u b c s then Classical.choose h else r

noncomputable def move : PanelA A B C D (U × W) V W where
  a := fun p v => g.a p.1 v
  b := g.b
  c := fun b v _ => g.c b v
  d := fun b c p => g.d b c p.1 (selectW g p.1 b c p.2)

theorem coverage (x : A × B × C × D) (hx : reaches g.out x) :
    reaches (move g).out x := by
  obtain ⟨u,v,w,rfl⟩ := hx
  refine ⟨(u,w),v,w,?_⟩
  have h : usable g u (g.b (g.a u v) w) (g.c (g.b (g.a u v) w) v) w :=
    ⟨_,⟨v,w,rfl,rfl,rfl⟩,rfl⟩
  simp [PanelA.out,PanelC.out,move,selectW,h]

theorem exact_iff : (∀ x, reaches (move g).out x ↔ reaches g.out x) ↔ Mixing g := by
  constructor
  · intro eq u b c a a' w ha ha' hb
    obtain ⟨v,s,h1,h2,h3⟩ := ha
    have h : usable g u b c w := ⟨a',ha',hb⟩
    apply (eq _).mp
    refine ⟨(u,w),v,s,?_⟩
    simp [PanelA.out,move,h1,h2,h3,selectW,h]
  · intro mix x
    refine ⟨?_,coverage g x⟩
    rintro ⟨⟨u,r⟩,v,w,rfl⟩
    let a := g.a u v
    let b := g.b a w
    let c := g.c b v
    have ha : active g u b c a := ⟨v,w,rfl,rfl,rfl⟩
    have ex : ∃ s, usable g u b c s := ⟨w,a,ha,rfl⟩
    have ok : usable g u b c (selectW g u b c r) := by
      unfold selectW
      split
      · assumption
      · exact Classical.choose_spec ex
    obtain ⟨a',ha',hb⟩ := ok
    exact mix u b c a a' _ ha ha' hb

end Figure32a.Transfer

namespace Figure32a.Separator
open Figure32a.Transfer
abbrev T := Fin 3
abbrev Event := T × Bool × Bool × T

def events : List Event :=
  [(0,false,false,1),(0,true,false,0),(1,false,true,0),(1,true,false,1),
   (1,true,false,2),(2,false,false,0),(2,true,false,1),(2,true,true,0)]

def witness : PanelC T Bool Bool T Bool T Bool where
  a := fun u v => if v = 2 then 1 else if u && v == 0 then 0 else 2
  b := fun a w => if a = 0 then !w else w
  c := fun b v => if b then v == 1 else v == 2
  d := fun b c u w => if c then 0 else if b then
    (if w then (if u then 2 else 1) else 0) else (if w then 1 else 0)

theorem panelC_exact : ∀ a : T, ∀ b c : Bool, ∀ d : T,
    (∃ u v w, witness.out u v w = (a,b,c,d)) ↔ (a,b,c,d) ∈ events := by
  decide +kernel

theorem zero_rules : ∀ b c d, (0,b,c,d) ∈ events →
    c = false ∧ d = (if b then 0 else 1) := by decide +kernel

theorem one_rules : ∀ b c d, (1,b,c,d) ∈ events →
    c = !b ∧ (b = true → d ≠ 0) := by decide +kernel

theorem two_rules : ∀ b c d, (2,b,c,d) ∈ events →
    (b = false → c = false ∧ d = 0) ∧ (b = true → c = false → d = 1) := by
  decide +kernel

theorem panelA_impossible {U V W : Type} (g : PanelA T Bool Bool T U V W)
    (h : ∀ x, reaches g.out x ↔ x ∈ events) : False := by
  have hit (a : T) (b c : Bool) (d : T) (mem : (a,b,c,d) ∈ events) :
      ∃ u v w, g.a u v = a ∧ g.b a w = b ∧ g.c b v w = c ∧ g.d b c u = d := by
    obtain ⟨u,v,w,e⟩ := (h _).mpr mem
    simp only [PanelA.out,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨u,v,w,rfl,rfl,rfl,rfl⟩
  have run (u : U) (v : V) (w : W) (a : T) (b : Bool)
      (ha : g.a u v = a) (hb : g.b a w = b) :
      (a,b,g.c b v w,g.d b (g.c b v w) u) ∈ events := by
    apply (h _).mp
    exact ⟨u,v,w,by simp [PanelA.out,ha,hb]⟩
  obtain ⟨u0,v0,w0,a0,b0,_,_⟩ := hit 0 false false 1 (by decide)
  obtain ⟨_,_,wt,_,bt,_,_⟩ := hit 0 true false 0 (by decide)
  obtain ⟨_,_,w1,_,b1,_,_⟩ := hit 1 false true 0 (by decide)
  obtain ⟨u1,_,ws,_,bs,_,d1⟩ := hit 1 true false 2 (by decide)
  obtain ⟨_,_,w2,_,b2,_,_⟩ := hit 2 false false 0 (by decide)
  obtain ⟨_,vc,wc,ac,bc,cc,_⟩ := hit 2 true true 0 (by decide)
  obtain ⟨ur,vr,wr,ar,br,cr,_⟩ := hit 2 true false 1 (by decide)
  have labels : ∀ a : T, a = 0 ∨ a = 1 ∨ a = 2 := by decide +kernel
  -- The row containing zero is entirely zero.
  have row (v : V) : g.a u0 v = 0 := by
    rcases labels (g.a u0 v) with e|e|e
    · exact e
    · obtain ⟨hc,hd⟩ := zero_rules _ _ _ (run u0 v0 wt 0 true a0 bt)
      obtain ⟨hc',hd'⟩ := one_rules _ _ _ (run u0 v ws 1 true e bs)
      rw [hc] at hd
      rw [hc'] at hd'
      exact False.elim (hd' rfl hd)
    · obtain ⟨hc,hd⟩ := zero_rules _ _ _ (run u0 v0 w0 0 false a0 b0)
      obtain ⟨hc',hd'⟩ := (two_rules _ _ _ (run u0 v w2 2 false e b2)).1 rfl
      rw [hc] at hd
      rw [hc'] at hd'
      rw [hd'] at hd
      contradiction
  -- When 1 goes left, 0 goes right. The column vc then forces 2 left.
  have right : g.b 0 w1 = true := by
    cases e : g.b 0 w1 with
    | true => rfl
    | false =>
      obtain ⟨u,v,_,ha,_,_,_⟩ := hit 1 false true 0 (by decide)
      have x := (zero_rules _ _ _ (run u0 v w1 0 false (row v) e)).1
      have y := (one_rules _ _ _ (run u v w1 1 false ha b1)).1
      rw [x] at y
      contradiction
  have left : g.b 2 w1 = false := by
    cases e : g.b 2 w1 with
    | false => rfl
    | true =>
      have x := (zero_rules _ _ _ (run u0 vc w1 0 true (row vc) right)).1
      rcases labels (g.a u1 vc) with z|z|z
      · obtain ⟨hc,hd⟩ := zero_rules _ _ _ (run u1 vc wt 0 true z bt)
        rw [hc,d1] at hd
        contradiction
      · cases t : g.b 1 wc with
        | true =>
          have q := (one_rules _ _ _ (run u1 vc wc 1 true z t)).1
          rw [cc] at q
          contradiction
        | false =>
          cases r : g.b 0 wc with
          | true =>
            have q := (zero_rules _ _ _ (run u0 vc wc 0 true (row vc) r)).1
            rw [cc] at q
            contradiction
          | false =>
            have q := (zero_rules _ _ _ (run u0 vc wc 0 false (row vc) r)).1
            have y := (one_rules _ _ _ (run u1 vc wc 1 false z t)).1
            rw [q] at y
            contradiction
      · have q := (two_rules _ _ _ (run u1 vc w1 2 true z e)).2 rfl x
        rw [x,d1] at q
        contradiction
  rcases labels (g.a u1 vr) with e|e|e
  · obtain ⟨hc,hd⟩ := zero_rules _ _ _ (run u1 vr wt 0 true e bt)
    rw [hc,d1] at hd
    contradiction
  · have x := (one_rules _ _ _ (run u1 vr w1 1 false e b1)).1
    have y := ((two_rules _ _ _ (run ur vr w1 2 false ar left)).1 rfl).1
    rw [y] at x
    contradiction
  · have q := (two_rules _ _ _ (run u1 vr wr 2 true e br)).2 rfl cr
    rw [cr,d1] at q
    contradiction

end Figure32a.Separator

namespace Figure32a.Separator
open Figure32a.Transfer

theorem separation {U V W : Type} (g : PanelA T Bool Bool T U V W) :
    ¬ ∀ x, reaches witness.out x ↔ reaches g.out x := by
  intro eq
  apply panelA_impossible g
  rintro ⟨a,b,c,d⟩
  exact (eq _).symm.trans (panelC_exact a b c d)

end Figure32a.Separator

namespace Figure32a.Corrected
open Figure32a.Transfer

abbrev Event := Profile.TernaryOutcome

-- The printed seven-event list with the D digit of (1,1,0,0) changed to 1.
def corrected : List Event :=
  [(0,false,false,false),(0,false,true,false),(0,true,false,false),
   (1,false,false,false),(1,true,false,true),(2,false,false,true),(2,true,true,false)]

theorem one_digit : ∀ a : Fin 3, ∀ b c d : Bool,
    (a,b,c,d) ∈ corrected ↔
      ((a,b,c,d) ∈ Profile.printed ∧ (a,b,c,d) ≠ (1,true,false,false)) ∨
        (a,b,c,d) = (1,true,false,true) := by
  decide +kernel

theorem zero_rules : ∀ b c d, (0,b,c,d) ∈ corrected → d = false ∧ (b = true → c = false) := by
  decide +kernel

theorem one_rules : ∀ b c d, (1,b,c,d) ∈ corrected → c = false ∧ d = b := by
  decide +kernel

theorem two_rules : ∀ b c d, (2,b,c,d) ∈ corrected → c = b ∧ d = !b := by
  decide +kernel

-- One hidden parent of all four nodes realizes the corrected support exactly.
theorem saturated_exact : ∀ a : Fin 3, ∀ b c d : Bool,
    (∃ i : Fin 7, corrected[i]! = (a,b,c,d)) ↔ (a,b,c,d) ∈ corrected := by
  decide +kernel

theorem panelA_impossible {U V W : Type} (g : PanelA (Fin 3) Bool Bool Bool U V W)
    (h : ∀ x, reaches g.out x ↔ x ∈ corrected) : False := by
  have hit (a : Fin 3) (b c d : Bool) (mem : (a,b,c,d) ∈ corrected) :
      ∃ u v w, g.a u v = a ∧ g.b a w = b ∧ g.c b v w = c ∧ g.d b c u = d := by
    obtain ⟨u,v,w,e⟩ := (h _).mpr mem
    simp only [PanelA.out,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨u,v,w,rfl,rfl,rfl,rfl⟩
  have run (u : U) (v : V) (w : W) (a : Fin 3) (b : Bool)
      (ha : g.a u v = a) (hb : g.b a w = b) :
      (a,b,g.c b v w,g.d b (g.c b v w) u) ∈ corrected := by
    apply (h _).mp
    exact ⟨u,v,w,by simp [PanelA.out,ha,hb]⟩
  have labels : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide +kernel
  obtain ⟨ua,va,_,a0,_,_,d0⟩ := hit 0 false false false (by decide)
  obtain ⟨_,vb,wb,_,bb,cb,_⟩ := hit 0 false true false (by decide)
  obtain ⟨_,_,wc,_,bc,_,_⟩ := hit 0 true false false (by decide)
  obtain ⟨_,_,wd,_,bd,_,_⟩ := hit 1 false false false (by decide)
  obtain ⟨ue,ve,we,ae,be,_,_⟩ := hit 1 true false true (by decide)
  obtain ⟨_,_,wf,_,bf,_,_⟩ := hit 2 false false true (by decide)
  obtain ⟨ug,vg,wg,ag,bg,cg,_⟩ := hit 2 true true false (by decide)
  -- No row of A contains both 0 and 1: D(1,0,u) would be both 0 and 1.
  have no01 (u : U) (v v' : V) (h0 : g.a u v = 0) (h1 : g.a u v' = 1) : False := by
    obtain ⟨xd,xc⟩ := zero_rules _ _ _ (run u v wc 0 true h0 bc)
    obtain ⟨yc,yd⟩ := one_rules _ _ _ (run u v' we 1 true h1 be)
    rw [xc rfl] at xd
    rw [yc] at yd
    rw [xd] at yd
    contradiction
  -- No row of A contains both 1 and 2: D(0,0,u) would be both 0 and 1.
  have no12 (u : U) (v v' : V) (h1 : g.a u v = 1) (h2 : g.a u v' = 2) : False := by
    obtain ⟨xc,xd⟩ := one_rules _ _ _ (run u v wd 1 false h1 bd)
    obtain ⟨yc,yd⟩ := two_rules _ _ _ (run u v' wf 2 false h2 bf)
    rw [xc] at xd
    rw [yc] at yd
    rw [xd] at yd
    contradiction
  -- The row of the witness of 1101 is constantly 1.
  have rowE (v : V) : g.a ue v = 1 := by
    rcases labels (g.a ue v) with e|e|e
    · exact False.elim (no01 ue v ve e ae)
    · exact e
    · exact False.elim (no12 ue ve v ae e)
  have b1g : g.b 1 wg = false := by
    cases e : g.b 1 wg with
    | false => rfl
    | true =>
      have q := (one_rules _ _ _ (run ue vg wg 1 true (rowE vg) e)).1
      rw [cg] at q
      contradiction
  have b1b : g.b 1 wb = true := by
    cases e : g.b 1 wb with
    | true => rfl
    | false =>
      have q := (one_rules _ _ _ (run ue vb wb 1 false (rowE vb) e)).1
      rw [cb] at q
      contradiction
  have dg : g.d false false ug = true := by
    obtain ⟨xc,xd⟩ := two_rules _ _ _ (run ug vg wf 2 false ag bf)
    rw [xc] at xd
    exact xd
  have aag : g.a ua vg = 0 := by
    rcases labels (g.a ua vg) with e|e|e
    · exact e
    · exact False.elim (no01 ua va vg a0 e)
    · obtain ⟨xc,xd⟩ := two_rules _ _ _ (run ua vg wf 2 false e bf)
      rw [xc,d0] at xd
      contradiction
  have b0g : g.b 0 wg = false := by
    cases e : g.b 0 wg with
    | false => rfl
    | true =>
      have q := (zero_rules _ _ _ (run ua vg wg 0 true aag e)).2 rfl
      rw [cg] at q
      contradiction
  have agb : g.a ug vb = 2 := by
    rcases labels (g.a ug vb) with e|e|e
    · have c0 := (one_rules _ _ _ (run ue vb wg 1 false (rowE vb) b1g)).1
      have q := (zero_rules _ _ _ (run ug vb wg 0 false e b0g)).1
      rw [c0,dg] at q
      contradiction
    · exact False.elim (no12 ug vb vg e ag)
    · exact e
  have b2b : g.b 2 wb = true := by
    cases e : g.b 2 wb with
    | true => rfl
    | false =>
      have q := (two_rules _ _ _ (run ug vb wb 2 false agb e)).1
      rw [cb] at q
      contradiction
  have x := (two_rules _ _ _ (run ug vb wb 2 true agb b2b)).1
  have y := (one_rules _ _ _ (run ue vb wb 1 true (rowE vb) b1b)).1
  rw [x] at y
  contradiction

end Figure32a.Corrected

namespace Figure32a.Alphabets
open Lean.Grind Both Paper Transfer

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {X : Type}

theorem sum_nonneg (s : Source K X) (f : X → K) (h : ∀ x, 0 ≤ f x) :
    0 ≤ s.sum f := by
  rw [← live_sum]
  exact (liveMean s).nonneg _ (fun x => h x.val)

-- A sum over a finite source is positive exactly when some live state contributes.
theorem sum_pos_iff (s : Source K X) (f : X → K) (h : ∀ x, 0 ≤ f x) :
    0 < s.sum f ↔ ∃ x, x ∈ s.states ∧ 0 < s.prob x ∧ 0 < f x := by
  rw [← live_sum]
  constructor
  · intro pos
    apply Classical.byContradiction
    intro none
    have zero : ∀ y : Live s, f y.val = 0 := by
      intro y
      have := h y.val
      have : ¬ 0 < f y.val := fun p => none ⟨y.val,y.property.1,y.property.2,p⟩
      grind
    have e : (liveMean s).avg (fun y => f y.val) = 0 := by
      rw [show (fun y : Live s => f y.val) = fun _ => 0 from funext zero]
      exact (liveMean s).const 0
    grind
  · rintro ⟨x,hx,hp,hf⟩
    have nn := (liveMean s).nonneg _ (fun y : Live s => h y.val)
    have ne : (liveMean s).avg (fun y => f y.val) ≠ 0 := by
      intro e
      have := (liveMean s).faithful _ (fun y : Live s => h y.val) e ⟨x,hx,hp⟩
      grind
    grind

-- Definition 5 for the canonical pDAG of Figure 32(a), with arbitrary
-- visible alphabets. Each root and each visible node has its own error.
structure Mechanism (K : Type) [Field K] [LE K] (α β γ δ : Type) where
  eu : Noise K
  ev : Noise K
  ew : Noise K
  ea : Noise K
  eb : Noise K
  ec : Noise K
  ed : Noise K
  U : Type
  V : Type
  W : Type
  u : eu.X → U
  v : ev.X → V
  w : ew.X → W
  A : U → V → ea.X → α
  B : α → W → eb.X → β
  C : β → V → W → ec.X → γ
  D : β → γ → U → ed.X → δ

variable {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

def dlt {Z : Type} [DecidableEq Z] (x y : Z) : K := if x = y then 1 else 0

-- The integrand of Eq. (3) after substituting the root values.
def term (m : Mechanism K α β γ δ) (x : α × β × γ × δ)
    (w : m.ew.X) (j : m.eb.X) (u : m.eu.X) (i : m.ea.X) (l : m.ed.X)
    (v : m.ev.X) (k : m.ec.X) : K :=
  let (a,b,c,d) := x
  dlt a (m.A (m.u u) (m.v v) i) *
  dlt b (m.B a (m.w w) j) *
  dlt c (m.C b (m.v v) (m.w w) k) *
  dlt d (m.D b c (m.u u) l)

-- The same summation order as Paper.observed, so the two agree at Bool alphabets.
def observed (m : Mechanism K α β γ δ) (x : α × β × γ × δ) : K :=
  m.ew.law.sum fun w => m.eb.law.sum fun j =>
  m.eu.law.sum fun u => m.ea.law.sum fun i => m.ed.law.sum fun l =>
  m.ev.law.sum fun v => m.ec.law.sum fun k => term m x w j u i l v k

theorem term_nonneg (m : Mechanism K α β γ δ) (x : α × β × γ × δ) w j u i l v k :
    0 ≤ term m x w j u i l v k := by
  obtain ⟨a,b,c,d⟩ := x
  simp only [term,dlt]
  split <;> split <;> split <;> split <;> grind

theorem term_pos (m : Mechanism K α β γ δ) (a : α) (b : β) (c : γ) (d : δ) w j u i l v k :
    0 < term m (a,b,c,d) w j u i l v k ↔
      m.A (m.u u) (m.v v) i = a ∧ m.B a (m.w w) j = b ∧
        m.C b (m.v v) (m.w w) k = c ∧ m.D b c (m.u u) l = d := by
  simp only [term,dlt]
  split <;> split <;> split <;> split <;> grind

-- Fold each private error into the latent source of its node, as in Paper.pack.
def pack (m : Mechanism K α β γ δ) :
    PanelA α β γ δ (Live m.eu.law × Live m.ea.law × Live m.ed.law)
      (Live m.ev.law × Live m.ec.law) (Live m.ew.law × Live m.eb.law) where
  a U V := m.A (m.u U.1.val) (m.v V.1.val) U.2.1.val
  b a W := m.B a (m.w W.1.val) W.2.val
  c b V W := m.C b (m.v V.1.val) (m.w W.1.val) V.2.val
  d b c U := m.D b c (m.u U.1.val) U.2.2.val

theorem observed_nonneg (m : Mechanism K α β γ δ) (x : α × β × γ × δ) :
    0 ≤ observed m x := by
  unfold observed
  repeat (apply sum_nonneg; intro _)
  exact term_nonneg ..

-- The support of every Definition 5 law is the image of the packed panel (a) model.
theorem support_iff (m : Mechanism K α β γ δ) (x : α × β × γ × δ) :
    0 < observed m x ↔ reaches (pack m).out x := by
  obtain ⟨a,b,c,d⟩ := x
  let F := term m (a,b,c,d)
  have n7 : ∀ w j u i l v, 0 ≤ m.ec.law.sum (F w j u i l v) :=
    fun _ _ _ _ _ _ => sum_nonneg _ _ (fun _ => term_nonneg ..)
  have n6 : ∀ w j u i l, 0 ≤ m.ev.law.sum fun v => m.ec.law.sum (F w j u i l v) :=
    fun _ _ _ _ _ => sum_nonneg _ _ (fun _ => n7 ..)
  have n5 : ∀ w j u i, 0 ≤ m.ed.law.sum fun l => m.ev.law.sum fun v =>
      m.ec.law.sum (F w j u i l v) :=
    fun _ _ _ _ => sum_nonneg _ _ (fun _ => n6 ..)
  have n4 : ∀ w j u, 0 ≤ m.ea.law.sum fun i => m.ed.law.sum fun l => m.ev.law.sum fun v =>
      m.ec.law.sum (F w j u i l v) :=
    fun _ _ _ => sum_nonneg _ _ (fun _ => n5 ..)
  have n3 : ∀ w j, 0 ≤ m.eu.law.sum fun u => m.ea.law.sum fun i => m.ed.law.sum fun l =>
      m.ev.law.sum fun v => m.ec.law.sum (F w j u i l v) :=
    fun _ _ => sum_nonneg _ _ (fun _ => n4 ..)
  have n2 : ∀ w, 0 ≤ m.eb.law.sum fun j => m.eu.law.sum fun u => m.ea.law.sum fun i =>
      m.ed.law.sum fun l => m.ev.law.sum fun v => m.ec.law.sum (F w j u i l v) :=
    fun _ => sum_nonneg _ _ (fun _ => n3 ..)
  constructor
  · intro pos
    obtain ⟨w,hw,pw,h⟩ := (sum_pos_iff _ _ n2).mp pos
    obtain ⟨j,hj,pj,h⟩ := (sum_pos_iff _ _ (n3 w)).mp h
    obtain ⟨u,hu,pu,h⟩ := (sum_pos_iff _ _ (n4 w j)).mp h
    obtain ⟨i,hi,pi,h⟩ := (sum_pos_iff _ _ (n5 w j u)).mp h
    obtain ⟨l,hl,pl,h⟩ := (sum_pos_iff _ _ (n6 w j u i)).mp h
    obtain ⟨v,hv,pv,h⟩ := (sum_pos_iff _ _ (n7 w j u i l)).mp h
    obtain ⟨k,hk,pk,h⟩ := (sum_pos_iff _ _ (term_nonneg m _ w j u i l v)).mp h
    obtain ⟨ea,eb,ec,ed⟩ := (term_pos m a b c d w j u i l v k).mp h
    refine ⟨(⟨u,hu,pu⟩,⟨i,hi,pi⟩,⟨l,hl,pl⟩),(⟨v,hv,pv⟩,⟨k,hk,pk⟩),(⟨w,hw,pw⟩,⟨j,hj,pj⟩),?_⟩
    simp only [PanelA.out,pack,ea,eb,ec,ed]
  · rintro ⟨⟨u,i,l⟩,⟨v,k⟩,⟨w,j⟩,e⟩
    simp only [PanelA.out,pack,Prod.mk.injEq] at e
    obtain ⟨ea,eb,ec,ed⟩ := e
    subst ea eb ec ed
    have t := (term_pos m _ _ _ _ w.val j.val u.val i.val l.val v.val k.val).mpr ⟨rfl,rfl,rfl,rfl⟩
    apply (sum_pos_iff _ _ n2).mpr ⟨w.val,w.property.1,w.property.2,?_⟩
    apply (sum_pos_iff _ _ (n3 _)).mpr ⟨j.val,j.property.1,j.property.2,?_⟩
    apply (sum_pos_iff _ _ (n4 _ _)).mpr ⟨u.val,u.property.1,u.property.2,?_⟩
    apply (sum_pos_iff _ _ (n5 _ _ _)).mpr ⟨i.val,i.property.1,i.property.2,?_⟩
    apply (sum_pos_iff _ _ (n6 _ _ _ _)).mpr ⟨l.val,l.property.1,l.property.2,?_⟩
    apply (sum_pos_iff _ _ (n7 _ _ _ _ _)).mpr ⟨v.val,v.property.1,v.property.2,?_⟩
    exact (sum_pos_iff _ _ (term_nonneg m _ _ _ _ _ _ _)).mpr ⟨k.val,k.property.1,k.property.2,t⟩

-- Consequences under Definition 5 itself.
theorem corrected_excluded :
    ¬ ∃ m : Mechanism K (Fin 3) Bool Bool Bool, ∀ x, 0 < observed m x ↔ x ∈ Corrected.corrected := by
  rintro ⟨m,h⟩
  exact Corrected.panelA_impossible (pack m) (fun x => (support_iff m x).symm.trans (h x))

theorem separator_excluded :
    ¬ ∃ m : Mechanism K (Fin 3) Bool Bool (Fin 3), ∀ x, 0 < observed m x ↔ x ∈ Separator.events := by
  rintro ⟨m,h⟩
  exact Separator.panelA_impossible (pack m) (fun x => (support_iff m x).symm.trans (h x))

-- Reverse direction: a panel (a) model with finite positive sources and
-- one-point private errors is a Definition 5 mechanism.
def expand {U V W : Type} (g : PanelA α β γ δ U V W)
    (su : Source K U) (sv : Source K V) (sw : Source K W) : Mechanism K α β γ δ where
  eu := ⟨U,su⟩
  ev := ⟨V,sv⟩
  ew := ⟨W,sw⟩
  ea := trivialNoise K
  eb := trivialNoise K
  ec := trivialNoise K
  ed := trivialNoise K
  U := U
  V := V
  W := W
  u := id
  v := id
  w := id
  A u v _ := g.a u v
  B a w _ := g.b a w
  C b v w _ := g.c b v w
  D b c u _ := g.d b c u

theorem expand_support {U V W : Type} (g : PanelA α β γ δ U V W)
    (su : Source K U) (sv : Source K V) (sw : Source K W)
    (pu : ∀ x ∈ su.states, 0 < su.prob x) (pv : ∀ x ∈ sv.states, 0 < sv.prob x)
    (pw : ∀ x ∈ sw.states, 0 < sw.prob x) (x : α × β × γ × δ) :
    0 < observed (expand g su sv sw) x ↔
      ∃ u ∈ su.states, ∃ v ∈ sv.states, ∃ w ∈ sw.states, g.out u v w = x := by
  rw [support_iff]
  have one : (0 : K) < 1 := by grind
  have unit : () ∈ (trivialNoise K).law.states ∧ 0 < (trivialNoise K).law.prob () :=
    ⟨List.mem_singleton.mpr rfl,one⟩
  constructor
  · rintro ⟨⟨i,_,_⟩,⟨j,_⟩,⟨k,_⟩,e⟩
    exact ⟨i.val,i.property.1,j.val,j.property.1,k.val,k.property.1,e⟩
  · rintro ⟨u,hu,v,hv,w,hw,e⟩
    exact ⟨(⟨u,hu,pu u hu⟩,⟨(),unit⟩,⟨(),unit⟩),(⟨v,hv,pv v hv⟩,⟨(),unit⟩),
      (⟨w,hw,pw w hw⟩,⟨(),unit⟩),e⟩

def half : Source K Bool :=
  ⟨[false,true],fun _ => 1/2,by intro; grind,by simp only [weighted]; grind⟩

def third : Source K (Fin 3) :=
  ⟨[0,1,2],fun _ => 1/3,by intro; grind,by simp only [weighted]; grind⟩

def printedModel : PanelA (Fin 3) Bool Bool Bool Bool (Fin 3) Bool where
  a := Profile.aA
  b := Profile.aB
  c := Profile.aC
  d := Profile.aD

theorem printed_grid : ∀ a : Fin 3, ∀ b c d : Bool,
    (∃ u ∈ [false,true], ∃ v ∈ [(0 : Fin 3),1,2], ∃ w ∈ [false,true],
      printedModel.out u v w = (a,b,c,d)) ↔ (a,b,c,d) ∈ Profile.printed := by
  decide +kernel

-- The printed seven-event list is a Definition 5 support of panel (a).
theorem printed_realized :
    ∃ m : Mechanism K (Fin 3) Bool Bool Bool, ∀ x, 0 < observed m x ↔ x ∈ Profile.printed := by
  have h2 : ∀ x ∈ (half : Source K Bool).states, 0 < (half : Source K Bool).prob x := by
    intro _ _; simp only [half]; grind
  have h3 : ∀ x ∈ (third : Source K (Fin 3)).states, 0 < (third : Source K (Fin 3)).prob x := by
    intro _ _; simp only [third]; grind
  refine ⟨expand printedModel half third half,?_⟩
  rintro ⟨a,b,c,d⟩
  rw [expand_support _ _ _ _ h2 h3 h2]
  exact printed_grid a b c d

end Figure32a.Alphabets

namespace Figure32a.Interpretations
open Lean.Grind Both Paper Alphabets

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

-- An observational model: for each tuple of visible alphabets, its set of laws.
abbrev Model (K : Type) := ∀ (α β γ δ : Type) [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq δ], (α × β × γ × δ → K) → Prop

-- A finite alphabet: some list contains every value.
def Enum (α : Type) : Prop := ∃ xs : List α, ∀ x, x ∈ xs

section
variable (G G' : Model K) (α β γ δ : Type) [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq δ]

def Supp (S : α × β × γ × δ → Prop) : Prop :=
  ∃ p, G α β γ δ p ∧ ∀ x, 0 < p x ↔ S x

-- Inclusion at one alphabet tuple, as in the element-wise order of Eq. (9).
def SuppIncl : Prop := ∀ S, Supp G α β γ δ S → Supp G' α β γ δ S
def LawIncl : Prop := ∀ p, G α β γ δ p → G' α β γ δ p
end

-- Conjecture 3 is the converse of Eq. (9): if a distribution is realizable
-- by G but not by G', some support is realizable by G but not by G'.
-- Interpretation A (fixed cardinalities): at every finite alphabet tuple,
-- inclusion of supports implies inclusion of laws.
def InterpA (G G' : Model K) : Prop :=
  ∀ (α β γ δ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ],
    Enum α → Enum β → Enum γ → Enum δ →
      SuppIncl G G' α β γ δ → LawIncl G G' α β γ δ

-- Interpretation B (profile): element-wise inclusion of supports at every
-- finite alphabet tuple implies element-wise inclusion of laws.
def InterpB (G G' : Model K) : Prop :=
  (∀ (α β γ δ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ],
    Enum α → Enum β → Enum γ → Enum δ → SuppIncl G G' α β γ δ) →
  ∀ (α β γ δ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ],
    Enum α → Enum β → Enum γ → Enum δ → LawIncl G G' α β γ δ

-- Definition 5 for Figure 32(a), and one finite hidden parent of all four nodes.
def fig32a : Model K := fun α β γ δ _ _ _ _ p =>
  ∃ m : Alphabets.Mechanism K α β γ δ, ∀ x, Alphabets.observed m x = p x

def saturated : Model K := fun α β γ δ _ _ _ _ p =>
  ∃ (X : Type) (s : Source K X) (out : X → α × β × γ × δ),
    ∀ x, s.sum (fun z => if out z = x then 1 else 0) = p x

theorem enum_bool : Enum Bool := ⟨[false,true],by decide⟩
theorem enum_three : Enum (Fin 3) := ⟨[0,1,2],by decide⟩

-- At Bool alphabets these are the binary models of Paper.
theorem paper_iff (p : Outcome → K) : Paper.Realizes p ↔ fig32a Bool Bool Bool Bool p := by
  rw [eq3_iff,← correspondence]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨⟨m.eu,m.ev,m.ew,m.ea,m.eb,m.ec,m.ed,m.U,m.V,m.W,m.u,m.v,m.w,m.A,m.B,m.C,m.D⟩,
      fun x => (h x)⟩
  · rintro ⟨m,h⟩
    exact ⟨⟨m.eu,m.ev,m.ew,m.ea,m.eb,m.ec,m.ed,m.U,m.V,m.W,m.u,m.v,m.w,m.A,m.B,m.C,m.D⟩,
      fun x => (h x)⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem common_iff (p : Outcome → K) : Paper.Common p ↔ saturated Bool Bool Bool Bool p :=
  Iff.rfl

theorem binary_supports_incl :
    SuppIncl (saturated (K := K)) fig32a Bool Bool Bool Bool := by
  intro S hS
  have e := same_binary_supports (K := K) S
  simp only [HasSupport,paper_iff,common_iff] at e
  exact e.mpr hS

-- Task 4: Interpretation A fails for G = saturated and G' = Figure 32(a).
-- At binary alphabets every saturated support is a 32(a) support, but the
-- four-atom law is saturated and not a 32(a) law.
theorem not_interpA : ¬ InterpA (saturated (K := K)) fig32a := by
  intro h
  have e := h Bool Bool Bool Bool enum_bool enum_bool enum_bool enum_bool binary_supports_incl
  have hc : saturated Bool Bool Bool Bool (fourAtoms (K := K)) := (common_iff _).mp common_target
  exact (eq3_separation (K := K)).2.2 ((paper_iff _).mpr (e _ hc))

-- The corrected support is a saturated support.
def correctedSource : Source K Corrected.Event :=
  ⟨Corrected.corrected,fun _ => 1/7,by intro; grind,by simp only [weighted,Corrected.corrected]; grind⟩

theorem corrected_saturated :
    Supp (saturated (K := K)) (Fin 3) Bool Bool Bool (· ∈ Corrected.corrected) := by
  refine ⟨_,⟨_,correctedSource,id,fun _ => rfl⟩,?_⟩
  intro x
  rw [sum_pos_iff _ _ (fun z => by split <;> grind)]
  constructor
  · rintro ⟨z,hz,_,hp⟩
    by_cases e : z = x
    · exact e ▸ hz
    · simp only [id,e] at hp; grind
  · intro hx
    exact ⟨x,hx,by simp only [correctedSource]; grind,by simp only [id]; grind⟩

-- With the corrected support, Interpretation B holds for this ordered pair:
-- at (3,2,2,2) a saturated support is not a 32(a) support, so the
-- hypothesis of Interpretation B fails.
theorem supports_not_incl :
    ¬ SuppIncl (saturated (K := K)) fig32a (Fin 3) Bool Bool Bool := by
  intro h
  obtain ⟨p,⟨m,hm⟩,hs⟩ := h _ corrected_saturated
  exact corrected_excluded ⟨m,fun x => (by rw [hm]; exact hs x)⟩

theorem interpB_pair : InterpB (saturated (K := K)) fig32a := by
  intro h
  exact False.elim (supports_not_incl (h _ _ _ _ enum_three enum_bool enum_bool enum_bool))

end Figure32a.Interpretations

namespace Figure32a.Restrict
open Figure32a.Transfer

-- Witness restriction: a model of panel (a) with latents of any type and
-- exactly the support S can be replaced by one whose latents are Fin S.length,
-- with S[i] realized by the diagonal input (i,i,i).
theorem panelA_restrict {A B C D U V W : Type} (g : PanelA A B C D U V W)
    (S : List (A × B × C × D)) (h : ∀ x, reaches g.out x ↔ x ∈ S) :
    ∃ g' : PanelA A B C D (Fin S.length) (Fin S.length) (Fin S.length),
      (∀ x, reaches g'.out x ↔ x ∈ S) ∧ ∀ i : Fin S.length, g'.out i i i = S[i] := by
  have wit (i : Fin S.length) : ∃ u v w, g.out u v w = S[i] :=
    (h _).mpr (List.getElem_mem i.isLt)
  let wu i := Classical.choose (wit i)
  let wv i := Classical.choose (Classical.choose_spec (wit i))
  let ww i := Classical.choose (Classical.choose_spec (Classical.choose_spec (wit i)))
  have hw (i) : g.out (wu i) (wv i) (ww i) = S[i] :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (wit i)))
  let g' : PanelA A B C D (Fin S.length) (Fin S.length) (Fin S.length) :=
    ⟨fun u v => g.a (wu u) (wv v), fun a w => g.b a (ww w),
     fun b v w => g.c b (wv v) (ww w), fun b c u => g.d b c (wu u)⟩
  have same (u v w) : g'.out u v w = g.out (wu u) (wv v) (ww w) := rfl
  refine ⟨g',fun x => ⟨?_,?_⟩,fun i => (same i i i).trans (hw i)⟩
  · rintro ⟨u,v,w,e⟩
    exact (h x).mp ⟨_,_,_,(same u v w).symm.trans e⟩
  · intro hx
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem hx
    exact ⟨⟨i,hi⟩,⟨i,hi⟩,⟨i,hi⟩,(same _ _ _).trans ((hw ⟨i,hi⟩).trans e)⟩

theorem panelC_restrict {A B C D U V W : Type} (g : PanelC A B C D U V W)
    (S : List (A × B × C × D)) (h : ∀ x, reaches g.out x ↔ x ∈ S) :
    ∃ g' : PanelC A B C D (Fin S.length) (Fin S.length) (Fin S.length),
      (∀ x, reaches g'.out x ↔ x ∈ S) ∧ ∀ i : Fin S.length, g'.out i i i = S[i] := by
  have wit (i : Fin S.length) : ∃ u v w, g.out u v w = S[i] :=
    (h _).mpr (List.getElem_mem i.isLt)
  let wu i := Classical.choose (wit i)
  let wv i := Classical.choose (Classical.choose_spec (wit i))
  let ww i := Classical.choose (Classical.choose_spec (Classical.choose_spec (wit i)))
  have hw (i) : g.out (wu i) (wv i) (ww i) = S[i] :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (wit i)))
  let g' : PanelC A B C D (Fin S.length) (Fin S.length) (Fin S.length) :=
    ⟨fun u v => g.a (wu u) (wv v), fun a w => g.b a (ww w),
     fun b v => g.c b (wv v), fun b c u w => g.d b c (wu u) (ww w)⟩
  have same (u v w) : g'.out u v w = g.out (wu u) (wv v) (ww w) := rfl
  refine ⟨g',fun x => ⟨?_,?_⟩,fun i => (same i i i).trans (hw i)⟩
  · rintro ⟨u,v,w,e⟩
    exact (h x).mp ⟨_,_,_,(same u v w).symm.trans e⟩
  · intro hx
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem hx
    exact ⟨⟨i,hi⟩,⟨i,hi⟩,⟨i,hi⟩,(same _ _ _).trans ((hw ⟨i,hi⟩).trans e)⟩

end Figure32a.Restrict

namespace Figure32a.ThreeNode
open Lean.Grind Both Paper Classical

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

-- The three-node structure A ↔ D (latent U), A ↔ C (latent V), C → D.
-- Each node is a function of what it reads. Private errors are not needed
-- for the construction below, so it also holds with them.
structure Three (K : Type) [Field K] [LE K] where
  U : Type
  V : Type
  su : Source K U
  sv : Source K V
  a : U → V → Bool
  c : V → Bool
  d : Bool → U → Bool

-- Observed law of (a,c,d).
def Three.law (m : Three K) (x : Bool × Bool × Bool) : K :=
  m.sv.sum fun v => m.su.sum fun u =>
    if (m.a u v, m.c v, m.d (m.c v) u) = x then 1 else 0

def pairs : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

section
variable (p : Bool × Bool × Bool → K)

-- Marginal of C.
def marg (c : Bool) : K := p (false,c,false) + p (false,c,true) + p (true,c,false) + p (true,c,true)

-- Conditional law of (A,D) given C = c, with a fixed default when P(c) = 0.
noncomputable def given (c : Bool) (z : Bool × Bool) : K :=
  if marg p c = 0 then (if z = (false,false) then 1 else 0) else p (z.1,c,z.2) / marg p c

variable {p}
variable (nn : ∀ x, 0 ≤ p x)
include nn

theorem marg_nonneg (c : Bool) : 0 ≤ marg p c := by
  have := nn (false,c,false); have := nn (false,c,true)
  have := nn (true,c,false); have := nn (true,c,true)
  simp only [marg]; grind

theorem given_nonneg (c : Bool) (z : Bool × Bool) : 0 ≤ given p c z := by
  have m := marg_nonneg nn c
  simp only [given]
  split
  · split <;> grind
  · next h =>
    have pos : 0 < marg p c := by grind
    have := nn (z.1,c,z.2)
    have cancel := Field.mul_inv_cancel h
    have hi : 0 ≤ (marg p c)⁻¹ := by
      by_cases e : (marg p c)⁻¹ ≤ 0
      · have := OrderedRing.mul_le_mul_of_nonneg_left e (Std.le_of_lt pos)
        grind
      · grind
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg this hi

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] nn in
theorem given_sum (c : Bool) : weighted (given p c) pairs (fun _ => 1) = 1 := by
  simp only [weighted,pairs,given]
  split
  · simp
    grind
  · next h =>
    simp only [Field.div_eq_mul_inv]
    have e := Field.mul_inv_cancel h
    simp only [marg] at e h ⊢
    grind

theorem marg_given (a c d : Bool) : marg p c * given p c (a,d) = p (a,c,d) := by
  simp only [given]
  split
  · next h =>
    have := nn (false,c,false); have := nn (false,c,true)
    have := nn (true,c,false); have := nn (true,c,true)
    simp only [marg] at h
    cases a <;> cases d <;> simp only [marg,h] <;> grind
  · next h =>
    rw [Field.div_eq_mul_inv]
    have e := Field.mul_inv_cancel h
    grind
end

-- U holds two independent draws of (A,D), one for each value of C.
-- V holds the value of C. A and D read the draw selected by C.
noncomputable def build (p : Bool × Bool × Bool → K) (nn : ∀ x, 0 ≤ p x)
    (total : marg p false + marg p true = 1) : Three K where
  U := (Bool × Bool) × (Bool × Bool)
  V := Bool
  su := ⟨cross pairs pairs, fun z => given p false z.1 * given p true z.2,
    fun z => OrderedRing.mul_nonneg (given_nonneg nn false z.1) (given_nonneg nn true z.2),
    by rw [weighted_cross]
       have h0 := given_sum (p := p) false; have h1 := given_sum (p := p) true
       simp only [weighted,pairs] at h0 h1 ⊢
       grind⟩
  sv := ⟨[false,true], marg p, marg_nonneg nn, by simp only [weighted]; grind⟩
  a u v := (if v then u.2 else u.1).1
  c v := v
  d c u := (if c then u.2 else u.1).2

-- Three-node lemma: the structure realizes every law on three binary nodes.
theorem three_saturated (p : Bool × Bool × Bool → K) (nn : ∀ x, 0 ≤ p x)
    (total : marg p false + marg p true = 1) :
    ∃ m : Three K, ∀ x, m.law x = p x := by
  refine ⟨build p nn total,?_⟩
  rintro ⟨a,c,d⟩
  have h0 := given_sum (p := p) false; have h1 := given_sum (p := p) true
  have k := marg_given nn a c d
  simp only [Three.law,build,Source.sum,weighted_cross]
  simp only [weighted,pairs] at h0 h1 ⊢
  cases a <;> cases c <;> cases d <;> simp <;> grind

-- Panel (e) of Figure 32 at binary alphabets: arrows a→b, b→c, b→d, c→d and
-- latents U1 {a,d}, U2 {a,c}, U3 {b,c}, U4 {b,d}. Each node is a function of
-- its parents and latents; a private error can be folded into a latent the
-- node reads, as in Paper.pack. The sum order (U2, U1, U3, U4) is immaterial.
structure PanelE (K : Type) [Field K] [LE K] where
  U1 : Type
  U2 : Type
  U3 : Type
  U4 : Type
  s1 : Source K U1
  s2 : Source K U2
  s3 : Source K U3
  s4 : Source K U4
  a : U1 → U2 → Bool
  b : Bool → U3 → U4 → Bool
  c : Bool → U2 → U3 → Bool
  d : Bool → Bool → U1 → U4 → Bool

def PanelE.out (m : PanelE K) (u1 : m.U1) (u2 : m.U2) (u3 : m.U3) (u4 : m.U4) :
    Bool × Bool × Bool × Bool :=
  let a := m.a u1 u2
  let b := m.b a u3 u4
  let c := m.c b u2 u3
  (a,b,c,m.d b c u1 u4)

def PanelE.law (m : PanelE K) (x : Bool × Bool × Bool × Bool) : K :=
  m.s2.sum fun u2 => m.s1.sum fun u1 => m.s3.sum fun u3 => m.s4.sum fun u4 =>
    if m.out u1 u2 u3 u4 = x then 1 else 0

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_const_mul {X : Type} (q : X → K) (xs : List X) (k : K) (f : X → K) :
    weighted q xs (fun x => k * f x) = k * weighted q xs f := by
  induction xs with
  | nil => simp only [weighted]; grind
  | cons x xs ih => simp only [weighted,ih]; grind

def unit : Source K Unit := ⟨[()],fun _ => 1,by intro; grind,by simp only [weighted]; grind⟩

-- Panel (e) built from a three-node model, with B computed from A.
def lift (m : Three K) (f : Bool → Bool) : PanelE K where
  U1 := m.U
  U2 := m.V
  U3 := Unit
  U4 := Unit
  s1 := m.su
  s2 := m.sv
  s3 := unit
  s4 := unit
  a u v := m.a u v
  b a _ _ := f a
  c _ v _ := m.c v
  d _ c u _ := m.d c u

theorem lift_law (m : Three K) (f : Bool → Bool) (a b c d : Bool) :
    (lift m f).law (a,b,c,d) = (if b = f a then 1 else 0) * m.law (a,c,d) := by
  simp only [PanelE.law,Three.law,Source.sum,lift,unit,weighted]
  rw [← weighted_const_mul]
  congr 1; funext v
  rw [← weighted_const_mul]
  congr 1; funext u
  simp only [PanelE.out]
  by_cases hb : b = f a
  · subst hb
    by_cases e : (m.a u v, m.c v, m.d (m.c v) u) = (a,c,d)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨e1,e2,e3⟩ := e
      subst e1 e2
      simp only [e3]
      grind
    · simp only [Prod.mk.injEq] at e
      grind
  · by_cases e : m.a u v = a
    · subst e
      simp only [hb]
      grind
    · grind

-- Corollary: panel (e) realizes every binary law in which B is a function of A.
theorem panelE_functional (p : Bool × Bool × Bool × Bool → K) (nn : ∀ x, 0 ≤ p x)
    (f : Bool → Bool) (hf : ∀ a b c d, b ≠ f a → p (a,b,c,d) = 0)
    (total : marg (fun y => p (y.1,f y.1,y.2.1,y.2.2)) false +
      marg (fun y => p (y.1,f y.1,y.2.1,y.2.2)) true = 1) :
    ∃ m : PanelE K, ∀ x, m.law x = p x := by
  obtain ⟨t,ht⟩ := three_saturated _ (fun y => nn _) total
  refine ⟨lift t f,?_⟩
  rintro ⟨a,b,c,d⟩
  rw [lift_law,ht]
  by_cases hb : b = f a
  · subst hb
    grind
  · rw [hf a b c d hb]
    simp only [hb]
    grind

end Figure32a.ThreeNode

namespace Figure32a.ProfileTest

-- A directed parent relation and the incidence of independent hidden sources.
-- Use acyclic visible parents for causal semantics.
structure Shape (N L : Type) where
  parent : N → N → Prop
  reads : N → L → Prop

variable {N L : Type} (G : Shape N L) {X : N → Type} {n : Nat}
abbrev Assignment (X : N → Type) := (i : N) → X i
abbrev Grid (H : L → Type) := (l : L) → H l
abbrev Input (H : L → Type) (X : N → Type) (i : N) :=
  ((l : {l // G.reads i l}) → H l.val) × ((j : {j // G.parent i j}) → X j.val)

def input {H : L → Type} (i : N) (t : Grid H) (x : Assignment X) : Input G H X i :=
  (fun l => t l.val, fun j => x j.val)

-- Exact image of a full product, with a local response at every node.
def Realizes (s : Fin n → Assignment X) : Prop :=
  ∃ (H : L → Type) (out : Grid H → Assignment X)
    (f : (i : N) → Input G H X i → X i),
    (∀ t i, f i (input G i t (out t)) = out t i) ∧
    (∀ t, ∃ e, out t = s e) ∧ (∀ e, ∃ t, out t = s e)

-- Only equality of labels within each visible column is used.
def Test (s : Fin n → Assignment X) : Prop :=
  ∃ r : (L → Fin n) → Fin n,
    (∀ e, s (r (fun _ => e)) = s e) ∧
    ∀ i t u, (∀ l, G.reads i l → t l = u l) →
      (∀ j, G.parent i j → s (r t) j = s (r u) j) →
      s (r t) i = s (r u) i

theorem toTest (s : Fin n → Assignment X) (h : Realizes G s) : Test G s := by
  obtain ⟨H,out,f,law,inside,cover⟩ := h
  let w := fun e => Classical.choose (cover e)
  let pick := fun t => Classical.choose (inside t)
  let sub := fun (t : L → Fin n) (l : L) => w (t l) l
  let r := fun t => pick (sub t)
  have hr (t) : s (r t) = out (sub t) := (Classical.choose_spec (inside (sub t))).symm
  refine ⟨r, fun e => (hr _).trans (Classical.choose_spec (cover e)), ?_⟩
  intro i t u hl hp
  rw [hr,hr]
  have eq : input G i (sub t) (out (sub t)) = input G i (sub u) (out (sub u)) := by
    apply Prod.ext
    · funext l
      change w (t l.val) l.val = w (u l.val) l.val
      rw [hl _ l.property]
    · funext j
      have e := hp _ j.property
      rw [hr,hr] at e
      exact e
  exact (law _ i).symm.trans ((congrArg (f i) eq).trans (law _ i))

-- Extend a response on reached inputs by any default elsewhere.
private theorem factor {P Q R : Type} (x : P → Q) (y : P → R) (d : R)
    (h : ∀ t u, x t = x u → y t = y u) :
    ∃ f : Q → R, ∀ t, f (x t) = y t := by
  classical
  refine ⟨fun q => if e : ∃ t, x t = q then y (Classical.choose e) else d, ?_⟩
  intro t
  have e : ∃ u, x u = x t := ⟨t,rfl⟩
  simp only [dif_pos e]
  exact h _ _ (Classical.choose_spec e)

theorem ofTest (s : Fin n → Assignment X) (e : Fin n) (h : Test G s) : Realizes G s := by
  obtain ⟨r,diag,locality⟩ := h
  let H : L → Type := fun _ => Fin n
  let out := fun t : Grid H => s (r t)
  have node (i : N) : ∃ f : Input G H X i → X i,
      ∀ t, f (input G i t (out t)) = out t i := by
    apply factor (fun t => input G i t (out t)) (fun t => out t i) (s e i)
    intro t u eq
    apply locality
    · intro l hl
      exact congrFun (congrArg Prod.fst eq) ⟨l,hl⟩
    · intro j hj
      exact congrFun (congrArg Prod.snd eq) ⟨j,hj⟩
  exact ⟨H,out,fun i => Classical.choose (node i),
    fun t i => Classical.choose_spec (node i) t,
    fun t => ⟨r t,rfl⟩,fun a => ⟨fun _ => a,diag a⟩⟩

theorem realizes_iff (s : Fin n → Assignment X) (e : Fin n) :
    Realizes G s ↔ Test G s := ⟨toTest G s,ofTest G s e⟩

end Figure32a.ProfileTest

namespace Figure32a.ProfileTest

variable {N L M : Type} {X Y : N → Type} {n : Nat}

def SameColumns (s : Fin n → Assignment X) (z : Fin n → Assignment Y) : Prop :=
  ∀ i a b, s a i = s b i ↔ z a i = z b i

theorem relabel (G : Shape N L) {s : Fin n → Assignment X} {z : Fin n → Assignment Y}
    (h : SameColumns s z) (hs : Test G s) : Test G z := by
  obtain ⟨r,diag,rule⟩ := hs
  refine ⟨r,?_,?_⟩
  · intro a
    funext i
    exact (h i _ _).mp (congrFun (diag a) i)
  · intro i t u hl hp
    exact (h i _ _).mp (rule i t u hl (fun j hj => (h j _ _).mpr (hp j hj)))

abbrev Labels (N : Type) (n : Nat) := Fin n → N → Fin n

theorem compress (s : Fin n → Assignment X) :
    ∃ z : Labels N n, SameColumns s (Y := fun _ => Fin n) z := by
  have ex (i : N) (x : X i) (h : ∃ a, s a i = x) : ∃ a, s a i = x := h
  let z := fun (a : Fin n) (i : N) => Classical.choose (ex i (s a i) ⟨a,rfl⟩)
  have hz (a i) : s (z a i) i = s a i := Classical.choose_spec (ex i (s a i) ⟨a,rfl⟩)
  refine ⟨z,?_⟩
  intro i a b
  constructor
  · intro eq
    have key : (⟨s a i,⟨a,rfl⟩⟩ : {x : X i // ∃ k, s k i = x}) = ⟨s b i,⟨b,rfl⟩⟩ :=
      Subtype.ext eq
    exact congrArg (fun x => Classical.choose (ex i x.val x.property)) key
  · intro eq
    exact (hz a i).symm.trans ((congrArg (fun k => s k i) eq).trans (hz b i))

variable (G : Shape N L) (H : Shape N M)

-- Compare exact nonempty finite supports for every choice of visible types.
def ProfileIncl : Prop :=
  ∀ (X : N → Type) (n : Nat), Fin n → ∀ s : Fin n → Assignment X,
    Realizes G s → Realizes H s

-- For finite N,L,M each fixed n has only finitely many tables and tests.
def TableIncl : Prop :=
  ∀ (n : Nat), Fin n → ∀ z : Labels N n,
    Test G (X := fun _ => Fin n) z → Test H (X := fun _ => Fin n) z

theorem profile_iff : ProfileIncl G H ↔ TableIncl G H := by
  constructor
  · intro incl n e z hz
    exact toTest H _ (incl _ n e _ (ofTest G _ e hz))
  · intro incl X n e s hs
    obtain ⟨z,h⟩ := compress s
    have hz := incl n e z (relabel G h (toTest G s hs))
    exact ofTest H s e (relabel H (X := fun _ => Fin n) (s := z)
      (fun i a b => (h i a b).symm) hz)

end Figure32a.ProfileTest

namespace Figure32a.ProfileTest

variable {N L M P : Type} {G : Shape N L} {H : Shape N M} {J : Shape N P}

theorem chain (gh : ProfileIncl G H) (hj : ProfileIncl H J) : ProfileIncl G J :=
  fun X n e s h => hj X n e s (gh X n e s h)

-- Several old sources may use the same new coordinate. The diagonal survives.
theorem embed (f : L → M)
    (hp : ∀ i j, G.parent i j → H.parent i j)
    (hl : ∀ i l, G.reads i l → H.reads i (f l)) : ProfileIncl G H := by
  apply (profile_iff G H).mpr
  intro n _ z h
  obtain ⟨r,diag,rule⟩ := h
  refine ⟨fun t => r (fun l => t (f l)),diag,?_⟩
  intro i t u same parents
  exact rule i _ _ (fun l h => same _ (hl i l h)) (fun j h => parents _ (hp i j h))

def common (N : Type) : Shape N Unit := ⟨fun _ _ => False, fun _ _ => True⟩

theorem top (G : Shape N L) : ProfileIncl G (common N) := by
  apply (profile_iff _ _).mpr
  intro n _ z _
  refine ⟨fun t => t (),fun _ => rfl,?_⟩
  intro i t u same _
  exact congrArg (fun k => z k i) (same () trivial)

inductive Node where
  | a | b | c | d
open Node

def arrows (i j : Node) : Prop :=
  match i with
  | a => False
  | b => j = a
  | c => j = b
  | d => j = b ∨ j = c

-- Sources in order AD, AC, BC, BD, CD. The last panel combines BC, BD, CD.
def E : Shape Node (Fin 4) := ⟨arrows, fun i l => match i with
  | a => l = 0 ∨ l = 1
  | b => l = 2 ∨ l = 3
  | c => l = 1 ∨ l = 2
  | d => l = 0 ∨ l = 3⟩

def F : Shape Node (Fin 5) := ⟨arrows, fun i l => match i with
  | a => l = 0 ∨ l = 1
  | b => l = 2 ∨ l = 3
  | c => l = 1 ∨ l = 2 ∨ l = 4
  | d => l = 0 ∨ l = 3 ∨ l = 4⟩

def G32 : Shape Node (Fin 3) := ⟨arrows, fun i l => match i with
  | a => l = 0 ∨ l = 1
  | b => l = 2
  | c => l = 1 ∨ l = 2
  | d => l = 0 ∨ l = 2⟩

theorem e_to_f : ProfileIncl E F := by
  apply embed (fun l : Fin 4 => l.castSucc) (fun _ _ h => h)
  intro i
  cases i <;> unfold E F <;> decide +kernel

theorem f_to_g : ProfileIncl F G32 := by
  apply embed (G := F) (H := G32) (fun l : Fin 5 => if l = 0 then 0 else if l = 1 then 1 else 2)
    (fun _ _ h => h)
  intro i
  cases i <;> unfold F G32 <;> decide +kernel

theorem all_targets (h : ProfileIncl (common Node) E) (src : Shape Node L) :
    ProfileIncl src E ∧ ProfileIncl src F ∧ ProfileIncl src G32 := by
  have e := chain (top src) h
  have f := chain e e_to_f
  exact ⟨e,f,chain f f_to_g⟩

theorem missing_in_g {n : Nat} (z : Labels Node n)
    (h : ¬ Test G32 (X := fun _ => Fin n) z) (e : Fin n) :
    ¬ Test F (X := fun _ => Fin n) z ∧ ¬ Test E (X := fun _ => Fin n) z := by
  have hf := mt ((profile_iff _ _).mp f_to_g n e z) h
  exact ⟨hf,mt ((profile_iff _ _).mp e_to_f n e z) hf⟩

end Figure32a.ProfileTest

namespace Figure32a.ProfileTest
open Node Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

-- Each observed A has exactly one available B in the designated set.
structure Defaults (T : X b → Prop) : Prop where
  cover : ∀ i, ∃ j, s j a = s i a ∧ T (s j b)
  unique : ∀ i j, s i a = s j a → T (s i b) → T (s j b) → s i b = s j b

variable (T : X b → Prop)

theorem fallback (h : Defaults s T) :
    ∃ (group : Fin n → X b) (col : X b → Fin n → X c) (pick : Fin n → X c → Fin n),
      (∀ i, s (pick i (col (group i) i)) a = s i a) ∧
      (∀ i, T (s i b) → pick i (col (group i) i) = i) ∧
      ∀ i j, let k := pick i (col (group i) j)
             T (s k b) ∧ s k b = group i ∧ s k c = col (group i) j := by
  let base := fun i => if T (s i b) then i else choose (h.cover i)
  have good (i) : s (base i) a = s i a ∧ T (s (base i) b) := by
    unfold base
    split
    · exact ⟨rfl,by assumption⟩
    · exact choose_spec (h.cover i)
  let group := fun i => s (base i) b
  let col := fun y j => if group j = y then s (base j) c else
    if e : ∃ k, s k b = y then s (choose e) c else s j c
  let pick := fun i (x : X c) => if s (base i) c = x then base i else
    if e : ∃ k, s k b = group i ∧ s k c = x then choose e else base i
  refine ⟨group,col,pick,?_,?_,?_⟩
  · intro i
    simp only [col,pick,if_pos rfl]
    exact (good i).1
  · intro i hi
    simp [col,pick,base,hi]
  · intro i j
    have ex : ∃ k, s k b = group i ∧ s k c = col (group i) j := by
      have avail : ∃ k, s k b = group i := ⟨base i,rfl⟩
      simp only [col,dif_pos avail]
      split
      · exact ⟨base j,by assumption,rfl⟩
      · exact ⟨choose avail,choose_spec avail,rfl⟩
    have both : let k := pick i (col (group i) j)
                s k b = group i ∧ s k c = col (group i) j := by
      simp only [pick,dif_pos ex]
      split
      · exact ⟨rfl,by assumption⟩
      · exact choose_spec ex
    exact ⟨both.1.symm ▸ (show T (group i) from (good i).2),both⟩

theorem defaults_test (h : Defaults s T) : Test E s := by
  obtain ⟨group,col,pick,ha,hi,hp⟩ := fallback s T h
  let base := fun t : Fin 4 → Fin n => pick (t 0) (col (group (t 0)) (t 1))
  let fire := fun t : Fin 4 → Fin n =>
    t 2 = t 3 ∧ ¬ T (s (t 2) b) ∧ s (base t) a = s (t 2) a
  let r := fun t => if fire t then t 2 else base t
  have ra (t) : s (r t) a = s (base t) a := by
    unfold r
    split
    · next ht => exact ht.2.2.symm
    · rfl
  have off (t) (ht : ¬fire t) : T (s (r t) b) ∧ s (r t) c = col (s (r t) b) (t 1) := by
    rw [show r t = base t from if_neg ht]
    have q := hp (t 0) (t 1)
    exact ⟨q.1,q.2.2.trans (congrArg (fun y => col y (t 1)) q.2.1.symm)⟩
  have on (t) (ht : fire t) : ¬ T (s (r t) b) := by
    rw [show r t = t 2 from if_pos ht]
    exact ht.2.1
  have sync (t u) (eq : s (r t) b = s (r u) b) : fire t ↔ fire u := by
    constructor
    · intro ht
      apply Classical.byContradiction
      intro hu
      exact on t ht (eq.symm ▸ (off u hu).1)
    · intro hu
      apply Classical.byContradiction
      intro ht
      exact on u hu (eq ▸ (off t ht).1)
  refine ⟨r,?_,?_⟩
  · intro i
    by_cases e : T (s i b)
    · simp [r,fire,base,e,hi i e]
    · simp [r,fire,base,e,ha i]
  · intro i t u lat par
    cases i with
    | a =>
      rw [ra,ra]
      simp only [base,lat 0 (Or.inl rfl),lat 1 (Or.inr rfl)]
    | b =>
      have e := par a rfl
      rw [ra,ra] at e
      have ef : fire t ↔ fire u := by
        simp only [fire,e,lat 2 (Or.inl rfl),lat 3 (Or.inr rfl)]
      by_cases ht : fire t
      · rw [show r t = t 2 from if_pos ht,show r u = u 2 from if_pos (ef.mp ht),lat 2 (Or.inl rfl)]
      · exact h.unique _ _ (par a rfl) (off t ht).1 (off u (mt ef.mpr ht)).1
    | c =>
      have ef := sync t u (par b rfl)
      by_cases ht : fire t
      · rw [show r t = t 2 from if_pos ht,show r u = u 2 from if_pos (ef.mp ht),lat 2 (Or.inr rfl)]
      · rw [(off t ht).2,(off u (mt ef.mpr ht)).2,par b rfl,lat 1 (Or.inl rfl)]
    | d =>
      have ef := sync t u (par b (Or.inl rfl))
      by_cases ht : fire t
      · have hu := ef.mp ht
        rw [show r t = t 2 from if_pos ht,show r u = u 2 from if_pos hu,
          ht.1,hu.1,lat 3 (Or.inr rfl)]
      · have hu := mt ef.mpr ht
        have q := par c (Or.inr rfl)
        rw [show r t = base t from if_neg ht,show r u = base u from if_neg hu] at q
        have ec := (hp (t 0) (t 1)).2.2.symm.trans (q.trans (hp (u 0) (u 1)).2.2)
        rw [lat 0 (Or.inl rfl)] at ec
        rw [show r t = base t from if_neg ht,show r u = base u from if_neg hu]
        simp only [base,ec,lat 0 (Or.inl rfl)]

end Figure32a.ProfileTest

namespace Figure32a.ProfileTest
open Node
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

theorem defaults_realize (e : Fin n) (T : X b → Prop) (h : Defaults s T) :
    Realizes E s := ofTest E s e (defaults_test s T h)

theorem commonB_realize (e : Fin n) (y : X b)
    (h : ∀ i, ∃ j, s j a = s i a ∧ s j b = y) : Realizes E s :=
  defaults_realize s e (· = y) ⟨h,fun _ _ _ h1 h2 => h1.trans h2.symm⟩

theorem functionalB_realize (e : Fin n)
    (h : ∀ i j, s i a = s j a → s i b = s j b) : Realizes E s :=
  defaults_realize s e (fun _ => True)
    ⟨fun i => ⟨i,rfl,trivial⟩,fun i j ha _ _ => h i j ha⟩

end Figure32a.ProfileTest

namespace Figure32a.ProfileTest
open Node Classical
variable {n : Nat} (s : Labels Node n)

def abc (i : Fin n) := (s i a,s i b,s i c)

def copyA : Labels Node n := fun i j => match j with
  | d => s i a
  | _ => s i j

-- Select a requested event if its first three entries match, else any match.
theorem restoreD (h : Test E (X := fun _ => Fin n) (copyA s)) :
    Test E (X := fun _ => Fin n) s := by
  obtain ⟨r,diag,rule⟩ := h
  let pick := fun i x => if abc s i = x then i else
    if e : ∃ j, abc s j = x then choose e else i
  let q := fun t : Fin 4 → Fin n => pick (t 0) (abc s (r t))
  have first (t) : abc s (q t) = abc s (r t) := by
    have ex : ∃ j, abc s j = abc s (r t) := ⟨_,rfl⟩
    simp only [q,pick,dif_pos ex]
    split
    · assumption
    · exact choose_spec ex
  have ea t : s (q t) a = s (r t) a := congrArg Prod.fst (first t)
  have eb t : s (q t) b = s (r t) b := congrArg (fun x => x.2.1) (first t)
  have ec t : s (q t) c = s (r t) c := congrArg (fun x => x.2.2) (first t)
  refine ⟨q,?_,?_⟩
  · intro i
    have eq : abc s (r (fun _ => i)) = abc s i :=
      Prod.ext (congrFun (diag i) a) (Prod.ext (congrFun (diag i) b) (congrFun (diag i) c))
    simp [q,pick,eq]
  · intro j t u lat par
    cases j with
    | a =>
      rw [ea,ea]
      exact rule a t u lat (fun _ e => False.elim e)
    | b =>
      rw [eb,eb]
      apply rule b t u lat
      intro k hk
      change k = a at hk
      subst k
      exact (ea t).symm.trans ((par a rfl).trans (ea u))
    | c =>
      rw [ec,ec]
      apply rule c t u lat
      intro k hk
      change k = b at hk
      subst k
      exact (eb t).symm.trans ((par b rfl).trans (eb u))
    | d =>
      have hb := (eb t).symm.trans ((par b (Or.inl rfl)).trans (eb u))
      have hc := (ec t).symm.trans ((par c (Or.inr rfl)).trans (ec u))
      have ha : s (r t) a = s (r u) a := by
        apply rule d t u lat
        intro k hk
        rcases hk with rfl|rfl
        · exact hb
        · exact hc
      have eq : abc s (r t) = abc s (r u) := Prod.ext ha (Prod.ext hb hc)
      simp only [q,lat 0 (Or.inl rfl),eq]

theorem universal_iff_copy :
    ProfileIncl (common Node) E ↔
    ∀ (n : Nat), Fin n → ∀ z : Labels Node n,
      Test E (X := fun _ => Fin n) (copyA z) := by
  rw [profile_iff]
  constructor
  · intro incl m e z
    apply incl m e
    exact ⟨fun t => t (),fun _ => rfl,fun i t u same _ =>
      congrArg (fun k => copyA z k i) (same () trivial)⟩
  · intro all m e z _
    exact restoreD z (all m e z)

end Figure32a.ProfileTest

namespace Figure32a.Mixed
open ProfileTest Node Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X) (p q : X b)

def has (i : Fin n) (y : X b) := ∃ j, s j a = s i a ∧ s j b = y
def fits (i : Fin n) (y : X b) (x : X c) := ∃ j, s j a = s i a ∧ s j b = y ∧ s j c = x
def forced (i : Fin n) (y : X b) := ∀ j, s j a = s i a → s j b = y
def anchor (y : X b) (x : X c) := ∃ j, forced s j y ∧ s j b = y ∧ s j c = x

structure Side : Prop where
  diff : p ≠ q
  binary : ∀ i, s i b = p ∨ s i b = q
  start : ∃ i, s i b = p
  anchors : ∀ i, s i b = p → anchor s p (s i c)

-- D first tries the requested row, then another event of the same A,
-- then a forced label. Only the row and visible B,C are available.
noncomputable def readRow (i : Fin n) (y : X b) (x : X c) : Fin n :=
  if s i b = y ∧ s i c = x then i else
  if e : fits s i y x then choose e else
  if e : anchor s y x then choose e else i

theorem read_fit {i y x} (h : fits s i y x) :
    let r := readRow s i y x
    s r a = s i a ∧ s r b = y ∧ s r c = x := by
  simp only [readRow,dif_pos h]
  split
  · exact ⟨rfl,by assumption⟩
  · exact choose_spec h

theorem read_anchor {i y x} (h : ¬ fits s i y x) (e : anchor s y x) :
    let r := readRow s i y x
    forced s r y ∧ s r b = y ∧ s r c = x := by
  have m : ¬ (s i b = y ∧ s i c = x) := fun z => h ⟨i,rfl,z⟩
  simp only [readRow,if_neg m,dif_neg h,dif_pos e]
  exact choose_spec e

noncomputable def send (v : X a) (w : Fin n) : X b :=
  if ¬ (∃ j, s j a = v ∧ s j b = p) ∨ (s w a = v ∧ s w b = q) then q else p

variable (h : Side s p q)

noncomputable def left (j : Fin n) : Fin n :=
  if s j b = p then j else
  if e : has s j p then choose e else choose h.start

theorem left_spec (j : Fin n) : s (left s p q h j) b = p ∧
    (has s j p → fits s j p (s (left s p q h j) c)) := by
  unfold left
  split
  · next e => exact ⟨e,fun _ => ⟨j,rfl,e,rfl⟩⟩
  · split
    · next e => exact ⟨(choose_spec e).2,fun _ =>
        ⟨_,(choose_spec e).1,(choose_spec e).2,rfl⟩⟩
    · next e => exact ⟨choose_spec h.start,fun r => False.elim (e r)⟩

noncomputable def emit (j w : Fin n) (y : X b) : X c :=
  if y = p then s (left s p q h j) c else if has s j p then s w c else s j c

-- A chooses its label before W arrives. For each i,j the same label must
-- work for every request w. On the diagonal it must be the requested A.
def Works (i j : Fin n) (v : X a) : Prop :=
  (i = j → v = s i a) ∧ ∀ w,
    let y := send s p q v w
    let x := emit s p q h j w y
    let r := readRow s i y x
    s r a = v ∧ s r b = y ∧ s r c = x

theorem use_anchor {i j y x} (miss : ¬ fits s i y x) (e : anchor s y x)
    (off : i ≠ j) (fixed : ∀ w, emit s p q h j w y = x) :
    ∃ v, Works s p q h i j v := by
  obtain ⟨force,hb,hc⟩ := read_anchor s miss e
  let k := readRow s i y x
  refine ⟨s k a,fun z => False.elim (off z),?_⟩
  intro w
  have sent : send s p q (s k a) w = y := by
    unfold send
    split
    · next t =>
      rcases t with t|⟨ha,hw⟩
      · rcases h.binary k with l|l
        · exact False.elim (t ⟨k,rfl,l⟩)
        · exact l.symm.trans hb
      · exact hw.symm.trans (force w ha)
    · next t =>
      have ex : ∃ l, s l a = s k a ∧ s l b = p := by
        apply Classical.byContradiction
        exact fun z => t (Or.inl z)
      obtain ⟨l,ha,hl⟩ := ex
      exact hl.symm.trans (force l ha)
  simp only [sent,fixed]
  exact ⟨rfl,hb,hc⟩

theorem row (i j : Fin n) : ∃ v, Works s p q h i j v := by
  have l := left_spec s p q h j
  have right (k : Fin n) (no : ¬ has s k p) : forced s k q := by
    intro z ha
    exact (h.binary z).resolve_left (fun e => no ⟨z,ha,e⟩)
  by_cases lp : has s i p
  · by_cases fit : fits s i p (s (left s p q h j) c)
    · by_cases conflict : ¬ has s j p ∧ has s i q ∧ ¬ fits s i q (s j c)
      · obtain ⟨nj,_,miss⟩ := conflict
        have f := right j nj
        apply use_anchor s p q h miss ⟨j,f,f j rfl,rfl⟩
        · exact fun e => nj (e ▸ lp)
        · intro w
          simp [emit,h.diff.symm,nj]
      · refine ⟨s i a,fun _ => rfl,?_⟩
        intro w
        apply read_fit
        change ∃ z, s z a = s i a ∧ s z b = p at lp
        by_cases req : s w a = s i a ∧ s w b = q
        · have eq : send s p q (s i a) w = q := if_pos (Or.inr req)
          simp only [eq,emit,if_neg h.diff.symm]
          split
          · exact ⟨w,req.1,req.2,rfl⟩
          · next nj =>
            apply Classical.byContradiction
            exact fun miss => conflict ⟨nj,⟨w,req⟩,miss⟩
        · simp only [send,if_neg (show ¬ (¬ (∃ z, s z a = s i a ∧ s z b = p) ∨
            (s w a = s i a ∧ s w b = q)) from fun z => (z.resolve_right req) lp),
            emit]
          exact fit
    · apply use_anchor s p q h fit (h.anchors _ l.1)
      · intro e
        subst j
        exact fit (l.2 lp)
      · intro w
        simp [emit]
  · by_cases e : i = j
    · subst j
      refine ⟨s i a,fun _ => rfl,?_⟩
      intro w
      apply read_fit
      have eq : send s p q (s i a) w = q := if_pos (Or.inl lp)
      simp only [eq,emit,if_neg h.diff.symm,if_neg lp]
      exact ⟨i,rfl,right i lp i rfl,rfl⟩
    · have miss : ¬ fits s i p (s (left s p q h j) c) := by
        rintro ⟨z,ha,hb,_⟩
        exact lp ⟨z,ha,hb⟩
      apply use_anchor s p q h miss (h.anchors _ l.1) e
      intro w
      simp [emit]

theorem side_test (ok : Side s p q) : Test E s := by
  let A := fun i j => choose (row s p q ok i j)
  let B := fun i j w => send s p q (A i j) w
  let C := fun i j w => emit s p q ok j w (B i j w)
  let r := fun t : Fin 4 → Fin n => readRow s (t 0) (B (t 0) (t 1) (t 2)) (C (t 0) (t 1) (t 2))
  have spec (t : Fin 4 → Fin n) :
      s (r t) a = A (t 0) (t 1) ∧ s (r t) b = B (t 0) (t 1) (t 2) ∧
      s (r t) c = C (t 0) (t 1) (t 2) :=
    (choose_spec (row s p q ok (t 0) (t 1))).2 (t 2)
  refine ⟨r,?_,?_⟩
  · intro i
    have ai : A i i = s i a := (choose_spec (row s p q ok i i)).1 rfl
    have bi : B i i i = s i b := by
      unfold B
      rw [ai]
      rcases ok.binary i with e|e
      · have ex : ∃ j, s j a = s i a ∧ s j b = p := ⟨i,rfl,e⟩
        simp [send,e,ok.diff,ex]
      · exact (show send s p q (s i a) i = q from if_pos (Or.inr ⟨rfl,e⟩)).trans e.symm
    have ci : C i i i = s i c := by
      unfold C
      rw [bi]
      unfold emit
      split
      · next e => simp [left,e]
      · split <;> rfl
    change s (readRow s i (B i i i) (C i i i)) = s i
    rw [bi,ci]
    simp [readRow]
  · intro j t u lat par
    have hb (v) : s (r v) b = send s p q (s (r v) a) (v 2) := by
      rw [(spec v).1]
      exact (spec v).2.1
    have hc (v) : s (r v) c = emit s p q ok (v 1) (v 2) (s (r v) b) := by
      rw [(spec v).2.1]
      exact (spec v).2.2
    cases j with
    | a => rw [(spec t).1,(spec u).1,lat 0 (Or.inl rfl),lat 1 (Or.inr rfl)]
    | b => rw [hb t,hb u,par a rfl,lat 2 (Or.inl rfl)]
    | c => rw [hc t,hc u,par b rfl,lat 1 (Or.inl rfl),lat 2 (Or.inr rfl)]
    | d =>
      have eq (v) : r v = readRow s (v 0) (s (r v) b) (s (r v) c) := by
        rw [(spec v).2.1,(spec v).2.2]
      have er : r t = r u := by
        refine (eq t).trans (Eq.trans ?_ (eq u).symm)
        rw [lat 0 (Or.inl rfl),par b (Or.inl rfl),par c (Or.inr rfl)]
      rw [er]

theorem side_realizes (e : Fin n) (ok : Side s p q) : Realizes E s :=
  ofTest E s e (side_test s p q ok)

end Figure32a.Mixed

namespace Figure32a.Mixed
open ProfileTest Node Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X) (m : X a)

-- A row has priority at its own BC. Otherwise prefer a forced witness.
noncomputable def decode (i : Fin n) (y : X b) (x : X c) : Fin n :=
  if s i b = y ∧ s i c = x then i else
  if h : anchor s y x then choose h else
  if e : ∃ k, s k b = y ∧ s k c = x then choose e else i

theorem decoded (i j : Fin n) :
    let r := decode s i (s j b) (s j c)
    s r b = s j b ∧ s r c = s j c := by
  have e : ∃ k, s k b = s j b ∧ s k c = s j c := ⟨j,rfl,rfl⟩
  simp only [decode,dif_pos e]
  split
  · assumption
  · split
    · next h => exact (choose_spec h).2
    · exact choose_spec e

theorem forced_other {i j : Fin n} (diff : s i b ≠ s j b) (f : forced s j (s j b)) :
    forced s (decode s i (s j b) (s j c)) (s j b) := by
  have e : anchor s (s j b) (s j c) := ⟨j,f,rfl,rfl⟩
  simp only [decode,if_neg (fun h => diff h.1 : ¬ (s i b = s j b ∧ s i c = s j c)),dif_pos e]
  exact (choose_spec e).1

variable (p q : X b)

structure Single : Prop where
  diff : p ≠ q
  binary : ∀ i, s i b = p ∨ s i b = q
  locked : ∀ i, s i a ≠ m → forced s i (s i b)
  flexible : ∀ i, s i a = m → ¬ forced s i (s i b)
  fixP : ∃ i, forced s i p ∧ s i b = p
  fixQ : ∃ i, forced s i q ∧ s i b = q

def Free (y : X b) := ∃ i, s i b = y ∧ ¬ anchor s y (s i c)

variable (h : Single s m p q) (fp : Free s p) (fq : Free s q)

-- The column j specifies C for either choice of B. On the opposite side
-- use a free value if j is flexible and a forced value otherwise.
theorem other (ok : Single s m p q) (xp : Free s p) (xq : Free s q) (j : Fin n) :
    ∃ k, s k b ≠ s j b ∧
      (s j a = m → ¬ anchor s (s k b) (s k c)) ∧
      (s j a ≠ m → forced s k (s k b)) := by
  have go (y : X b) (ne : y ≠ s j b) (free : Free s y)
      (fix : ∃ i, forced s i y ∧ s i b = y) :
      ∃ k, s k b ≠ s j b ∧ (s j a = m → ¬ anchor s (s k b) (s k c)) ∧
        (s j a ≠ m → forced s k (s k b)) := by
    by_cases e : s j a = m
    · obtain ⟨i,rfl,hi⟩ := free
      exact ⟨i,ne,fun _ => hi,fun z => False.elim (z e)⟩
    · obtain ⟨i,hi,rfl⟩ := fix
      exact ⟨i,ne,fun z => False.elim (e z),fun _ => hi⟩
  rcases ok.binary j with z|z
  · exact go q (z.symm ▸ ok.diff.symm) xq ok.fixQ
  · exact go p (z.symm ▸ ok.diff) xp ok.fixP

noncomputable def nextB (i w : Fin n) := if s i a = m then s w b else s i b

-- Select the A label from the decoded event on the column's own side.
-- If a forced column meets a flexible row at the same BC, use the other side.
theorem choice_row (ok : Single s m p q) (j k i : Fin n)
    (ne : s k b ≠ s j b) (free : s j a = m → ¬ anchor s (s k b) (s k c))
    (fixed : s j a ≠ m → forced s k (s k b)) :
    ∃ l, (i = j → l = i) ∧ ∀ w,
      let y := nextB s m l w
      let x := if y = s j b then s j c else s k c
      let r := decode s i y x
      s r a = s l a ∧ s r b = y ∧ s r c = x := by
  let r := decode s i (s j b) (s j c)
  let t := decode s i (s k b) (s k c)
  have dr := decoded s i j
  have dt := decoded s i k
  have diag (e : i = j) : r = i := by subst j; simp [r,decode]
  by_cases rm : s r a = m
  · by_cases jm : s j a = m
    · have tm : s t a = m := by
        apply Classical.byContradiction
        intro z
        have f := ok.locked t z
        have eq : s t b = s k b := dt.1
        rw [eq] at f
        exact free jm ⟨t,f,dt⟩
      refine ⟨r,diag,?_⟩
      intro w
      have alt : s w b = s j b ∨ s w b = s k b := by
        have := ok.binary w
        have := ok.binary j
        have := ok.binary k
        grind
      simp only [nextB,if_pos rm]
      rcases alt with e|e
      · rw [e,if_pos rfl]
        exact ⟨rfl,dr⟩
      · rw [e,if_neg ne]
        exact ⟨tm.trans rm.symm,dt⟩
    · have jf := ok.locked j jm
      have eq : s i b = s j b := by
        apply Classical.byContradiction
        intro z
        have f : forced s r (s j b) := forced_other s z jf
        have er : s r b = s j b := dr.1
        rw [← er] at f
        exact ok.flexible r rm f
      have ik : s i b ≠ s k b := fun z => ne (z.symm.trans eq)
      have tf : forced s t (s k b) := forced_other s ik (fixed jm)
      have tb : s t b = s k b := dt.1
      have tm : s t a ≠ m := by
        rw [← tb] at tf
        exact fun z => ok.flexible t z tf
      refine ⟨t,?_,?_⟩
      · intro e
        exact False.elim (jm (by rw [← e,← diag e]; exact rm))
      · intro w
        simp only [nextB,if_neg tm,tb,if_neg ne]
        exact ⟨rfl,dt⟩
  · refine ⟨r,diag,?_⟩
    intro w
    have rb : s r b = s j b := dr.1
    simp only [nextB,if_neg rm,rb]
    exact ⟨rfl,dr⟩

theorem free_test (ok : Single s m p q) (xp : Free s p) (xq : Free s q) : Test E s := by
  let k := fun j => choose (other s m p q ok xp xq j)
  have plan (i j : Fin n) := choice_row s m p q ok j (k j) i
    (choose_spec (other s m p q ok xp xq j)).1
    (choose_spec (other s m p q ok xp xq j)).2.1
    (choose_spec (other s m p q ok xp xq j)).2.2
  let label := fun i j => choose (plan i j)
  let B := fun t : Fin 4 → Fin n => nextB s m (label (t 0) (t 1)) (t 2)
  let C := fun t : Fin 4 → Fin n => if B t = s (t 1) b then s (t 1) c else s (k (t 1)) c
  let r := fun t : Fin 4 → Fin n => decode s (t 0) (B t) (C t)
  have spec (t) : s (r t) a = s (label (t 0) (t 1)) a ∧ s (r t) b = B t ∧ s (r t) c = C t :=
    (choose_spec (plan (t 0) (t 1))).2 (t 2)
  refine ⟨r,?_,?_⟩
  · intro i
    have di : label i i = i := (choose_spec (plan i i)).1 rfl
    have bi : B (fun _ => i) = s i b := by simp [B,di,nextB]
    have ci : C (fun _ => i) = s i c := by simp [C,bi]
    simp [r,bi,ci,decode]
  · intro j t u lat par
    cases j with
    | a => rw [(spec t).1,(spec u).1,lat 0 (Or.inl rfl),lat 1 (Or.inr rfl)]
    | b =>
      have send_eq (v) : s (r v) b = nextB s m (r v) (v 2) := by
        by_cases e : s (r v) a = m
        · have z := (spec v).1.symm.trans e
          rw [nextB,if_pos e,(spec v).2.1]
          exact if_pos z
        · exact (if_neg e).symm
      have ha := par a rfl
      by_cases e : s (r t) a = m
      · have f := ha.symm.trans e
        exact (show s (r t) b = s (t 2) b from (send_eq t).trans (if_pos e)).trans
          ((congrArg (fun i => s i b) (lat 2 (Or.inl rfl))).trans
            ((send_eq u).trans (if_pos f)).symm)
      · exact (ok.locked _ e _ ha.symm).symm
    | c =>
      have eq := (spec t).2.1.symm.trans ((par b rfl).trans (spec u).2.1)
      rw [(spec t).2.2,(spec u).2.2]
      simp only [C,eq,lat 1 (Or.inl rfl)]
    | d =>
      have hb := (spec t).2.1.symm.trans ((par b (Or.inl rfl)).trans (spec u).2.1)
      have hc := (spec t).2.2.symm.trans ((par c (Or.inr rfl)).trans (spec u).2.2)
      simp only [r,hb,hc,lat 0 (Or.inl rfl)]

theorem single_realizes (e : Fin n) (ok : Single s m p q) : Realizes E s := by
  by_cases xp : Free s p
  · by_cases xq : Free s q
    · exact ofTest E s e (free_test s m p q ok xp xq)
    · obtain ⟨i,_,hi⟩ := ok.fixQ
      exact side_realizes s q p e ⟨ok.diff.symm,fun j => (ok.binary j).symm,⟨i,hi⟩,
        fun j hj => Classical.byContradiction (fun z => xq ⟨j,hj,z⟩)⟩
  · obtain ⟨i,_,hi⟩ := ok.fixP
    exact side_realizes s p q e ⟨ok.diff,ok.binary,⟨i,hi⟩,
      fun j hj => Classical.byContradiction (fun z => xp ⟨j,hj,z⟩)⟩

-- Every A value in the support is one of at most three labels.
theorem three_by_two (e : Fin n) (diff : p ≠ q)
    (binary : ∀ i, s i b = p ∨ s i b = q)
    (small : ∃ x y z, ∀ i, s i a = x ∨ s i a = y ∨ s i a = z) :
    Realizes E s := by
  have go (l r : X b) (bin : ∀ i, s i b = l ∨ s i b = r)
      (no : ¬ ∃ i, forced s i l ∧ s i b = l) : Realizes E s := by
    apply commonB_realize s e r
    intro i
    apply Classical.byContradiction
    intro miss
    have f : forced s i l := fun j h => (bin j).resolve_right (fun b' => miss ⟨j,h,b'⟩)
    exact no ⟨i,f,f i rfl⟩
  by_cases hp : ∃ i, forced s i p ∧ s i b = p
  case neg => exact go p q binary hp
  by_cases hq : ∃ i, forced s i q ∧ s i b = q
  case neg => exact go q p (fun i => (binary i).symm) hq
  by_cases all : ∀ i, forced s i (s i b)
  · exact functionalB_realize s e (fun i j h => (all i j h.symm).symm)
  obtain ⟨k,hk⟩ := Classical.not_forall.mp all
  have transfer (i j) (same : s i a = s j a) (f : forced s i (s i b)) :
      forced s j (s j b) := by
    rw [f j same.symm]
    exact fun l hl => f l (hl.trans same.symm)
  apply single_realizes s (s k a) p q e
  refine ⟨diff,binary,?_,?_,hp,hq⟩
  · intro i hi
    obtain ⟨u,fu,bu⟩ := hp
    obtain ⟨v,fv,bv⟩ := hq
    have uv : s u a ≠ s v a := fun z => diff ((fu v z.symm).symm.trans bv)
    rw [← bu] at fu
    rw [← bv] at fv
    have uk : s u a ≠ s k a := fun z => hk (transfer u k z fu)
    have vk : s v a ≠ s k a := fun z => hk (transfer v k z fv)
    obtain ⟨x,y,z,h⟩ := small
    have iu : s u a = s i a ∨ s v a = s i a := by
      have := h u
      have := h v
      have := h k
      have := h i
      grind
    exact iu.elim (fun t => transfer u i t fu) (fun t => transfer v i t fv)
  · exact fun i h f => hk (transfer i k h f)

end Figure32a.Mixed

namespace Figure32a.Request
open ProfileTest Node Mixed Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X) (p q : X b)

-- At a p-cell we may use a flexible substitute if all its q outputs
-- are distinguishable from forced q outputs.
def safe (i : Fin n) : Prop :=
  ∀ j, s j a = s i a → s j b = q → ¬ anchor s q (s j c)

structure Cover : Prop where
  diff : p ≠ q
  binary : ∀ i, s i b = p ∨ s i b = q
  start : ∃ i, s i b = p ∧ forced s i p
  fill : ∀ i, s i b = p → ∃ k, s k b = p ∧ s k c = s i c ∧ safe s q k

variable (h : Cover s p q)
noncomputable def leftIndex (j : Fin n) :=
  if s j b = p then j else if e : has s j p then choose e else choose h.start

theorem left_ok (j : Fin n) :
    let l := leftIndex s p q h j
    s l b = p ∧ (has s j p → fits s j p (s l c)) ∧ (¬ has s j p → forced s l p) := by
  unfold leftIndex
  split
  · next e => exact ⟨e,fun _ => ⟨j,rfl,e,rfl⟩,fun z => False.elim (z ⟨j,rfl,e⟩)⟩
  · split
    · next e => exact ⟨(choose_spec e).2,fun _ =>
        ⟨_,(choose_spec e).1,(choose_spec e).2,rfl⟩,fun z => False.elim (z e)⟩
    · next e => exact ⟨(choose_spec h.start).1,fun r => False.elim (e r),
        fun _ => (choose_spec h.start).2⟩

noncomputable def route (v : X a) (w z : Fin n) : X b :=
  if ¬ (∃ j, s j a = v ∧ s j b = p) ∨ (w = z ∧ s w a = v ∧ s w b = q) then q else p

noncomputable def showC (j w : Fin n) (y : X b) : X c :=
  if y = p then s (leftIndex s p q h j) c else if has s j p then s w c else s j c

noncomputable def recover (i z : Fin n) (y : X b) (x : X c) : Fin n :=
  if y = q ∧ ¬ anchor s q x then z else
  if fits s i y x ∨ anchor s y x then readRow s i y x else
  if e : ∃ k, s k b = y ∧ s k c = x ∧ safe s q k then choose e else i

theorem atP (i j z : Fin n) (f : fits s i p (s (leftIndex s p q h j) c)) :
    let x := s (leftIndex s p q h j) c
    let r := recover s q i z p x
    s r a = s i a ∧ s r b = p ∧ s r c = x := by
  simp only [recover, h.diff, false_and, if_false, if_pos (Or.inl f)]
  exact read_fit s f

def Valid (i j : Fin n) (v : X a) : Prop :=
  (i = j → v = s i a) ∧ ∀ w z,
    let y := route s p q v w z
    let x := showC s p q h j w y
    let r := recover s q i z y x
    s r a = v ∧ s r b = y ∧ s r c = x

theorem substitute (i j : Fin n) (off : i ≠ j)
    (miss : ¬ fits s i p (s (leftIndex s p q h j) c)) :
    ∃ v, Valid s p q h i j v := by
  let l := leftIndex s p q h j
  let x := s l c
  have le := left_ok s p q h j
  have ex := h.fill l le.1
  let k := recover s q i i p x
  have fk : s k b = p ∧ s k c = x ∧ safe s q k := by
    by_cases an : anchor s p x
    · have e : k = readRow s i p x := by
        simp [k,recover,h.diff,an]
      rw [e]
      obtain ⟨f,hb,hc⟩ := read_anchor s miss an
      exact ⟨hb,hc,fun w a' b' => False.elim (h.diff ((f w a').symm.trans b'))⟩
    · have m : ¬ fits s i p x := miss
      have e : ∃ k, s k b = p ∧ s k c = x ∧ safe s q k := ex
      simp only [k,recover,h.diff,false_and,if_false,m,an,or_self,dif_pos e]
      exact choose_spec e
  refine ⟨s k a,fun e => False.elim (off e),?_⟩
  intro w z
  by_cases req : w = z ∧ s w a = s k a ∧ s w b = q
  · obtain ⟨rfl,ha,hb⟩ := req
    have clean := fk.2.2 w ha hb
    have col : has s j p := by
      apply Classical.byContradiction
      intro nj
      have an : anchor s p x := ⟨l,le.2.2 nj,le.1,rfl⟩
      have e : k = readRow s i p x := by simp [k,recover,h.diff,an]
      rw [e] at ha
      exact h.diff (((read_anchor s miss an).1 w ha).symm.trans hb)
    have eq : route s p q (s k a) w w = q := if_pos (Or.inr ⟨rfl,ha,hb⟩)
    simp only [eq,showC,if_neg h.diff.symm,if_pos col,recover,clean]
    exact ⟨ha,hb,rfl⟩
  · have avail : ∃ j, s j a = s k a ∧ s j b = p := ⟨k,rfl,fk.1⟩
    have eq : route s p q (s k a) w z = p := if_neg (fun u => (u.resolve_right req) avail)
    have same : recover s q i z p x = k := by simp [k,recover,h.diff]
    simp only [eq,showC,if_true]
    change s (recover s q i z p x) a = _ ∧ _
    rw [same]
    exact ⟨rfl,fk.1,fk.2.1⟩

theorem chooseA (i j : Fin n) : ∃ v, Valid s p q h i j v := by
  have l := left_ok s p q h j
  have right (k : Fin n) (no : ¬ has s k p) : forced s k q := by
    intro z ha
    exact (h.binary z).resolve_left (fun e => no ⟨z,ha,e⟩)
  by_cases lp : has s i p
  · by_cases fit : fits s i p (s (leftIndex s p q h j) c)
    · by_cases conflict : ¬ has s j p ∧ has s i q ∧ ¬ fits s i q (s j c)
      · obtain ⟨nj,_,miss⟩ := conflict
        have f := right j nj
        have an : anchor s q (s j c) := ⟨j,f,f j rfl,rfl⟩
        let k := readRow s i q (s j c)
        obtain ⟨force,hb,hc⟩ := read_anchor s miss an
        have no : ¬ has s k p := by
          rintro ⟨u,hu,pu⟩
          exact h.diff (pu.symm.trans (force u hu))
        refine ⟨s k a,fun e => False.elim (nj (e ▸ lp)),?_⟩
        intro w z
        have eq : route s p q (s k a) w z = q := if_pos (Or.inl no)
        simp [eq,showC,h.diff.symm,nj,recover,an]
        exact ⟨rfl,hb,hc⟩
      · refine ⟨s i a,fun _ => rfl,?_⟩
        intro w z
        by_cases req : w = z ∧ s w a = s i a ∧ s w b = q
        · obtain ⟨rfl,ha,hb⟩ := req
          have eq : route s p q (s i a) w w = q := if_pos (Or.inr ⟨rfl,ha,hb⟩)
          simp only [eq,showC,if_neg h.diff.symm]
          by_cases jp : has s j p
          · have fw : fits s i q (s w c) := ⟨w,ha,hb,rfl⟩
            by_cases an : anchor s q (s w c)
            · simp [jp,recover,an,fw]
              exact read_fit s fw
            · simp [jp,recover,an,ha,hb]
          · have an : anchor s q (s j c) := ⟨j,right j jp,right j jp j rfl,rfl⟩
            have fj : fits s i q (s j c) := Classical.byContradiction
              (fun miss => conflict ⟨jp,⟨w,ha,hb⟩,miss⟩)
            simp [jp,recover,an]
            exact read_fit s fj
        · have eq : route s p q (s i a) w z = p :=
            if_neg (fun u => (u.resolve_right req) lp)
          simp only [eq,showC,if_true]
          exact atP s p q h i j z fit
    · apply substitute s p q h i j _ fit
      intro e
      subst j
      exact fit (l.2.1 lp)
  · by_cases e : i = j
    · subst j
      refine ⟨s i a,fun _ => rfl,?_⟩
      intro w z
      have eq : route s p q (s i a) w z = q := if_pos (Or.inl lp)
      have an : anchor s q (s i c) := ⟨i,right i lp,right i lp i rfl,rfl⟩
      have fi : fits s i q (s i c) := ⟨i,rfl,right i lp i rfl,rfl⟩
      simp [eq,showC,h.diff.symm,lp,recover,an]
      exact read_fit s fi
    · apply substitute s p q h i j e
      rintro ⟨z,ha,hb,_⟩
      exact lp ⟨z,ha,hb⟩

theorem request_test (ok : Cover s p q) : Test E s := by
  let A := fun i j => choose (chooseA s p q ok i j)
  let B := fun t : Fin 4 → Fin n => route s p q (A (t 0) (t 1)) (t 2) (t 3)
  let C := fun t => showC s p q ok (t 1) (t 2) (B t)
  let r := fun t => recover s q (t 0) (t 3) (B t) (C t)
  have spec (t) :
      s (r t) a = A (t 0) (t 1) ∧ s (r t) b = B t ∧ s (r t) c = C t :=
    (choose_spec (chooseA s p q ok (t 0) (t 1))).2 (t 2) (t 3)
  refine ⟨r,?_,?_⟩
  · intro i
    have ai : A i i = s i a := (choose_spec (chooseA s p q ok i i)).1 rfl
    have bi : B (fun _ => i) = s i b := by
      change route s p q (A i i) i i = _
      rw [ai]
      rcases ok.binary i with e|e
      · have ex : ∃ j, s j a = s i a ∧ s j b = p := ⟨i,rfl,e⟩
        simp [route,e,ok.diff,ex]
      · exact (show route s p q (s i a) i i = q from if_pos (Or.inr ⟨rfl,rfl,e⟩)).trans e.symm
    have ci : C (fun _ => i) = s i c := by
      unfold C
      rw [bi]
      unfold showC
      split
      · next e => simp [leftIndex,e]
      · split <;> rfl
    have f : fits s i (s i b) (s i c) := ⟨i,rfl,rfl,rfl⟩
    simp [r,bi,ci,recover,f,readRow]
  · intro j t u lat par
    cases j with
    | a => rw [(spec t).1,(spec u).1,lat 0 (Or.inl rfl),lat 1 (Or.inr rfl)]
    | b =>
      have ha := (spec t).1.symm.trans ((par a rfl).trans (spec u).1)
      rw [(spec t).2.1,(spec u).2.1]
      simp only [B,ha,lat 2 (Or.inl rfl),lat 3 (Or.inr rfl)]
    | c =>
      have hb := (spec t).2.1.symm.trans ((par b rfl).trans (spec u).2.1)
      rw [(spec t).2.2,(spec u).2.2]
      simp only [C,hb,lat 1 (Or.inl rfl),lat 2 (Or.inr rfl)]
    | d =>
      have hb := (spec t).2.1.symm.trans ((par b (Or.inl rfl)).trans (spec u).2.1)
      have hc := (spec t).2.2.symm.trans ((par c (Or.inr rfl)).trans (spec u).2.2)
      simp only [r,hb,hc,lat 0 (Or.inl rfl),lat 3 (Or.inr rfl)]

theorem request_realizes (e : Fin n) (ok : Cover s p q) : Realizes E s :=
  ofTest E s e (request_test s p q ok)

end Figure32a.Request

namespace Figure32a.Color
open ProfileTest Node Mixed Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X) (p q : X b)

def flex (i : Fin n) := ¬ forced s i (s i b)

-- Edges join different flexible A labels sharing an observed BC pair.
def Proper (color : X a → Bool) : Prop :=
  ∀ i j, flex s i → flex s j → s i b = s j b → s i c = s j c →
    color (s i a) = color (s j a) → s i a = s j a

theorem same_flex {i j : Fin n} (ha : s i a = s j a) (fi : flex s i) : flex s j := by
  intro fj
  apply fi
  intro k hk
  exact (fj k (hk.trans ha)).trans (fj i ha).symm

def candidates (y : X b) (x : X c) (k : Fin n) :=
  s k b = y ∧ s k c = x ∧ flex s k

-- Give a column a flexible label at its own BC if possible. Otherwise
-- all labels there are forced, and the choice depends only on BC.
noncomputable def mainAt (y : X b) (x : X c) (dflt : Fin n) :=
  if h : ∃ k, candidates s y x k then choose h else
  if h : ∃ k, s k b = y ∧ s k c = x then choose h else dflt

noncomputable def main (j : Fin n) :=
  if flex s j then j else mainAt s (s j b) (s j c) j

theorem main_bc (j : Fin n) : s (main s j) b = s j b ∧ s (main s j) c = s j c := by
  have h : ∃ k, s k b = s j b ∧ s k c = s j c := ⟨j,rfl,rfl⟩
  unfold main
  split
  · exact ⟨rfl,rfl⟩
  · unfold mainAt
    split
    · next e => exact ⟨(choose_spec e).1,(choose_spec e).2.1⟩
    · exact choose_spec h

theorem main_locked (j : Fin n) (h : forced s (main s j) (s (main s j) b)) :
    (¬ ∃ k, candidates s (s j b) (s j c) k) ∧
    ∀ dflt, main s j = mainAt s (s j b) (s j c) dflt := by
  have fj : ¬ flex s j := by
    intro e
    rw [show main s j = j from if_pos e] at h
    exact e h
  have none : ¬ ∃ k, candidates s (s j b) (s j c) k := by
    intro e
    have eq : main s j = choose e := by simp [main,fj,mainAt,e]
    rw [eq] at h
    exact (choose_spec e).2.2 h
  have ex : ∃ k, s k b = s j b ∧ s k c = s j c := ⟨j,rfl,rfl⟩
  exact ⟨none,fun _ => by simp [main,fj,mainAt,none,ex]⟩

-- Column response for C. On the column's own side preserve its original C.
noncomputable def col (j : Fin n) (y : X b) : X c :=
  if s j b = y then s j c else
  if e : has s (main s j) y then s (choose e) c else s j c

theorem col_fit (j : Fin n) (y : X b) (e : has s (main s j) y) :
    fits s (main s j) y (col s j y) := by
  unfold col
  split
  · next h => exact ⟨_,rfl,(main_bc s j).1.trans h,(main_bc s j).2⟩
  · exact ⟨_,(choose_spec e).1,(choose_spec e).2,rfl⟩

def overrideAt (i j : Fin n) := forced s i (s i b) ∧ has s (main s j) (s i b) ∧
  col s j (s i b) = s i c

noncomputable def label (i j : Fin n) := if overrideAt s i j then i else main s j

theorem label_diag (i : Fin n) : label s i i = i := by
  by_cases e : flex s i
  · simp [label,main,e]
  · have f : forced s i (s i b) := Classical.byContradiction e
    have t : overrideAt s i i :=
      ⟨f,⟨_,rfl,(main_bc s i).1⟩,by simp [col]⟩
    exact if_pos t

variable (color : X a → Bool)
-- B uses the side requested by Z for its own color and the opposite side
-- for the other color. Forced labels always use their unique side.
noncomputable def side (l z : Fin n) :=
  if flex s l then
    if color (s l a) = color (s z a) then s z b else if s z b = p then q else p
  else s l b

theorem side_local {i j : Fin n} (z : Fin n) (ha : s i a = s j a) :
    side s p q color i z = side s p q color j z := by
  by_cases f : flex s i
  · simp [side,f,same_flex s ha f,ha]
  · have fi : forced s i (s i b) := Classical.byContradiction f
    have fj : ¬ flex s j := fun g => f (same_flex s ha.symm g)
    simp only [side,if_neg f,if_neg fj]
    exact (fi j ha.symm).symm

theorem side_has (bin : ∀ i, s i b = p ∨ s i b = q) (l z : Fin n) :
    has s l (side s p q color l z) := by
  unfold side
  split
  · next f =>
    have ex : ∃ k, s k a = s l a ∧ s k b ≠ s l b := by
      apply Classical.byContradiction
      exact fun t => f (fun k h => Classical.byContradiction (fun u => t ⟨k,h,u⟩))
    obtain ⟨k,hk,ne⟩ := ex
    have := bin k
    have := bin l
    have := bin z
    unfold has
    grind
  · exact ⟨l,rfl,rfl⟩

theorem side_color (diff : p ≠ q) (i j z : Fin n) (fi : flex s i) (fj : flex s j)
    (eq : side s p q color i z = side s p q color j z) :
    color (s i a) = color (s j a) := by
  simp only [side,if_pos fi,if_pos fj] at eq
  cases hi : color (s i a) <;> cases hj : color (s j a) <;> cases hz : color (s z a) <;> grind

-- A forced main label is canonical at any BC it can produce.
theorem locked_at (j : Fin n) (y : X b) (x : X c) (fit : fits s (main s j) y x)
    (cx : col s j y = x) (f : ¬ flex s (main s j)) :
    (¬ ∃ k, candidates s y x k) ∧ ∀ dflt, main s j = mainAt s y x dflt := by
  have force : forced s (main s j) (s (main s j) b) := Classical.byContradiction f
  obtain ⟨k,hk,hb,_⟩ := fit
  have eq := hb.symm.trans ((force k hk).trans (main_bc s j).1)
  rw [eq] at cx ⊢
  have ex : s j c = x := (show col s j (s j b) = s j c from if_pos rfl).symm.trans cx
  rw [← ex]
  exact main_locked s j force

theorem distinguish (diff : p ≠ q) (good : Proper s color) (j k z : Fin n)
    (y : X b) (x : X c)
    (sj : side s p q color (main s j) z = y)
    (sk : side s p q color (main s k) z = y)
    (cj : col s j y = x) (ck : col s k y = x)
    (hj : fits s (main s j) y x) (hk : fits s (main s k) y x) :
    s (main s j) a = s (main s k) a := by
  by_cases fj : flex s (main s j)
  · obtain ⟨u,hu,bu,cu⟩ := hj
    have fu := same_flex s hu.symm fj
    by_cases fk : flex s (main s k)
    · obtain ⟨v,hv,bv,cv⟩ := hk
      have fv := same_flex s hv.symm fk
      have eq := side_color s p q color diff _ _ z fj fk (sj.trans sk.symm)
      exact hu.symm.trans ((good u v fu fv (bu.trans bv.symm) (cu.trans cv.symm)
        (by rw [hu,hv]; exact eq)).trans hv)
    · exact False.elim ((locked_at s k y x hk ck fk).1 ⟨u,bu,cu,fu⟩)
  · have lk := locked_at s j y x hj cj fj
    by_cases fk : flex s (main s k)
    · obtain ⟨v,hv,bv,cv⟩ := hk
      exact False.elim (lk.1 ⟨v,bv,cv,same_flex s hv.symm fk⟩)
    · rw [lk.2 j,(locked_at s k y x hk ck fk).2 j]

-- For the final output, prefer the requested row at its own ABC.
noncomputable def selectEvent (i : Fin n) (v : X a) (y : X b) (x : X c) :=
  if s i a = v ∧ s i b = y ∧ s i c = x then i else
    if e : ∃ l, s l a = v ∧ s l b = y ∧ s l c = x then choose e else i

theorem select_ok (i l : Fin n) (y : X b) (x : X c) (h : fits s l y x) :
    let r := selectEvent s i (s l a) y x
    s r a = s l a ∧ s r b = y ∧ s r c = x := by
  unfold fits at h
  simp only [selectEvent,dif_pos h]
  split
  · assumption
  · exact choose_spec h

theorem usable (i j : Fin n) (y : X b) (e : has s (label s i j) y) :
    has s (main s j) y ∧ fits s (label s i j) y (col s j y) := by
  unfold label at *
  split at e
  · next h =>
    obtain ⟨k,ha,hb⟩ := e
    have eq := hb.symm.trans (h.1 k ha)
    rw [if_pos h,eq]
    exact ⟨h.2.1,⟨i,rfl,rfl,h.2.2.symm⟩⟩
  · next h =>
    rw [if_neg h]
    exact ⟨e,col_fit s j y e⟩

theorem override_iff (i j : Fin n) (y : X b) (x : X c)
    (e : has s (label s i j) y) (cx : col s j y = x) :
    overrideAt s i j ↔ forced s i (s i b) ∧ y = s i b ∧ x = s i c := by
  constructor
  · intro h
    rw [show label s i j = i from if_pos h] at e
    obtain ⟨k,ha,hb⟩ := e
    have eq := hb.symm.trans (h.1 k ha)
    exact ⟨h.1,eq,cx.symm.trans (by rw [eq]; exact h.2.2)⟩
  · rintro ⟨f,rfl,rfl⟩
    exact ⟨f,(usable s i j _ e).1,cx⟩

theorem decodeA (diff : p ≠ q) (bin : ∀ i, s i b = p ∨ s i b = q)
    (good : Proper s color) (i j k z : Fin n) (y : X b) (x : X c)
    (sj : side s p q color (label s i j) z = y)
    (sk : side s p q color (label s i k) z = y)
    (cj : col s j y = x) (ck : col s k y = x) :
    s (label s i j) a = s (label s i k) a := by
  have hj := side_has s p q color bin (label s i j) z
  have hk := side_has s p q color bin (label s i k) z
  rw [sj] at hj
  rw [sk] at hk
  have e := (override_iff s i j y x hj cj).trans (override_iff s i k y x hk ck).symm
  by_cases ov : overrideAt s i j
  · simp [label,ov,e.mp ov]
  · have oj : label s i j = main s j := if_neg ov
    have ok : label s i k = main s k := if_neg (mt e.mpr ov)
    rw [oj] at sj hj ⊢
    rw [ok] at sk hk ⊢
    exact distinguish s p q color diff good j k z y x sj sk cj ck
      (cj ▸ col_fit s j y hj) (ck ▸ col_fit s k y hk)

theorem color_test (diff : p ≠ q) (bin : ∀ i, s i b = p ∨ s i b = q)
    (good : Proper s color) : Test E s := by
  let L := fun t : Fin 4 → Fin n => label s (t 0) (t 1)
  let B := fun t => side s p q color (L t) (t 3)
  let C := fun t => col s (t 1) (B t)
  let r := fun t => selectEvent s (t 0) (s (L t) a) (B t) (C t)
  have spec (t) : s (r t) a = s (L t) a ∧ s (r t) b = B t ∧ s (r t) c = C t :=
    select_ok s _ _ _ _ (usable s _ _ _ (side_has s p q color bin (L t) (t 3))).2
  refine ⟨r,?_,?_⟩
  · intro i
    have li : L (fun _ => i) = i := label_diag s i
    have bi : B (fun _ => i) = s i b := by simp [B,li,side]
    have ci : C (fun _ => i) = s i c := by simp [C,bi,col]
    simp [r,li,bi,ci,selectEvent]
  · intro j t u lat par
    cases j with
    | a =>
      rw [(spec t).1,(spec u).1]
      simp only [L,lat 0 (Or.inl rfl),lat 1 (Or.inr rfl)]
    | b =>
      have ha := (spec t).1.symm.trans ((par a rfl).trans (spec u).1)
      rw [(spec t).2.1,(spec u).2.1]
      unfold B
      rw [lat 3 (Or.inr rfl)]
      exact side_local s p q color _ ha
    | c =>
      have hb := (spec t).2.1.symm.trans ((par b rfl).trans (spec u).2.1)
      rw [(spec t).2.2,(spec u).2.2]
      simp only [C,hb,lat 1 (Or.inl rfl)]
    | d =>
      have hb := (spec t).2.1.symm.trans ((par b (Or.inl rfl)).trans (spec u).2.1)
      have hc := (spec t).2.2.symm.trans ((par c (Or.inr rfl)).trans (spec u).2.2)
      have row := lat 0 (Or.inl rfl)
      have zz := lat 3 (Or.inr rfl)
      have ha : s (L t) a = s (L u) a := by
        have sj : side s p q color (label s (t 0) (t 1)) (t 3) = B u := hb
        rw [row,zz] at sj
        have cj : col s (t 1) (B u) = C u := by rw [← hb]; exact hc
        unfold L
        rw [row]
        exact decodeA s p q color diff bin good (u 0) (t 1) (u 1) (u 3)
          (B u) (C u) sj rfl cj rfl
      simp only [r,row,ha,hb,hc]

theorem color_realizes (e : Fin n) (diff : p ≠ q) (bin : ∀ i, s i b = p ∨ s i b = q)
    (good : Proper s color) : Realizes E s :=
  ofTest E s e (color_test s p q color diff bin good)

theorem two_flexible (e : Fin n) (diff : p ≠ q) (bin : ∀ i, s i b = p ∨ s i b = q)
    (x y : X a) (two : ∀ i, flex s i → s i a = x ∨ s i a = y) : Realizes E s := by
  apply color_realizes s p q (fun v => decide (v = x)) e diff bin
  intro i j fi fj _ _ eq
  have := two i fi
  have := two j fj
  grind

-- Two forced classes leave at most two flexible labels among four.
theorem four_by_two (e : Fin n) (diff : p ≠ q) (bin : ∀ i, s i b = p ∨ s i b = q)
    (small : ∃ x y v w, ∀ i, s i a = x ∨ s i a = y ∨ s i a = v ∨ s i a = w) :
    Realizes E s := by
  have go (l r : X b) (lr : ∀ i, s i b = l ∨ s i b = r)
      (no : ¬ ∃ i, forced s i l ∧ s i b = l) : Realizes E s := by
    apply commonB_realize s e r
    intro i
    apply Classical.byContradiction
    intro miss
    have f : forced s i l := fun j h => (lr j).resolve_right (fun b' => miss ⟨j,h,b'⟩)
    exact no ⟨i,f,f i rfl⟩
  by_cases hp : ∃ i, forced s i p ∧ s i b = p
  case neg => exact go p q bin hp
  by_cases hq : ∃ i, forced s i q ∧ s i b = q
  case neg => exact go q p (fun i => (bin i).symm) hq
  obtain ⟨u,fu,bu⟩ := hp
  obtain ⟨v,fv,bv⟩ := hq
  have uv : s u a ≠ s v a := fun h => diff ((fu v h.symm).symm.trans bv)
  have avoid (i) (fi : flex s i) : s i a ≠ s u a ∧ s i a ≠ s v a := by
    rw [← bu] at fu
    rw [← bv] at fv
    exact ⟨fun h => same_flex s h fi fu,fun h => same_flex s h fi fv⟩
  by_cases pair : ∃ i j, flex s i ∧ flex s j ∧ s i a ≠ s j a
  · obtain ⟨i,j,fi,fj,ij⟩ := pair
    apply two_flexible s p q e diff bin (s i a) (s j a)
    intro k fk
    obtain ⟨x,y,z,w,h⟩ := small
    have := h u
    have := h v
    have := h i
    have := h j
    have := h k
    have := avoid i fi
    have := avoid j fj
    have := avoid k fk
    grind
  · apply color_realizes s p q (fun _ => false) e diff bin
    intro i j fi fj _ _ _
    exact Classical.byContradiction (fun ne => pair ⟨i,j,fi,fj,ne⟩)

end Figure32a.Color

namespace Figure32a.Columns
open ProfileTest Node Color Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

def available (v : X a) (y : X b) (x : X c) :=
  ∃ i, s i a = v ∧ s i b = y ∧ s i c = x

-- none means flexible. The two other tags force p and q respectively.
structure Family (p q : X b) (x y : X c) (tag : X a → Option Bool) : Prop where
  diff : p ≠ q
  binary : ∀ i, s i b = p ∨ s i b = q
  left : ∀ i, tag (s i a) = some false → s i b = p ∧ s i c = x
  right : ∀ i, tag (s i a) = some true → s i b = q ∧ s i c = y
  lrep : ∃ l, tag l = some false ∧ available s l p x
  rrep : ∃ r, tag r = some true ∧ available s r q y
  normal : ∀ i, tag (s i a) = none → available s (s i a) q y
  bridge : ∀ i, tag (s i a) = none → s i b = q → s i c ≠ y → available s (s i a) p x
  extra : ∃ i, tag (s i a) = none ∧ s i b = q ∧ s i c ≠ y

variable (p q : X b) (x y : X c) (tag : X a → Option Bool)

-- The column value is the C output when B=q.
noncomputable def column (extra : X c) (j : Fin n) :=
  if s j b = q then s j c else if tag (s j a) = some false then extra else y

noncomputable def send (v : X a) (w z : Fin n) :=
  match tag v with
  | some false => p
  | some true => q
  | none => if w = z ∧ s z a = v ∧ s z b = p then p else q

noncomputable def emit (v : X c) (w : Fin n) (side : X b) :=
  if side = q then v else if v = y then s w c else x

-- On a forced row the label depends only on the column class. On a
-- flexible row each extra column supplies a bridge between two BC pairs.
def Plan (A : X c → X a) (P : Fin n → X a) : Prop :=
  ∀ v, (v = y ∨ ∃ j, tag (s j a) = none ∧ s j b = q ∧ s j c = v) →
    ∀ w z, let b' := send s p q tag (A v) w z
           available s (A v) b' (emit s q x y v w b') ∧ (b' = p → A v = P z)

theorem plan_exists (h : Family s p q x y tag) (extra : X c) (ne : extra ≠ y) (i : Fin n) :
    ∃ A P, A (column s q y tag extra i) = s i a ∧ Plan s p q x y tag A P := by
  cases ti : tag (s i a) with
  | some t =>
    obtain ⟨l,hl,al⟩ := h.lrep
    obtain ⟨r,hr,ar⟩ := h.rrep
    have pair (u v : X a) (hu : tag u = some false) (hv : tag v = some true)
        (au : available s u p x) (av : available s v q y) :
        Plan s p q x y tag (fun j => if j = y then v else u) (fun _ => u) := by
      intro j _ w z
      by_cases e : j = y
      · subst j
        simp [send,hv,emit,av,h.diff.symm]
      · simp [e,send,hu,emit,h.diff,au]
    cases t with
    | false =>
      obtain ⟨hb,hc⟩ := h.left i ti
      exact ⟨_,_,by simp [column,hb,h.diff,ti,ne],pair _ _ ti hr ⟨i,rfl,hb,hc⟩ ar⟩
    | true =>
      obtain ⟨hb,hc⟩ := h.right i ti
      exact ⟨_,_,by simp [column,hb,hc],pair _ _ hl ti al ⟨i,rfl,hb,hc⟩⟩
  | none =>
    let good := fun v => ∃ j, tag (s j a) = none ∧ s j b = q ∧ s j c = v
    let A := fun v => if v = y ∨ (s i b = q ∧ s i c = v) then s i a else
      if e : good v then s (choose e) a else s i a
    refine ⟨A,fun z => s z a,?_,?_⟩
    · by_cases e : s i b = q <;> simp [A,column,e,ti]
    intro v hv w z
    have props : tag (A v) = none ∧ available s (A v) q v ∧
        (v ≠ y → available s (A v) p x) := by
      by_cases eq : v = y
      · subst v
        simp [A,ti,h.normal i ti]
      · have ex : good v := hv.resolve_left eq
        by_cases own : s i b = q ∧ s i c = v
        · have ae : A v = s i a := if_pos (Or.inr own)
          rw [ae]
          exact ⟨ti,⟨i,rfl,own⟩,fun _ => h.bridge i ti own.1 (own.2 ▸ eq)⟩
        · have ae : A v = s (choose ex) a := by simp [A,eq,own,ex]
          rw [ae]
          obtain ⟨ht,hb,hc⟩ := choose_spec ex
          exact ⟨ht,⟨_,rfl,hb,hc⟩,fun _ => h.bridge _ ht hb (fun zz => eq (hc.symm.trans zz))⟩
    by_cases req : w = z ∧ s z a = A v ∧ s z b = p
    · have e : send s p q tag (A v) w z = p := by simp [send,props.1,req]
      simp only [e,emit,if_neg h.diff]
      refine ⟨?_,fun _ => req.2.1.symm⟩
      split
      · rw [req.1]
        exact ⟨z,req.2.1,req.2.2,rfl⟩
      · exact props.2.2 (by assumption)
    · have e : send s p q tag (A v) w z = q := by simp [send,props.1,req]
      simp [e,emit,h.diff.symm,props.2.1]

theorem family_test (h : Family s p q x y tag) : Test E s := by
  obtain ⟨k,tk,bk,ne⟩ := h.extra
  let V := column s q y tag (s k c)
  have hv (j) : V j = y ∨ ∃ l, tag (s l a) = none ∧ s l b = q ∧ s l c = V j := by
    unfold V column
    split
    next e =>
      by_cases c0 : s j c = y
      · exact Or.inl c0
      have tj : tag (s j a) = none := by
        cases t : tag (s j a) with
        | none => rfl
        | some b' =>
          cases b' with
          | false => exact False.elim (h.diff ((h.left j t).1.symm.trans e))
          | true => exact False.elim (c0 (h.right j t).2)
      exact Or.inr ⟨j,tj,e,rfl⟩
    · split
      · exact Or.inr ⟨k,tk,bk,rfl⟩
      · exact Or.inl rfl
  let plan := plan_exists s p q x y tag h (s k c) ne
  let A := fun i => choose (plan i)
  let P := fun i => choose (choose_spec (plan i))
  have rows (i) : A i (V i) = s i a ∧ Plan s p q x y tag (A i) (P i) :=
    choose_spec (choose_spec (plan i))
  let av := fun t : Fin 4 → Fin n => A (t 0) (V (t 1))
  let B := fun t => send s p q tag (av t) (t 2) (t 3)
  let C := fun t => emit s q x y (V (t 1)) (t 2) (B t)
  let r := fun t => selectEvent s (t 0) (av t) (B t) (C t)
  have data (t) : available s (av t) (B t) (C t) ∧ (B t = p → av t = P (t 0) (t 3)) :=
    (rows (t 0)).2 _ (hv (t 1)) (t 2) (t 3)
  have spec (t) : s (r t) a = av t ∧ s (r t) b = B t ∧ s (r t) c = C t := by
    have ex := (data t).1
    unfold available at ex
    simp only [r,selectEvent,dif_pos ex]
    split
    · assumption
    · exact choose_spec ex
  have sides (t) : B t = p ∨ B t = q := by
    unfold B send
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
    · split <;> simp
  refine ⟨r,?_,?_⟩
  · intro i
    have ai : av (fun _ => i) = s i a := (rows i).1
    have bi : B (fun _ => i) = s i b := by
      unfold B
      rw [ai]
      cases ti : tag (s i a) with
      | none =>
        rcases h.binary i with bp|bq
        · simp [send,ti,bp]
        · simp [send,ti,bq,h.diff.symm]
      | some v =>
        cases v with
        | false => simp [send,ti,(h.left i ti).1]
        | true => simp [send,ti,(h.right i ti).1]
    have ci : C (fun _ => i) = s i c := by
      unfold C
      rw [bi]
      rcases h.binary i with bp|bq
      · by_cases t : tag (s i a) = some false
        · simp [emit,V,column,bp,h.diff,t,ne,(h.left i t).2]
        · simp [emit,V,column,bp,h.diff,t]
      · simp [emit,V,column,bq]
    simp [r,ai,bi,ci,selectEvent]
  · intro j t u lat par
    cases j with
    | a =>
      rw [(spec t).1,(spec u).1]
      simp only [av,lat 0 (Or.inl rfl),lat 1 (Or.inr rfl)]
    | b =>
      have ha := (spec t).1.symm.trans ((par a rfl).trans (spec u).1)
      rw [(spec t).2.1,(spec u).2.1]
      simp only [B,ha,lat 2 (Or.inl rfl),lat 3 (Or.inr rfl)]
    | c =>
      have hb := (spec t).2.1.symm.trans ((par b rfl).trans (spec u).2.1)
      rw [(spec t).2.2,(spec u).2.2]
      simp only [C,hb,lat 1 (Or.inl rfl),lat 2 (Or.inr rfl)]
    | d =>
      have hb := (spec t).2.1.symm.trans ((par b (Or.inl rfl)).trans (spec u).2.1)
      have hc := (spec t).2.2.symm.trans ((par c (Or.inr rfl)).trans (spec u).2.2)
      have row := lat 0 (Or.inl rfl)
      have zz := lat 3 (Or.inr rfl)
      have ha : av t = av u := by
        rcases sides t with bp|bq
        · rw [(data t).2 bp,(data u).2 (hb.symm.trans bp),row,zz]
        · have hu := hb.symm.trans bq
          have same : V (t 1) = V (u 1) := by simpa [C,emit,bq,hu] using hc
          simp only [av,row,same]
      simp only [r,row,ha,hb,hc]

theorem family_realizes (e : Fin n) (h : Family s p q x y tag) : Realizes E s :=
  ofTest E s e (family_test s p q x y tag h)

def triangle (i : Fin 10) : Assignment (fun _ : Node => Fin 5) := fun node =>
  match node with
  | a | d => ([0,1,2,2,3,3,4,4,2,3] : List (Fin 5))[i.val]'(by exact i.isLt)
  | b => if i.val % 2 = 1 then 1 else 0
  | c => if i.val ≥ 8 then 1 else 0

theorem triangle_realizes : Realizes E (X := fun _ => Fin 5) triangle := by
  apply family_realizes (X := fun _ => Fin 5) triangle 0 1 0 0
    (fun v => if v = 0 then some false else if v = 1 then some true else none) 0
  constructor <;> (try unfold available) <;> decide +kernel

end Figure32a.Columns

namespace Figure32a.Wide
open ProfileTest Node Color Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

open Columns

-- none means flexible. The two other tags force p and q respectively.
structure Family (p q : X b) (x y : X c) (tag : X a → Option Bool) : Prop where
  diff : p ≠ q
  binary : ∀ i, s i b = p ∨ s i b = q
  left : ∀ i, tag (s i a) = some false → s i b = p
  right : ∀ i, tag (s i a) = some true → s i b = q ∧ s i c = y
  lrep : ∃ l, tag l = some false ∧ available s l p x
  rrep : ∃ r, tag r = some true ∧ available s r q y
  normal : ∀ i, tag (s i a) = none → available s (s i a) q y
  bridge : ∀ i, tag (s i a) = none → s i b = q → s i c ≠ y → available s (s i a) p x
  extra : ∃ i, tag (s i a) = none ∧ s i b = q ∧ s i c ≠ y

variable (p q : X b) (x y : X c) (tag : X a → Option Bool)

-- For a new forced output, keep a compatible unforced row. Otherwise
-- prefer its own forced label before choosing a representative.
def forcedAt (v : X a) (u : X c) := tag v = some false ∧ available s v p u

noncomputable def pick (i : Fin n) (u : X c) :=
  if tag (s i a) = none ∧ available s (s i a) p u then s i a
  else if forcedAt s p tag (s i a) u then s i a
  else if e : ∃ v, forcedAt s p tag v u then choose e else s i a

def special (j : Fin n) := tag (s j a) = some false ∧ s j c ≠ x

theorem plan_exists (h : Family s p q x y tag) (extra : X c) (ne : extra ≠ y) (i : Fin n) :
    ∃ A P, (¬ special s x tag i → A (column s q y tag extra i) = s i a) ∧
      (tag (s i a) = none → A y = s i a) ∧
      (∀ v, tag (A v) = none → tag (s i a) = none) ∧
      (tag (s i a) ≠ none → tag (A y) = some true) ∧
      Plan s p q x y tag A P := by
  cases ti : tag (s i a) with
  | some t =>
    obtain ⟨l,hl,al⟩ := h.lrep
    obtain ⟨r,hr,ar⟩ := h.rrep
    have pair (u v : X a) (hu : tag u = some false) (hv : tag v = some true)
        (au : available s u p x) (av : available s v q y) :
        Plan s p q x y tag (fun j => if j = y then v else u) (fun _ => u) := by
      intro j _ w z
      by_cases e : j = y
      · subst j
        simp [send,hv,emit,av,h.diff.symm]
      · simp [e,send,hu,emit,h.diff,au]
    cases t with
    | false =>
      have hb := h.left i ti
      by_cases hc : s i c = x
      · refine ⟨_,_,?_,?_,?_,?_,pair _ _ ti hr ⟨i,rfl,hb,hc⟩ ar⟩
        all_goals simp [column,hb,h.diff,ti,ne,hr]; try grind
      · refine ⟨_,_,?_,?_,?_,?_,pair _ _ hl hr al ar⟩
        all_goals simp [special,hc,ti,hr]; try grind
    | true =>
      obtain ⟨hb,hc⟩ := h.right i ti
      refine ⟨_,_,?_,?_,?_,?_,pair _ _ hl ti al ⟨i,rfl,hb,hc⟩⟩
      all_goals simp [column,hb,hc,ti]; try grind
  | none =>
    let good := fun v => ∃ j, tag (s j a) = none ∧ s j b = q ∧ s j c = v
    let A := fun v => if v = y ∨ (s i b = q ∧ s i c = v) then s i a else
      if e : good v then s (choose e) a else s i a
    refine ⟨A,fun z => s z a,?_,by simp [A],by simp,by simp,?_⟩
    · by_cases e : s i b = q <;> simp [A,column,e,ti]
    intro v hv w z
    have props : tag (A v) = none ∧ available s (A v) q v ∧
        (v ≠ y → available s (A v) p x) := by
      by_cases eq : v = y
      · subst v
        simp [A,ti,h.normal i ti]
      · have ex : good v := hv.resolve_left eq
        by_cases own : s i b = q ∧ s i c = v
        · have ae : A v = s i a := if_pos (Or.inr own)
          rw [ae]
          exact ⟨ti,⟨i,rfl,own⟩,fun _ => h.bridge i ti own.1 (own.2 ▸ eq)⟩
        · have ae : A v = s (choose ex) a := by simp [A,eq,own,ex]
          rw [ae]
          obtain ⟨ht,hb,hc⟩ := choose_spec ex
          exact ⟨ht,⟨_,rfl,hb,hc⟩,fun _ => h.bridge _ ht hb (fun zz => eq (hc.symm.trans zz))⟩
    by_cases req : w = z ∧ s z a = A v ∧ s z b = p
    · have e : send s p q tag (A v) w z = p := by simp [send,props.1,req]
      simp only [e,emit,if_neg h.diff]
      refine ⟨?_,fun _ => req.2.1.symm⟩
      split
      · rw [req.1]
        exact ⟨z,req.2.1,req.2.2,rfl⟩
      · exact props.2.2 (by assumption)
    · have e : send s p q tag (A v) w z = q := by simp [send,props.1,req]
      simp [e,emit,h.diff.symm,props.2.1]

theorem family_test (h : Family s p q x y tag) : Test E s := by
  obtain ⟨k,tk,bk,ne⟩ := h.extra
  let V := column s q y tag (s k c)
  have hv (j) : V j = y ∨ ∃ l, tag (s l a) = none ∧ s l b = q ∧ s l c = V j := by
    unfold V column
    split
    next e =>
      by_cases c0 : s j c = y
      · exact Or.inl c0
      have tj : tag (s j a) = none := by
        cases t : tag (s j a) with
        | none => rfl
        | some b' =>
          cases b' with
          | false => exact False.elim (h.diff ((h.left j t).symm.trans e))
          | true => exact False.elim (c0 (h.right j t).2)
      exact Or.inr ⟨j,tj,e,rfl⟩
    · split
      · exact Or.inr ⟨k,tk,bk,rfl⟩
      · exact Or.inl rfl
  let plan := plan_exists s p q x y tag h (s k c) ne
  let A := fun i => choose (plan i)
  let P := fun i => choose (choose_spec (plan i))
  have rows := fun i => choose_spec (choose_spec (plan i))
  let S := special s x tag
  let av := fun t : Fin 4 → Fin n =>
    if S (t 1) then pick s p tag (t 0) (s (t 1) c) else A (t 0) (V (t 1))
  let B := fun t => send s p q tag (av t) (t 2) (t 3)
  let C := fun t => if S (t 1) then (if B t = q then y else s (t 1) c)
                    else emit s q x y (V (t 1)) (t 2) (B t)
  let r := fun t => selectEvent s (t 0) (av t) (B t) (C t)
  have data (t) : available s (av t) (B t) (C t) ∧
      (B t = p → av t = if C t = x then P (t 0) (t 3) else pick s p tag (t 0) (C t)) ∧
      (B t = q → av t = A (t 0) (C t)) := by
    let i := t 0
    let j := t 1
    by_cases sp : S (t 1)
    · have f : forcedAt s p tag (s j a) (s j c) := ⟨sp.1,j,rfl,h.left j sp.1,rfl⟩
      have eq : av t = pick s p tag i (s j c) := if_pos sp
      have alt : (av t = s i a ∧ tag (s i a) = none ∧ available s (s i a) p (s j c)) ∨
          forcedAt s p tag (av t) (s j c) := by
        rw [eq]
        unfold pick
        split
        · exact Or.inl ⟨rfl,by assumption⟩
        split
        · exact Or.inr (by assumption)
        have ex : ∃ v, forcedAt s p tag v (s j c) := ⟨_,f⟩
        rw [dif_pos ex]
        exact Or.inr (choose_spec ex)
      by_cases bq : B t = q
      · have ct : C t = y := by simp [C,sp,bq]
        rcases alt with ⟨ea,ti,_⟩|fa
        · rw [ct,bq,ea]
          exact ⟨h.normal i ti,fun e => False.elim (h.diff e.symm),fun _ => ((rows i).2.1 ti).symm⟩
        · exact False.elim (h.diff (by simpa [B,send,fa.1] using bq))
      · have ct : C t = s j c := by simp [C,sp,bq,j]
        have bp : B t = p := by
          suffices B t = p ∨ B t = q from this.resolve_right bq
          unfold B send
          split
          · exact Or.inl rfl
          · exact Or.inr rfl
          · split <;> simp
        rw [ct,bp,if_neg (show s j c ≠ x from sp.2)]
        refine ⟨?_,fun _ => eq,fun e => False.elim (h.diff e)⟩
        rcases alt with ⟨ea,_,ok⟩|fa
        · rw [ea]; exact ok
        · exact fa.2
    · have ea : av t = A (t 0) (V (t 1)) := if_neg sp
      have ec : C t = emit s q x y (V (t 1)) (t 2) (B t) := if_neg sp
      have base : available s (av t) (B t) (C t) ∧ (B t = p → av t = P (t 0) (t 3)) := by
        rw [ec]
        simp only [B,ea]
        exact (rows (t 0)).2.2.2.2 _ (hv (t 1)) (t 2) (t 3)
      refine ⟨base.1,?_,fun bq => by simpa [ec,emit,bq] using ea⟩
      intro bp
      split
      · exact base.2 bp
      next ne' =>
        have vy : V (t 1) = y := by
          apply Classical.byContradiction
          intro bad
          exact ne' (by simp [ec,emit,bp,h.diff,bad])
        rw [vy] at ea
        have ti : tag (s (t 0) a) = none := by
          apply Classical.byContradiction
          intro bad
          have ta : tag (A (t 0) y) = some true := (rows (t 0)).2.2.2.1 bad
          exact h.diff (by simpa [B,ea,send,ta] using bp.symm)
        have own := ea.trans ((rows (t 0)).2.1 ti)
        have ok := base.1
        rw [own,bp] at ok
        simp [pick,ti,ok,own]
  have spec (t) : s (r t) a = av t ∧ s (r t) b = B t ∧ s (r t) c = C t := by
    have ex := (data t).1
    unfold available at ex
    simp only [r,selectEvent,dif_pos ex]
    split
    · assumption
    · exact choose_spec ex
  have sides (t) : B t = p ∨ B t = q := by
    unfold B send
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
    · split <;> simp
  refine ⟨r,?_,?_⟩
  · intro i
    have ai : av (fun _ => i) = s i a := by
      by_cases sp : S i
      · have f : forcedAt s p tag (s i a) (s i c) := ⟨sp.1,i,rfl,h.left i sp.1,rfl⟩
        simp [av,sp,pick,f]
      · simpa [av,sp] using (rows i).1 sp
    have bi : B (fun _ => i) = s i b := by
      unfold B
      rw [ai]
      cases ti : tag (s i a) with
      | none =>
        rcases h.binary i with bp|bq
        · simp [send,ti,bp]
        · simp [send,ti,bq,h.diff.symm]
      | some v =>
        cases v with
        | false => simp [send,ti,(h.left i ti)]
        | true => simp [send,ti,(h.right i ti).1]
    have ci : C (fun _ => i) = s i c := by
      unfold C
      rw [bi]
      by_cases sp : S i
      · simp [sp,h.left i sp.1,h.diff]
      · rcases h.binary i with bp|bq
        · by_cases t : tag (s i a) = some false
          · have cx : s i c = x := Classical.byContradiction fun bad => sp ⟨t,bad⟩
            simp [sp,emit,V,column,bp,h.diff,t,ne,cx]
          · simp [sp,emit,V,column,bp,h.diff,t]
        · simp [sp,emit,V,column,bq]
    simp [r,ai,bi,ci,selectEvent]
  · intro j t u lat par
    cases j with
    | a =>
      rw [(spec t).1,(spec u).1]
      simp only [av,lat 0 (Or.inl rfl),lat 1 (Or.inr rfl)]
    | b =>
      have ha := (spec t).1.symm.trans ((par a rfl).trans (spec u).1)
      rw [(spec t).2.1,(spec u).2.1]
      simp only [B,ha,lat 2 (Or.inl rfl),lat 3 (Or.inr rfl)]
    | c =>
      have hb := (spec t).2.1.symm.trans ((par b rfl).trans (spec u).2.1)
      rw [(spec t).2.2,(spec u).2.2]
      simp only [C,hb,lat 1 (Or.inl rfl),lat 2 (Or.inr rfl)]
    | d =>
      have hb := (spec t).2.1.symm.trans ((par b (Or.inl rfl)).trans (spec u).2.1)
      have hc := (spec t).2.2.symm.trans ((par c (Or.inr rfl)).trans (spec u).2.2)
      have row := lat 0 (Or.inl rfl)
      have zz := lat 3 (Or.inr rfl)
      have ha : av t = av u := by
        rcases sides t with bp|bq
        · rw [(data t).2.1 bp,(data u).2.1 (hb.symm.trans bp),row,zz,hc]
        · rw [(data t).2.2 bq,(data u).2.2 (hb.symm.trans bq),row,hc]
      simp only [r,row,ha,hb,hc]

theorem family_realizes (e : Fin n) (h : Family s p q x y tag) : Realizes E s :=
  ofTest E s e (family_test s p q x y tag h)

def extendedTriangle (i : Fin 11) : Assignment (fun _ : Node => Fin 6) := fun node =>
  match node with
  | a | d => ([0,1,2,2,3,3,4,4,2,3,5] : List (Fin 6))[i.val]'(by exact i.isLt)
  | b => if i.val % 2 = 1 then 1 else 0
  | c => if i.val ≥ 8 then 1 else 0

theorem extendedTriangle_realizes : Realizes E (X := fun _ => Fin 6) extendedTriangle := by
  apply family_realizes (X := fun _ => Fin 6) extendedTriangle 0 1 0 0
    (fun v => if v = 0 ∨ v = 5 then some false else if v = 1 then some true else none) 0
  constructor <;> (try unfold available) <;> decide +kernel

end Figure32a.Wide

namespace Figure32a.Bilateral
open ProfileTest Node Color Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

open Columns

-- none means flexible. The two other tags force p and q respectively.
structure Family (p q : X b) (x y : X c) (tag : X a → Option Bool) : Prop where
  diff : p ≠ q
  binary : ∀ i, s i b = p ∨ s i b = q
  left : ∀ i, tag (s i a) = some false → s i b = p
  right : ∀ i, tag (s i a) = some true → s i b = q
  lrep : ∃ l, tag l = some false ∧ available s l p x
  rrep : ∃ r, tag r = some true ∧ available s r q y
  normal : ∀ i, tag (s i a) = none → available s (s i a) q y
  bridge : ∀ i, tag (s i a) = none → s i b = q → s i c ≠ y → available s (s i a) p x
  extra : ∃ i, s i b = q ∧ s i c ≠ y

variable (p q : X b) (x y : X c) (tag : X a → Option Bool)

open Wide (special pick forcedAt)

-- On the q side a column may now be witnessed by a forced label.
def Row (A : X c → X a) (P : Fin n → X a) : Prop :=
  ∀ v, (v = y ∨ ∃ j, s j b = q ∧ s j c = v) →
    ∀ w z, let b' := send s p q tag (A v) w z
           available s (A v) b' (emit s q x y v w b') ∧ (b' = p → A v = P z)

theorem plan_exists (h : Family s p q x y tag) (extra : X c) (ne : extra ≠ y) (i : Fin n) :
    ∃ A P, (¬ special s x tag i → A (column s q y tag extra i) = s i a) ∧
      (tag (s i a) = none → A y = s i a) ∧
      (∀ v, tag (A v) = none → tag (s i a) = none) ∧
      (tag (s i a) ≠ none → tag (A y) = some true) ∧
      Row s p q x y tag A P := by
  cases ti : tag (s i a) with
  | some t =>
    obtain ⟨l,hl,al⟩ := h.lrep
    obtain ⟨r,hr,ar⟩ := h.rrep
    have pair (u v : X a) (hu : tag u = some false) (hv : tag v = some true)
        (au : available s u p x) (av : available s v q y) :
        Row s p q x y tag (fun j => if j = y then v else u) (fun _ => u) := by
      intro j _ w z
      by_cases e : j = y
      · subst j
        simp [send,hv,emit,av,h.diff.symm]
      · simp [e,send,hu,emit,h.diff,au]
    cases t with
    | false =>
      have hb := h.left i ti
      by_cases hc : s i c = x
      · refine ⟨_,_,?_,?_,?_,?_,pair _ _ ti hr ⟨i,rfl,hb,hc⟩ ar⟩
        all_goals simp [column,hb,h.diff,ti,ne,hr]; try grind
      · refine ⟨_,_,?_,?_,?_,?_,pair _ _ hl hr al ar⟩
        all_goals simp [special,hc,ti,hr]; try grind
    | true =>
      have hb := h.right i ti
      let A := fun v => if v = s i c then s i a else if v = y then r else l
      refine ⟨A,fun _ => l,?_,by simp,?_,?_,?_⟩
      · simp [A,column,hb]
      · intro v
        unfold A
        split
        · simp [ti]
        · split <;> simp [hr,hl]
      · by_cases e : y = s i c <;> simp [A,e,hr,ti]
      · intro v _ w z
        by_cases e : v = s i c
        · subst v
          have ok : available s (s i a) q (s i c) := ⟨i,rfl,hb,rfl⟩
          simp [A,send,ti,emit,ok,h.diff.symm]
        · by_cases ey : v = y
          · simp [A,ey,show y ≠ s i c by grind,send,hr,emit,ar,h.diff.symm]
          · simp [A,e,ey,send,hl,emit,h.diff,al]
  | none =>
    let good := fun v => ∃ j, s j b = q ∧ s j c = v
    let A := fun v => if v = y ∨ (s i b = q ∧ s i c = v) then s i a else
      if e : good v then s (choose e) a else s i a
    refine ⟨A,fun z => s z a,?_,by simp [A],by simp,by simp,?_⟩
    · by_cases e : s i b = q <;> simp [A,column,e,ti]
    intro v hv w z
    have props : available s (A v) q v ∧ (tag (A v) = none →
        v ≠ y → available s (A v) p x) := by
      by_cases eq : v = y
      · subst v
        simp [A,h.normal i ti]
      · have ex : good v := hv.resolve_left eq
        by_cases own : s i b = q ∧ s i c = v
        · have ae : A v = s i a := if_pos (Or.inr own)
          rw [ae]
          exact ⟨⟨i,rfl,own⟩,fun _ _ => h.bridge i ti own.1 (own.2 ▸ eq)⟩
        · have ae : A v = s (choose ex) a := by simp [A,eq,own,ex]
          rw [ae]
          obtain ⟨hb,hc⟩ := choose_spec ex
          exact ⟨⟨_,rfl,hb,hc⟩,fun ht _ => h.bridge _ ht hb (fun zz => eq (hc.symm.trans zz))⟩
    by_cases lockedCase : tag (A v) ≠ none
    · have locked : tag (A v) = some true := by
        obtain ⟨j,aj,bj,_⟩ := props.1
        cases e : tag (A v) with
        | none => contradiction
        | some b' =>
          cases b' with
          | true => rfl
          | false => exact False.elim (h.diff ((h.left j (aj ▸ e)).symm.trans bj))
      simp [send,locked,emit,props.1,h.diff.symm]
    have free := Classical.byContradiction lockedCase
    by_cases req : w = z ∧ s z a = A v ∧ s z b = p
    · have e : send s p q tag (A v) w z = p := by simp [send,free,req]
      simp only [e,emit,if_neg h.diff]
      refine ⟨?_,fun _ => req.2.1.symm⟩
      split
      · rw [req.1]
        exact ⟨z,req.2.1,req.2.2,rfl⟩
      · exact props.2 free (by assumption)
    · have e : send s p q tag (A v) w z = q := by simp [send,free,req]
      simp [e,emit,h.diff.symm,props.1]

theorem family_test (h : Family s p q x y tag) : Test E s := by
  obtain ⟨k,bk,ne⟩ := h.extra
  let V := column s q y tag (s k c)
  have hv (j) : V j = y ∨ ∃ l, s l b = q ∧ s l c = V j := by
    unfold V column
    split
    next e => exact Or.inr ⟨j,e,rfl⟩
    · split
      · exact Or.inr ⟨k,bk,rfl⟩
      · exact Or.inl rfl
  let plan := plan_exists s p q x y tag h (s k c) ne
  let A := fun i => choose (plan i)
  let P := fun i => choose (choose_spec (plan i))
  have rows := fun i => choose_spec (choose_spec (plan i))
  let S := special s x tag
  let av := fun t : Fin 4 → Fin n =>
    if S (t 1) then pick s p tag (t 0) (s (t 1) c) else A (t 0) (V (t 1))
  let B := fun t => send s p q tag (av t) (t 2) (t 3)
  let C := fun t => if S (t 1) then (if B t = q then y else s (t 1) c)
                    else emit s q x y (V (t 1)) (t 2) (B t)
  let r := fun t => selectEvent s (t 0) (av t) (B t) (C t)
  have data (t) : available s (av t) (B t) (C t) ∧
      (B t = p → av t = if C t = x then P (t 0) (t 3) else pick s p tag (t 0) (C t)) ∧
      (B t = q → av t = A (t 0) (C t)) := by
    let i := t 0
    let j := t 1
    by_cases sp : S (t 1)
    · have f : forcedAt s p tag (s j a) (s j c) := ⟨sp.1,j,rfl,h.left j sp.1,rfl⟩
      have eq : av t = pick s p tag i (s j c) := if_pos sp
      have alt : (av t = s i a ∧ tag (s i a) = none ∧ available s (s i a) p (s j c)) ∨
          forcedAt s p tag (av t) (s j c) := by
        rw [eq]
        unfold pick
        split
        · exact Or.inl ⟨rfl,by assumption⟩
        split
        · exact Or.inr (by assumption)
        have ex : ∃ v, forcedAt s p tag v (s j c) := ⟨_,f⟩
        rw [dif_pos ex]
        exact Or.inr (choose_spec ex)
      by_cases bq : B t = q
      · have ct : C t = y := by simp [C,sp,bq]
        rcases alt with ⟨ea,ti,_⟩|fa
        · rw [ct,bq,ea]
          exact ⟨h.normal i ti,fun e => False.elim (h.diff e.symm),fun _ => ((rows i).2.1 ti).symm⟩
        · exact False.elim (h.diff (by simpa [B,send,fa.1] using bq))
      · have ct : C t = s j c := by simp [C,sp,bq,j]
        have bp : B t = p := by
          suffices B t = p ∨ B t = q from this.resolve_right bq
          unfold B send
          split
          · exact Or.inl rfl
          · exact Or.inr rfl
          · split <;> simp
        rw [ct,bp,if_neg (show s j c ≠ x from sp.2)]
        refine ⟨?_,fun _ => eq,fun e => False.elim (h.diff e)⟩
        rcases alt with ⟨ea,_,ok⟩|fa
        · rw [ea]; exact ok
        · exact fa.2
    · have ea : av t = A (t 0) (V (t 1)) := if_neg sp
      have ec : C t = emit s q x y (V (t 1)) (t 2) (B t) := if_neg sp
      have base : available s (av t) (B t) (C t) ∧ (B t = p → av t = P (t 0) (t 3)) := by
        rw [ec]
        simp only [B,ea]
        exact (rows (t 0)).2.2.2.2 _ (hv (t 1)) (t 2) (t 3)
      refine ⟨base.1,?_,fun bq => by simpa [ec,emit,bq] using ea⟩
      intro bp
      split
      · exact base.2 bp
      next ne' =>
        have vy : V (t 1) = y := by
          apply Classical.byContradiction
          intro bad
          exact ne' (by simp [ec,emit,bp,h.diff,bad])
        rw [vy] at ea
        have ti : tag (s (t 0) a) = none := by
          apply Classical.byContradiction
          intro bad
          have ta : tag (A (t 0) y) = some true := (rows (t 0)).2.2.2.1 bad
          exact h.diff (by simpa [B,ea,send,ta] using bp.symm)
        have own := ea.trans ((rows (t 0)).2.1 ti)
        have ok := base.1
        rw [own,bp] at ok
        simp [pick,ti,ok,own]
  have spec (t) : s (r t) a = av t ∧ s (r t) b = B t ∧ s (r t) c = C t := by
    have ex := (data t).1
    unfold available at ex
    simp only [r,selectEvent,dif_pos ex]
    split
    · assumption
    · exact choose_spec ex
  have sides (t) : B t = p ∨ B t = q := by
    unfold B send
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
    · split <;> simp
  refine ⟨r,?_,?_⟩
  · intro i
    have ai : av (fun _ => i) = s i a := by
      by_cases sp : S i
      · have f : forcedAt s p tag (s i a) (s i c) := ⟨sp.1,i,rfl,h.left i sp.1,rfl⟩
        simp [av,sp,pick,f]
      · simpa [av,sp] using (rows i).1 sp
    have bi : B (fun _ => i) = s i b := by
      unfold B
      rw [ai]
      cases ti : tag (s i a) with
      | none =>
        rcases h.binary i with bp|bq
        · simp [send,ti,bp]
        · simp [send,ti,bq,h.diff.symm]
      | some v =>
        cases v with
        | false => simp [send,ti,(h.left i ti)]
        | true => simp [send,ti,(h.right i ti)]
    have ci : C (fun _ => i) = s i c := by
      unfold C
      rw [bi]
      by_cases sp : S i
      · simp [sp,h.left i sp.1,h.diff]
      · rcases h.binary i with bp|bq
        · by_cases t : tag (s i a) = some false
          · have cx : s i c = x := Classical.byContradiction fun bad => sp ⟨t,bad⟩
            simp [sp,emit,V,column,bp,h.diff,t,ne,cx]
          · simp [sp,emit,V,column,bp,h.diff,t]
        · simp [sp,emit,V,column,bq]
    simp [r,ai,bi,ci,selectEvent]
  · intro j t u lat par
    cases j with
    | a =>
      rw [(spec t).1,(spec u).1]
      simp only [av,lat 0 (Or.inl rfl),lat 1 (Or.inr rfl)]
    | b =>
      have ha := (spec t).1.symm.trans ((par a rfl).trans (spec u).1)
      rw [(spec t).2.1,(spec u).2.1]
      simp only [B,ha,lat 2 (Or.inl rfl),lat 3 (Or.inr rfl)]
    | c =>
      have hb := (spec t).2.1.symm.trans ((par b rfl).trans (spec u).2.1)
      rw [(spec t).2.2,(spec u).2.2]
      simp only [C,hb,lat 1 (Or.inl rfl),lat 2 (Or.inr rfl)]
    | d =>
      have hb := (spec t).2.1.symm.trans ((par b (Or.inl rfl)).trans (spec u).2.1)
      have hc := (spec t).2.2.symm.trans ((par c (Or.inr rfl)).trans (spec u).2.2)
      have row := lat 0 (Or.inl rfl)
      have zz := lat 3 (Or.inr rfl)
      have ha : av t = av u := by
        rcases sides t with bp|bq
        · rw [(data t).2.1 bp,(data u).2.1 (hb.symm.trans bp),row,zz,hc]
        · rw [(data t).2.2 bq,(data u).2.2 (hb.symm.trans bq),row,hc]
      simp only [r,row,ha,hb,hc]

theorem family_realizes (e : Fin n) (h : Family s p q x y tag) : Realizes E s :=
  ofTest E s e (family_test s p q x y tag h)

def bothTriangle (i : Fin 12) : Assignment (fun _ : Node => Fin 7) := fun node =>
  match node with
  | a | d => ([0,1,2,2,3,3,4,4,2,3,5,6] : List (Fin 7))[i.val]'(by exact i.isLt)
  | b => if i.val % 2 = 1 then 1 else 0
  | c => if i.val = 11 then 2 else if i.val ≥ 8 then 1 else 0

theorem bothTriangle_realizes : Realizes E (X := fun _ => Fin 7) bothTriangle := by
  apply family_realizes (X := fun _ => Fin 7) bothTriangle 0 1 0 0
    (fun v => if v = 0 ∨ v = 5 then some false else if v = 1 ∨ v = 6 then some true else none) 0
  constructor <;> (try unfold available) <;> decide +kernel

end Figure32a.Bilateral

namespace Figure32a.Routed
open ProfileTest Node Color Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

open Columns

-- none means flexible. The two other tags force p and q respectively.
structure Family (p q : X b) (x y : X c) (tag : X a → Option Bool) : Prop where
  diff : p ≠ q
  binary : ∀ i, s i b = p ∨ s i b = q
  left : ∀ i, tag (s i a) = some false → s i b = p
  right : ∀ i, tag (s i a) = some true → s i b = q
  lrep : ∃ l, tag l = some false ∧ available s l p x
  rrep : ∃ r, tag r = some true ∧ available s r q y
  route : ∀ i, tag (s i a) = none → ∃ v, available s (s i a) q v ∧
    (s i b = p → s i c ≠ x → v = y)
  bridge : ∀ i, tag (s i a) = none → s i b = q → s i c ≠ y → available s (s i a) p x
  extra : ∃ i, s i b = q ∧ s i c ≠ y

variable (p q : X b) (x y : X c) (tag : X a → Option Bool)

open Wide (special pick forcedAt)

open Bilateral (Row)

-- A p event at x may use any q partner. Other p events need the normal column.
noncomputable def dest (h : Family s p q x y tag) (extra : X c) (j : Fin n) :=
  if e : tag (s j a) = none then
    if s j b = q then s j c else choose (h.route j e)
  else column s q y tag extra j

theorem normal (h : Family s p q x y tag) (i : Fin n) (ti : tag (s i a) = none)
    (u : X c) (ok : available s (s i a) p u) (ne : u ≠ x) : available s (s i a) q y := by
  obtain ⟨j,aj,bj,cj⟩ := ok
  obtain ⟨v,hv,ev⟩ := h.route j (by rw [aj]; exact ti)
  rw [ev bj (fun e => ne (cj.symm.trans e)),aj] at hv
  exact hv

theorem plan_exists (h : Family s p q x y tag) (extra : X c) (ne : extra ≠ y) (i : Fin n) :
    ∃ A P, (¬ special s x tag i → A (dest s p q x y tag h extra i) = s i a) ∧
      (tag (s i a) = none → available s (s i a) q y → A y = s i a) ∧
      (tag (A y) ≠ some true → A y = s i a) ∧
      (tag (s i a) ≠ none → tag (A y) = some true) ∧
      Row s p q x y tag A P := by
  cases ti : tag (s i a) with
  | some t =>
    obtain ⟨l,hl,al⟩ := h.lrep
    obtain ⟨r,hr,ar⟩ := h.rrep
    have pair (u v : X a) (hu : tag u = some false) (hv : tag v = some true)
        (au : available s u p x) (av : available s v q y) :
        Row s p q x y tag (fun j => if j = y then v else u) (fun _ => u) := by
      intro j _ w z
      by_cases e : j = y
      · subst j
        simp [send,hv,emit,av,h.diff.symm]
      · simp [e,send,hu,emit,h.diff,au]
    cases t with
    | false =>
      have hb := h.left i ti
      by_cases hc : s i c = x
      · refine ⟨_,_,?_,?_,?_,?_,pair _ _ ti hr ⟨i,rfl,hb,hc⟩ ar⟩
        all_goals simp [dest,column,hb,h.diff,ti,ne,hr]; try grind
      · refine ⟨_,_,?_,?_,?_,?_,pair _ _ hl hr al ar⟩
        all_goals simp [special,hc,ti,hr]; try grind
    | true =>
      have hb := h.right i ti
      let A := fun v => if v = s i c then s i a else if v = y then r else l
      refine ⟨A,fun _ => l,?_,by simp,?_,?_,?_⟩
      · simp [A,dest,ti,column,hb]
      · by_cases e : y = s i c <;> simp [A,e,hr,ti]
      · by_cases e : y = s i c <;> simp [A,e,hr,ti]
      · intro v _ w z
        by_cases e : v = s i c
        · subst v
          have ok : available s (s i a) q (s i c) := ⟨i,rfl,hb,rfl⟩
          simp [A,send,ti,emit,ok,h.diff.symm]
        · by_cases ey : v = y
          · simp [A,ey,show y ≠ s i c by grind,send,hr,emit,ar,h.diff.symm]
          · simp [A,e,ey,send,hl,emit,h.diff,al]
  | none =>
    obtain ⟨r,hr,ar⟩ := h.rrep
    let good := fun v => ∃ j, s j b = q ∧ s j c = v
    let A := fun v => if available s (s i a) q v then s i a else
      if v = y then r else if e : good v then s (choose e) a else r
    refine ⟨A,fun z => s z a,?_,?_,?_,by simp,?_⟩
    · intro _
      have ok : available s (s i a) q (dest s p q x y tag h extra i) := by
        by_cases e : s i b = q
        · simp [dest,ti,e]; exact ⟨i,rfl,e,rfl⟩
        · simpa [dest,ti,e] using (choose_spec (h.route i ti)).1
      simp [A,ok]
    · intro _ ok
      simp [A,ok]
    · by_cases e : available s (s i a) q y <;> simp [A,e,hr]
    intro v hv w z
    have props : available s (A v) q v ∧ (tag (A v) = none →
        v ≠ y → available s (A v) p x) := by
      have ok : available s (A v) q v := by
        unfold A
        split
        · assumption
        split
        · subst v; exact ar
        next ne =>
          have ex : good v := hv.resolve_left ne
          rw [dif_pos ex]
          exact ⟨_,rfl,choose_spec ex⟩
      refine ⟨ok,?_⟩
      obtain ⟨j,aj,bj,cj⟩ := ok
      intro tj ne
      rw [← aj]
      exact h.bridge j (by rw [aj]; exact tj) bj (fun e => ne (cj.symm.trans e))
    by_cases lockedCase : tag (A v) ≠ none
    · have locked : tag (A v) = some true := by
        obtain ⟨j,aj,bj,_⟩ := props.1
        cases e : tag (A v) with
        | none => contradiction
        | some b' =>
          cases b' with
          | true => rfl
          | false => exact False.elim (h.diff ((h.left j (aj ▸ e)).symm.trans bj))
      simp [send,locked,emit,props.1,h.diff.symm]
    have free := Classical.byContradiction lockedCase
    by_cases req : w = z ∧ s z a = A v ∧ s z b = p
    · have e : send s p q tag (A v) w z = p := by simp [send,free,req]
      simp only [e,emit,if_neg h.diff]
      refine ⟨?_,fun _ => req.2.1.symm⟩
      split
      · rw [req.1]
        exact ⟨z,req.2.1,req.2.2,rfl⟩
      · exact props.2 free (by assumption)
    · have e : send s p q tag (A v) w z = q := by simp [send,free,req]
      simp [e,emit,h.diff.symm,props.1]

theorem family_test (h : Family s p q x y tag) : Test E s := by
  obtain ⟨k,bk,ne⟩ := h.extra
  let V := dest s p q x y tag h (s k c)
  have hv (j) : V j = y ∨ ∃ l, s l b = q ∧ s l c = V j := by
    unfold V dest
    split
    next tj =>
      split
      next e => exact Or.inr ⟨j,e,rfl⟩
      · obtain ⟨l,_,bl,cl⟩ := (choose_spec (h.route j tj)).1
        exact Or.inr ⟨l,bl,cl⟩
    · unfold column
      split
      next e => exact Or.inr ⟨j,e,rfl⟩
      · split
        · exact Or.inr ⟨k,bk,rfl⟩
        · exact Or.inl rfl
  let plan := plan_exists s p q x y tag h (s k c) ne
  let A := fun i => choose (plan i)
  let P := fun i => choose (choose_spec (plan i))
  have rows := fun i => choose_spec (choose_spec (plan i))
  let S := special s x tag
  let av := fun t : Fin 4 → Fin n =>
    if S (t 1) then pick s p tag (t 0) (s (t 1) c) else A (t 0) (V (t 1))
  let B := fun t => send s p q tag (av t) (t 2) (t 3)
  let C := fun t => if S (t 1) then (if B t = q then y else s (t 1) c)
                    else emit s q x y (V (t 1)) (t 2) (B t)
  let r := fun t => selectEvent s (t 0) (av t) (B t) (C t)
  have data (t) : available s (av t) (B t) (C t) ∧
      (B t = p → av t = if C t = x then P (t 0) (t 3) else pick s p tag (t 0) (C t)) ∧
      (B t = q → av t = A (t 0) (C t)) := by
    let i := t 0
    let j := t 1
    by_cases sp : S (t 1)
    · have f : forcedAt s p tag (s j a) (s j c) := ⟨sp.1,j,rfl,h.left j sp.1,rfl⟩
      have eq : av t = pick s p tag i (s j c) := if_pos sp
      have alt : (av t = s i a ∧ tag (s i a) = none ∧ available s (s i a) p (s j c)) ∨
          forcedAt s p tag (av t) (s j c) := by
        rw [eq]
        unfold pick
        split
        · exact Or.inl ⟨rfl,by assumption⟩
        split
        · exact Or.inr (by assumption)
        have ex : ∃ v, forcedAt s p tag v (s j c) := ⟨_,f⟩
        rw [dif_pos ex]
        exact Or.inr (choose_spec ex)
      by_cases bq : B t = q
      · have ct : C t = y := by simp [C,sp,bq]
        rcases alt with ⟨ea,ti,ok⟩|fa
        · have ny := normal s p q x y tag h i ti _ ok sp.2
          rw [ct,bq,ea]
          exact ⟨ny,fun e => False.elim (h.diff e.symm),fun _ => ((rows i).2.1 ti ny).symm⟩
        · exact False.elim (h.diff (by simpa [B,send,fa.1] using bq))
      · have ct : C t = s j c := by simp [C,sp,bq,j]
        have bp : B t = p := by
          suffices B t = p ∨ B t = q from this.resolve_right bq
          unfold B send
          split
          · exact Or.inl rfl
          · exact Or.inr rfl
          · split <;> simp
        rw [ct,bp,if_neg (show s j c ≠ x from sp.2)]
        refine ⟨?_,fun _ => eq,fun e => False.elim (h.diff e)⟩
        rcases alt with ⟨ea,_,ok⟩|fa
        · rw [ea]; exact ok
        · exact fa.2
    · have ea : av t = A (t 0) (V (t 1)) := if_neg sp
      have ec : C t = emit s q x y (V (t 1)) (t 2) (B t) := if_neg sp
      have base : available s (av t) (B t) (C t) ∧ (B t = p → av t = P (t 0) (t 3)) := by
        rw [ec]
        simp only [B,ea]
        exact (rows (t 0)).2.2.2.2 _ (hv (t 1)) (t 2) (t 3)
      refine ⟨base.1,?_,fun bq => by simpa [ec,emit,bq] using ea⟩
      intro bp
      split
      · exact base.2 bp
      next ne' =>
        have vy : V (t 1) = y := by
          apply Classical.byContradiction
          intro bad
          exact ne' (by simp [ec,emit,bp,h.diff,bad])
        rw [vy] at ea
        have ti : tag (s (t 0) a) = none := by
          apply Classical.byContradiction
          intro bad
          have ta : tag (A (t 0) y) = some true := (rows (t 0)).2.2.2.1 bad
          exact h.diff (by simpa [B,ea,send,ta] using bp.symm)
        have free : tag (A (t 0) y) ≠ some true := by
          intro e
          exact h.diff (by simpa [B,ea,send,e] using bp.symm)
        have own := ea.trans ((rows (t 0)).2.2.1 free)
        have ok := base.1
        rw [own,bp] at ok
        simp [pick,ti,ok,own]
  have spec (t) : s (r t) a = av t ∧ s (r t) b = B t ∧ s (r t) c = C t := by
    have ex := (data t).1
    unfold available at ex
    simp only [r,selectEvent,dif_pos ex]
    split
    · assumption
    · exact choose_spec ex
  have sides (t) : B t = p ∨ B t = q := by
    unfold B send
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
    · split <;> simp
  refine ⟨r,?_,?_⟩
  · intro i
    have ai : av (fun _ => i) = s i a := by
      by_cases sp : S i
      · have f : forcedAt s p tag (s i a) (s i c) := ⟨sp.1,i,rfl,h.left i sp.1,rfl⟩
        simp [av,sp,pick,f]
      · simpa [av,sp] using (rows i).1 sp
    have bi : B (fun _ => i) = s i b := by
      unfold B
      rw [ai]
      cases ti : tag (s i a) with
      | none =>
        rcases h.binary i with bp|bq
        · simp [send,ti,bp]
        · simp [send,ti,bq,h.diff.symm]
      | some v =>
        cases v with
        | false => simp [send,ti,(h.left i ti)]
        | true => simp [send,ti,(h.right i ti)]
    have ci : C (fun _ => i) = s i c := by
      unfold C
      rw [bi]
      by_cases sp : S i
      · simp [sp,h.left i sp.1,h.diff]
      · rcases h.binary i with bp|bq
        · by_cases t : tag (s i a) = some false
          · have cx : s i c = x := Classical.byContradiction fun bad => sp ⟨t,bad⟩
            simp [sp,emit,V,dest,column,bp,h.diff,t,ne,cx]
          · have ti : tag (s i a) = none := by
              cases e : tag (s i a) with
              | none => rfl
              | some v =>
                cases v with
                | false => contradiction
                | true => exact False.elim (h.diff (bp.symm.trans (h.right i e)))
            by_cases cx : s i c = x
            · simp [sp,emit,bp,h.diff,cx]
            · have ey := (choose_spec (h.route i ti)).2 bp cx
              have vy : V i = y := by unfold V dest; rw [dif_pos ti,if_neg (bp ▸ h.diff)]; exact ey
              simp [sp,emit,bp,h.diff,vy]
        · by_cases ti : tag (s i a) = none <;> simp [sp,emit,V,dest,column,bq,ti]
    simp [r,ai,bi,ci,selectEvent]
  · intro j t u lat par
    cases j with
    | a =>
      rw [(spec t).1,(spec u).1]
      simp only [av,lat 0 (Or.inl rfl),lat 1 (Or.inr rfl)]
    | b =>
      have ha := (spec t).1.symm.trans ((par a rfl).trans (spec u).1)
      rw [(spec t).2.1,(spec u).2.1]
      simp only [B,ha,lat 2 (Or.inl rfl),lat 3 (Or.inr rfl)]
    | c =>
      have hb := (spec t).2.1.symm.trans ((par b rfl).trans (spec u).2.1)
      rw [(spec t).2.2,(spec u).2.2]
      simp only [C,hb,lat 1 (Or.inl rfl),lat 2 (Or.inr rfl)]
    | d =>
      have hb := (spec t).2.1.symm.trans ((par b (Or.inl rfl)).trans (spec u).2.1)
      have hc := (spec t).2.2.symm.trans ((par c (Or.inr rfl)).trans (spec u).2.2)
      have row := lat 0 (Or.inl rfl)
      have zz := lat 3 (Or.inr rfl)
      have ha : av t = av u := by
        rcases sides t with bp|bq
        · rw [(data t).2.1 bp,(data u).2.1 (hb.symm.trans bp),row,zz,hc]
        · rw [(data t).2.2 bq,(data u).2.2 (hb.symm.trans bq),row,hc]
      simp only [r,row,ha,hb,hc]

theorem family_realizes (e : Fin n) (h : Family s p q x y tag) : Realizes E s :=
  ofTest E s e (family_test s p q x y tag h)

def disjoint (i : Fin 14) : Assignment (fun _ : Node => Fin 8) := fun node =>
  match node with
  | a | d => ([0,1,2,2,3,3,4,4,2,3,5,6,7,7] : List (Fin 8))[i.val]'(by exact i.isLt)
  | b => if i.val % 2 = 1 then 1 else 0
  | c => if i.val = 12 then 0 else if i.val = 13 then 3 else if i.val = 11 then 2 else if i.val ≥ 8 then 1 else 0

theorem disjoint_realizes : Realizes E (X := fun _ => Fin 8) disjoint := by
  apply family_realizes (X := fun _ => Fin 8) disjoint 0 1 0 0
    (fun v => if v = 0 ∨ v = 5 then some false else if v = 1 ∨ v = 6 then some true else none) 0
  constructor <;> (try unfold available) <;> decide +kernel

-- Both labels occur on both sides, but no q output works for both.
theorem no_common :
    let has := available (X := fun _ => Fin 8) disjoint
    has 4 0 0 ∧ has 4 1 0 ∧ has 7 0 0 ∧ has 7 1 3 ∧
      ¬ ∃ v, has 4 1 v ∧ has 7 1 v := by
  dsimp only [available]
  decide +kernel

end Figure32a.Routed

namespace Figure32a.Paste
open ProfileTest Node Classical
variable {X : Node → Type} {n : Nat} {K : Type} (s : Fin n → Assignment X)

-- Source V selects a block. Different blocks may share A when B agrees,
-- and may share BC when D agrees. There is no binary alphabet assumption.
theorem paste_test (key : Fin n → K) (proj : K → Fin n → Fin n)
    (fix : ∀ i, proj (key i) i = i)
    (inside : ∀ k i, key (proj k i) = k)
    (ab : ∀ i j, key i ≠ key j → s i a = s j a → s i b = s j b)
    (bcd : ∀ i j, key i ≠ key j → s i b = s j b → s i c = s j c → s i d = s j d)
    (blocks : ∀ k, Test E (fun i => s (proj k i))) : Test E s := by
  let R := fun k => choose (blocks k)
  let k := fun t : Fin 4 → Fin n => key (t 1)
  let r := fun t => proj (k t) (R (k t) t)
  have kr (t) : key (r t) = k t := inside _ _
  refine ⟨r,?_,?_⟩
  · intro i
    exact (choose_spec (blocks (key i))).1 i |>.trans (congrArg s (fix i))
  · intro j t u lat par
    by_cases eq : k t = k u
    · have rt : r t = proj (k u) (R (k u) t) := by simp only [r,eq]
      rw [rt] at par ⊢
      exact (choose_spec (blocks (k u))).2 j t u lat par
    · have diff : key (r t) ≠ key (r u) := by rw [kr,kr]; exact eq
      cases j with
      | a => exact False.elim (eq (congrArg key (lat 1 (Or.inr rfl))))
      | b => exact ab _ _ diff (par a rfl)
      | c => exact False.elim (eq (congrArg key (lat 1 (Or.inl rfl))))
      | d => exact bcd _ _ diff (par b (Or.inl rfl)) (par c (Or.inr rfl))

-- Move label 7's p output from 0 to 4. Its q output remains 3.
def separated (i : Fin 14) : Assignment (fun _ : Node => Fin 8) := fun j =>
  match j with
  | c => if i = 12 then 4 else Routed.disjoint i c
  | j => Routed.disjoint i j

def group (i : Fin 14) : Bool := decide (i.val ≥ 12)
def project (k : Bool) (i : Fin 14) : Fin 14 :=
  if group i = k then i else if k then 12 else 0

theorem separated_realizes : Realizes E (X := fun _ => Fin 8) separated := by
  apply ofTest E _ 0
  apply paste_test _ group project
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro k
  cases k
  · apply Routed.family_test (X := fun _ => Fin 8) _ 0 1 0 0
      (fun v => if v = 0 ∨ v = 5 then some false else if v = 1 ∨ v = 6 then some true else none)
    constructor <;> (try unfold Columns.available) <;> decide +kernel
  · apply toTest
    apply ProfileTest.commonB_realize (X := fun _ => Fin 8) _ 0 0
    intro i
    exact ⟨12,by revert i; decide +kernel,rfl⟩

-- No choice of reference outputs or tags rescues the old hypotheses.
theorem outside_routed (x y : Fin 8) (tag : Fin 8 → Option Bool) :
    ¬ Routed.Family (X := fun _ => Fin 8) separated 0 1 x y tag := by
  intro h
  have free : tag 7 = none := by
    cases e : tag 7 with
    | none => rfl
    | some v =>
      cases v with
      | false => exact False.elim ((by decide +kernel : separated 13 b ≠ 0) (h.left 13 e))
      | true => exact False.elim ((by decide +kernel : separated 12 b ≠ 1) (h.right 12 e))
  have only7 : ∀ i, separated i c = 4 ∨ separated i c = 3 → separated i a = 7 := by
    decide +kernel
  obtain ⟨l,hl,i,ai,_,ci⟩ := h.lrep
  obtain ⟨r,hr,j,aj,_,cj⟩ := h.rrep
  have nx : x ≠ 4 := by
    intro ex
    rw [← ai,only7 i (Or.inl (ci.trans ex)),free] at hl
    contradiction
  have ny : separated 13 c ≠ y := by
    intro ey
    rw [← aj,only7 j (Or.inr (cj.trans ey.symm)),free] at hr
    contradiction
  have on7 : ∀ k, separated k a = 7 → separated k b = 0 → separated k c = 4 := by
    decide +kernel
  obtain ⟨k,ak,bk,ck⟩ := h.bridge 13 free rfl ny
  exact nx (ck.symm.trans (on7 k ak bk))

end Figure32a.Paste

namespace Figure32a.Paste
open ProfileTest Node
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

-- Attach any number of flexible labels as a single block. No restrictions
-- on C within that block, even when different labels share BC and disagree on D.
theorem attach (part : X a → Bool) (base extra : Fin n)
    (hb : part (s base a) = false) (he : part (s extra a) = true)
    (q : X b) (partner : ∀ i, part (s i a) = true → ∃ j, s j a = s i a ∧ s j b = q)
    (boundary : ∀ i j, part (s i a) ≠ part (s j a) →
      s i b = s j b → s i c = s j c → s i d = s j d)
    (core : Realizes E (fun i => s (if part (s i a) then base else i))) :
    Realizes E s := by
  let key := fun i => part (s i a)
  let proj := fun k i => if k = true then (if key i then i else extra)
    else (if key i then base else i)
  have fix (i) : proj (key i) i = i := by cases e : key i <;> simp [proj,e]
  have inside (k i) : key (proj k i) = k := by
    have eb : key base = false := hb
    have ee : key extra = true := he
    cases k <;> cases e : key i <;> simp [proj,e,eb,ee]
  apply ofTest E _ base
  apply paste_test _ key proj fix inside (fun _ _ ne eq => False.elim (ne (congrArg part eq))) boundary
  intro k
  cases k with
  | false => exact toTest E _ core
  | true =>
    apply toTest
    apply commonB_realize _ extra q
    intro i
    obtain ⟨j,aj,bj⟩ := partner (proj true i) (inside true i)
    have ej : key j = true := (congrArg part aj).trans (inside true i)
    have fj := fix j
    rw [ej] at fj
    exact ⟨j,by rw [fj]; exact aj,by rw [fj]; exact bj⟩

end Figure32a.Paste

namespace Figure32a.OverlapUZ
open ProfileTest Node Classical
abbrev Labels8 := fun _ : Node => Fin 8

-- The same fourteen rows as Routed.disjoint except (7,0,0,7) becomes (7,0,1,7).
def target (i : Fin 14) : Assignment Labels8 := fun j =>
  match j with
  | c => if i = 12 then 1 else Routed.disjoint i c
  | j => Routed.disjoint i j

def row (u : Fin 4) : Fin 8 := if u = 0 then 1 else ⟨u.val + 1, by omega⟩

def label (u : Fin 4) (v : Fin 5) : Fin 8 :=
  match v.val with
  | 0 => row u
  | 1 => if u = 0 then 0 else 3
  | 2 => 6
  | 3 => if u = 1 then 2 else 5
  | _ => if u = 1 then 7 else 5

def request (z : Fin 5) : Fin 8 :=
  if z = 4 then 7 else ⟨z.val + 1, by omega⟩

def side (l : Fin 8) (z : Fin 5) : Fin 8 :=
  if l = 0 ∨ l = 5 then 0 else if l = 1 ∨ l = 6 then 1 else
  if l = request z then 0 else 1

def output (b' : Fin 8) (v : Fin 5) : Fin 8 :=
  if b' = 0 then (if v.val ≥ 3 then 1 else 0) else
  match v.val with
  | 1 => 1
  | 2 => 2
  | 4 => 3
  | _ => 0

-- D has no access to A or V.
def decode (u : Fin 4) (z : Fin 5) (b' c' : Fin 8) : Fin 8 :=
  if b' = 0 then
    if c' = 0 then (if u = 0 then 0 else request z)
    else if u = 1 then (if z = 4 then 7 else 2) else 5
  else match c'.val with
    | 0 => row u
    | 1 => 3
    | 2 => 6
    | _ => 7

def run (u : Fin 4) (v z : Fin 5) : Assignment Labels8 :=
  let l := label u v
  let b' := side l z
  let c' := output b' v
  fun j => match j with
    | a => l
    | b => b'
    | c => c'
    | d => decode u z b' c'

def matchesRow (u : Fin 4) (v z : Fin 5) (i : Fin 14) : Prop :=
  run u v z a = target i a ∧ run u v z b = target i b ∧
  run u v z c = target i c ∧ run u v z d = target i d

theorem inside : ∀ u v z, ∃ i, matchesRow u v z i := by
  unfold matchesRow
  decide +kernel

theorem covers : ∀ i, ∃ u v z, matchesRow u v z i := by
  unfold matchesRow
  decide +kernel

theorem equal_row {u v z i} (h : matchesRow u v z i) : run u v z = target i := by
  funext j
  cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

-- Use a singleton W. The response functions read only their E inputs.
theorem overlap_realizes : Realizes E target := by
  let H : Fin 4 → Type := fun l => match l.val with
    | 0 => Fin 4
    | 2 => Fin 1
    | _ => Fin 5
  let out : Grid H → Assignment Labels8 := fun t => run (t 0) (t 1) (t 3)
  let f : (i : Node) → Input E H Labels8 i → Labels8 i := fun i =>
    match i with
    | a => fun x => label (x.1 ⟨0,Or.inl rfl⟩) (x.1 ⟨1,Or.inr rfl⟩)
    | b => fun x => side (x.2 ⟨a,rfl⟩) (x.1 ⟨3,Or.inr rfl⟩)
    | c => fun x => output (x.2 ⟨b,rfl⟩) (x.1 ⟨1,Or.inl rfl⟩)
    | d => fun x => decode (x.1 ⟨0,Or.inl rfl⟩) (x.1 ⟨3,Or.inr rfl⟩)
        (x.2 ⟨b,Or.inl rfl⟩) (x.2 ⟨c,Or.inr rfl⟩)
  refine ⟨H,out,f,?_,?_,?_⟩
  · intro t i
    cases i <;> rfl
  · intro t
    obtain ⟨i,h⟩ := inside (t 0) (t 1) (t 3)
    exact ⟨i,equal_row h⟩
  · intro i
    obtain ⟨u,v,z,h⟩ := covers i
    let t : Grid H := fun l => match l with
      | 0 => u
      | 1 => v
      | 2 => (0 : Fin 1)
      | 3 => z
    exact ⟨t,equal_row h⟩

-- With BC and U fixed, Z distinguishes D=2 from D=7.
-- At fixed Z, changing U changes D from 2 to 5. V is hidden from D.
theorem collision :
    matchesRow 1 3 1 8 ∧ matchesRow 1 4 4 12 ∧ matchesRow 0 3 1 10 := by
  unfold matchesRow
  decide +kernel

end Figure32a.OverlapUZ

namespace Figure32a.Refine
open ProfileTest Node Classical
variable {X Y : Node → Type} {n m : Nat}

-- A and D share the refined event index through U. The other three
-- sources and the original response table operate on projected indices.
theorem lift_support (s : Fin n → Assignment X) (t : Fin m → Assignment Y)
    (e : Fin m) (base : Realizes E s)
    (recover : ∀ i j, s i b = s j b → s i c = s j c → s i d = s j d → s i a = s j a)
    (proj : Fin m → Fin n) (refineA : Fin m → X a → Y a)
    (coarse : Y a → X a) (left : ∀ i v, coarse (refineA i v) = v)
    (diagA : ∀ i, refineA i (s (proj i) a) = t i a)
    (encB : X b → Y b) (encC : X c → Y c)
    (ib : ∀ x y, encB x = encB y → x = y) (ic : ∀ x y, encC x = encC y → x = y)
    (diagB : ∀ i, encB (s (proj i) b) = t i b)
    (diagC : ∀ i, encC (s (proj i) c) = t i c)
    (full : ∀ i j, Columns.available t (refineA i (s j a)) (encB (s j b)) (encC (s j c))) :
    Realizes E t := by
  obtain ⟨r,diag,locality⟩ := toTest E s base
  let old := fun u : Fin 4 → Fin m => fun l => proj (u l)
  let j := fun u => r (old u)
  let A := fun u => refineA (u 0) (s (j u) a)
  let B := fun u => encB (s (j u) b)
  let C := fun u => encC (s (j u) c)
  let R := fun u => Color.selectEvent t (u 0) (A u) (B u) (C u)
  have spec (u) : t (R u) a = A u ∧ t (R u) b = B u ∧ t (R u) c = C u := by
    have ok : ∃ l, t l a = A u ∧ t l b = B u ∧ t l c = C u := full (u 0) (j u)
    simp only [R,Color.selectEvent,dif_pos ok]
    split
    · assumption
    · exact choose_spec ok
  apply ofTest E t e
  refine ⟨R,?_,?_⟩
  · intro i
    have eq : s (j (fun _ => i)) = s (proj i) := diag (proj i)
    simp [R,A,B,C,eq,diagA,diagB,diagC,Color.selectEvent]
  · intro node u v lat par
    have src : ∀ l, E.reads node l → old u l = old v l :=
      fun l h => congrArg proj (lat l h)
    cases node with
    | a =>
      have ha : s (j u) a = s (j v) a :=
        locality a _ _ src (fun _ h => False.elim h)
      rw [(spec u).1,(spec v).1]
      simp only [A,ha,lat 0 (Or.inl rfl)]
    | b =>
      have eq := (spec u).1.symm.trans ((par a rfl).trans (spec v).1)
      have ha : s (j u) a = s (j v) a := by simpa [A,left] using congrArg coarse eq
      rw [(spec u).2.1,(spec v).2.1]
      apply congrArg encB
      exact locality b _ _ src (by intro l h; change l = a at h; subst l; exact ha)
    | c =>
      have hb := ib _ _ ((spec u).2.1.symm.trans ((par b rfl).trans (spec v).2.1))
      rw [(spec u).2.2,(spec v).2.2]
      apply congrArg encC
      exact locality c _ _ src (by intro l h; change l = b at h; subst l; exact hb)
    | d =>
      have hb := ib _ _ ((spec u).2.1.symm.trans ((par b (Or.inl rfl)).trans (spec v).2.1))
      have hc := ic _ _ ((spec u).2.2.symm.trans ((par c (Or.inr rfl)).trans (spec v).2.2))
      have hd : s (j u) d = s (j v) d := by
        apply locality d _ _ src
        intro l h
        change l = b ∨ l = c at h
        rcases h with rfl|rfl
        · exact hb
        · exact hc
      have ha := recover _ _ hb hc hd
      simp only [R,A,B,C,lat 0 (Or.inl rfl),ha,hb,hc]

open OverlapUZ

def alphabet (k : Nat) : Node → Type
  | a | d => Fin 8 × Fin k
  | b | c => Fin 8

def original {k : Nat} (i : Fin (14*k)) : Fin 14 := ⟨i.val % 14, by omega⟩
def copyId {k : Nat} (i : Fin (14*k)) : Fin k := ⟨i.val / 14, by omega⟩
def pack {k : Nat} (i : Fin 14) (h : Fin k) : Fin (14*k) :=
  ⟨i.val + 14*h.val, by omega⟩

def copies (k : Nat) (i : Fin (14*k)) : Assignment (alphabet k) := fun node =>
  match node with
  | a => (target (original i) a,copyId i)
  | b => target (original i) b
  | c => target (original i) c
  | d => (target (original i) d,copyId i)

theorem unpack {k : Nat} (i : Fin 14) (h : Fin k) :
    original (pack i h) = i ∧ copyId (pack i h) = h := by
  constructor <;> apply Fin.ext <;> simp only [original,copyId,pack] <;> omega

theorem arbitrary_overlap (k : Nat) (pos : 0 < k) : Realizes E (copies k) := by
  apply lift_support target (copies k) (pack 0 ⟨0,pos⟩) overlap_realizes
    _ original (fun i v => (v,copyId i)) Prod.fst (fun _ _ => rfl) (fun _ => rfl)
    id id (fun _ _ h => h) (fun _ _ h => h) (fun _ => rfl) (fun _ => rfl)
  · intro i j
    exact ⟨pack j (copyId i),by simp [copies,(unpack j (copyId i)).1,(unpack j (copyId i)).2]; exact ⟨rfl,rfl,rfl⟩⟩
  · decide +kernel

-- An explicit injection of k distinct A and D labels at the very same BC.
theorem shared_pair (k : Nat) (h : Fin k) :
    copies k (pack 12 h) a = ((7 : Fin 8),h) ∧
    copies k (pack 12 h) b = (0 : Fin 8) ∧
    copies k (pack 12 h) c = (1 : Fin 8) ∧
    copies k (pack 12 h) d = ((7 : Fin 8),h) := by
  simp only [copies,(unpack 12 h).1,(unpack 12 h).2]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Figure32a.Refine

namespace Figure32a.RowSplit
open ProfileTest Node

abbrev alphabet (L B C : Type) : Node → Type
  | a | d => L
  | b => B
  | c => C

def event {L B C : Type} (l : L) (y : B) (x : C) : Assignment (alphabet L B C) :=
  fun node => match node with
    | a | d => l
    | b => y
    | c => x

section
variable {U V W Z A B C L : Type}
    (la : U → V → A) (sb : A → W → Z → B) (oc : B → V → W → C)
    (splitA : U → A → L)

-- The refined support is exactly the union of the rows assigned to each child.
def imageRow (u : U) (v : V) (w : W) (z : Z) : Assignment (alphabet L B C) :=
  let l := la u v
  let y := sb l w z
  event (splitA u l) y (oc y v w)

theorem realizes {n : Nat} (s : Fin n → Assignment (alphabet L B C))
    (decode : U → Z → B → C → A) (forget : L → A)
    (left : ∀ u l, forget (splitA u l) = l)
    (recovers : ∀ u v w z, let y := sb (la u v) w z;
                            decode u z y (oc y v w) = la u v)
    (inside : ∀ u v w z, ∃ i, imageRow la sb oc splitA u v w z = s i)
    (cover : ∀ i, ∃ u v w z, imageRow la sb oc splitA u v w z = s i) :
    Realizes E s := by
  let H : Fin 4 → Type := fun l => match l.val with
    | 0 => U
    | 1 => V
    | 2 => W
    | _ => Z
  let out : Grid H → Assignment (alphabet L B C) :=
    fun t => imageRow la sb oc splitA (t 0) (t 1) (t 2) (t 3)
  let f : (i : Node) → Input E H (alphabet L B C) i → alphabet L B C i := fun i =>
    match i with
    | a => fun x =>
      let u := x.1 ⟨0,Or.inl rfl⟩
      splitA u (la u (x.1 ⟨1,Or.inr rfl⟩))
    | b => fun x => sb (forget (x.2 ⟨a,rfl⟩)) (x.1 ⟨2,Or.inl rfl⟩) (x.1 ⟨3,Or.inr rfl⟩)
    | c => fun x => oc (x.2 ⟨b,rfl⟩) (x.1 ⟨1,Or.inl rfl⟩) (x.1 ⟨2,Or.inr rfl⟩)
    | d => fun x =>
      let u := x.1 ⟨0,Or.inl rfl⟩
      splitA u (decode u (x.1 ⟨3,Or.inr rfl⟩) (x.2 ⟨b,Or.inl rfl⟩) (x.2 ⟨c,Or.inr rfl⟩))
  refine ⟨H,out,f,?_,fun t => inside (t 0) (t 1) (t 2) (t 3),?_⟩
  · intro t i
    cases i with
    | a => rfl
    | b => exact congrArg (fun l => sb l (t 2) (t 3)) (left (t 0) (la (t 0) (t 1)))
    | c => rfl
    | d => exact congrArg (splitA (t 0)) (recovers (t 0) (t 1) (t 2) (t 3))
  · intro i
    obtain ⟨u,v,w,z,h⟩ := cover i
    let t : Grid H := fun l => match l with
      | 0 => u
      | 1 => v
      | 2 => w
      | 3 => z
    exact ⟨t,h⟩

end

open OverlapUZ
abbrev Child := Fin 8 × Bool
abbrev Visible := alphabet Child (Fin 8) (Fin 8)

def child (u : Fin 4) (l : Fin 8) : Child := (l, decide (l = 3 ∧ u ≠ 2))

-- Keep the old 14 events and add two with a new child of label 3.
def refined (i : Fin 16) : Assignment Visible :=
  if i.val < 14 then
    let j : Fin 14 := ⟨i.val % 14, by omega⟩
    event (target j a,false) (target j b) (target j c)
  else if i.val = 14 then event (3,true) 0 0 else event (3,true) 1 1

def hit (u : Fin 4) (v z : Fin 5) (i : Fin 16) : Prop :=
  let l := label u v
  let y := side l z
  child u l = refined i a ∧ y = refined i b ∧ output y v = refined i c

theorem exact_hit {u v z i} (h : hit u v z i) :
    imageRow label (fun l (_ : Unit) => side l) (fun y v _ => output y v) child u v () z =
    refined i := by
  have ad : refined i a = refined i d := by
    unfold refined
    split
    · rfl
    · split <;> rfl
  funext j
  cases j with
  | a => exact h.1
  | b => exact h.2.1
  | c => exact h.2.2
  | d => exact h.1.trans ad

theorem refined_realizes : Realizes E refined := by
  apply realizes label (fun l (_ : Unit) => side l) (fun y v _ => output y v)
    child refined decode Prod.fst (fun _ _ => rfl)
  · intro u v _ z
    obtain ⟨i,h⟩ := inside u v z
    have ad : ∀ j, target j d = target j a := by decide +kernel
    exact h.2.2.2.trans ((ad i).trans h.1.symm)
  · have allRows : ∀ u v z, ∃ i, hit u v z i := by unfold hit; decide +kernel
    intro u v _ z
    obtain ⟨i,h⟩ := allRows u v z
    exact ⟨i,exact_hit h⟩
  · have allEvents : ∀ i, ∃ u v z, hit u v z i := by unfold hit; decide +kernel
    intro i
    obtain ⟨u,v,z,h⟩ := allEvents i
    exact ⟨u,v,(),z,exact_hit h⟩

theorem distinct_supports :
    let has := Columns.available refined
    has (3,false) 0 0 ∧ has (3,true) 0 0 ∧
    has (3,false) 1 1 ∧ has (3,true) 1 1 ∧
    has (3,false) 1 0 ∧ ¬ has (3,true) 1 0 := by
  dsimp only [Columns.available]
  decide +kernel

end Figure32a.RowSplit

namespace Figure32a.Prescribed
open ProfileTest Node RowSplit

inductive Menu where
  | p | q | r | pq | pr | qr | pqr
inductive Lab (K : Type) where
  | zero | one | two | four | five | six | seven | kid (k : K)
  deriving DecidableEq
inductive Row (K : Type) where
  | base | second | fourth | own (k : K)
inductive Col where
  | normal | extra | sixC | special | last

open Menu Lab Row Col
variable {K : Type} [DecidableEq K] (m : K → Menu) (r0 : K)

def pairs : Menu → List (Nat × Nat)
  | p => [(0,0)]
  | q => [(1,0)]
  | r => [(1,1)]
  | pq => [(0,0),(1,0)]
  | pr => [(0,0),(1,1)]
  | qr => [(1,0),(1,1)]
  | pqr => [(0,0),(1,0),(1,1)]

def allowed : Lab K → List (Nat × Nat)
  | zero => [(0,0)]
  | one => [(1,0)]
  | two => [(0,0),(1,0),(0,1)]
  | four => [(0,0),(1,0)]
  | five => [(0,1)]
  | six => [(1,2)]
  | seven => [(0,1),(1,3)]
  | kid k => pairs (m k)

def atA : Row K → Col → Lab K
  | base, normal => one
  | second, normal => two
  | fourth, normal => four
  | own k, normal => match m k with
    | r | pr => one
    | _ => kid k
  | base, extra => zero
  | own k, extra => match m k with
    | q | pq => kid r0
    | _ => kid k
  | _, extra => kid r0
  | _, sixC => six
  | second, special => two
  | second, last => seven
  | _, _ => five

def atB (l : Lab K) (_ : Unit) (z : Option (Lab K)) : Nat :=
  let request := if z = some l then 0 else 1
  match l with
  | zero | five => 0
  | one | six => 1
  | kid k => match m k with
    | p => 0
    | q | r | qr => 1
    | _ => request
  | _ => request

def atC (y : Nat) (v : Col) (_ : Unit) : Nat :=
  match y,v with
  | 0, special | 0, last => 1
  | 0, _ => 0
  | _, extra => 1
  | _, sixC => 2
  | _, last => 3
  | _, _ => 0

def atD (u : Row K) (z : Option (Lab K)) (y x : Nat) : Lab K :=
  match y,x with
  | 0,0 => match u with
    | base => zero
    | own k => match m k with
      | p => kid k
      | _ => z.getD zero
    | _ => z.getD zero
  | 0,_ => match u with
    | second => if z = some seven then seven else two
    | _ => five
  | _,0 => atA m r0 u normal
  | _,1 => atA m r0 u extra
  | _,2 => six
  | _,_ => seven

def Good (u : Row K) (v : Col) (z : Option (Lab K)) :=
  let l := atA m r0 u v
  let y := atB m l () z
  let x := atC y v ()
  (y,x) ∈ allowed m l ∧ atD m r0 u z y x = l

theorem good (hr : (1,1) ∈ pairs (m r0)) (u : Row K) (v : Col) (z : Option (Lab K)) :
    Good m r0 u v z := by
  have fallback (i : Row K) (h : atA m r0 i extra = kid r0)
      (hz : atD m r0 i z 0 0 = z.getD zero) : Good m r0 i extra z := by
    unfold Good
    simp only [h]
    cases e : m r0 <;> simp [e,pairs] at hr
    all_goals by_cases ez : z = some (kid r0) <;>
      simp only [atB,e,if_pos,ez,atC,allowed,pairs] <;>
      first | (simp [atD,h]; done) | (subst z; simp_all only [Option.getD_some,List.mem_cons,List.not_mem_nil,true_or, and_self])
  cases u with
  | base => cases v <;> simp [Good,atA,atB,atC,atD,allowed]
  | second =>
    cases v
    · by_cases e : z = some two <;> simp [Good,atA,atB,atC,atD,allowed,e]
    · exact fallback _ rfl rfl
    · simp [Good,atA,atB,atC,atD,allowed]
    · by_cases e : z = some two <;> simp [Good,atA,atB,atC,atD,allowed,e]
    · by_cases e : z = some seven <;> simp [Good,atA,atB,atC,atD,allowed,e]
  | fourth =>
    cases v
    · by_cases e : z = some four <;> simp [Good,atA,atB,atC,atD,allowed,e]
    · exact fallback _ rfl rfl
    all_goals simp [Good,atA,atB,atC,atD,allowed]
  | own k =>
    cases v
    · cases e : m k <;> by_cases ez : z = some (kid k) <;>
        simp [Good,atA,atB,atC,atD,allowed,e,ez,pairs]
    · cases e : m k
      case q | pq => exact fallback _ (by simp [atA,e]) (by simp [atD,e])
      all_goals by_cases ez : z = some (kid k) <;>
        simp [Good,atA,atB,atC,atD,allowed,e,ez,pairs]
    all_goals simp [Good,atA,atB,atC,atD,allowed]

def Reach (l : Lab K) (yx : Nat × Nat) :=
  ∃ u v z, atA m r0 u v = l ∧ atB m l () z = yx.1 ∧ atC yx.1 v () = yx.2

theorem reaches (l : Lab K) (yx : Nat × Nat) (h : yx ∈ allowed m l) :
    Reach m r0 l yx := by
  cases l with
  | zero =>
    simp [allowed] at h
    subst yx
    exact ⟨base,extra,none,rfl,rfl,rfl⟩
  | one =>
    simp [allowed] at h
    subst yx
    exact ⟨base,normal,none,rfl,rfl,rfl⟩
  | two =>
    simp [allowed] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨second,normal,some two,rfl,by simp [atB],rfl⟩
    · exact ⟨second,normal,none,rfl,by simp [atB],rfl⟩
    · exact ⟨second,special,some two,rfl,by simp [atB],rfl⟩
  | four =>
    simp [allowed] at h
    rcases h with rfl|rfl
    · exact ⟨fourth,normal,some four,rfl,by simp [atB],rfl⟩
    · exact ⟨fourth,normal,none,rfl,by simp [atB],rfl⟩
  | five =>
    simp [allowed] at h
    subst yx
    exact ⟨base,special,none,rfl,rfl,rfl⟩
  | six =>
    simp [allowed] at h
    subst yx
    exact ⟨base,sixC,none,rfl,rfl,rfl⟩
  | seven =>
    simp [allowed] at h
    rcases h with rfl|rfl
    · exact ⟨second,last,some seven,rfl,by simp [atB],rfl⟩
    · exact ⟨second,last,none,rfl,by simp [atB],rfl⟩
  | kid k =>
    have hp (ok : (0,0) ∈ pairs (m k)) : Reach m r0 (kid k) (0,0) := by
      refine ⟨own k, if (1,1) ∈ pairs (m k) then extra else normal,some (kid k),?_⟩
      cases e : m k <;> simp [e,pairs] at ok <;> simp [atA,atB,atC,e,pairs]
    have hq (ok : (1,0) ∈ pairs (m k)) : Reach m r0 (kid k) (1,0) := by
      refine ⟨own k,normal,none,?_⟩
      cases e : m k <;> simp [e,pairs] at ok <;> simp [atA,atB,atC,e]
    have hr (ok : (1,1) ∈ pairs (m k)) : Reach m r0 (kid k) (1,1) := by
      refine ⟨own k,extra,none,?_⟩
      cases e : m k <;> simp [e,pairs] at ok <;> simp [atA,atB,atC,e]
    change yx ∈ pairs (m k) at h
    have cases3 : yx = (0,0) ∨ yx = (1,0) ∨ yx = (1,1) := by
      cases e : m k <;> simp [e,pairs] at h <;> grind
    rcases cases3 with rfl|rfl|rfl
    · exact hp h
    · exact hq h
    · exact hr h

abbrev X (K : Type) := alphabet (Lab K) Nat Nat

theorem prescribed_realizes {n : Nat} (s : Fin n → Assignment (X K))
    (hr : (1,1) ∈ pairs (m r0))
    (valid : ∀ i, (s i b,s i c) ∈ allowed m (s i a))
    (complete : ∀ l y x, (y,x) ∈ allowed m l → Columns.available s l y x) :
    Realizes E s := by
  let t := fun i => event (s i a) (s i b) (s i c)
  have old : Realizes E t := by
    apply RowSplit.realizes (atA m r0) (atB m) atC (fun _ => id) t (atD m r0) id
      (fun _ _ => rfl)
    · intro u v w z
      exact (good m r0 hr u v z).2
    · intro u v w z
      obtain ⟨i,ha,hb,hc⟩ := complete _ _ _ (good m r0 hr u v z).1
      exact ⟨i,by simp only [t,ha,hb,hc]; rfl⟩
    · intro i
      obtain ⟨u,v,z,ha,hb,hc⟩ := reaches m r0 _ _ (valid i)
      exact ⟨u,v,(),z,by simp only [imageRow,ha,hb,hc,t,id]⟩
  obtain ⟨i,_⟩ := complete zero 0 0 (by simp [allowed])
  apply Refine.lift_support t s i old (fun _ _ _ _ hd => hd) id (fun _ => id) id
    (fun _ _ => rfl) (fun _ => rfl) id id (fun _ _ h => h) (fun _ _ h => h)
    (fun _ => rfl) (fun _ => rfl)
  intro _ j
  exact ⟨j,rfl,rfl,rfl⟩

end Figure32a.Prescribed

namespace Figure32a.Five
open ProfileTest Node RowSplit Columns

-- p=0 and q=1. Each list contains the ten target ABC triples.
abbrev Triple := Nat × Nat × Nat
def pattern (i : Fin 5) : List Triple :=
  match i.val with
  | 0 => [(0,0,0),(1,1,0),(2,0,0),(2,1,0),(3,0,0),(3,0,1),(3,1,0),(4,0,0),(4,0,2),(4,1,1)]
  | 1 => [(0,0,0),(1,1,0),(2,0,0),(2,1,0),(3,0,1),(3,0,2),(3,1,0),(4,0,0),(4,0,1),(4,1,1)]
  | 2 => [(0,0,0),(1,1,0),(2,0,1),(2,1,0),(3,0,0),(3,0,2),(3,1,0),(4,0,0),(4,0,1),(4,1,1)]
  | 3 => [(0,0,0),(1,1,0),(2,0,1),(2,1,0),(3,0,1),(3,0,2),(3,1,0),(4,0,0),(4,0,1),(4,1,1)]
  | _ => [(0,0,0),(1,1,0),(2,0,0),(2,0,1),(2,1,0),(3,0,0),(3,1,1),(4,0,0),(4,0,2),(4,1,1)]

-- Flat response tables in lexicographic input order, last input fastest.
structure Table where
  labels : List Nat
  sides : List Nat
  outputs : List Nat
  decoder : List Nat

def witness (i : Fin 5) : Table :=
  match i.val with
  | 0 =>
    ⟨[0,1,4,4,2,4,4,3,4],
     [0,0,0,0,1,1,1,1,1,1,1,0,0,0,1,0,0,1,1,1],
     [0,0,1,0,2,0,1,1,0,0,1,1],
     [0,0,4,2,4,3,3,3,3,3,3,3,4,4,4,4,4,4,1,1,2,2,3,1,4,4,4,4,4,4,0,0,0,0,0,0]⟩
  | 1 =>
    ⟨[0,0,3,2,2,4,1,4,4],
     [0,0,0,0,1,1,1,1,0,1,0,0,0,1,0,0,0,0,1,1],
     [0,0,0,0,1,2,0,0,0,1,0,1],
     [0,0,2,2,4,4,3,3,4,4,4,4,3,3,3,3,3,3,3,3,2,2,1,1,4,4,4,4,4,4,0,0,0,0,0,0]⟩
  | 2 =>
    ⟨[0,1,4,4,1,4,3,3,2],
     [0,0,0,0,1,1,1,1,0,0,0,1,0,0,1,0,1,1,0,0],
     [0,0,0,2,1,1,1,0,0,0,1,0],
     [0,0,4,4,3,3,4,4,4,4,2,2,3,3,3,3,3,3,1,1,1,1,3,2,4,4,4,4,4,4,0,0,0,0,0,0]⟩
  | 3 =>
    ⟨[0,3,4,4,2,4,4,1,4],
     [0,0,0,0,1,1,1,1,1,0,1,1,1,0,0,0,0,1,1,1],
     [0,0,1,2,1,0,1,1,0,0,1,1],
     [0,0,4,4,4,4,4,3,4,2,4,3,3,3,4,3,3,3,3,4,2,2,1,1,4,4,4,4,4,4,0,0,0,0,0,0]⟩
  | _ =>
    ⟨[0,1,4,3,2,3,4,2,4],
     [0,0,0,0,1,1,1,1,0,0,1,0,1,1,0,1,0,1,1,1],
     [0,0,1,0,2,0,1,1,0,0,1,1],
     [0,0,3,2,4,2,2,4,2,2,2,2,4,4,4,4,4,4,1,1,2,1,2,4,4,4,3,3,4,4,0,0,0,0,0,0]⟩

def Table.la (t : Table) (u v : Fin 3) := t.labels.getD (3*u.val + v.val) 0
def Table.sb (t : Table) (l : Nat) (w z : Fin 2) :=
  t.sides.getD (4*l + 2*w.val + z.val) 0
def Table.oc (t : Table) (y : Nat) (v : Fin 3) (w : Fin 2) :=
  t.outputs.getD (6*y + 2*v.val + w.val) 0
def Table.dec (t : Table) (u : Fin 3) (z : Fin 2) (y x : Nat) :=
  t.decoder.getD (18*y + 6*x + 2*u.val + z.val) 0

def Table.abc (t : Table) (u v : Fin 3) (w z : Fin 2) : Triple :=
  let l := t.la u v
  let y := t.sb l w z
  (l,y,t.oc y v w)

theorem safe_decode : ∀ i : Fin 5, ∀ u v w z,
    let t := witness i
    let x := t.abc u v w z
    x ∈ pattern i ∧ t.dec u z x.2.1 x.2.2 = x.1 := by
  decide +kernel

theorem all_hit : ∀ i : Fin 5, ∀ x ∈ pattern i, ∃ u v w z, (witness i).abc u v w z = x := by
  decide +kernel

def visible (D : Type) : Node → Type
  | a | b | c => Nat
  | d => D

-- No condition on D. Multiple events may have the same ABC.
theorem five_realizes {D : Type} {n : Nat} (i : Fin 5)
    (s : Fin n → Assignment (visible D))
    (valid : ∀ j, (s j a,s j b,s j c) ∈ pattern i)
    (full : ∀ l y x, (l,y,x) ∈ pattern i → available s l y x) :
    Realizes E s := by
  let t := witness i
  let copy := fun j => event (s j a) (s j b) (s j c)
  have old : Realizes E copy := by
    apply RowSplit.realizes t.la t.sb t.oc (fun _ => id) copy t.dec id (fun _ _ => rfl)
    · intro u v w z
      exact (safe_decode i u v w z).2
    · intro u v w z
      obtain ⟨j,ha,hb,hc⟩ := full _ _ _ (safe_decode i u v w z).1
      exact ⟨j,by simp only [copy,ha,hb,hc]; rfl⟩
    · intro j
      obtain ⟨u,v,w,z,h⟩ := all_hit i _ (valid j)
      refine ⟨u,v,w,z,?_⟩
      exact congrArg (fun x : Triple => event x.1 x.2.1 x.2.2) h
  have first : ∀ k, (0,0,0) ∈ pattern k := by decide +kernel
  obtain ⟨e,_⟩ := full 0 0 0 (first i)
  apply Refine.lift_support copy s e old (fun _ _ _ _ hd => hd) id (fun _ => id) id
    (fun _ _ => rfl) (fun _ => rfl) id id (fun _ _ h => h) (fun _ _ h => h)
  all_goals first | exact fun _ => rfl | exact fun _ j => ⟨j,rfl,rfl,rfl⟩

end Figure32a.Five

namespace Figure32a.Compatible
open ProfileTest Node RowSplit Columns Classical
variable {A B C V W Z D : Type} (side : A → W → Z → B) (emit : B → V → W → C)
    (allowed : A → B → C → Prop)

-- One row is one possible state of U. A signature records precisely what
-- D can observe beyond U. V and W may differ between the two cells.
def shows (r : V → A) (v : V) (w : W) (z : Z) (b' : B) (c' : C) :=
  side (r v) w z = b' ∧ emit b' v w = c'

def CompatibleRow (r : V → A) : Prop :=
  (∀ v w z, let y := side (r v) w z;
             allowed (r v) y (emit y v w)) ∧
  ∀ v w v' w' z y x, shows side emit r v w z y x →
    shows side emit r v' w' z y x → r v = r v'

-- The row may be chosen separately for each desired triple.
def Covers : Prop :=
  ∀ l y x, allowed l y x → ∃ r, CompatibleRow side emit allowed r ∧
    ∃ v w z, r v = l ∧ shows side emit r v w z y x

-- For fixed B and C responses this is exactly the decoder-existence
-- problem, with U unrestricted. No decoder or U alphabet is supplied.
def HasDecoder : Prop :=
  ∃ (U : Type) (label : U → V → A) (readD : U → Z → B → C → A),
    (∀ u v w z, let y := side (label u v) w z;
                 let x := emit y v w;
                 allowed (label u v) y x ∧ readD u z y x = label u v) ∧
    ∀ l y x, allowed l y x → ∃ u v w z, label u v = l ∧ shows side emit (label u) v w z y x

theorem rows_iff (a0 : A) : Covers side emit allowed ↔ HasDecoder side emit allowed := by
  constructor
  · intro cover
    let U := {r // CompatibleRow side emit allowed r}
    let seen := fun (u : U) z y x l => ∃ v w, u.val v = l ∧ shows side emit u.val v w z y x
    let readD := fun u z y x => if e : ∃ l, seen u z y x l then choose e else a0
    refine ⟨U,Subtype.val,readD,?_,?_⟩
    · intro u v w z
      let y := side (u.val v) w z
      let x := emit y v w;
      have obs : shows side emit u.val v w z y x := ⟨rfl,rfl⟩
      have ex : ∃ l, seen u z y x l := ⟨_,v,w,rfl,obs⟩
      refine ⟨u.property.1 v w z,?_⟩
      change readD u z y x = u.val v
      unfold readD
      rw [dif_pos ex]
      obtain ⟨v',w',eq,obs'⟩ := choose_spec ex
      exact eq.symm.trans (u.property.2 v' w' v w z y x obs' obs)
    · intro l y x ok
      obtain ⟨r,good,hit⟩ := cover l y x ok
      exact ⟨⟨r,good⟩,hit⟩
  · rintro ⟨U,label,readD,law,hit⟩ l y x ok
    obtain ⟨u,hu⟩ := hit l y x ok
    refine ⟨label u,⟨fun v w z => (law u v w z).1,?_⟩,hu⟩
    intro v w v' w' z b' c' h h'
    have decode (i j) (o : shows side emit (label u) i j z b' c') :
        readD u z b' c' = label u i := by
      simpa only [o.1,o.2] using (law u i j z).2
    exact (decode v w h).symm.trans (decode v' w' h')

abbrev Visible (A B C D : Type) : Node → Type
  | a => A
  | b => B
  | c => C
  | d => D

theorem compatible_realizes {n : Nat} (s : Fin n → Assignment (Visible A B C D)) (e : Fin n)
    (valid : ∀ i, allowed (s i a) (s i b) (s i c))
    (full : ∀ l y x, allowed l y x → available s l y x)
    (cover : Covers side emit allowed) : Realizes E s := by
  obtain ⟨U,label,readD,law,hit⟩ := (rows_iff side emit allowed (s e a)).mp cover
  let copy := fun i => event (s i a) (s i b) (s i c)
  have old : Realizes E copy := by
    apply RowSplit.realizes label side emit (fun _ => id) copy readD id (fun _ _ => rfl)
    · intro u v w z
      exact (law u v w z).2
    · intro u v w z
      obtain ⟨i,ha,hb,hc⟩ := full _ _ _ (law u v w z).1
      exact ⟨i,by simp only [copy,ha,hb,hc]; rfl⟩
    · intro i
      obtain ⟨u,v,w,z,ha,hb,hc⟩ := hit _ _ _ (valid i)
      rw [ha] at hb
      exact ⟨u,v,w,z,by simp only [copy,imageRow,hb,hc,ha,id]⟩
  apply Refine.lift_support copy s e old (fun _ _ _ _ h => h) id (fun _ => id) id
    (fun _ _ => rfl) (fun _ => rfl) id id (fun _ _ h => h) (fun _ _ h => h)
    (fun _ => rfl) (fun _ => rfl)
  intro _ j
  exact ⟨j,rfl,rfl,rfl⟩

end Figure32a.Compatible

namespace Figure32a.Compatible
open ProfileTest Node Columns
variable {A B C V W Z D : Type}

-- Keep one V column per event. The row used for one witness still has
-- to work on every retained column, including the other witnesses'.
theorem restrict_columns (side : A → W → Z → B) (emit : B → V → W → C)
    {n : Nat} (s : Fin n → Assignment (Visible A B C D))
    (h : Covers side emit (available s)) :
    ∃ cols : Fin n → V, Covers side (fun y i w => emit y (cols i) w) (available s) := by
  have hits (i : Fin n) := h (s i a) (s i b) (s i c) ⟨i,rfl,rfl,rfl⟩
  let r := fun i => Classical.choose (hits i)
  let good := fun i => (Classical.choose_spec (hits i)).1
  let witness := fun i => (Classical.choose_spec (hits i)).2
  let cols := fun i => Classical.choose (witness i)
  refine ⟨cols,?_⟩
  rintro l y x ⟨i,hi,hy,hx⟩
  subst l; subst y; subst x
  refine ⟨fun j => r i (cols j),⟨?_,?_⟩,i,?_⟩
  · exact fun j w z => (good i).1 (cols j) w z
  · exact fun j w j' w' => (good i).2 (cols j) w (cols j') w'
  · exact Classical.choose_spec (witness i)

-- Two schedules, with three flexible roles and two forced roles.
inductive Role where
  | forcedP | forcedQ | first | second | third
  deriving DecidableEq

def schedule (alt : Bool) (role : Role) (w z : Bool) : Bool :=
  match role with
  | .forcedP => false
  | .forcedQ => true
  | .first => !w && !z
  | .second => if alt then w != z else !w && z
  | .third => if alt then z else w && !z

-- One compatible row can be chosen separately for each desired event.
theorem binary_recipe {n : Nat} (s : Fin n → Assignment (Visible A Bool C D))
    (e : Fin n) (alt : Bool) (role : A → Role) (emit : Bool → V → Bool → C)
    (rows : ∀ i, ∃ r, CompatibleRow (fun l => schedule alt (role l)) emit (available s) r ∧
      ∃ v w z, r v = s i a ∧ shows (fun l => schedule alt (role l)) emit r v w z (s i b) (s i c)) :
    Realizes E s := by
  apply compatible_realizes (fun l => schedule alt (role l)) emit (available s) s e
    (fun i => ⟨i,rfl,rfl,rfl⟩) (fun _ _ _ h => h)
  rintro l y x ⟨i,rfl,rfl,rfl⟩
  exact rows i

end Figure32a.Compatible

namespace Figure32a.Neighborhood
open ProfileTest Node Columns Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

-- A is named by its BC neighborhood. C is named separately at each B.
abbrev Types (X : Node → Type) : Node → Type
  | a | d => X b → X c → Prop
  | b => X b
  | c => X a → Prop

def column (y : X b) (x : X c) := fun v => available s v y x

def core (i : Fin n) : Assignment (Types X) := fun j => match j with
  | a | d => available s (s i a)
  | b => s i b
  | c => column s (s i b) (s i c)

theorem incidence (v : X a) (y : X b) (x : X c) :
    available (core s) (available s v) y (column s y x) ↔ available s v y x := by
  constructor
  · rintro ⟨i,ha,hb,hc⟩
    change available s (s i a) = available s v at ha
    change s i b = y at hb
    subst y
    change column s (s i b) (s i c) = column s (s i b) x at hc
    rw [← ha]
    change column s (s i b) x (s i a)
    rw [← hc]
    exact ⟨i,rfl,rfl,rfl⟩
  · rintro ⟨i,ha,hb,hc⟩
    subst v; subst y; subst x
    exact ⟨i,rfl,rfl,rfl⟩

-- Only observed labels are compared. C may reuse a name across B values.
def Reduced : Prop :=
  (∀ i j, (∀ y x, available s (s i a) y x ↔ available s (s j a) y x) → s i a = s j a) ∧
  (∀ i j, s i b = s j b →
    (∀ v, available s v (s i b) (s i c) ↔ available s v (s j b) (s j c)) → s i c = s j c) ∧
  (∀ i j, s i d = s j d ↔ s i a = s j a)

theorem reduced_core : Reduced (core s) := by
  refine ⟨?_,?_,fun _ _ => Iff.rfl⟩
  · intro i j h
    change available s (s i a) = available s (s j a)
    funext y x
    exact propext ((incidence s _ _ _).symm.trans
      ((h y (column s y x)).trans (incidence s _ _ _)))
  · intro i j _ h
    change column s (s i b) (s i c) = column s (s j b) (s j c)
    funext v
    exact propext ((incidence s _ _ _).symm.trans
      ((h (available s v)).trans (incidence s _ _ _)))

-- The extra source index selects the requested representative on the diagonal.
noncomputable def pick {T P : Type} (f : T → P) (i k : T) : T :=
  if f i = f k then i else choose (show ∃ j, f j = f k from ⟨k,rfl⟩)

theorem pick_eq {T P : Type} (f : T → P) (i k : T) : f (pick f i k) = f k := by
  unfold pick
  split
  · assumption
  · exact choose_spec (show ∃ j, f j = f k from ⟨k,rfl⟩)

theorem pick_local {T P : Type} (f : T → P) (i k l : T) (h : f k = f l) :
    pick f i k = pick f i l := by
  unfold pick
  simp only [h]

theorem neighborhood_lift (e : Fin n) (h : Realizes E (core s)) : Realizes E s := by
  obtain ⟨r,diag,rule⟩ := toTest E _ h
  let A := fun t => pick (available s) (s (t 0) a) (s (r t) a)
  let B := fun t => s (r t) b
  let C := fun t => pick (column s (B t)) (s (t 1) c) (s (r t) c)
  let R := fun t => Color.selectEvent s (t 0) (A t) (B t) (C t)
  have spec (t) : s (R t) a = A t ∧ s (R t) b = B t ∧ s (R t) c = C t := by
    have ok : available s (A t) (B t) (C t) := by
      apply (incidence s _ _ _).mp
      unfold A C
      rw [pick_eq (available s),pick_eq (column s (B t))]
      exact ⟨r t,rfl,rfl,rfl⟩
    unfold available at ok
    simp only [R,Color.selectEvent,dif_pos ok]
    split
    · assumption
    · exact choose_spec ok
  apply ofTest E _ e
  refine ⟨R,?_,?_⟩
  · intro i
    let t := fun _ : Fin 4 => i
    have ha : available s (s (r t) a) = available s (s i a) := congrFun (diag i) a
    have hb : B t = s i b := congrFun (diag i) b
    have hc : column s (B t) (s (r t) c) = column s (s i b) (s i c) := congrFun (diag i) c
    have ai : A t = s i a := if_pos ha.symm
    have ci : C t = s i c := if_pos (by rw [hc,hb])
    change s (R t) = s i
    simp [R,ai,ci,hb,Color.selectEvent,t]
  · intro j t u lat par
    cases j with
    | a =>
      have ha : available s (s (r t) a) = available s (s (r u) a) :=
        rule a t u lat (fun _ h => False.elim h)
      rw [(spec t).1,(spec u).1]
      unfold A
      rw [lat 0 (Or.inl rfl)]
      exact pick_local _ _ _ _ ha
    | b =>
      have eq := (spec t).1.symm.trans ((par a rfl).trans (spec u).1)
      have ha := congrArg (available s) eq
      simp only [A,pick_eq] at ha
      rw [(spec t).2.1,(spec u).2.1]
      exact rule b t u lat (by intro l hl; change l = a at hl; subst l; exact ha)
    | c =>
      have hb := (spec t).2.1.symm.trans ((par b rfl).trans (spec u).2.1)
      have hc : column s (B t) (s (r t) c) = column s (B u) (s (r u) c) :=
        rule c t u lat (by intro l hl; change l = b at hl; subst l; exact hb)
      rw [(spec t).2.2,(spec u).2.2]
      unfold C
      rw [hb,lat 1 (Or.inl rfl)]
      rw [hb] at hc
      exact pick_local _ _ _ _ hc
    | d =>
      have hb := (spec t).2.1.symm.trans ((par b (Or.inl rfl)).trans (spec u).2.1)
      have hc := (spec t).2.2.symm.trans ((par c (Or.inr rfl)).trans (spec u).2.2)
      have hc' : column s (B t) (s (r t) c) = column s (B u) (s (r u) c) := by
        have eq : column s (B t) (C t) = column s (B u) (C u) := by rw [hb,hc]
        simpa only [C,pick_eq] using eq
      have ha : available s (s (r t) a) = available s (s (r u) a) := by
        apply rule d t u lat
        intro l hl
        change l = b ∨ l = c at hl
        rcases hl with rfl|rfl
        · exact hb
        · exact hc'
      have eq : A t = A u := by
        unfold A
        rw [lat 0 (Or.inl rfl)]
        exact pick_local _ _ _ _ ha
      simp only [R,lat 0 (Or.inl rfl),eq,hb,hc]

-- A universal equivalence. We do not claim that merging labels in a
-- particular realizing model preserves its locality.
def BinaryAll : Prop :=
  ∀ {Y : Node → Type} {m : Nat} (t : Fin m → Assignment Y), Fin m →
    ∀ p q : Y b, p ≠ q → (∀ i, t i b = p ∨ t i b = q) → Realizes E t

def BinaryReduced : Prop :=
  ∀ {Y : Node → Type} {m : Nat} (t : Fin m → Assignment Y), Fin m →
    ∀ p q : Y b, p ≠ q → (∀ i, t i b = p ∨ t i b = q) → Reduced t → Realizes E t

theorem binary_iff : BinaryAll ↔ BinaryReduced := by
  constructor
  · intro h Y m t e p q diff bin _
    exact h t e p q diff bin
  · intro h Y m t e p q diff bin
    exact neighborhood_lift t e (h (core t) e p q diff bin (reduced_core t))

theorem core_flex (i : Fin n) (h : Color.flex (core s) i) : Color.flex s i := by
  intro f
  apply h
  intro j hj
  change available s (s j a) = available s (s i a) at hj
  have ok : available s (s i a) (s j b) (s j c) := by
    rw [← hj]
    exact ⟨j,rfl,rfl,rfl⟩
  obtain ⟨k,ha,hb,_⟩ := ok
  exact hb.symm.trans (f k ha)

-- Color the distinct flexible neighborhoods, not the individual labels.
theorem colored_neighborhoods (e : Fin n) (p q : X b) (diff : p ≠ q)
    (bin : ∀ i, s i b = p ∨ s i b = q)
    (paint : (X b → X c → Prop) → Bool)
    (proper : ∀ i j, Color.flex s i → Color.flex s j → s i b = s j b → s i c = s j c →
      paint (available s (s i a)) = paint (available s (s j a)) →
      available s (s i a) = available s (s j a)) : Realizes E s := by
  apply neighborhood_lift s e
  apply Color.color_realizes (core s) p q paint e diff bin
  intro i j fi fj hb hc eq
  change column s (s i b) (s i c) = column s (s j b) (s j c) at hc
  have ok : available s (s j a) (s i b) (s i c) := by
    change column s (s i b) (s i c) (s j a)
    rw [hc]
    exact ⟨j,rfl,rfl,rfl⟩
  obtain ⟨k,ak,bk,ck⟩ := ok
  have fk := Color.same_flex s ak.symm (core_flex s j fj)
  have hk := proper i k (core_flex s i fi) fk bk.symm ck.symm
  rw [ak] at hk
  exact hk eq

theorem two_neighborhoods (e : Fin n) (p q : X b) (diff : p ≠ q)
    (bin : ∀ i, s i b = p ∨ s i b = q) (L R : X b → X c → Prop)
    (two : ∀ i, Color.flex s i →
      available s (s i a) = L ∨ available s (s i a) = R) : Realizes E s := by
  apply neighborhood_lift s e
  apply Color.two_flexible (core s) p q e diff bin L R
  intro i fi
  exact two i (core_flex s i fi)

end Figure32a.Neighborhood

namespace Figure32a.BinarySides
open ProfileTest Node Mixed Request Columns Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X) (p q : X b)

def Small (y : X b) := ∃ x z, ∀ i, s i b = y → s i c = x ∨ s i c = z

def Blocked (v : X c) :=
  (∃ i, s i b = p ∧ s i c = v) ∧
  ∀ k, s k b = p → s k c = v → ¬ safe s q k

theorem obstruction (diff : p ≠ q) (bin : ∀ i, s i b = p ∨ s i b = q)
    (start : ∃ i, s i b = p ∧ forced s i p) (no : ¬ Cover s p q) :
    ∃ v, Blocked s p q v := by
  apply Classical.byContradiction
  intro none
  apply no
  refine ⟨diff,bin,start,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro miss
  exact none ⟨s i c,⟨i,hi,rfl⟩,fun k hk ck ok => miss ⟨k,hk,ck,ok⟩⟩

theorem unanchored {v : X c} (diff : p ≠ q) (bad : Blocked s p q v) :
    ¬ anchor s p v := by
  rintro ⟨i,fi,bi,ci⟩
  exact bad.2 i bi ci (fun j aj bj _ => diff ((fi j aj).symm.trans bj))

theorem separated {x v : X c} (diff : p ≠ q) (few : Small s p)
    (ax : anchor s p x) (bad : Blocked s p q v) :
    v ≠ x ∧ (∀ i, s i b = p → s i c ≠ x → s i c = v) ∧
    (∀ z, anchor s p z → z = x) := by
  have nv := unanchored s p q diff bad
  have ne : v ≠ x := fun h => nv (h.symm ▸ ax)
  obtain ⟨l,r,lr⟩ := few
  obtain ⟨i,bi,ci⟩ := bad.1
  obtain ⟨j,_,bj,cj⟩ := ax
  have iv := lr i bi
  have jx := lr j bj
  have side (k) (bk : s k b = p) (nk : s k c ≠ x) : s k c = v := by
    have := lr k bk
    grind
  refine ⟨ne,side,?_⟩
  intro z az
  obtain ⟨k,fk,bk,ck⟩ := az
  apply Classical.byContradiction
  intro nz
  have eq : z = v := ck.symm.trans (side k bk (by rw [ck]; exact nz))
  exact nv ⟨k,fk,bk,ck.trans eq⟩

theorem cross {x y v : X c} (bad : Blocked s p q v)
    (side : ∀ i, s i b = p → s i c ≠ x → s i c = v)
    (unique : ∀ z, anchor s q z → z = y) (i : Fin n)
    (bi : s i b = p) (ne : s i c ≠ x) : available s (s i a) q y := by
  apply Classical.byContradiction
  intro miss
  apply bad.2 i bi (side i bi ne)
  intro j aj bj ajc
  exact miss ⟨j,aj,bj,unique _ ajc⟩

theorem binary_sides (e : Fin n) (diff : p ≠ q) (bin : ∀ i, s i b = p ∨ s i b = q)
    (sp : Small s p) (sq : Small s q) : Realizes E s := by
  have common (l r : X b) (lr : ∀ i, s i b = l ∨ s i b = r)
      (no : ¬ ∃ i, s i b = l ∧ forced s i l) : Realizes E s := by
    apply commonB_realize s e r
    intro i
    apply Classical.byContradiction
    intro miss
    have f : forced s i l := fun j h => (lr j).resolve_right (fun b' => miss ⟨j,h,b'⟩)
    exact no ⟨i,f i rfl,f⟩
  have rev := fun i => (bin i).symm
  by_cases hp : ∃ i, s i b = p ∧ forced s i p
  case neg => exact common p q bin hp
  by_cases hq : ∃ i, s i b = q ∧ forced s i q
  case neg => exact common q p rev hq
  by_cases cp : Cover s p q
  · exact request_realizes s p q e cp
  by_cases cq : Cover s q p
  · exact request_realizes s q p e cq
  obtain ⟨v,pbad⟩ := obstruction s p q diff bin hp cp
  obtain ⟨w,qbad⟩ := obstruction s q p diff.symm rev hq cq
  obtain ⟨l,bl,fl⟩ := hp
  obtain ⟨r,br,fr⟩ := hq
  obtain ⟨_,ps,pu⟩ := separated s p q diff sp ⟨l,fl,bl,rfl⟩ pbad
  obtain ⟨wn,qs,qu⟩ := separated s q p diff.symm sq ⟨r,fr,br,rfl⟩ qbad
  let tag := fun a' : X a =>
    if ∀ i, s i a = a' → s i b = p then some false
    else if ∀ i, s i a = a' → s i b = q then some true else none
  have tl : tag (s l a) = some false := if_pos fl
  have tr : tag (s r a) = some true := by
    have nf : ¬ forced s r p := fun h => diff ((h r rfl).symm.trans br)
    unfold tag
    unfold forced at nf fr
    rw [if_neg nf,if_pos fr]
  apply Routed.family_realizes s p q (s l c) (s r c) tag e
  refine ⟨diff,bin,?_,?_,⟨_,tl,l,rfl,bl,rfl⟩,⟨_,tr,r,rfl,br,rfl⟩,?_,?_,?_⟩
  · intro i hi
    unfold tag at hi
    split at hi
    next h => exact h i rfl
    · split at hi <;> contradiction
  · intro i hi
    unfold tag at hi
    split at hi
    · contradiction
    · split at hi
      next h => exact h i rfl
      · contradiction
  · intro i ti
    by_cases need : s i b = p ∧ s i c ≠ s l c
    · exact ⟨_,cross s p q pbad ps qu i need.1 need.2,fun _ _ => rfl⟩
    have ex : has s i q := by
      apply Classical.byContradiction
      intro miss
      have fi : forced s i p := fun j h => (bin j).resolve_right (fun eq => miss ⟨j,h,eq⟩)
      exact absurd ti (by unfold forced at fi; unfold tag; rw [if_pos fi]; decide)
    obtain ⟨j,aj,bj⟩ := ex
    exact ⟨_,⟨j,aj,bj,rfl⟩,fun bp ne => False.elim (need ⟨bp,ne⟩)⟩
  · intro i _ bi ne
    exact cross s q p qbad qs pu i bi ne
  · obtain ⟨i,bi,ci⟩ := qbad.1
    exact ⟨i,bi,fun h => wn (ci.symm.trans h)⟩

end Figure32a.BinarySides

namespace Figure32a.BinarySides
open ProfileTest Node Neighborhood
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

-- Count distinct sets of A neighbors, even when C has many names.
def TwoColumns (y : X b) :=
  ∃ L R : X a → Prop, ∀ i, s i b = y → column s y (s i c) = L ∨ column s y (s i c) = R

theorem small_core (y : X b) (h : TwoColumns s y) : Small (core s) y := by
  obtain ⟨L,R,h⟩ := h
  refine ⟨L,R,?_⟩
  intro i hi
  change s i b = y at hi
  subst y
  exact h i rfl

theorem binary_two_columns (e : Fin n) (p q : X b) (diff : p ≠ q)
    (bin : ∀ i, s i b = p ∨ s i b = q)
    (sp : TwoColumns s p) (sq : TwoColumns s q) : Realizes E s :=
  neighborhood_lift s e
    (binary_sides (core s) p q e diff bin (small_core s p sp) (small_core s q sq))

end Figure32a.BinarySides

namespace Figure32a.Def5Bridge
open Lean.Grind Both Paper Transfer Alphabets ProfileTest Node Classical

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

-- Panel (a) as a profile shape. Sources AD, AC, BC are indices 0, 1, 2.
def A32 : Shape Node (Fin 3) := ⟨arrows, fun i l => match i with
  | a => l = 0 ∨ l = 1
  | b => l = 2
  | c => l = 1 ∨ l = 2
  | d => l = 0⟩

variable {X : Node → Type}

def tuple (x : Assignment X) : X a × X b × X c × X d := (x a, x b, x c, x d)

def untuple (x : X a × X b × X c × X d) : Assignment X := fun i => match i with
  | a => x.1
  | b => x.2.1
  | c => x.2.2.1
  | d => x.2.2.2

theorem untuple_tuple (x : Assignment X) : untuple (tuple x) = x := by
  funext i
  cases i <;> rfl

-- Every nonempty list carries a source with strictly positive weights.
theorem positive_source {Y : Type} (xs : List Y) (pos : 0 < xs.length) :
    ∃ s : Source K Y, s.states = xs ∧ ∀ x, 0 < s.prob x := by
  let count := fun ys : List Y => weighted (fun _ => (1:K)) ys (fun _ => 1)
  have hn : 0 < count xs := by
    cases xs with
    | nil => simp at pos
    | cons y ys =>
      have h := weighted_nonneg (fun _ => (1:K)) (by intro; grind) ys
        (fun _ => 1) (by intro; grind)
      unfold count
      rw [weighted]
      grind
  have cancel := Field.mul_inv_cancel (a := count xs) (by grind)
  have hi : 0 < (count xs)⁻¹ := by
    by_cases e : (count xs)⁻¹ ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_left e (Std.le_of_lt hn)
      grind
    · grind
  let p := fun _ : Y => (count xs)⁻¹
  have scale (ys : List Y) :
      weighted p ys (fun _ => 1) = count ys * (count xs)⁻¹ := by
    induction ys with
    | nil => unfold count; rw [weighted,weighted]; grind
    | cons y ys ih =>
      have e : count (y :: ys) = 1 * 1 + count ys := rfl
      rw [weighted,ih,e]
      unfold p
      grind
  exact ⟨⟨xs,p,fun _ => Std.le_of_lt hi,(scale xs).trans cancel⟩,rfl,fun _ => hi⟩

-- Definition 5 supports of panel (a) give profile realizations.
theorem of_mechanism {n : Nat} (s : Fin n → Assignment X)
    (m : Mechanism K (X a) (X b) (X c) (X d))
    (h : ∀ x, 0 < Alphabets.observed m x ↔ ∃ e, tuple (s e) = x) : Realizes A32 s := by
  let g := pack m
  let H : Fin 3 → Type := fun l => match l.val with
    | 0 => Live m.eu.law × Live m.ea.law × Live m.ed.law
    | 1 => Live m.ev.law × Live m.ec.law
    | _ => Live m.ew.law × Live m.eb.law
  let out : Grid H → Assignment X := fun t => untuple (g.out (t 0) (t 1) (t 2))
  let f : (i : Node) → Input A32 H X i → X i := fun i =>
    match i with
    | a => fun x => g.a (x.1 ⟨0,Or.inl rfl⟩) (x.1 ⟨1,Or.inr rfl⟩)
    | b => fun x => g.b (x.2 ⟨a,rfl⟩) (x.1 ⟨2,rfl⟩)
    | c => fun x => g.c (x.2 ⟨b,rfl⟩) (x.1 ⟨1,Or.inl rfl⟩) (x.1 ⟨2,Or.inr rfl⟩)
    | d => fun x => g.d (x.2 ⟨b,Or.inl rfl⟩) (x.2 ⟨c,Or.inr rfl⟩) (x.1 ⟨0,rfl⟩)
  refine ⟨H,out,f,?_,?_,?_⟩
  · intro t i
    cases i <;> rfl
  · intro t
    have pos : 0 < Alphabets.observed m (g.out (t 0) (t 1) (t 2)) :=
      (support_iff m _).mpr ⟨t 0,t 1,t 2,rfl⟩
    obtain ⟨e,he⟩ := (h _).mp pos
    exact ⟨e,by rw [← untuple_tuple (s e),he]⟩
  · intro e
    obtain ⟨u,v,w,hu⟩ := (support_iff m _).mp ((h _).mpr ⟨e,rfl⟩)
    let t : Grid H := fun l => match l with
      | 0 => u
      | 1 => v
      | 2 => w
    exact ⟨t,by
      change untuple (g.out u v w) = s e
      rw [show g.out u v w = tuple (s e) from hu,untuple_tuple]⟩

def grid {n : Nat} (u v w : Fin n) : Fin 3 → Fin n := fun l => match l with
  | 0 => u
  | 1 => v
  | 2 => w

-- A profile test for panel (a) yields a finite panel (a) model with the same image.
theorem to_panel {n : Nat} (e0 : Fin n) (s : Fin n → Assignment X) (h : Test A32 s) :
    ∃ g : PanelA (X a) (X b) (X c) (X d) (Fin n) (Fin n) (Fin n),
      ∀ x, reaches g.out x ↔ ∃ e, tuple (s e) = x := by
  obtain ⟨r,diag,loc⟩ := h
  let ev := fun u v w => s (r (grid u v w))
  let g : PanelA (X a) (X b) (X c) (X d) (Fin n) (Fin n) (Fin n) :=
    { a := fun u v => ev u v e0 a
      b := fun x w => if hx : ∃ u v, ev u v w a = x
        then ev (choose hx) (choose (choose_spec hx)) w b else s e0 b
      c := fun y v w => if hy : ∃ u, ev u v w b = y
        then ev (choose hy) v w c else s e0 c
      d := fun y z u => if hz : ∃ v w, ev u v w b = y ∧ ev u v w c = z
        then ev u (choose hz) (choose (choose_spec hz)) d else s e0 d }
  have out (u v w) : g.out u v w = tuple (ev u v w) := by
    have ha : ev u v e0 a = ev u v w a := by
      apply loc a
      · intro l hl
        change l = 0 ∨ l = 1 at hl
        rcases hl with rfl|rfl <;> rfl
      · intro j hj
        exact False.elim hj
    have hb : g.b (ev u v w a) w = ev u v w b := by
      have hx : ∃ u' v', ev u' v' w a = ev u v w a := ⟨u,v,rfl⟩
      change (if hx : ∃ u' v', ev u' v' w a = ev u v w a
        then ev (choose hx) (choose (choose_spec hx)) w b else s e0 b) = _
      rw [dif_pos hx]
      apply loc b
      · intro l hl
        change l = 2 at hl
        subst l
        rfl
      · intro j hj
        change j = a at hj
        subst j
        exact choose_spec (choose_spec hx)
    have hc : g.c (ev u v w b) v w = ev u v w c := by
      have hy : ∃ u', ev u' v w b = ev u v w b := ⟨u,rfl⟩
      change (if hy : ∃ u', ev u' v w b = ev u v w b
        then ev (choose hy) v w c else s e0 c) = _
      rw [dif_pos hy]
      apply loc c
      · intro l hl
        change l = 1 ∨ l = 2 at hl
        rcases hl with rfl|rfl <;> rfl
      · intro j hj
        change j = b at hj
        subst j
        exact choose_spec hy
    have hd : g.d (ev u v w b) (ev u v w c) u = ev u v w d := by
      have hz : ∃ v' w', ev u v' w' b = ev u v w b ∧ ev u v' w' c = ev u v w c :=
        ⟨v,w,rfl,rfl⟩
      change (if hz : ∃ v' w', ev u v' w' b = ev u v w b ∧ ev u v' w' c = ev u v w c
        then ev u (choose hz) (choose (choose_spec hz)) d else s e0 d) = _
      rw [dif_pos hz]
      apply loc d
      · intro l hl
        change l = 0 at hl
        subst l
        rfl
      · intro j hj
        change j = b ∨ j = c at hj
        rcases hj with rfl|rfl
        · exact (choose_spec (choose_spec hz)).1
        · exact (choose_spec (choose_spec hz)).2
    have hga : g.a u v = ev u v w a := ha
    simp only [PanelA.out,tuple]
    rw [hga,hb,hc,hd]
  refine ⟨g,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨u,v,w,rfl⟩
    exact ⟨r (grid u v w),(out u v w).symm⟩
  · rintro ⟨e,rfl⟩
    have eq : grid e e e = fun _ => e := by
      funext l
      match l with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
    refine ⟨e,e,e,?_⟩
    rw [out]
    change tuple (s (r (grid e e e))) = _
    rw [eq,diag]

-- Profile realizability for panel (a) is exactly Definition 5 support, at any finite alphabets.
theorem def5_iff {n : Nat} (e0 : Fin n) (s : Fin n → Assignment X) :
    Realizes A32 s ↔ ∃ m : Mechanism K (X a) (X b) (X c) (X d),
      ∀ x, 0 < Alphabets.observed m x ↔ ∃ e, tuple (s e) = x := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := to_panel e0 s (toTest A32 s h)
    have pos : 0 < (List.finRange n).length := by
      rw [List.length_finRange]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) e0.isLt
    obtain ⟨src,hs,hp⟩ := positive_source (K := K) (List.finRange n) pos
    refine ⟨expand g src src src,fun x => ?_⟩
    rw [expand_support g src src src (fun x _ => hp x) (fun x _ => hp x) (fun x _ => hp x)]
    rw [← hg x]
    constructor
    · rintro ⟨u,_,v,_,w,_,hx⟩
      exact ⟨u,v,w,hx⟩
    · rintro ⟨u,v,w,hx⟩
      exact ⟨u,by rw [hs]; exact List.mem_finRange u,v,by rw [hs]; exact List.mem_finRange v,
        w,by rw [hs]; exact List.mem_finRange w,hx⟩
  · rintro ⟨m,hm⟩
    exact of_mechanism s m hm

end Figure32a.Def5Bridge

namespace Figure32a.Refute
open Lean.Grind Both Paper

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {X Y : Type}

-- Elementary facts about a finite source. Only states of positive weight count.
def Live (s : Source K X) (x : X) : Prop := x ∈ s.states ∧ 0 < s.prob x

theorem weighted_le (p : X → K) (nn : ∀ x, 0 ≤ p x) (xs : List X) (f g : X → K)
    (h : ∀ x ∈ xs, 0 < p x → f x ≤ g x) : weighted p xs f ≤ weighted p xs g := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hd : p x * f x ≤ p x * g x := by
      by_cases e : 0 < p x
      · exact OrderedRing.mul_le_mul_of_nonneg_left (h x List.mem_cons_self e) (nn x)
      · have z : p x = 0 := by have := nn x; grind
        rw [z]; grind
    simp only [weighted]; grind

theorem sum_le (s : Source K X) (f g : X → K) (h : ∀ x, Live s x → f x ≤ g x) :
    s.sum f ≤ s.sum g :=
  weighted_le _ s.nn _ f g (fun x hx hp => h x ⟨hx,hp⟩)

theorem sum_congr (s : Source K X) (f g : X → K) (h : ∀ x, Live s x → f x = g x) :
    s.sum f = s.sum g := by
  have a := sum_le s f g (fun x hx => by rw [h x hx]; grind)
  have b := sum_le s g f (fun x hx => by rw [h x hx]; grind)
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_mul (s : Source K X) (k : K) (f : X → K) :
    s.sum (fun x => k * f x) = k * s.sum f := ThreeNode.weighted_const_mul _ _ _ _

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_mul_right (s : Source K X) (k : K) (f : X → K) :
    s.sum (fun x => f x * k) = s.sum f * k := by
  have e := sum_mul s k f
  have : (fun x => f x * k) = fun x => k * f x := by funext x; grind
  rw [this,e]; grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_add (s : Source K X) (f g : X → K) :
    s.sum (fun x => f x + g x) = s.sum f + s.sum g := by
  unfold Source.sum
  induction s.states with
  | nil => simp only [weighted]; grind
  | cons x xs ih => simp only [weighted,ih]; grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_one (s : Source K X) : s.sum (fun _ => 1) = 1 := s.total

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_const (s : Source K X) (k : K) : s.sum (fun _ => k) = k := by
  have e := sum_mul s k (fun _ => 1)
  rw [sum_one] at e
  have : (fun _ : X => k) = fun _ => k * 1 := by funext x; grind
  rw [this,e]; grind

-- Indicator of a proposition.
open Classical in
noncomputable def ind (P : Prop) : K := if P then 1 else 0

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ind_true {P : Prop} (h : P) : (ind P : K) = 1 := by simp [ind,h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ind_false {P : Prop} (h : ¬ P) : (ind P : K) = 0 := by simp [ind,h]
theorem ind_nonneg (P : Prop) : (0:K) ≤ ind P := by
  by_cases h : P
  · rw [ind_true h]; grind
  · rw [ind_false h]; grind
theorem ind_le_one (P : Prop) : (ind P : K) ≤ 1 := by
  by_cases h : P
  · rw [ind_true h]; grind
  · rw [ind_false h]; grind

section exclusion
variable {U V W : Type} (su : Source K U) (sv : Source K V) (sw : Source K W)
  (a : U → V → Fin 3)

-- Probability of the label x under independent U and V.
noncomputable def pr (x : Fin 3) : K := su.sum fun u => sv.sum fun v => ind (a u v = x)

def Row (x y : Fin 3) : Prop :=
  ∃ u v v', Live su u ∧ Live sv v ∧ Live sv v' ∧ a u v = x ∧ a u v' = y
def Col (x y : Fin 3) : Prop :=
  ∃ u u' v, Live su u ∧ Live su u' ∧ Live sv v ∧ a u v = x ∧ a u' v = y

-- Two numbers in [0,1] cannot have both products at least 1/3.
theorem half_box (p q : K) (hp : 0 ≤ p) (hq : 0 ≤ q) (le : p + q ≤ 1)
    (h : 1 ≤ 3 * (p * q)) : False := by
  have s1 : 0 ≤ (p - q) * (p - q) := by
    by_cases t : 0 ≤ p - q
    · exact OrderedRing.mul_nonneg t t
    · have n : 0 ≤ q - p := by grind
      have := OrderedRing.mul_nonneg n n
      have e : (q - p) * (q - p) = (p - q) * (p - q) := by grind
      rw [← e]; exact this
  have s2 : (p + q) * (p + q) ≤ (p + q) * 1 :=
    OrderedRing.mul_le_mul_of_nonneg_left le (by grind)
  have e1 : (p - q) * (p - q) = (p + q) * (p + q) - 4 * (p * q) := by grind
  generalize (p + q) * (p + q) = m at *
  generalize p * q = r at *
  rw [e1] at s1
  grind

theorem no_box (p q : K) (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (h1 : 1 ≤ 3 * (p * q)) (h2 : 1 ≤ 3 * ((1-p) * (1-q))) : False := by
  by_cases le : p + q ≤ 1
  · exact half_box p q p0 q0 le h1
  · exact half_box (1-p) (1-q) (by grind) (by grind) (by grind) h2

-- Labels that share no row and no column occupy complementary boxes.
theorem share {x y : Fin 3} (hx : 3 * pr su sv a x = 1) (hy : 3 * pr su sv a y = 1) :
    Row su sv a x y ∨ Col su sv a x y := by
  apply Classical.byContradiction
  intro no
  have nr : ¬ Row su sv a x y := fun h => no (.inl h)
  have nc : ¬ Col su sv a x y := fun h => no (.inr h)
  let f : U → K := fun u => ind (∃ v, Live sv v ∧ a u v = x)
  let g : V → K := fun v => ind (∃ u, Live su u ∧ a u v = x)
  have box : ∀ f' : U → K, ∀ g' : V → K,
      (su.sum fun u => sv.sum fun v => f' u * g' v) = su.sum f' * sv.sum g' := by
    intro f' g'
    simp only [sum_mul,sum_mul_right]
  have hp : pr su sv a x ≤ su.sum f * sv.sum g := by
    rw [← box]
    refine sum_le _ _ _ fun u hu => sum_le _ _ _ fun v hv => ?_
    by_cases e : a u v = x
    · have h1 : f u = 1 := ind_true ⟨v,hv,e⟩
      have h2 : g v = 1 := ind_true ⟨u,hu,e⟩
      rw [ind_true e,h1,h2]; grind
    · rw [ind_false e]
      exact OrderedRing.mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have comp : ∀ {Z : Type} (s : Source K Z) (h : Z → K),
      s.sum (fun z => 1 - h z) = 1 - s.sum h := by
    intro Z s h
    have e := sum_add s (fun z => 1 - h z) h
    have : (fun z => 1 - h z + h z) = fun _ => (1:K) := by funext z; grind
    rw [this,sum_one] at e
    grind
  have hq : pr su sv a y ≤ (1 - su.sum f) * (1 - sv.sum g) := by
    rw [← comp,← comp,← box]
    refine sum_le _ _ _ fun u hu => sum_le _ _ _ fun v hv => ?_
    by_cases e : a u v = y
    · have h1 : f u = 0 := ind_false fun ⟨v',hv',e'⟩ => nr ⟨u,v',v,hu,hv',hv,e',e⟩
      have h2 : g v = 0 := ind_false fun ⟨u',hu',e'⟩ => nc ⟨u',u,v,hu',hu,hv,e',e⟩
      rw [ind_true e,h1,h2]; grind
    · rw [ind_false e]
      have h1 : f u ≤ 1 := ind_le_one _
      have h2 : g v ≤ 1 := ind_le_one _
      exact OrderedRing.mul_nonneg (by grind) (by grind)
  have unit : ∀ {Z : Type} (s : Source K Z) (P : Z → Prop),
      0 ≤ s.sum (fun z => (ind (P z) : K)) ∧ s.sum (fun z => (ind (P z) : K)) ≤ 1 := by
    intro Z s P
    constructor
    · have := sum_le s (fun _ => 0) (fun z => (ind (P z) : K)) (fun z _ => ind_nonneg _)
      rw [sum_const] at this; exact this
    · have := sum_le s (fun z => (ind (P z) : K)) (fun _ => 1) (fun z _ => ind_le_one _)
      rw [sum_const] at this; exact this
  obtain ⟨p0,p1⟩ := unit su _
  obtain ⟨q0,q1⟩ := unit sv _
  refine no_box (su.sum f) (sv.sum g) p0 p1 q0 q1 ?_ ?_
  · generalize su.sum f * sv.sum g = r at hp; grind
  · generalize (1 - su.sum f) * (1 - sv.sum g) = r at hq; grind

-- The finishing step. Each label has b = false with probability one half, and
-- no pair of labels is allowed both values in common.
theorem no_plan (b : Fin 3 → W → Bool)
    (half : ∀ x, 2 * sw.sum (fun w => ind (b x w = false)) = 1)
    (apart : ∀ x y, x ≠ y → (∀ w, Live sw w → ¬ (b x w = false ∧ b y w = false)) ∨
      (∀ w, Live sw w → ¬ (b x w = true ∧ b y w = true))) : False := by
  have same : ∀ x y, x ≠ y → sw.sum (fun w => ind (b x w = b y w)) = (0:K) := by
    intro x y ne
    have hx := half x; have hy := half y
    have ad := sum_add sw (fun w => ind (b x w = false)) (fun w => ind (b y w = false))
    rcases apart x y ne with h | h
    · have e := sum_add sw (fun w => ind (b x w = b y w))
        (fun w => ind (b x w = false) + ind (b y w = false))
      have one : sw.sum (fun w => ind (b x w = b y w) +
          (ind (b x w = false) + ind (b y w = false))) = (1:K) := by
        rw [← sum_one sw]
        refine sum_congr _ _ _ fun w hw => ?_
        have := h w hw
        cases p : b x w <;> cases q : b y w <;> simp [p,q] at this <;> simp [ind] <;> grind
      grind
    · have e := sum_add sw (fun w => ind (b x w = b y w)) (fun _ => (1:K))
      have one : sw.sum (fun w => ind (b x w = b y w) + (1:K)) =
          sw.sum (fun w => ind (b x w = false) + ind (b y w = false)) := by
        refine sum_congr _ _ _ fun w hw => ?_
        have := h w hw
        cases p : b x w <;> cases q : b y w <;> simp [p,q] at this <;> simp [ind] <;> grind
      rw [sum_one] at e
      grind
  have h01 := same 0 1 (by decide)
  have h02 := same 0 2 (by decide)
  have h12 := same 1 2 (by decide)
  have e1 := sum_add sw (fun w => (ind (b 0 w = b 1 w) : K)) (fun w => ind (b 0 w = b 2 w))
  have e2 := sum_add sw (fun w => (ind (b 0 w = b 1 w) + ind (b 0 w = b 2 w) : K))
    (fun w => ind (b 1 w = b 2 w))
  have big : sw.sum (fun _ => (1:K)) ≤ sw.sum (fun w =>
      ind (b 0 w = b 1 w) + ind (b 0 w = b 2 w) + ind (b 1 w = b 2 w)) := by
    refine sum_le _ _ _ fun w _ => ?_
    cases b 0 w <;> cases b 1 w <;> cases b 2 w <;> simp [ind] <;> grind
  rw [sum_one] at big
  grind

end exclusion

-- Independent pairs of sources, and private errors folded into a source.
def prod (s : Source K X) (t : Source K Y) : Source K (X × Y) :=
  ⟨cross s.states t.states, fun z => s.prob z.1 * t.prob z.2,
    fun z => OrderedRing.mul_nonneg (s.nn z.1) (t.nn z.2), by
      rw [weighted_cross]
      have e : (fun _ : X => weighted t.prob t.states (fun _ => (1:K))) = fun _ => 1 := by
        funext _; exact t.total
      rw [e]; exact s.total⟩

theorem sum_prod (s : Source K X) (t : Source K Y) (f : X × Y → K) :
    (prod s t).sum f = s.sum fun x => t.sum fun y => f (x,y) := weighted_cross _ _ _ _ _

theorem live_exists (s : Source K X) : ∃ x, Live s x := by
  have h : 0 < s.sum (fun _ => (1:K)) := by rw [sum_one]; grind
  obtain ⟨x,m,p,_⟩ := (Alphabets.sum_pos_iff s _ (fun _ => by grind)).mp h
  exact ⟨x,m,p⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ite_ind (P : Prop) [Decidable P] : (if P then (1:K) else 0) = ind P := by
  by_cases h : P <;> simp [ind,h]

theorem ind_pos {P : Prop} : (0:K) < ind P ↔ P := by
  by_cases h : P
  · rw [ind_true h]; exact ⟨fun _ => h,fun _ => by grind⟩
  · rw [ind_false h]; exact ⟨fun q => by grind,fun q => absurd q h⟩

theorem sum_ind_nonneg (s : Source K X) (f : X → K) (h : ∀ x, 0 ≤ f x) : 0 ≤ s.sum f :=
  Alphabets.sum_nonneg s f h

theorem sum_live_iff (s : Source K X) (f : X → K) (h : ∀ x, 0 ≤ f x) :
    0 < s.sum f ↔ ∃ x, Live s x ∧ 0 < f x := by
  rw [Alphabets.sum_pos_iff s f h]
  exact ⟨fun ⟨x,a,b,c⟩ => ⟨x,⟨a,b⟩,c⟩,fun ⟨x,⟨a,b⟩,c⟩ => ⟨x,a,b,c⟩⟩

-- Definition 5 for panel (g) of Figure 32. Arrows a→b, b→c, b→d, c→d and
-- latents U {a,d}, V {a,c}, W {b,c,d}. Every node also has a private error.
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

-- Definition 5 for the comparator. Arrows b→c, b→d, c→d and one latent
-- L {a,c,d}. Nothing links a and b.
structure Comparator (K α β γ δ : Type) [Field K] [LE K] where
  L : Type
  EA : Type
  EB : Type
  EC : Type
  ED : Type
  l : Source K L
  ea : Source K EA
  eb : Source K EB
  ec : Source K EC
  ed : Source K ED
  A : L → EA → α
  B : EB → β
  C : β → L → EC → γ
  D : β → γ → L → ED → δ

section laws
variable {α β γ δ : Type}

def PanelG.out (m : PanelG K α β γ δ) (w : m.W) (j : m.EB) (u : m.U) (i : m.EA) (l : m.ED)
    (v : m.V) (k : m.EC) : α × β × γ × δ :=
  let a := m.A u v i
  let b := m.B a w j
  let c := m.C b v w k
  (a,b,c,m.D b c u w l)

-- The observed law. All seven sources are independent.
def PanelG.law [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (m : PanelG K α β γ δ) (x : α × β × γ × δ) : K :=
  m.w.sum fun w => m.eb.sum fun j => m.u.sum fun u => m.ea.sum fun i => m.ed.sum fun l =>
    m.v.sum fun v => m.ec.sum fun k => if m.out w j u i l v k = x then 1 else 0

def Comparator.out (m : Comparator K α β γ δ) (l : m.L) (i : m.EA) (j : m.EB) (k : m.EC)
    (n : m.ED) : α × β × γ × δ :=
  let b := m.B j
  let c := m.C b l k
  (m.A l i,b,c,m.D b c l n)

def Comparator.law [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (m : Comparator K α β γ δ) (x : α × β × γ × δ) : K :=
  m.l.sum fun l => m.ea.sum fun i => m.eb.sum fun j => m.ec.sum fun k => m.ed.sum fun n =>
    if m.out l i j k n = x then 1 else 0
end laws

def panelG : Interpretations.Model K := fun α β γ δ _ _ _ _ p =>
  ∃ m : PanelG K α β γ δ, ∀ x, m.law x = p x

def comparator : Interpretations.Model K := fun α β γ δ _ _ _ _ p =>
  ∃ m : Comparator K α β γ δ, ∀ x, m.law x = p x

-- The law: a uniform on three labels, b an independent fair coin, and
-- (c,d) = (0,a) when b = false, (a,0) when b = true.
def Good : Fin 3 × Bool × Fin 3 × Fin 3 → Prop
  | (a,false,c,d) => c = 0 ∧ d = a
  | (a,true,c,d) => c = a ∧ d = 0

instance : DecidablePred Good := fun ⟨a,b,c,d⟩ => by
  cases b <;> (simp only [Good]; infer_instance)

def star (x : Fin 3 × Bool × Fin 3 × Fin 3) : K := if Good x then 1/6 else 0

-- No panel (g) mechanism, with any finite sources, has this law.
theorem star_excluded : ¬ panelG (K := K) (Fin 3) Bool (Fin 3) (Fin 3) star := by
  rintro ⟨m,hm⟩
  let su := prod m.u (prod m.ea m.ed)
  let sv := prod m.v m.ec
  let sw := prod m.w m.eb
  let a : m.U × m.EA × m.ED → m.V × m.EC → Fin 3 := fun u v => m.A u.1 v.1 u.2.1
  let b : Fin 3 → m.W × m.EB → Bool := fun x w => m.B x w.1 w.2
  let c : Bool → m.V × m.EC → m.W × m.EB → Fin 3 := fun y v w => m.C y v.1 w.1 v.2
  let d : Bool → Fin 3 → m.U × m.EA × m.ED → m.W × m.EB → Fin 3 :=
    fun y z u w => m.D y z u.1 w.1 u.2.2
  let out := fun w u v => let x := a u v; let y := b x w; let z := c y v w; (x,y,z,d y z u w)
  have law : ∀ x, (sw.sum fun w => su.sum fun u => sv.sum fun v => (ind (out w u v = x) : K))
      = star x := by
    intro x
    rw [← hm x]
    simp only [sw,su,sv,sum_prod,PanelG.law,ite_ind]
    rfl
  have good : ∀ w u v, Live sw w → Live su u → Live sv v → Good (out w u v) := by
    intro w u v hw hu hv
    apply Classical.byContradiction
    intro no
    have pos : (0:K) < star (out w u v) := by
      rw [← law]
      refine (sum_live_iff _ _ fun _ => sum_ind_nonneg _ _ fun _ => sum_ind_nonneg _ _
        fun _ => ind_nonneg _).mpr ⟨w,hw,?_⟩
      refine (sum_live_iff _ _ fun _ => sum_ind_nonneg _ _ fun _ => ind_nonneg _).mpr ⟨u,hu,?_⟩
      exact (sum_live_iff _ _ fun _ => ind_nonneg _).mpr ⟨v,hv,ind_pos.mpr rfl⟩
    simp only [star,no,if_false] at pos
    grind
  have split : ∀ x y, (sw.sum fun w => (ind (b x w = y) : K)) * pr su sv a x = 1/6 := by
    intro x y
    have e := law (x,y,if y then x else 0,if y then 0 else x)
    have g : Good (x,y,if y then x else 0,if y then 0 else x) := by cases y <;> simp [Good]
    simp only [star,g,if_true] at e
    rw [← e,← sum_mul_right]
    refine sum_congr _ _ _ fun w hw => ?_
    rw [pr,← sum_mul]
    refine sum_congr _ _ _ fun u hu => ?_
    rw [← sum_mul]
    refine sum_congr _ _ _ fun v hv => ?_
    have t := good w u v hw hu hv
    by_cases hx : a u v = x
    · by_cases hy : b x w = y
      · have : out w u v = (x,y,if y then x else 0,if y then 0 else x) := by
          simp only [out,hx,hy] at t ⊢
          cases y <;> simp only [Good] at t <;> simp [t.1] <;> (rw [← t.1]; simp [t.2])
        rw [ind_true hx,ind_true hy,ind_true this]; grind
      · have : ¬ out w u v = (x,y,if y then x else 0,if y then 0 else x) := by
          intro h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg (fun z => z.2.1) h
          simp only [out] at h1 h2
          rw [h1] at h2; exact hy h2
        rw [ind_false hy,ind_false this]; grind
    · have : ¬ out w u v = (x,y,if y then x else 0,if y then 0 else x) :=
        fun h => hx (congrArg Prod.fst h)
      rw [ind_false hx,ind_false this]; grind
  have both : ∀ x, (sw.sum fun w => (ind (b x w = false) : K)) +
      (sw.sum fun w => (ind (b x w = true) : K)) = 1 := by
    intro x
    rw [← sum_add,← sum_one sw]
    refine sum_congr _ _ _ fun w _ => ?_
    cases b x w <;> simp [ind] <;> grind
  have third : ∀ x, 3 * pr su sv a x = (1:K) := by
    intro x
    have h0 := split x false; have h1 := split x true; have h := both x
    generalize (sw.sum fun w => (ind (b x w = false) : K)) = p at *
    generalize (sw.sum fun w => (ind (b x w = true) : K)) = q at *
    grind
  have half : ∀ x, 2 * sw.sum (fun w => (ind (b x w = false) : K)) = 1 := by
    intro x
    have h0 := split x false; have h := third x
    generalize (sw.sum fun w => (ind (b x w = false) : K)) = p at *
    grind
  refine no_plan sw b half fun x y ne => ?_
  rcases share su sv a (third x) (third y) with ⟨u,v,v',hu,hv,hv',ex,ey⟩ | ⟨u,u',v,hu,hu',hv,ex,ey⟩
  · refine .inl fun w hw ⟨bx,b'⟩ => ne ?_
    have h1 := good w u v hw hu hv
    have h2 := good w u v' hw hu hv'
    simp only [out,ex,ey,bx,b',Good] at h1 h2
    rw [h1.1] at h1; rw [h2.1] at h2
    exact h1.2.symm.trans h2.2
  · refine .inr fun w hw ⟨bx,b'⟩ => ne ?_
    have h1 := good w u v hw hu hv
    have h2 := good w u' v hw hu' hv
    simp only [out,ex,ey,bx,b',Good] at h1 h2
    exact h1.1.symm.trans h2.1


section supports
variable {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
open Interpretations

theorem unit_sum (f : Unit → K) : (ThreeNode.unit (K := K)).sum f = f () := by
  simp only [Source.sum,ThreeNode.unit,weighted]; grind

-- A panel (g) mechanism from local tables on finite sources of full support.
theorem from_table {T Z : Type} (st : Source K T) (sz : Source K Z)
    (ht : ∀ t, Live st t) (hz : ∀ z, Live sz z)
    (a : T → T → α) (b : α → Z → β) (c : β → T → Z → γ) (d : β → γ → T → Z → δ)
    (S : α × β × γ × δ → Prop)
    (h : ∀ x, S x ↔ ∃ u v z, (let i := a u v; let j := b i z; let k := c j v z
      (i,j,k,d j k u z)) = x) :
    Supp (panelG (K := K)) α β γ δ S := by
  let m : PanelG K α β γ δ :=
    ⟨T,T,Z,Unit,Unit,Unit,Unit,st,st,sz,ThreeNode.unit,ThreeNode.unit,ThreeNode.unit,
      ThreeNode.unit,fun u v _ => a u v,fun x z _ => b x z,fun y v z _ => c y v z,
      fun y k u z _ => d y k u z⟩
  refine ⟨m.law,⟨m,fun _ => rfl⟩,fun x => ?_⟩
  have e : m.law x = sz.sum fun z => st.sum fun u => st.sum fun v =>
      ind ((let i := a u v; let j := b i z; let k := c j v z; (i,j,k,d j k u z)) = x) := by
    simp only [PanelG.law,ite_ind,m,unit_sum]
    rfl
  rw [e,h x]
  rw [sum_live_iff _ _ fun _ => sum_ind_nonneg _ _ fun _ => sum_ind_nonneg _ _
    fun _ => ind_nonneg _]
  constructor
  · rintro ⟨z,_,p⟩
    obtain ⟨u,_,p⟩ := (sum_live_iff _ _ fun _ => sum_ind_nonneg _ _
      fun _ => ind_nonneg _).mp p
    obtain ⟨v,_,p⟩ := (sum_live_iff _ _ fun _ => ind_nonneg _).mp p
    exact ⟨u,v,z,ind_pos.mp p⟩
  · rintro ⟨u,v,z,p⟩
    refine ⟨z,hz z,(sum_live_iff _ _ fun _ => sum_ind_nonneg _ _
      fun _ => ind_nonneg _).mpr ⟨u,ht u,?_⟩⟩
    exact (sum_live_iff _ _ fun _ => ind_nonneg _).mpr ⟨v,ht v,ind_pos.mpr p⟩

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem mem_cross {P Q : Type} {xs : List P} {ys : List Q} {x : P} {y : Q}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ cross xs ys := by
  simp only [cross,List.mem_flatMap,List.mem_map]
  exact ⟨x,hx,y,hy,rfl⟩

-- Every nonempty finite type carries a source with every state live.
omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem full_source {T : Type} (en : Enum T) (t : T) : ∃ s : Source K T, ∀ x, Live s x := by
  obtain ⟨xs,h⟩ := en
  obtain ⟨s,e,p⟩ := Def5Bridge.positive_source (K := K) xs
    (List.length_pos_of_mem (h t))
  exact ⟨s,fun x => ⟨e ▸ h x,p x⟩⟩

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem enum_events (S : α × β × γ × δ → Prop) (ha : Enum α) (hb : Enum β) (hc : Enum γ)
    (hd : Enum δ) : Enum {x // S x} := by
  classical
  obtain ⟨as,ha⟩ := ha; obtain ⟨bs,hb⟩ := hb; obtain ⟨cs,hc⟩ := hc; obtain ⟨ds,hd⟩ := hd
  refine ⟨(cross as (cross bs (cross cs ds))).filterMap
    (fun x => if h : S x then some ⟨x,h⟩ else none),?_⟩
  rintro ⟨⟨a,b,c,d⟩,h⟩
  rw [List.mem_filterMap]
  exact ⟨(a,b,c,d),mem_cross (ha a) (mem_cross (hb b) (mem_cross (hc c) (hd d))),by simp [h]⟩

-- Supports in which every occurring label a meets every occurring value b are
-- supports of panel (g), at every finite cardinality.
theorem mixed_support (S : α × β × γ × δ → Prop) (ha : Enum α) (hb : Enum β) (hc : Enum γ)
    (hd : Enum δ) (x0 : {x // S x})
    (mix : ∀ x y : {x // S x}, ∃ c d, S (x.val.1,y.val.2.1,c,d)) :
    Supp (panelG (K := K)) α β γ δ S := by
  classical
  let Ev := {x // S x}
  have en : Enum Ev := enum_events S ha hb hc hd
  obtain ⟨sz,hz⟩ := full_source (K := K) en x0
  by_cases one : ∀ x y : Ev, x.val.2.1 = y.val.2.1
  · -- One value of b. V supplies c. The row u is a table c ↦ event.
    let tab : Ev → γ → Ev := fun e c =>
      if e.val.2.2.1 = c then e
      else if h : ∃ f : Ev, f.val.2.2.1 = c then Classical.choose h else e
    have ht : ∀ e v : Ev, (tab e v.val.2.2.1).val.2.2.1 = v.val.2.2.1 := by
      intro e v
      have ex : ∃ f : Ev, f.val.2.2.1 = v.val.2.2.1 := ⟨v,rfl⟩
      by_cases q : e.val.2.2.1 = v.val.2.2.1
      · simp only [tab,q,if_true]
      · simp only [tab,q,if_false,ex,dif_pos]
        exact Classical.choose_spec ex
    refine from_table sz sz hz hz (fun u v => (tab u v.val.2.2.1).val.1)
      (fun _ _ => x0.val.2.1) (fun _ v _ => v.val.2.2.1)
      (fun _ c u _ => (tab u c).val.2.2.2) S fun x => ⟨?_,?_⟩
    · intro hx
      refine ⟨⟨x,hx⟩,⟨x,hx⟩,x0,?_⟩
      have t : tab ⟨x,hx⟩ x.2.2.1 = ⟨x,hx⟩ := by simp only [tab,if_true]
      have b := one x0 ⟨x,hx⟩
      simp only [t]
      simp only at b
      rw [b]
    · rintro ⟨u,v,z,rfl⟩
      have h := (tab u v.val.2.2.1).property
      have b := one x0 (tab u v.val.2.2.1)
      have c := ht u v
      simp only
      rw [b]
      have := h
      revert this
      generalize tab u v.val.2.2.1 = f at *
      rw [← c]
      exact id
  · -- Two values of b. Off the diagonal a is a fixed label r, and W gives r a
    -- value of b that no other label receives.
    have two : ∀ b : β, ∃ y : Ev, y.val.2.1 ≠ b := by
      intro b
      apply Classical.byContradiction
      intro no
      have all : ∀ y : Ev, y.val.2.1 = b :=
        fun y => Classical.byContradiction fun h => no ⟨y,h⟩
      exact one fun x y => (all x).trans (all y).symm
    let oth : β → Ev := fun b => Classical.choose (two b)
    have hoth : ∀ b, (oth b).val.2.1 ≠ b := fun b => Classical.choose_spec (two b)
    let r : α := x0.val.1
    -- pick t e f: outputs (c,d) for the label of e and the b value of f,
    -- equal to those of the target t when they apply.
    let pick : Ev → Ev → Ev → γ × δ := fun t e f =>
      if t.val.1 = e.val.1 ∧ t.val.2.1 = f.val.2.1 then (t.val.2.2.1,t.val.2.2.2)
      else (Classical.choose (mix e f),Classical.choose (Classical.choose_spec (mix e f)))
    have hpick : ∀ t e f, S (e.val.1,f.val.2.1,(pick t e f).1,(pick t e f).2) := by
      intro t e f
      by_cases q : t.val.1 = e.val.1 ∧ t.val.2.1 = f.val.2.1
      · simp only [pick,q,and_self,if_true]
        rw [← q.1,← q.2]
        exact t.property
      · simp only [pick,q,if_false]
        exact Classical.choose_spec (Classical.choose_spec (mix e f))
    let fr : Ev → Ev := fun t => if t.val.1 = r then t else oth t.val.2.1
    let fo : Ev → Ev := fun t => if t.val.1 = r then oth t.val.2.1 else t
    have ne : ∀ t, (fr t).val.2.1 ≠ (fo t).val.2.1 := by
      intro t
      by_cases q : t.val.1 = r
      · simp only [fr,fo,q,if_true]; exact (hoth _).symm
      · simp only [fr,fo,q,if_false]; exact hoth _
    have enT : Enum (Ev × Bool) := by
      obtain ⟨xs,h⟩ := en
      exact ⟨cross xs [false,true],fun ⟨x,b⟩ => mem_cross (h x) (by cases b <;> simp)⟩
    obtain ⟨st,ht⟩ := full_source (K := K) enT (x0,false)
    refine from_table st sz ht hz (fun u v => if u = v then u.1.val.1 else r)
      (fun x t => if x = r then (fr t).val.2.1 else (fo t).val.2.1)
      (fun y v t => if y = (fr t).val.2.1 then (pick t x0 (fr t)).1 else (pick t v.1 (fo t)).1)
      (fun y _ u t => if y = (fr t).val.2.1 then (pick t x0 (fr t)).2 else (pick t u.1 (fo t)).2)
      S fun x => ⟨?_,?_⟩
    · intro hx
      let t : Ev := ⟨x,hx⟩
      by_cases q : x.1 = r
      · refine ⟨(t,false),(t,true),t,?_⟩
        have f : fr t = t := by simp only [fr,t,q,if_true]
        have p : pick t x0 t = (x.2.2.1,x.2.2.2) := by
          simp only [pick,t]; rw [if_pos ⟨q,trivial⟩]
        have n : ¬ ((t,false) : Ev × Bool) = (t,true) := by simp
        simp only [n,if_false,if_true,f,p]
        simp only [t,← q]
      · refine ⟨(t,false),(t,false),t,?_⟩
        have f : fo t = t := by simp only [fo,t,q,if_false]
        have p : pick t t t = (x.2.2.1,x.2.2.2) := by simp only [pick,t,and_self,if_true]
        have n : ¬ t.val.2.1 = (fr t).val.2.1 := by
          have := ne t; rw [f] at this; exact this.symm
        have q' : ¬ t.val.1 = r := q
        simp only [if_true,q',if_false,f,n,p]
        rfl
    · rintro ⟨u,v,t,rfl⟩
      by_cases q : (if u = v then u.1.val.1 else r) = r
      · simp only [q,if_true]
        exact hpick t x0 (fr t)
      · have uv : u = v := by
          apply Classical.byContradiction
          intro n; exact q (by simp only [n,if_false])
        subst uv
        simp only [if_true] at q ⊢
        have n := (ne t).symm
        simp only [q,if_false,n]
        exact hpick t u.1 (fo t)

-- In the comparator a and b have no common ancestor, so its supports are mixed.
theorem supports_incl (ha : Enum α) (hb : Enum β) (hc : Enum γ) (hd : Enum δ) :
    SuppIncl (comparator (K := K)) panelG α β γ δ := by
  rintro S ⟨p,⟨m,hm⟩,hs⟩
  have key : ∀ x, S x ↔ ∃ l i j k n, Live m.l l ∧ Live m.ea i ∧ Live m.eb j ∧ Live m.ec k ∧
      Live m.ed n ∧ m.out l i j k n = x := by
    intro x
    rw [← hs x,← hm x]
    simp only [Comparator.law,ite_ind]
    have n5 : ∀ l i j k n, (0:K) ≤ ind (m.out l i j k n = x) := fun _ _ _ _ _ => ind_nonneg _
    have n4 := fun l i j k => sum_ind_nonneg m.ed _ (n5 l i j k)
    have n3 := fun l i j => sum_ind_nonneg m.ec _ (n4 l i j)
    have n2 := fun l i => sum_ind_nonneg m.eb _ (n3 l i)
    have n1 := fun l => sum_ind_nonneg m.ea _ (n2 l)
    rw [sum_live_iff _ _ n1]
    constructor
    · rintro ⟨l,hl,q⟩
      obtain ⟨i,hi,q⟩ := (sum_live_iff _ _ (n2 l)).mp q
      obtain ⟨j,hj,q⟩ := (sum_live_iff _ _ (n3 l i)).mp q
      obtain ⟨k,hk,q⟩ := (sum_live_iff _ _ (n4 l i j)).mp q
      obtain ⟨n,hn,q⟩ := (sum_live_iff _ _ (n5 l i j k)).mp q
      exact ⟨l,i,j,k,n,hl,hi,hj,hk,hn,ind_pos.mp q⟩
    · rintro ⟨l,i,j,k,n,hl,hi,hj,hk,hn,q⟩
      exact ⟨l,hl,(sum_live_iff _ _ (n2 l)).mpr ⟨i,hi,(sum_live_iff _ _ (n3 l i)).mpr
        ⟨j,hj,(sum_live_iff _ _ (n4 l i j)).mpr ⟨k,hk,(sum_live_iff _ _ (n5 l i j k)).mpr
          ⟨n,hn,ind_pos.mpr q⟩⟩⟩⟩⟩
  obtain ⟨l,hl⟩ := live_exists m.l
  obtain ⟨i,hi⟩ := live_exists m.ea
  obtain ⟨j,hj⟩ := live_exists m.eb
  obtain ⟨k,hk⟩ := live_exists m.ec
  obtain ⟨n,hn⟩ := live_exists m.ed
  refine mixed_support S ha hb hc hd ⟨_,(key _).mpr ⟨l,i,j,k,n,hl,hi,hj,hk,hn,rfl⟩⟩ ?_
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨l,i,_,k,n,hl,hi,_,hk,hn,rfl⟩ := (key x).mp hx
  obtain ⟨_,_,j,_,_,_,_,hj,_,_,rfl⟩ := (key y).mp hy
  exact ⟨_,_,(key _).mpr ⟨l,i,j,k,n,hl,hi,hj,hk,hn,rfl⟩⟩

end supports

-- The comparator has the law: L is the label and b is a private fair coin.
def starModel : Comparator K (Fin 3) Bool (Fin 3) (Fin 3) :=
  ⟨Fin 3,Unit,Bool,Unit,Unit,Alphabets.third,ThreeNode.unit,Alphabets.half,ThreeNode.unit,
    ThreeNode.unit,fun l _ => l,fun j => j,fun b l _ => if b then l else 0,
    fun b _ l _ => if b then 0 else l⟩

theorem star_realized : comparator (K := K) (Fin 3) Bool (Fin 3) (Fin 3) star := by
  refine ⟨starModel,?_⟩
  rintro ⟨a,b,c,d⟩
  simp only [Comparator.law,starModel,Comparator.out,Source.sum,ThreeNode.unit,Alphabets.third,
    Alphabets.half,weighted,star]
  revert a b c d
  have e : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  intro a b c d
  rcases e a with rfl | rfl | rfl <;> rcases e c with rfl | rfl | rfl <;>
    rcases e d with rfl | rfl | rfl <;> cases b <;> simp [Good] <;> grind

-- Interpretation B of Conjecture 3 fails for G = comparator and
-- G' = panel (g) of Figure 32: every support of G at every finite cardinality
-- is a support of G', but the star law is a law of G and not of G'.
theorem not_interpB : ¬ Interpretations.InterpB (comparator (K := K)) panelG := fun h =>
  star_excluded (h (fun _ _ _ _ _ _ _ _ ha hb hc hd => supports_incl ha hb hc hd)
    (Fin 3) Bool (Fin 3) (Fin 3) Interpretations.enum_three Interpretations.enum_bool
    Interpretations.enum_three Interpretations.enum_three star star_realized)


end Figure32a.Refute


namespace Figure32a.Star

-- The two events for i are (i,false,c0,i) and (i,true,tip i,i).
-- Neither W nor Z is assumed finite. The conclusion gives an injection.
variable {I U V W Z C : Type}
def Fits (label : U → V → I) (side : I → W → Z → Bool)
    (emit : Bool → V → W → C) (readD : U → Z → Bool → C → I)
    (c0 : C) (tip : I → C) : Prop :=
  (∀ u v w z, let i := label u v; let b := side i w z
              emit b v w = (if b then tip i else c0) ∧ readD u z b (emit b v w) = i) ∧
  (∀ i b, ∃ u v w z, label u v = i ∧ side i w z = b)

theorem lower {label : U → V → I} {side : I → W → Z → Bool}
    {emit : Bool → V → W → C} {readD : U → Z → Bool → C → I}
    {c0 : C} {tip : I → C} (distinct : ∀ i j, tip i = tip j → i = j)
    (h : Fits label side emit readD c0 tip) :
    (∃ f : I → W, ∀ i j, f i = f j → i = j) ∨
    (∃ f : I → Z, ∀ i j, f i = f j → i = j) := by
  classical
  have one : ∀ u v w z, side (label u v) w z = true →
      emit true v w = tip (label u v) := by
    intro u v w z e
    simpa only [e,if_true] using (h.1 u v w z).1
  have zero : ∀ u v w z, side (label u v) w z = false →
      readD u z false c0 = label u v := by
    intro u v w z e
    have t := h.1 u v w z
    dsimp only at t
    rw [e] at t
    have a := t.2
    rw [t.1] at a
    exact a
  by_cases flat : ∀ u v v', label u v = label u v'
  · left
    have pick : ∀ i, ∃ w, ∀ v, emit true v w = tip i := by
      intro i
      obtain ⟨u,v,w,z,rfl,e⟩ := h.2 i true
      exact ⟨w,fun t => by rw [← flat u t v] at e ⊢; exact one u t w z e⟩
    refine ⟨fun i => Classical.choose (pick i),?_⟩
    intro i j eq
    obtain ⟨_,v,_⟩ := h.2 i true
    apply distinct
    exact (Classical.choose_spec (pick i) v).symm.trans
      ((congrArg (emit true v) eq).trans (Classical.choose_spec (pick j) v))
  · right
    obtain ⟨u,hn⟩ := Classical.not_forall.mp flat
    have fixed : ∀ v t, label t v = label u v := by
      intro v t
      have other : ∃ x, label u x ≠ label u v := by
        apply Classical.byContradiction
        intro no
        apply hn
        have same : ∀ x, label u x = label u v :=
          fun x => Classical.byContradiction fun ne => no ⟨x,ne⟩
        exact fun x y => (same x).trans (same y).symm
      obtain ⟨x,ne⟩ := other
      obtain ⟨_,_,w₀,z₀,_,e₀⟩ := h.2 (label u x) false
      obtain ⟨_,_,w,z,_,e⟩ := h.2 (label t v) true
      have yes : side (label u v) w z₀ = true := by
        cases q : side (label u v) w z₀ with
        | true => rfl
        | false => exact False.elim (ne ((zero u x w₀ z₀ e₀).symm.trans (zero u v w z₀ q)))
      exact distinct _ _ ((one t v w z e).symm.trans (one u v w z₀ yes))
    have pick : ∀ i, ∃ z, readD u z false c0 = i := by
      intro i
      obtain ⟨t,v,w,z,rfl,e⟩ := h.2 i false
      rw [fixed v t] at e ⊢
      exact ⟨z,zero u v w z e⟩
    refine ⟨fun i => Classical.choose (pick i),?_⟩
    intro i j eq
    have a := Classical.choose_spec (pick i)
    dsimp only at eq
    rw [eq] at a
    exact a.symm.trans (Classical.choose_spec (pick j))

-- One Z state per label suffices. C uses the label itself as its tip.
theorem upper [DecidableEq I] (c0 : I) (other : ∀ i : I, ∃ j, i ≠ j) :
    Fits (fun (_ : Unit) (v : I) => v)
      (fun i (_ : Unit) z => decide (i ≠ z))
      (fun b v _ => if b then v else c0)
      (fun _ z b c => if b then c else z) c0 id := by
  constructor
  · intro u v w z
    by_cases e : v = z <;> simp [e]
  · intro i b
    obtain ⟨j,h⟩ := other i
    cases b with
    | false => exact ⟨(),i,(),i,rfl,by simp⟩
    | true => exact ⟨(),i,(),j,rfl,by simp [h]⟩

open ProfileTest RowSplit

theorem realizes {label : U → V → I} {side : I → W → Z → Bool}
    {emit : Bool → V → W → C} {readD : U → Z → Bool → C → I}
    {c0 : C} {tip : I → C} (h : Fits label side emit readD c0 tip)
    {n : Nat} (s : Fin n → Assignment (alphabet I Bool C))
    (inside : ∀ (i : I) (b : Bool), ∃ k, event i b (if b then tip i else c0) = s k)
    (cover : ∀ k, ∃ (i : I) (b : Bool), event i b (if b then tip i else c0) = s k) :
    Realizes E s := by
  apply RowSplit.realizes label side emit (fun _ => id) s readD id (fun _ _ => rfl)
  · exact fun u v w z => (h.1 u v w z).2
  · intro u v w z
    unfold imageRow
    dsimp only
    rw [(h.1 u v w z).1]
    exact inside _ _
  · intro k
    obtain ⟨i,b,e⟩ := cover k
    obtain ⟨u,v,w,z,rfl,rfl⟩ := h.2 i b
    refine ⟨u,v,w,z,?_⟩
    unfold imageRow
    dsimp only
    rw [(h.1 u v w z).1]
    exact e

end Figure32a.Star


namespace Figure32a.GrowingZ
variable {K : Type} (bad : K → K → Bool → Prop)

-- A bad pair may not choose the same indicated bit. A self-pair bans a bit.
def Safe (p : K → Bool) := ∀ i j b, bad i j b → p i = b → p j = b → False

inductive Force (k : K) (b : Bool) : K → Bool → Prop
  | seed : Force k b k b
  | step {i j t} : Force k b i t → (bad i j t ∨ bad j i t) → Force k b j (!t)

def Consistent (k : K) (b : Bool) :=
  ∀ i t, Force bad k b i t → Force bad k b i (!t) → False

theorem extendPlan {p : K → Bool} (base : Safe bad p) (k : K) (b : Bool) :
    Consistent bad k b ↔ ∃ q, Safe bad q ∧ q k = b := by
  classical
  constructor
  · intro ok
    let q := fun i => if Force bad k b i true then true else
      if Force bad k b i false then false else p i
    have keep : ∀ i t, Force bad k b i t → q i = t := by
      intro i t h
      cases t with
      | true => simp [q,h]
      | false => simp [q,h,show ¬Force bad k b i true from ok i false h]
    have unchanged : ∀ i t, q i = t → ¬Force bad k b i t → p i = t := by
      intro i t eq no
      by_cases h : Force bad k b i true
      · exact False.elim (no (eq ▸ (show Force bad k b i (q i) by rw [keep i true h]; exact h)))
      by_cases g : Force bad k b i false
      · exact False.elim (no (eq ▸ (show Force bad k b i (q i) by rw [keep i false g]; exact g)))
      simpa [q,h,g] using eq
    refine ⟨q,?_,keep k b .seed⟩
    intro i j t clash hi hj
    have flip : (!t) ≠ t := by cases t <;> decide
    apply base i j t clash
    · exact unchanged i t hi fun h => flip ((keep j (!t) (.step h (.inl clash))).symm.trans hj)
    · exact unchanged j t hj fun h => flip ((keep i (!t) (.step h (.inr clash))).symm.trans hi)
  · rintro ⟨q,safe,eq⟩
    have follows : ∀ i t, Force bad k b i t → q i = t := by
      intro i t h
      induction h with
      | seed => exact eq
      | @step i j t _ clash ih =>
        have ne : q j ≠ t := by
          intro e
          exact clash.elim (fun c => safe i j t c ih e) (fun c => safe j i t c e ih)
        cases t <;> cases e : q j <;> simp_all
    intro i t h g
    have e := (follows i t h).symm.trans (follows i (!t) g)
    cases t <;> contradiction

variable {A U V W C : Type} (row : U → V → A) (emit : Bool → V → W → C)
    (target : A → Bool → C → Prop)

-- Only cells in the same U row can collide. W and V can both differ.
def conflict (i j : A × W) (b : Bool) : Prop :=
  ∃ u v v', row u v = i.1 ∧ row u v' = j.1 ∧
    (¬target i.1 b (emit b v i.2) ∨
      (i.1 ≠ j.1 ∧ emit b v i.2 = emit b v' j.2))

def Feasible :=
  ∃ (Z : Type) (plan : Z → A × W → Bool) (decode : U → Z → Bool → C → A),
    (∀ u v w z, let a := row u v; let b := plan z (a,w)
                target a b (emit b v w) ∧ decode u z b (emit b v w) = a) ∧
    (∀ a b c, target a b c → ∃ u v w z,
      row u v = a ∧ plan z (a,w) = b ∧ emit b v w = c)

theorem criterion (a0 : A) (nonempty : ∃ a b c, target a b c) :
    Feasible row emit target ↔
    (∃ p, Safe (conflict row emit target) p) ∧
    ∀ a b c, target a b c → ∃ u v w, row u v = a ∧ emit b v w = c ∧
      Consistent (conflict row emit target) (a,w) b := by
  classical
  constructor
  · rintro ⟨Z,plan,decode,law,hit⟩
    have safe : ∀ z, Safe (conflict row emit target) (plan z) := by
      rintro z ⟨a,w⟩ ⟨a',w'⟩ b ⟨u,v,v',rfl,rfl,bad⟩ h g
      have x := law u v w z
      have y := law u v' w' z
      dsimp only at x y bad
      rw [h] at x
      rw [g] at y
      rcases bad with no | ⟨ne,e⟩
      · exact no x.1
      · rw [e] at x
        exact ne (x.2.symm.trans y.2)
    obtain ⟨a,b,c,t⟩ := nonempty
    obtain ⟨_,_,_,z,_⟩ := hit a b c t
    refine ⟨⟨_,safe z⟩,?_⟩
    intro l y x hx
    obtain ⟨u,v,w,s,h,e,f⟩ := hit l y x hx
    exact ⟨u,v,w,h,f,(extendPlan _ (safe z) _ _).mpr ⟨_,safe s,e⟩⟩
  · rintro ⟨⟨p,base⟩,loc⟩
    let Z := {t : A × Bool × C // target t.1 t.2.1 t.2.2}
    have witness : ∀ z : Z, ∃ q, Safe (conflict row emit target) q ∧
        ∃ u v w, row u v = z.val.1 ∧ q (z.val.1,w) = z.val.2.1 ∧
          emit z.val.2.1 v w = z.val.2.2 := by
      rintro ⟨⟨a,b,c⟩,ht⟩
      obtain ⟨u,v,w,h,e,ok⟩ := loc a b c ht
      obtain ⟨q,s,g⟩ := (extendPlan _ base _ _).mp ok
      exact ⟨q,s,u,v,w,h,g,e⟩
    let plan := fun z => Classical.choose (witness z)
    have safe : ∀ z, Safe (conflict row emit target) (plan z) :=
      fun z => (Classical.choose_spec (witness z)).1
    let seen := fun u z b c => ∃ v w, plan z (row u v,w) = b ∧ emit b v w = c
    let decode := fun u z b c => if h : seen u z b c then row u (Classical.choose h) else a0
    refine ⟨Z,plan,decode,?_,fun a b c ht =>
      ?_⟩
    · intro u v w z
      let b := plan z (row u v,w)
      constructor
      · exact Classical.byContradiction fun no =>
          safe z (row u v,w) (row u v,w) b ⟨u,v,v,rfl,rfl,.inl no⟩ rfl rfl
      · have h : seen u z b (emit b v w) := ⟨v,w,rfl,rfl⟩
        change decode u z b (emit b v w) = _
        unfold decode
        rw [dif_pos h]
        obtain ⟨w',g,e⟩ := Classical.choose_spec h
        exact Classical.byContradiction fun ne =>
          safe z (row u (Classical.choose h),w') (row u v,w) b
            ⟨u,_,v,rfl,rfl,.inr ⟨ne,e⟩⟩ g rfl
    · let z : Z := ⟨(a,b,c),ht⟩
      obtain ⟨u,v,w,h,e,f⟩ := (Classical.choose_spec (witness z)).2
      exact ⟨u,v,w,z,h,e,f⟩

end Figure32a.GrowingZ

namespace Figure32a.GrowingZ
open ProfileTest RowSplit

theorem realizes {A U V W C : Type} {row : U → V → A} {emit : Bool → V → W → C}
    {target : A → Bool → C → Prop} (h : Feasible row emit target)
    {n : Nat} (s : Fin n → Assignment (alphabet A Bool C))
    (inside : ∀ a b c, target a b c → ∃ k, event a b c = s k)
    (cover : ∀ k, ∃ a b c, target a b c ∧ event a b c = s k) :
    Realizes E s := by
  obtain ⟨Z,plan,decode,law,hit⟩ := h
  apply RowSplit.realizes row (fun a w z => plan z (a,w)) emit (fun _ => id)
    s decode id (fun _ _ => rfl)
  · exact fun u v w z => (law u v w z).2
  · exact fun u v w z => inside _ _ _ (law u v w z).1
  · intro k
    obtain ⟨a,b,c,t,e⟩ := cover k
    obtain ⟨u,v,w,z,rfl,rfl,rfl⟩ := hit a b c t
    exact ⟨u,v,w,z,e⟩

end Figure32a.GrowingZ

namespace Figure32a.OneForced
open ProfileTest Node Mixed Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

-- No B value used by the label of m is the only B value of some label.
def Loose (m : Fin n) : Prop :=
  ∀ k, s k a = s m a → ∀ i, ¬ forced s i (s k b)

-- One plan. Every label gets one event, the requested label gets the request,
-- and no other label sits at the B value given to m.
theorem plan (m w : Fin n) (h : Loose s m) :
    ∃ q : X a → Fin n, (∀ i, s (q (s i a)) a = s i a) ∧ q (s w a) = w ∧
      ∀ i, s i a ≠ s m a → s (q (s i a)) b ≠ s (q (s m a)) b := by
  have away (k : Fin n) (hk : s k a = s m a) (i : Fin n) :
      ∃ j, s j a = s i a ∧ s j b ≠ s k b := by
    apply Classical.byContradiction
    intro none
    exact h k hk i (fun j hj => Classical.byContradiction fun ne => none ⟨j,hj,ne⟩)
  have base : ∃ k, s k a = s m a ∧ (s w a = s m a → k = w) ∧
      (s w a ≠ s m a → s w b ≠ s k b) := by
    by_cases e : s w a = s m a
    · exact ⟨w,e,fun _ => rfl,fun ne => absurd e ne⟩
    · obtain ⟨j,hj,ne⟩ := away m rfl m
      by_cases f : s w b = s m b
      · exact ⟨j,hj,fun x => absurd x e,fun _ x => ne (x.symm.trans f)⟩
      · exact ⟨m,rfl,fun x => absurd x e,fun _ => f⟩
  obtain ⟨k,ka,kw,kb⟩ := base
  have each (v : X a) : ∃ j, (∀ i, s i a = v → s j a = v) ∧ (v = s w a → j = w) ∧
      (v = s m a → j = k) ∧ (∀ i, s i a = v → v ≠ s m a → s j b ≠ s k b) := by
    by_cases e : v = s m a
    · exact ⟨k,fun _ _ => ka.trans e.symm,fun x => kw (x.symm.trans e),fun _ => rfl,
        fun _ _ ne => absurd e ne⟩
    by_cases f : v = s w a
    · exact ⟨w,fun _ _ => f.symm,fun _ => rfl,fun x => absurd x e,
        fun _ _ _ => kb (fun x => e (f.trans x))⟩
    by_cases g : ∃ i, s i a = v
    · obtain ⟨i,hi⟩ := g
      obtain ⟨j,ja,jb⟩ := away k ka i
      exact ⟨j,fun _ _ => ja.trans hi,fun x => absurd x f,fun x => absurd x e,fun _ _ _ => jb⟩
    · exact ⟨w,fun i hi => absurd ⟨i,hi⟩ g,fun _ => rfl,fun x => absurd x e,
        fun i hi => absurd ⟨i,hi⟩ g⟩
  let q := fun v => choose (each v)
  have hq (v) := choose_spec (each v)
  refine ⟨q,fun i => (hq _).1 i rfl,(hq _).2.1 rfl,?_⟩
  intro i ne
  have hm : q (s m a) = k := (hq _).2.2.1 rfl
  rw [hm]
  exact (hq _).2.2.2 i rfl ne

-- A shows the common label of row and column, and the label of m otherwise.
theorem loose_test (m : Fin n) (h : Loose s m) : Test G32 s := by
  let q := fun w => choose (plan s m w h)
  have hq (w) := choose_spec (plan s m w h)
  let lab := fun u v : Fin n => if s u a = s v a then u else m
  let out := fun t : Fin 3 → Fin n => q (t 2) (s (lab (t 0) (t 1)) a)
  have hout (t) : s (out t) a = s (lab (t 0) (t 1)) a := (hq _).1 _
  -- Two labels, one of them that of m, are told apart by B under a single plan.
  have tell (w x i j : Fin n) (hi : s i a = s x a ∨ s i a = s m a)
      (hj : s j a = s x a ∨ s j a = s m a)
      (same : s (q w (s i a)) b = s (q w (s j a)) b) : q w (s i a) = q w (s j a) := by
    by_cases e : s i a = s j a
    · rw [e]
    · by_cases im : s i a = s m a
      · have jm : s j a ≠ s m a := fun x => e (im.trans x.symm)
        rw [im] at same
        exact absurd same.symm ((hq w).2.2 j jm)
      · by_cases jm : s j a = s m a
        · rw [jm] at same
          exact absurd same ((hq w).2.2 i im)
        · exact absurd ((hi.resolve_right im).trans (hj.resolve_right jm).symm) e
  have row (u v) : s (lab u v) a = s u a ∨ s (lab u v) a = s m a := by
    by_cases e : s u a = s v a
    · exact Or.inl (by simp only [lab,if_pos e])
    · exact Or.inr (by simp only [lab,if_neg e])
  have col (u v) : s (lab u v) a = s v a ∨ s (lab u v) a = s m a := by
    by_cases e : s u a = s v a
    · exact Or.inl (by simp only [lab,if_pos e]; exact e)
    · exact Or.inr (by simp only [lab,if_neg e])
  refine ⟨out,?_,?_⟩
  · intro e
    have : lab e e = e := by simp [lab]
    show s (q e (s (lab e e) a)) = s e
    rw [this]
    exact congrArg s (hq e).2.1
  · intro i t u hl hp
    cases i with
    | a =>
      rw [hout,hout,hl 0 (Or.inl rfl),hl 1 (Or.inr rfl)]
    | b =>
      have ha := hp a rfl
      rw [hout,hout] at ha
      show s (q (t 2) _) b = s (q (u 2) _) b
      rw [hl 2 rfl,ha]
    | c =>
      have hb : s (q (t 2) _) b = s (q (u 2) _) b := hp b rfl
      rw [hl 2 (Or.inr rfl)] at hb
      have cv := col (t 0) (t 1)
      rw [hl 1 (Or.inl rfl)] at cv
      show s (q (t 2) _) c = s (q (u 2) _) c
      rw [hl 2 (Or.inr rfl)]
      rw [hl 1 (Or.inl rfl)] at hb ⊢
      rw [tell (u 2) (u 1) _ _ cv (col (u 0) (u 1)) hb]
    | d =>
      have hb : s (q (t 2) _) b = s (q (u 2) _) b := hp b (Or.inl rfl)
      rw [hl 2 (Or.inr rfl)] at hb
      have cv := row (t 0) (t 1)
      rw [hl 0 (Or.inl rfl)] at cv
      show s (q (t 2) _) d = s (q (u 2) _) d
      rw [hl 2 (Or.inr rfl)]
      rw [hl 0 (Or.inl rfl)] at hb ⊢
      rw [tell (u 2) (u 0) _ _ cv (row (u 0) (u 1)) hb]

theorem loose_realizes (m : Fin n) (h : Loose s m) : Realizes G32 s :=
  ofTest G32 s m (loose_test s m h)

-- At most one B value is the only B value of some label. No bound on any alphabet.
theorem one_forced (e : Fin n)
    (one : ∀ i j, forced s i (s i b) → forced s j (s j b) → s i b = s j b) :
    Realizes G32 s := by
  by_cases f : ∃ i, forced s i (s i b)
  case neg =>
    apply loose_realizes s e
    intro k _ i hi
    have eq := hi i rfl
    exact f ⟨i,by rw [eq]; exact hi⟩
  obtain ⟨i,hi⟩ := f
  by_cases all : ∀ j, ∃ k, s k a = s j a ∧ s k b = s i b
  · exact chain e_to_f f_to_g X n e s (commonB_realize s e (s i b) all)
  · obtain ⟨m,hm⟩ := Classical.not_forall.mp all
    apply loose_realizes s m
    intro k hk j hj
    have eq := hj j rfl
    have : s j b = s i b := one j i (by rw [eq]; exact hj) hi
    exact hm ⟨k,hk,eq.symm.trans this⟩

end Figure32a.OneForced

/-! Two cases of claim C17: supports that panel (g) of Figure 32 realizes.
`table_realizes` turns a table with plans into a mechanism of shape G32. -/

namespace Figure32a.PanelGCases
open ProfileTest Node Mixed Color Columns Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

/-- `x` is accepted at `y` by some label whose only B value is `y`. -/
def Public (y : X b) (x : X c) : Prop := ∃ f, forced s f y ∧ s f c = x

theorem public_available {y : X b} {x : X c} (h : Public s y x) :
    ∃ v, available s v y x := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨s f a,f,rfl,hf f rfl,e⟩

/-- A table shared by all plans. B sees the label and the plan, C sees B, the column and
the plan, and D recovers the label from B, C, the row and the plan.
The index types are arbitrary: only one row, column and plan per event is used. -/
theorem table_test {U V W : Type _} (cell : U → V → X a) (side : W → X a → X b)
    (out : W → X b → V → X c)
    (law : ∀ w u v, available s (cell u v) (side w (cell u v)) (out w (side w (cell u v)) v))
    (dec : ∀ w u v v', side w (cell u v) = side w (cell u v') →
      out w (side w (cell u v)) v = out w (side w (cell u v')) v' → cell u v = cell u v')
    (hit : ∀ k, ∃ w u v, cell u v = s k a ∧ side w (s k a) = s k b ∧ out w (s k b) v = s k c) :
    Test G32 s := by
  let pw := fun k => choose (hit k)
  let pu := fun k => choose (choose_spec (hit k))
  let pv := fun k => choose (choose_spec (choose_spec (hit k)))
  have hp (k) : cell (pu k) (pv k) = s k a ∧ side (pw k) (s k a) = s k b ∧
      out (pw k) (s k b) (pv k) = s k c := choose_spec (choose_spec (choose_spec (hit k)))
  -- The requested event if it matches, else any event with the same first three entries.
  let pick := fun (k : Fin n) (v : X a) (y : X b) (x : X c) =>
    if s k a = v ∧ s k b = y ∧ s k c = x then k else
    if e : available s v y x then choose e else k
  have hpick (k v y x) (e : available s v y x) :
      s (pick k v y x) a = v ∧ s (pick k v y x) b = y ∧ s (pick k v y x) c = x := by
    by_cases h : s k a = v ∧ s k b = y ∧ s k c = x
    · simp only [pick,if_pos h]; exact h
    · simp only [pick,if_neg h,dif_pos e]; exact choose_spec e
  let ca := fun t : Fin 3 → Fin n => cell (pu (t 0)) (pv (t 1))
  let cb := fun t : Fin 3 → Fin n => side (pw (t 2)) (ca t)
  let cc := fun t : Fin 3 → Fin n => out (pw (t 2)) (cb t) (pv (t 1))
  let r := fun t : Fin 3 → Fin n => pick (t 2) (ca t) (cb t) (cc t)
  have hr (t) : s (r t) a = ca t ∧ s (r t) b = cb t ∧ s (r t) c = cc t :=
    hpick _ _ _ _ (law _ _ _)
  refine ⟨r,?_,?_⟩
  · intro e
    obtain ⟨h1,h2,h3⟩ := hp e
    have ea : ca (fun _ => e) = s e a := h1
    have eb : cb (fun _ => e) = s e b := by simp only [cb,ea]; exact h2
    have ec : cc (fun _ => e) = s e c := by simp only [cc,eb]; exact h3
    show s (pick e _ _ _) = s e
    rw [ea,eb,ec]
    simp [pick]
  · intro i t u hl par
    cases i with
    | a => rw [(hr t).1,(hr u).1]; simp only [ca,hl 0 (Or.inl rfl),hl 1 (Or.inr rfl)]
    | b =>
      have h := par a rfl
      rw [(hr t).1,(hr u).1] at h
      rw [(hr t).2.1,(hr u).2.1]; simp only [cb,h,hl 2 rfl]
    | c =>
      have h := par b rfl
      rw [(hr t).2.1,(hr u).2.1] at h
      rw [(hr t).2.2,(hr u).2.2]; simp only [cc,h,hl 1 (Or.inl rfl),hl 2 (Or.inr rfl)]
    | d =>
      have h := par b (Or.inl rfl)
      have h' := par c (Or.inr rfl)
      rw [(hr t).2.1,(hr u).2.1] at h
      rw [(hr t).2.2,(hr u).2.2] at h'
      have e0 : t 0 = u 0 := hl 0 (Or.inl rfl)
      have e2 : t 2 = u 2 := hl 2 (Or.inr rfl)
      have ha : ca t = ca u := by
        simp only [cc,cb,ca,e0,e2] at h h' ⊢
        exact dec _ _ _ _ h h'
      show s (pick _ _ _ _) d = s (pick _ _ _ _) d
      rw [ha,h,h',e2]

theorem table_realizes {U V W : Type _} (e : Fin n) (cell : U → V → X a)
    (side : W → X a → X b) (out : W → X b → V → X c)
    (law : ∀ w u v, available s (cell u v) (side w (cell u v)) (out w (side w (cell u v)) v))
    (dec : ∀ w u v v', side w (cell u v) = side w (cell u v') →
      out w (side w (cell u v)) v = out w (side w (cell u v')) v' → cell u v = cell u v')
    (hit : ∀ k, ∃ w u v, cell u v = s k a ∧ side w (s k a) = s k b ∧ out w (s k b) v = s k c) :
    Realizes G32 s := ofTest G32 s e (table_test s cell side out law dec hit)

/-- Each flexible label uses one side `h` at which all its values are public, and none of
its values on any other side is public. No bound on any alphabet. -/
def OneHome : Prop :=
  ∀ i, flex s i → ∃ h, (∃ j, s j a = s i a ∧ s j b = h) ∧
    ∀ j, s j a = s i a → (Public s (s j b) (s j c) ↔ s j b = h)

theorem one_home (e : Fin n) (hyp : OneHome s) : Realizes G32 s := by
  -- Forced labels satisfy the same condition, with their only side as home.
  have all (i : Fin n) : ∃ h, (∃ j, s j a = s i a ∧ s j b = h) ∧
      ∀ j, s j a = s i a → (Public s (s j b) (s j c) ↔ s j b = h) := by
    by_cases f : flex s i
    · exact hyp i f
    · have f : forced s i (s i b) := Classical.not_not.mp f
      refine ⟨s i b,⟨i,rfl,rfl⟩,fun j hj => ⟨fun _ => f j hj,fun eb => ⟨j,?_,rfl⟩⟩⟩
      intro k hk
      rw [eb]; exact f k (hk.trans hj)
  have ho (v : X a) : ∃ h, ∀ i, s i a = v → (∃ j, s j a = v ∧ s j b = h) ∧
      ∀ j, s j a = v → (Public s (s j b) (s j c) ↔ s j b = h) := by
    by_cases ex : ∃ i, s i a = v
    · obtain ⟨i,rfl⟩ := ex
      obtain ⟨h,hh⟩ := all i
      exact ⟨h,fun _ _ => hh⟩
    · exact ⟨s e b,fun i hi => absurd ⟨i,hi⟩ ex⟩
  let home := fun v : X a => choose (ho v)
  have hh (i : Fin n) : (∃ j, s j a = s i a ∧ s j b = home (s i a)) ∧
      ∀ j, s j a = s i a → (Public s (s j b) (s j c) ↔ s j b = home (s i a)) :=
    choose_spec (ho (s i a)) i rfl
  -- One column per public pair.
  let V := {p : X b × X c // Public s p.1 p.2}
  let fill := fun v : V => choose (public_available s v.2)
  let cell := fun (u : Fin n) (v : V) =>
    if available s (s u a) v.1.1 v.1.2 then s u a else fill v
  let side := fun (w : Fin n) (x : X a) => if x = s w a then s w b else home x
  let out := fun (w : Fin n) (y : X b) (v : V) => if y = v.1.1 then v.1.2 else s w c
  have good (u) (v : V) : available s (cell u v) v.1.1 v.1.2 := by
    simp only [cell]
    split
    · assumption
    · exact choose_spec (public_available s v.2)
  have homeCell (u) (v : V) : home (cell u v) = v.1.1 := by
    obtain ⟨i,ha,hb,hc⟩ := good u v
    rw [← ha,← hb]
    exact (((hh i).2 i rfl).mp (by rw [hb,hc]; exact v.2)).symm
  -- A cell is at home and emits the value of its column, or it is the requested private event.
  have two (w u) (v : V) :
      (side w (cell u v) = v.1.1 ∧ out w (side w (cell u v)) v = v.1.2) ∨
      (cell u v = s w a ∧ side w (cell u v) = s w b ∧ out w (side w (cell u v)) v = s w c ∧
        ¬ Public s (s w b) (s w c)) := by
    by_cases eb : side w (cell u v) = v.1.1
    · exact Or.inl ⟨eb,by simp only [out,if_pos eb]⟩
    · have ea : cell u v = s w a := by
        apply Classical.byContradiction
        intro ne
        exact eb (by simp only [side,if_neg ne]; exact homeCell u v)
      have es : side w (cell u v) = s w b := by simp only [side,if_pos ea]
      refine Or.inr ⟨ea,es,by simp only [out,if_neg eb],?_⟩
      intro pub
      have := ((hh w).2 w rfl).mp pub
      rw [← ea,homeCell] at this
      exact eb (es.trans this)
  apply table_realizes s e cell side out
  · intro w u v
    rcases two w u v with ⟨h1,h2⟩ | ⟨h1,h2,h3,_⟩
    · rw [h2,h1]; exact good u v
    · rw [h3,h2,h1]; exact ⟨w,rfl,rfl,rfl⟩
  · intro w u v v' eb ec
    rcases two w u v with ⟨h1,h2⟩ | ⟨h1,h2,h3,h4⟩ <;>
      rcases two w u v' with ⟨k1,k2⟩ | ⟨k1,k2,k3,k4⟩
    · have : v = v' := Subtype.ext (Prod.ext (h1.symm.trans (eb.trans k1))
        (h2.symm.trans (ec.trans k2)))
      rw [this]
    · refine absurd ?_ k4
      rw [← k2,← k3,← ec,h2,← eb,h1]
      exact v.2
    · refine absurd ?_ h4
      rw [← h2,← h3,ec,k2,eb,k1]
      exact v'.2
    · exact h1.trans k1.symm
  · intro k
    obtain ⟨⟨j,ja,jb⟩,hk⟩ := hh k
    by_cases pub : Public s (s k b) (s k c)
    · exact ⟨k,k,⟨(s k b,s k c),pub⟩,by simp only [cell]; exact if_pos ⟨k,rfl,rfl,rfl⟩,
        by simp [side],by simp [out]⟩
    · have pj : Public s (s j b) (s j c) := (hk j ja).mpr jb
      refine ⟨k,k,⟨(s j b,s j c),pj⟩,by simp only [cell]; exact if_pos ⟨j,ja,rfl,rfl⟩,
        by simp [side],?_⟩
      have ne : s k b ≠ s j b := fun x => pub ((hk k rfl).mpr (x.trans jb))
      simp [out,ne]

/-- The label of `m` has a value that is not public at every side it uses. -/
def PrivateEverywhere (m : Fin n) : Prop :=
  ∀ i, s i a = s m a → ∃ j, s j a = s m a ∧ s j b = s i b ∧ ¬ Public s (s j b) (s j c)

/-- Columns: a public value at every forced side, one per label, one per shared pair of `m`. -/
inductive Col (m : Fin n) where
  | full (p : X b → X c) (h : ∀ y, (∃ f, forced s f y) → Public s y (p y))
  | solo (i : Fin n)
  | pair (i : Fin n) (ha : s i a = s m a) (h : Public s (s i b) (s i c))

/-- Plan for the request `w`: no other flexible label sits at the side of `m`. Labels that
are not requested sit at a side with forced labels whenever they can. -/
theorem pivot_plan (m w : Fin n) (fm : flex s m) :
    ∃ side : X a → X b, (∀ i, ∃ j, s j a = s i a ∧ s j b = side (s i a)) ∧
      side (s w a) = s w b ∧ (∀ i, flex s i → s i a ≠ s m a → side (s i a) ≠ side (s m a)) ∧
      ∀ i, s i a ≠ s m a → s i a ≠ s w a → flex s i →
        (∃ j, s j a = s i a ∧ s j b ≠ side (s m a) ∧ ∃ f, forced s f (s j b)) →
        ∃ f, forced s f (side (s i a)) := by
  have away (i : Fin n) (fi : flex s i) (y : X b) : ∃ j, s j a = s i a ∧ s j b ≠ y := by
    apply Classical.byContradiction
    intro none
    have all : ∀ j, s j a = s i a → s j b = y := fun j hj =>
      Classical.byContradiction fun ne => none ⟨j,hj,ne⟩
    exact fi (fun j hj => (all j hj).trans (all i rfl).symm)
  obtain ⟨r,ra,rw1,rw2⟩ : ∃ r, s r a = s m a ∧ (s w a = s m a → r = w) ∧
      (s w a ≠ s m a → s w b ≠ s r b) := by
    by_cases e : s w a = s m a
    · exact ⟨w,e,fun _ => rfl,fun ne => absurd e ne⟩
    · obtain ⟨r,ra,rb⟩ := away m fm (s w b)
      exact ⟨r,ra,fun x => absurd x e,fun _ => rb.symm⟩
  have each (v : X a) : ∃ y, (∀ i, s i a = v → ∃ j, s j a = v ∧ s j b = y) ∧
      (v = s w a → y = s w b) ∧ (v = s m a → y = s r b) ∧
      (∀ i, s i a = v → flex s i → v ≠ s m a → y ≠ s r b) ∧
      (∀ i, s i a = v → v ≠ s m a → v ≠ s w a → flex s i →
        (∃ j, s j a = v ∧ s j b ≠ s r b ∧ ∃ f, forced s f (s j b)) → ∃ f, forced s f y) := by
    by_cases e : v = s m a
    · exact ⟨s r b,fun _ _ => ⟨r,ra.trans e.symm,rfl⟩,fun x => by rw [rw1 (x.symm.trans e)],
        fun _ => rfl,fun _ _ _ ne => absurd e ne,fun _ _ ne => absurd e ne⟩
    by_cases f : v = s w a
    · exact ⟨s w b,fun _ _ => ⟨w,f.symm,rfl⟩,fun _ => rfl,fun x => absurd x e,
        fun _ _ _ _ => rw2 (fun x => e (f.trans x)),fun _ _ _ ne => absurd f ne⟩
    by_cases g : ∃ i, s i a = v ∧ flex s i
    · obtain ⟨i,hi,fi⟩ := g
      by_cases c : ∃ j, s j a = v ∧ s j b ≠ s r b ∧ ∃ f, forced s f (s j b)
      · obtain ⟨j,ja,jb,jf⟩ := c
        exact ⟨s j b,fun _ _ => ⟨j,ja,rfl⟩,fun x => absurd x f,fun x => absurd x e,
          fun _ _ _ _ => jb,fun _ _ _ _ _ _ => jf⟩
      obtain ⟨j,ja,jb⟩ := away i fi (s r b)
      exact ⟨s j b,fun _ _ => ⟨j,ja.trans hi,rfl⟩,fun x => absurd x f,fun x => absurd x e,
        fun _ _ _ _ => jb,fun _ _ _ _ _ x => absurd x c⟩
    by_cases o : ∃ i, s i a = v
    · obtain ⟨i,hi⟩ := o
      exact ⟨s i b,fun _ _ => ⟨i,hi,rfl⟩,fun x => absurd x f,fun x => absurd x e,
        fun k hk fk _ => absurd ⟨k,hk,fk⟩ g,fun k hk _ _ fk _ => absurd ⟨k,hk,fk⟩ g⟩
    · exact ⟨s w b,fun i hi => absurd ⟨i,hi⟩ o,fun _ => rfl,fun x => absurd x e,
        fun i hi => absurd ⟨i,hi⟩ o,fun i hi => absurd ⟨i,hi⟩ o⟩
  have hq (v) := choose_spec (each v)
  refine ⟨fun v => choose (each v),fun i => (hq _).1 i rfl,(hq _).2.1 rfl,?_,?_⟩
  · intro i fi ne
    show choose (each (s i a)) ≠ choose (each (s m a))
    rw [(hq (s m a)).2.2.1 rfl]
    exact (hq _).2.2.2.1 i rfl fi ne
  · intro i ne nw fi h
    obtain ⟨j,ja,jb,jf⟩ := h
    have em : choose (each (s m a)) = s r b := (hq (s m a)).2.2.1 rfl
    exact (hq _).2.2.2.2 i rfl ne nw fi ⟨j,ja,fun x => jb (x.trans em.symm),jf⟩

/-- Case B, with no assumption that every side has a forced label: some flexible label has
a private value at every side it uses. No bound on any alphabet. -/
theorem case_b (m : Fin n) (fm : flex s m) (priv : PrivateEverywhere s m) :
    Realizes G32 s := by
  by_cases one : ∀ i j, forced s i (s i b) → forced s j (s j b) → s i b = s j b
  · exact OneForced.one_forced s m one
  -- Two different sides with forced labels.
  obtain ⟨f1,f2,hf1,hf2,f12⟩ : ∃ f1 f2, forced s f1 (s f1 b) ∧ forced s f2 (s f2 b) ∧
      s f1 b ≠ s f2 b := by
    apply Classical.byContradiction
    intro none
    exact one fun i j hi hj => Classical.byContradiction fun ne => none ⟨i,j,hi,hj,ne⟩
  -- Plans, with a private value `q` for m at its side.
  have pl (w : Fin n) : ∃ (side : X a → X b) (q : X c),
      ((∀ i, ∃ j, s j a = s i a ∧ s j b = side (s i a)) ∧ side (s w a) = s w b ∧
        (∀ i, flex s i → s i a ≠ s m a → side (s i a) ≠ side (s m a)) ∧
        ∀ i, s i a ≠ s m a → s i a ≠ s w a → flex s i →
          (∃ j, s j a = s i a ∧ s j b ≠ side (s m a) ∧ ∃ f, forced s f (s j b)) →
          ∃ f, forced s f (side (s i a))) ∧
      available s (s m a) (side (s m a)) q ∧ ¬ Public s (side (s m a)) q ∧
      (s w a = s m a → ¬ Public s (s w b) (s w c) → q = s w c) := by
    obtain ⟨side,h1,h2,h3,h4⟩ := pivot_plan s m w fm
    by_cases e : s w a = s m a ∧ ¬ Public s (s w b) (s w c)
    · have hb : side (s m a) = s w b := by rw [← e.1]; exact h2
      exact ⟨side,s w c,⟨h1,h2,h3,h4⟩,⟨w,e.1,hb.symm,rfl⟩,by rw [hb]; exact e.2,fun _ _ => rfl⟩
    · obtain ⟨i,ia,ib⟩ := h1 m
      obtain ⟨j,ja,jb,jp⟩ := priv i ia
      rw [ib] at jb
      exact ⟨side,s j c,⟨h1,h2,h3,h4⟩,⟨j,ja,jb,rfl⟩,by rw [← jb]; exact jp,
        fun x y => absurd ⟨x,y⟩ e⟩
  let side := fun w => choose (pl w)
  let q := fun w => choose (choose_spec (pl w))
  have hs (w) : (∀ i, ∃ j, s j a = s i a ∧ s j b = side w (s i a)) ∧ side w (s w a) = s w b ∧
        (∀ i, flex s i → s i a ≠ s m a → side w (s i a) ≠ side w (s m a)) ∧
        ∀ i, s i a ≠ s m a → s i a ≠ s w a → flex s i →
          (∃ j, s j a = s i a ∧ s j b ≠ side w (s m a) ∧ ∃ f, forced s f (s j b)) →
          ∃ f, forced s f (side w (s i a)) :=
    (choose_spec (choose_spec (pl w))).1
  have hq (w) : available s (s m a) (side w (s m a)) (q w) ∧
      ¬ Public s (side w (s m a)) (q w) ∧
      (s w a = s m a → ¬ Public s (s w b) (s w c) → q w = s w c) :=
    (choose_spec (choose_spec (pl w))).2
  -- Canonical forced label for a public pair.
  let fill := fun (y : X b) (x : X c) =>
    if h : Public s y x then s (choose h) a else s m a
  have hfill (y x) (h : Public s y x) : ∃ f, fill y x = s f a ∧ forced s f y ∧ s f c = x := by
    simp only [fill,dif_pos h]
    exact ⟨_,rfl,choose_spec h⟩
  -- The value for the label of i in its own column.
  have ow (w i : Fin n) : ∃ x, available s (s i a) (side w (s i a)) x ∧
      (s i a = s w a → x = s w c) := by
    by_cases e : s i a = s w a
    · exact ⟨s w c,⟨w,e.symm,by rw [e]; exact (hs w).2.1.symm,rfl⟩,fun _ => rfl⟩
    · obtain ⟨j,ja,jb⟩ := (hs w).1 i
      exact ⟨s j c,⟨j,ja,jb,rfl⟩,fun x => absurd x e⟩
  let own := fun w i => choose (ow w i)
  have hown (w i) : available s (s i a) (side w (s i a)) (own w i) ∧
      (s i a = s w a → own w i = s w c) := choose_spec (ow w i)
  -- A forced side whose prescribed value the label of u does not have, used or not.
  let Rej := fun (u : Fin n) (p : X b → X c) (y : X b) =>
    Public s y (p y) ∧ ¬ available s (s u a) y (p y)
  let same := fun (u : Fin n) (x : X c) => if x = s u c then s u a else fill (s u b) x
  let cell := fun (u : Fin n) (v : Col s m) =>
    if flex s u then
      match v with
      | .full p _ => if h : ∃ y, Rej u p y then fill (choose h) (p (choose h)) else s u a
      | .solo i => if s i a = s u a then s u a else s m a
      | .pair i _ _ => if available s (s u a) (s i b) (s i c) then s m a else fill (s i b) (s i c)
    else
      match v with
      | .full p _ => same u (p (s u b))
      | .solo _ => s m a
      | .pair i _ _ => if s i b = s u b then same u (s i c) else s m a
  let out := fun (w : Fin n) (y : X b) (v : Col s m) =>
    match v with
    | .full p _ => if ∃ f, forced s f y then p y else if y = side w (s m a) then q w else s w c
    | .solo i => if y = side w (s m a) then q w else own w i
    | .pair i _ _ => if y = s i b then s i c else q w
  -- Behaviour of a forced label under a plan.
  have atForced (w f : Fin n) (y : X b) (hf : forced s f y) : side w (s f a) = y := by
    obtain ⟨j,ja,jb⟩ := (hs w).1 f
    exact jb.symm.trans (hf j ja)
  have fillSide (w y x) (h : Public s y x) : side w (fill y x) = y ∧ available s (fill y x) y x := by
    obtain ⟨f,e,hf,hc⟩ := hfill y x h
    rw [e]
    exact ⟨atForced w f y hf,f,rfl,hf f rfl,hc⟩
  -- The three kinds of entry in the row of a flexible label.
  let Flex := fun (w u : Fin n) (l : X a) (y : X b) (x : X c) =>
    available s l y x ∧ (l = s u a ∨ (l = s m a ∧ (¬ Public s y x ∨ available s (s u a) y x)) ∨
      (l = fill y x ∧ Public s y x ∧ ¬ available s (s u a) y x))
  have rowFlex (w u) (fu : flex s u) (v : Col s m) :
      Flex w u (cell u v) (side w (cell u v)) (out w (side w (cell u v)) v) := by
    cases v with
    | full p h =>
      by_cases e : ∃ y, Rej u p y
      · have ce : cell u (.full p h) = fill (choose e) (p (choose e)) := by
          simp only [cell,if_pos fu,dif_pos e]
        obtain ⟨pub,rej⟩ := choose_spec e
        have hf := fillSide w _ _ pub
        have ex : ∃ f, forced s f (choose e) := pub.imp fun _ x => x.1
        rw [ce,hf.1]
        simp only [out,if_pos ex]
        exact ⟨hf.2,Or.inr (Or.inr ⟨rfl,pub,rej⟩)⟩
      · have ce : cell u (.full p h) = s u a := by simp only [cell,if_pos fu,dif_neg e]
        rw [ce]
        refine ⟨?_,Or.inl rfl⟩
        simp only [out]
        split
        · next ex =>
          apply Classical.byContradiction
          intro rej
          exact e ⟨_,h _ ex,rej⟩
        · next ex =>
          by_cases um : s u a = s m a
          · rw [if_pos (by rw [um]),um]; exact (hq w).1
          · rw [if_neg ((hs w).2.2.1 u fu um)]
            by_cases uw : s u a = s w a
            · exact ⟨w,uw.symm,by rw [uw]; exact (hs w).2.1.symm,rfl⟩
            -- The label of u uses both forced sides, so it can avoid that of m.
            · refine absurd ((hs w).2.2.2 u um uw fu ?_) ex
              have acc (f) (hf : forced s f (s f b)) :
                  available s (s u a) (s f b) (p (s f b)) :=
                Classical.byContradiction fun rej => e ⟨_,h _ ⟨f,hf⟩,rej⟩
              by_cases eb : s f1 b = side w (s m a)
              · obtain ⟨j,ja,jb,_⟩ := acc f2 hf2
                exact ⟨j,ja,fun x => f12 (eb.trans (x.symm.trans jb)),f2,jb ▸ hf2⟩
              · obtain ⟨j,ja,jb,_⟩ := acc f1 hf1
                exact ⟨j,ja,fun x => eb (jb.symm.trans x),f1,jb ▸ hf1⟩
    | solo i =>
      by_cases e : s i a = s u a
      · have ce : cell u (.solo i) = s u a := by simp only [cell,if_pos fu,if_pos e]
        rw [ce]
        refine ⟨?_,Or.inl rfl⟩
        simp only [out]
        split
        · next eb =>
          have um : s u a = s m a := Classical.byContradiction fun ne => (hs w).2.2.1 u fu ne eb
          rw [um]; exact (hq w).1
        · rw [← e]; exact (hown w i).1
      · have ce : cell u (.solo i) = s m a := by simp only [cell,if_pos fu,if_neg e]
        rw [ce]
        simp only [out,if_pos]
        exact ⟨(hq w).1,Or.inr (Or.inl ⟨rfl,Or.inl (hq w).2.1⟩)⟩
    | pair i ia ip =>
      by_cases e : available s (s u a) (s i b) (s i c)
      · have ce : cell u (.pair i ia ip) = s m a := by simp only [cell,if_pos fu,if_pos e]
        rw [ce]
        simp only [out]
        split
        · next eb => rw [eb]; exact ⟨⟨i,ia,rfl,rfl⟩,Or.inr (Or.inl ⟨rfl,Or.inr e⟩)⟩
        · exact ⟨(hq w).1,Or.inr (Or.inl ⟨rfl,Or.inl (hq w).2.1⟩)⟩
      · have ce : cell u (.pair i ia ip) = fill (s i b) (s i c) := by
          simp only [cell,if_pos fu,if_neg e]
        have hf := fillSide w _ _ ip
        rw [ce,hf.1]
        simp only [out,if_pos]
        exact ⟨hf.2,Or.inr (Or.inr ⟨rfl,ip,e⟩)⟩
  -- The two kinds of entry in the row of a forced event.
  have hsame (w u) (fu : forced s u (s u b)) (x) (pub : Public s (s u b) x) :
      side w (same u x) = s u b ∧ available s (same u x) (s u b) x := by
    simp only [same]
    split
    · next e => exact ⟨atForced w u _ fu,u,rfl,rfl,e.symm⟩
    · exact fillSide w _ _ pub
  have rowForced (w u) (nf : ¬ flex s u) (v : Col s m) :
      let l := cell u v; let y := side w l; let x := out w y v
      available s l y x ∧ ((l = s m a ∧ ¬ (y = s u b ∧ Public s y x)) ∨
        (l = same u x ∧ y = s u b ∧ Public s y x)) := by
    have fu : forced s u (s u b) := Classical.not_not.mp nf
    cases v with
    | full p h =>
      have ce : cell u (.full p h) = same u (p (s u b)) := by simp only [cell,if_neg nf]
      have pub := h (s u b) ⟨u,fu⟩
      have hx := hsame w u fu _ pub
      have ex : ∃ f, forced s f (s u b) := ⟨u,fu⟩
      simp only [ce,hx.1,out,if_pos ex]
      exact ⟨hx.2,Or.inr ⟨trivial,trivial,pub⟩⟩
    | solo i =>
      have ce : cell u (.solo i) = s m a := by simp only [cell,if_neg nf]
      simp only [ce,out,if_pos]
      exact ⟨(hq w).1,Or.inl ⟨trivial,fun x => (hq w).2.1 x.2⟩⟩
    | pair i ia ip =>
      by_cases e : s i b = s u b
      · have ce : cell u (.pair i ia ip) = same u (s i c) := by
          simp only [cell,if_neg nf,if_pos e]
        have pub : Public s (s u b) (s i c) := e ▸ ip
        have hx := hsame w u fu _ pub
        simp only [ce,hx.1,out,if_pos e.symm]
        exact ⟨hx.2,Or.inr ⟨trivial,trivial,pub⟩⟩
      · have ce : cell u (.pair i ia ip) = s m a := by simp only [cell,if_neg nf,if_neg e]
        by_cases eb : side w (s m a) = s i b
        · simp only [ce,out,if_pos eb]
          exact ⟨⟨i,ia,eb.symm,rfl⟩,Or.inl ⟨trivial,fun x => e (eb.symm.trans x.1)⟩⟩
        · simp only [ce,out,if_neg eb]
          exact ⟨(hq w).1,Or.inl ⟨trivial,fun x => (hq w).2.1 x.2⟩⟩
  apply table_realizes s m cell side out
  · intro w u v
    by_cases fu : flex s u
    · exact (rowFlex w u fu v).1
    · exact (rowForced w u fu v).1
  · intro w u v v' eb ec
    by_cases fu : flex s u
    · obtain ⟨av,hv⟩ := rowFlex w u fu v
      obtain ⟨av',hv'⟩ := rowFlex w u fu v'
      rw [← ec,← eb] at hv' av'
      have apart (l l' : X a) (hl : l = s u a) (hl' : l' = s m a)
          (e : side w l = side w l') : l = l' := by
        apply Classical.byContradiction
        intro ne
        rw [hl,hl'] at ne e
        exact (hs w).2.2.1 u fu ne e
      rcases hv with h | ⟨h,k⟩ | ⟨h,k,k2⟩ <;> rcases hv' with h' | ⟨h',k'⟩ | ⟨h',k',k2'⟩
      · exact h.trans h'.symm
      · exact apart _ _ h h' eb
      · rw [h] at av k2'; exact absurd av k2'
      · exact (apart _ _ h' h eb.symm).symm
      · exact h.trans h'.symm
      · exact absurd k (fun x => x.elim (· k') k2')
      · rw [h'] at av'; exact absurd av' k2
      · exact absurd k' (fun x => x.elim (· k) k2)
      · exact h.trans h'.symm
    · have hv := (rowForced w u fu v).2
      have hv' := (rowForced w u fu v').2
      rw [← ec,← eb] at hv'
      rcases hv with ⟨h,k⟩ | ⟨h,k⟩ <;> rcases hv' with ⟨h',k'⟩ | ⟨h',k'⟩
      · exact h.trans h'.symm
      · exact absurd k' k
      · exact absurd k k'
      · exact h.trans h'.symm
  · intro k
    by_cases fk : flex s k
    · by_cases km : s k a = s m a
      · by_cases pub : Public s (s k b) (s k c)
        · refine ⟨k,k,.pair k km pub,?_,(hs k).2.1,?_⟩
          · simp only [cell,if_pos fk]
            rw [if_pos ⟨k,rfl,rfl,rfl⟩]; exact km.symm
          · simp [out]
        · refine ⟨k,k,.solo k,?_,(hs k).2.1,?_⟩
          · simp [cell,fk]
          · have : s k b = side k (s m a) := by rw [← km]; exact (hs k).2.1.symm
            simp only [out,if_pos this]
            exact (hq k).2.2 km pub
      · refine ⟨k,k,.solo k,?_,(hs k).2.1,?_⟩
        · simp [cell,fk]
        · have : s k b ≠ side k (s m a) := by
            rw [← (hs k).2.1]; exact (hs k).2.2.1 k fk km
          simp only [out,if_neg this]
          exact (hown k k).2 rfl
    · have fu : forced s k (s k b) := Classical.not_not.mp fk
      let p := fun y => if y = s k b then s k c else
        if h : ∃ x, Public s y x then choose h else s k c
      have hp : ∀ y, (∃ f, forced s f y) → Public s y (p y) := by
        intro y ⟨f,hf⟩
        simp only [p]
        split
        · next e => rw [e]; exact ⟨k,fu,rfl⟩
        · have ex : ∃ x, Public s y x := ⟨_,f,hf,rfl⟩
          rw [dif_pos ex]; exact choose_spec ex
      refine ⟨k,k,.full p hp,?_,(hs k).2.1,?_⟩
      · simp [cell,fk,same,p]
      · have ex : ∃ f, forced s f (s k b) := ⟨k,fu⟩
        simp only [out,if_pos ex]
        simp [p]

end Figure32a.PanelGCases

/-! Two small supports, each with two forced sides, so that `one_forced` does not apply. -/
namespace Figure32a.PanelGCases.Examples
open ProfileTest Node Mixed Color

def ofList {n : Nat} (t : Fin n → Nat × Nat × Nat) : Fin n → Assignment (fun _ : Node => Nat) :=
  fun i j => match j with
  | a => (t i).1
  | b => (t i).2.1
  | c => (t i).2.2
  | d => (t i).1

instance {n : Nat} (t : Fin n → Nat × Nat × Nat) (i j : Fin n) :
    Decidable (ofList t i a = ofList t j a) := inferInstanceAs (Decidable ((t i).1 = (t j).1))
instance {n : Nat} (t : Fin n → Nat × Nat × Nat) (i j : Fin n) :
    Decidable (ofList t i b = ofList t j b) := inferInstanceAs (Decidable ((t i).2.1 = (t j).2.1))
instance {n : Nat} (t : Fin n → Nat × Nat × Nat) (i j : Fin n) :
    Decidable (ofList t i c = ofList t j c) := inferInstanceAs (Decidable ((t i).2.2 = (t j).2.2))

/-- B value 2 has no forced label. Labels 3 and 4 share the public pair (0,0) and have
different values at 2. Label 2 is the pivot. -/
def gap : Fin 8 → Nat × Nat × Nat := fun i =>
  [(0,0,0),(1,1,0),(2,0,1),(2,1,1),(3,0,0),(3,2,0),(4,0,0),(4,2,1)][i]

theorem gap_realizes : Realizes G32 (ofList gap) := by
  apply case_b (ofList gap) 2
  · unfold flex forced; decide
  · unfold PrivateEverywhere Public forced; decide

def homes : Fin 6 → Nat × Nat × Nat := fun i =>
  [(0,0,0),(1,1,0),(2,0,0),(2,1,1),(3,1,0),(3,0,1)][i]

theorem homes_realizes : Realizes G32 (ofList homes) := by
  apply one_home (ofList homes) 0
  have all : ∀ i, flex (ofList homes) i → ∃ k, (∃ j, ofList homes j a = ofList homes i a ∧
      ofList homes j b = ofList homes k b) ∧ ∀ j, ofList homes j a = ofList homes i a →
      ((∃ f, (∀ l, ofList homes l a = ofList homes f a → ofList homes l b = ofList homes j b) ∧
        ofList homes f c = ofList homes j c) ↔ ofList homes j b = ofList homes k b) := by
    unfold flex forced; decide
  intro i hi
  obtain ⟨k,hk⟩ := all i hi
  exact ⟨_,hk⟩

end Figure32a.PanelGCases.Examples

/-! Third case of claim C17: one flexible label `m` (the pivot) that the other flexible
labels can be separated from, with C fixed to a public value at one side of each column. -/

namespace Figure32a.PanelGCases
open ProfileTest Node Mixed Color Columns Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

/-- The public value `x` at `y` suits the event `i` and the pivot `m`: each of the two labels
has it if it uses `y` at all, and if `i` itself sits at `y` then `x` is its own value. -/
structure Anchor (m i : Fin n) (y : X b) (x : X c) : Prop where
  pub : Public s y x
  self : s i b = y → s i c = x
  own : (∃ j, s j a = s i a ∧ s j b = y) → available s (s i a) y x
  piv : (∃ j, s j a = s m a ∧ s j b = y) → available s (s m a) y x

/-- At `y` there is only one public value, and it is the only value of `m` there. -/
def Tight (m : Fin n) (y : X b) (z : X c) : Prop :=
  ∀ x, (Public s y x ↔ x = z) ∧ (available s (s m a) y x ↔ x = z)

/-- Columns: one fixed value next to the label of an event, or a public value at every
forced side, one of them not a value of the pivot. -/
inductive Col2 (m : Fin n) (base : X b → X c) where
  | fix (i : Fin n) (y : X b) (x : X c) (h : Anchor s m i y x)
  | full (k : Fin n) (hk : forced s k (s k b)) (h : ¬ available s (s m a) (s k b) (s k c))

/-- General pivot theorem. No bound on any alphabet. -/
theorem anchored (m : Fin n) (fm : flex s m)
    (anchor : ∀ i, flex s i → ∃ y x, Anchor s m i y x)
    (tight : ∀ y z, Tight s m y z → ∀ r, flex s r → available s (s r a) y z) :
    Realizes G32 s := by
  by_cases one : ∀ i j, forced s i (s i b) → forced s j (s j b) → s i b = s j b
  · exact OneForced.one_forced s m one
  obtain ⟨f1,f2,hf1,hf2,f12⟩ : ∃ f1 f2, forced s f1 (s f1 b) ∧ forced s f2 (s f2 b) ∧
      s f1 b ≠ s f2 b := by
    apply Classical.byContradiction
    intro none
    exact one fun i j hi hj => Classical.byContradiction fun ne => none ⟨i,j,hi,hj,ne⟩
  -- A default public value at each side, not a value of m if possible.
  have eb (y : X b) : ∃ z, (∀ x, Public s y x → Public s y z) ∧
      (available s (s m a) y z → ∀ x, Public s y x → available s (s m a) y x) := by
    by_cases h : ∃ z, Public s y z ∧ ¬ available s (s m a) y z
    · obtain ⟨z,h1,h2⟩ := h
      exact ⟨z,fun _ _ => h1,fun x => absurd x h2⟩
    · have all : ∀ x, Public s y x → available s (s m a) y x := fun x hx =>
        Classical.byContradiction fun na => h ⟨x,hx,na⟩
      by_cases o : ∃ z, Public s y z
      · exact ⟨choose o,fun _ _ => choose_spec o,fun _ => all⟩
      · exact ⟨s m c,fun x hx => absurd ⟨x,hx⟩ o,fun _ => all⟩
  let base := fun y => choose (eb y)
  have hbase (y) := choose_spec (eb y)
  -- Plans, with a free value v for m at its side that no filler repeats.
  have pl (w : Fin n) : ∃ (side : X a → X b) (v : X c),
      ((∀ i, ∃ j, s j a = s i a ∧ s j b = side (s i a)) ∧ side (s w a) = s w b ∧
        (∀ i, flex s i → s i a ≠ s m a → side (s i a) ≠ side (s m a)) ∧
        ∀ i, s i a ≠ s m a → s i a ≠ s w a → flex s i →
          (∃ j, s j a = s i a ∧ s j b ≠ side (s m a) ∧ ∃ f, forced s f (s j b)) →
          ∃ f, forced s f (side (s i a))) ∧
      available s (s m a) (side (s m a)) v ∧
      (Public s (side (s m a)) v → v = base (side (s m a)) →
        ∀ r, flex s r → available s (s r a) (side (s m a)) v) ∧
      (s w a = s m a → ¬ (Public s (s w b) (s w c) ∧ s w c = base (s w b)) → v = s w c) := by
    obtain ⟨side,h⟩ := pivot_plan s m w fm
    by_cases e : s w a = s m a ∧ ¬ (Public s (s w b) (s w c) ∧ s w c = base (s w b))
    · have hb : side (s m a) = s w b := by rw [← e.1]; exact h.2.1
      refine ⟨side,s w c,h,⟨w,e.1,hb.symm,rfl⟩,?_,fun _ _ => rfl⟩
      rw [hb]
      exact fun x y => absurd ⟨x,y⟩ e.2
    · have back : ∀ v : X c, s w a = s m a →
          ¬ (Public s (s w b) (s w c) ∧ s w c = base (s w b)) → v = s w c :=
        fun _ x y => absurd ⟨x,y⟩ e
      by_cases o : ∃ v, available s (s m a) (side (s m a)) v ∧ v ≠ base (side (s m a))
      · obtain ⟨v,hv,ne⟩ := o
        exact ⟨side,v,h,hv,fun _ x => absurd x ne,back v⟩
      · have only : ∀ v, available s (s m a) (side (s m a)) v → v = base (side (s m a)) :=
          fun v hv => Classical.byContradiction fun ne => o ⟨v,hv,ne⟩
        obtain ⟨j,ja,jb⟩ := h.1 m
        have hj : available s (s m a) (side (s m a)) (s j c) := ⟨j,ja,jb,rfl⟩
        refine ⟨side,s j c,h,hj,?_,back _⟩
        intro pub eq
        apply tight
        intro x
        have key : available s (s m a) (side (s m a)) x ↔ x = s j c :=
          ⟨fun hx => (only x hx).trans eq.symm,fun hx => by rw [hx]; exact hj⟩
        refine ⟨⟨fun hx => ?_,fun hx => by rw [hx]; exact pub⟩,key⟩
        exact key.mp ((hbase _).2 (by rw [show choose (eb (side (s m a))) = s j c from eq.symm]; exact hj) x hx)
  let side := fun w => choose (pl w)
  let v := fun w => choose (choose_spec (pl w))
  have hs (w) : (∀ i, ∃ j, s j a = s i a ∧ s j b = side w (s i a)) ∧ side w (s w a) = s w b ∧
        (∀ i, flex s i → s i a ≠ s m a → side w (s i a) ≠ side w (s m a)) ∧
        ∀ i, s i a ≠ s m a → s i a ≠ s w a → flex s i →
          (∃ j, s j a = s i a ∧ s j b ≠ side w (s m a) ∧ ∃ f, forced s f (s j b)) →
          ∃ f, forced s f (side w (s i a)) :=
    (choose_spec (choose_spec (pl w))).1
  have hv (w) : available s (s m a) (side w (s m a)) (v w) ∧
      (Public s (side w (s m a)) (v w) → v w = base (side w (s m a)) →
        ∀ r, flex s r → available s (s r a) (side w (s m a)) (v w)) ∧
      (s w a = s m a → ¬ (Public s (s w b) (s w c) ∧ s w c = base (s w b)) → v w = s w c) :=
    (choose_spec (choose_spec (pl w))).2
  let fill := fun (y : X b) (x : X c) =>
    if h : Public s y x then s (choose h) a else s m a
  have hfill (y x) (h : Public s y x) : ∃ f, fill y x = s f a ∧ forced s f y ∧ s f c = x := by
    simp only [fill,dif_pos h]
    exact ⟨_,rfl,choose_spec h⟩
  have ow (w i : Fin n) : ∃ x, available s (s i a) (side w (s i a)) x ∧
      (s i a = s w a → x = s w c) := by
    by_cases e : s i a = s w a
    · exact ⟨s w c,⟨w,e.symm,by rw [e]; exact (hs w).2.1.symm,rfl⟩,fun _ => rfl⟩
    · obtain ⟨j,ja,jb⟩ := (hs w).1 i
      exact ⟨s j c,⟨j,ja,jb,rfl⟩,fun x => absurd x e⟩
  let own := fun w i => choose (ow w i)
  have hown (w i) : available s (s i a) (side w (s i a)) (own w i) ∧
      (s i a = s w a → own w i = s w c) := choose_spec (ow w i)
  -- Values of a full column.
  let vec := fun (k : Fin n) (y : X b) => if y = s k b then s k c else base y
  have hvec (k) (hk : forced s k (s k b)) (y) (h : ∃ f, forced s f y) : Public s y (vec k y) := by
    simp only [vec]
    split
    · next e => rw [e]; exact ⟨k,hk,rfl⟩
    · obtain ⟨f,hf⟩ := h
      exact (hbase y).1 _ ⟨f,hf,rfl⟩
  let Rej := fun (u k : Fin n) (y : X b) =>
    Public s y (vec k y) ∧ ¬ available s (s u a) y (vec k y)
  let same := fun (u : Fin n) (y : X b) (x : X c) =>
    if y = s u b ∧ x = s u c then s u a else fill y x
  let cell := fun (u : Fin n) (col : Col2 s m base) =>
    if flex s u then
      match col with
      | .fix i y x _ => if s i a = s u a then s u a else
          if ¬ available s (s u a) y x ∧ x = base y then fill y x else s m a
      | .full k _ _ => if h : ∃ y, Rej u k y then fill (choose h) (vec k (choose h)) else s u a
    else
      match col with
      | .fix _ y x _ => same u y x
      | .full k _ _ => same u (s u b) (vec k (s u b))
  let out := fun (w : Fin n) (y : X b) (col : Col2 s m base) =>
    match col with
    | .fix i y' x _ => if y = y' then x else if y = side w (s m a) then v w else own w i
    | .full k _ _ => if ∃ f, forced s f y then vec k y else s w c
  have atForced (w f : Fin n) (y : X b) (hf : forced s f y) : side w (s f a) = y := by
    obtain ⟨j,ja,jb⟩ := (hs w).1 f
    exact jb.symm.trans (hf j ja)
  have fillSide (w y x) (h : Public s y x) : side w (fill y x) = y ∧ available s (fill y x) y x := by
    obtain ⟨f,e,hf,hc⟩ := hfill y x h
    rw [e]
    exact ⟨atForced w f y hf,f,rfl,hf f rfl,hc⟩
  -- Entries in the row of a flexible label: itself, the pivot, or a filler.
  let Flex := fun (u : Fin n) (l : X a) (y : X b) (x : X c) =>
    available s l y x ∧ (l = s u a ∨
      (l = s m a ∧ (Public s y x → x = base y → available s (s u a) y x)) ∨
      (l = fill y x ∧ Public s y x ∧ ¬ available s (s u a) y x ∧
        (available s (s m a) y x → x = base y)))
  have rowFlex (w u) (fu : flex s u) (col : Col2 s m base) :
      Flex u (cell u col) (side w (cell u col)) (out w (side w (cell u col)) col) := by
    cases col with
    | fix i y x h =>
      by_cases e : s i a = s u a
      · have ce : cell u (.fix i y x h) = s u a := by simp only [cell,if_pos fu,if_pos e]
        rw [ce]
        refine ⟨?_,Or.inl rfl⟩
        simp only [out]
        split
        · next ey =>
          obtain ⟨j,ja,jb⟩ := (hs w).1 u
          rw [ey,← e]
          exact h.own ⟨j,ja.trans e.symm,jb.trans ey⟩
        · split
          · next eb =>
            have um : s u a = s m a :=
              Classical.byContradiction fun ne => (hs w).2.2.1 u fu ne eb
            rw [um]; exact (hv w).1
          · rw [← e]; exact (hown w i).1
      · by_cases r : ¬ available s (s u a) y x ∧ x = base y
        · have ce : cell u (.fix i y x h) = fill y x := by
            simp only [cell,if_pos fu,if_neg e,if_pos r]
          have hf := fillSide w _ _ h.pub
          rw [ce,hf.1]
          simp only [out,if_pos]
          exact ⟨hf.2,Or.inr (Or.inr ⟨rfl,h.pub,r.1,fun _ => r.2⟩)⟩
        · have ce : cell u (.fix i y x h) = s m a := by
            simp only [cell,if_pos fu,if_neg e,if_neg r]
          rw [ce]
          simp only [out]
          split
          · next ey =>
            obtain ⟨j,ja,jb⟩ := (hs w).1 m
            rw [ey]
            exact ⟨h.piv ⟨j,ja,jb.trans ey⟩,Or.inr (Or.inl ⟨rfl,fun _ eq =>
              Classical.byContradiction fun na => r ⟨na,eq⟩⟩)⟩
          · simp only [if_pos]
            exact ⟨(hv w).1,Or.inr (Or.inl ⟨rfl,fun p eq => (hv w).2.1 p eq u fu⟩)⟩
    | full k hk h =>
      by_cases e : ∃ y, Rej u k y
      · have ce : cell u (.full k hk h) = fill (choose e) (vec k (choose e)) := by
          simp only [cell,if_pos fu,dif_pos e]
        obtain ⟨pub,rej⟩ := choose_spec e
        have hf := fillSide w _ _ pub
        have ex : ∃ f, forced s f (choose e) := pub.imp fun _ x => x.1
        rw [ce,hf.1]
        simp only [out,if_pos ex]
        refine ⟨hf.2,Or.inr (Or.inr ⟨rfl,pub,rej,fun av => ?_⟩)⟩
        by_cases ey : choose e = s k b
        · refine absurd ?_ h
          simp only [vec,if_pos ey] at av
          rw [ey] at av
          exact av
        · simp only [vec,if_neg ey]
      · have ce : cell u (.full k hk h) = s u a := by simp only [cell,if_pos fu,dif_neg e]
        have acc (y) (hy : ∃ f, forced s f y) : available s (s u a) y (vec k y) :=
          Classical.byContradiction fun rej => e ⟨y,hvec k hk y hy,rej⟩
        have um : s u a ≠ s m a := by
          intro um
          have := acc _ ⟨k,hk⟩
          simp only [vec,if_pos] at this
          rw [um] at this
          exact h this
        rw [ce]
        refine ⟨?_,Or.inl rfl⟩
        simp only [out]
        split
        · next ex => exact acc _ ex
        · next ex =>
          by_cases uw : s u a = s w a
          · exact ⟨w,uw.symm,by rw [uw]; exact (hs w).2.1.symm,rfl⟩
          · refine absurd ((hs w).2.2.2 u um uw fu ?_) ex
            by_cases eb : s f1 b = side w (s m a)
            · obtain ⟨j,ja,jb,_⟩ := acc _ ⟨f2,hf2⟩
              exact ⟨j,ja,fun x => f12 (eb.trans (x.symm.trans jb)),f2,jb ▸ hf2⟩
            · obtain ⟨j,ja,jb,_⟩ := acc _ ⟨f1,hf1⟩
              exact ⟨j,ja,fun x => eb (jb.symm.trans x),f1,jb ▸ hf1⟩
  -- In the row of a forced event the entry is a function of the emitted pair.
  have hsame (w u) (fu : forced s u (s u b)) (y x) (pub : Public s y x) :
      side w (same u y x) = y ∧ available s (same u y x) y x := by
    simp only [same]
    split
    · next e => rw [e.1,e.2]; exact ⟨atForced w u _ fu,u,rfl,rfl,rfl⟩
    · exact fillSide w _ _ pub
  have rowForced (w u) (nf : ¬ flex s u) (col : Col2 s m base) :
      available s (cell u col) (side w (cell u col)) (out w (side w (cell u col)) col) ∧
        cell u col = same u (side w (cell u col)) (out w (side w (cell u col)) col) := by
    have fu : forced s u (s u b) := Classical.not_not.mp nf
    cases col with
    | fix i y x h =>
      have ce : cell u (.fix i y x h) = same u y x := by simp only [cell,if_neg nf]
      have hx := hsame w u fu y x h.pub
      rw [ce,hx.1]
      simp only [out,if_pos]
      exact ⟨hx.2,trivial⟩
    | full k hk h =>
      have ce : cell u (.full k hk h) = same u (s u b) (vec k (s u b)) := by
        simp only [cell,if_neg nf]
      have ex : ∃ f, forced s f (s u b) := ⟨u,fu⟩
      have hx := hsame w u fu _ _ (hvec k hk _ ex)
      rw [ce,hx.1]
      simp only [out,if_pos ex]
      exact ⟨hx.2,trivial⟩
  apply table_realizes s m cell side out
  · intro w u col
    by_cases fu : flex s u
    · exact (rowFlex w u fu col).1
    · exact (rowForced w u fu col).1
  · intro w u col col' eb ec
    by_cases fu : flex s u
    · obtain ⟨av,h⟩ := rowFlex w u fu col
      obtain ⟨av',h'⟩ := rowFlex w u fu col'
      rw [← ec,← eb] at h' av'
      have apart (l l' : X a) (hl : l = s u a) (hl' : l' = s m a)
          (e : side w l = side w l') : l = l' := by
        apply Classical.byContradiction
        intro ne
        rw [hl,hl'] at ne e
        exact (hs w).2.2.1 u fu ne e
      rcases h with h | ⟨h,k⟩ | ⟨h,p,r,k⟩ <;> rcases h' with h' | ⟨h',k'⟩ | ⟨h',p',r',k'⟩
      · exact h.trans h'.symm
      · exact apart _ _ h h' eb
      · rw [h] at av r'; exact absurd av r'
      · exact (apart _ _ h' h eb.symm).symm
      · exact h.trans h'.symm
      · exact absurd (k p' (k' (h ▸ av))) r'
      · rw [h'] at av'; exact absurd av' r
      · exact absurd (k' p (k (h' ▸ av'))) r
      · exact h.trans h'.symm
    · rw [(rowForced w u fu col).2,(rowForced w u fu col').2,← ec,← eb]
  · intro k
    by_cases fk : flex s k
    · by_cases sp : s k a = s m a ∧ Public s (s k b) (s k c) ∧ s k c = base (s k b)
      · have av : available s (s k a) (s k b) (s k c) := ⟨k,rfl,rfl,rfl⟩
        exact ⟨k,k,.fix k (s k b) (s k c) ⟨sp.2.1,fun _ => rfl,fun _ => av,fun _ => sp.1 ▸ av⟩,
          by simp [cell,fk],(hs k).2.1,by simp [out]⟩
      · obtain ⟨y,x,h⟩ := anchor k fk
        refine ⟨k,k,.fix k y x h,by simp [cell,fk],(hs k).2.1,?_⟩
        simp only [out]
        split
        · next e => exact (h.self e).symm
        · split
          · next e =>
            have km : s k a = s m a := Classical.byContradiction fun ne =>
              (hs k).2.2.1 k fk ne ((hs k).2.1.trans e)
            exact (hv k).2.2 km fun x => sp ⟨km,x⟩
          · exact (hown k k).2 rfl
    · have fu : forced s k (s k b) := Classical.not_not.mp fk
      by_cases av : available s (s m a) (s k b) (s k c)
      · obtain ⟨j,ja,jb,jc⟩ := av
        refine ⟨k,k,.fix j (s k b) (s k c) ⟨⟨k,fu,rfl⟩,fun _ => jc,
          fun _ => ⟨j,rfl,jb,jc⟩,fun _ => ⟨j,ja,jb,jc⟩⟩,?_,(hs k).2.1,by simp [out]⟩
        simp [cell,fk,same]
      · refine ⟨k,k,.full k fu av,?_,(hs k).2.1,?_⟩
        · simp [cell,fk,same,vec]
        · have ex : ∃ f, forced s f (s k b) := ⟨k,fu⟩
          simp only [out,if_pos ex]
          simp [vec]

/-- Single pivot, any number of B values: at every side with a forced label, every other
flexible label shares a public value with the flexible label of `m`. -/
theorem single_pivot (m : Fin n) (fm : flex s m)
    (share : ∀ i, flex s i → s i a ≠ s m a → ∀ y, (∃ f, forced s f y) →
      ∃ x, Public s y x ∧ available s (s i a) y x ∧ available s (s m a) y x) :
    Realizes G32 s := by
  by_cases priv : PrivateEverywhere s m
  · exact case_b s m fm priv
  by_cases one : ∀ i j, forced s i (s i b) → forced s j (s j b) → s i b = s j b
  · exact OneForced.one_forced s m one
  obtain ⟨f1,f2,hf1,hf2,f12⟩ : ∃ f1 f2, forced s f1 (s f1 b) ∧ forced s f2 (s f2 b) ∧
      s f1 b ≠ s f2 b := by
    apply Classical.byContradiction
    intro none
    exact one fun i j hi hj => Classical.byContradiction fun ne => none ⟨i,j,hi,hj,ne⟩
  -- A side where every value of m is public.
  obtain ⟨o,oa,op⟩ : ∃ o, s o a = s m a ∧
      ∀ j, s j a = s m a → s j b = s o b → Public s (s j b) (s j c) := by
    apply Classical.byContradiction
    intro none
    apply priv
    intro i ia
    apply Classical.byContradiction
    intro no
    exact none ⟨i,ia,fun j ja jb => Classical.byContradiction fun np => no ⟨j,ja,jb,np⟩⟩
  apply anchored s m fm
  · intro i fi
    by_cases im : s i a = s m a
    · have mine (j : Fin n) (ja : s j a = s m a) (jp : Public s (s j b) (s j c))
          (self : s i b = s j b → s i c = s j c) : Anchor s m i (s j b) (s j c) :=
        ⟨jp,self,fun _ => ⟨j,ja.trans im.symm,rfl,rfl⟩,fun _ => ⟨j,ja,rfl,rfl⟩⟩
      by_cases e : s i b = s o b
      · exact ⟨_,_,mine i im (op i im e) fun _ => rfl⟩
      · exact ⟨_,_,mine o oa (op o oa rfl) fun x => absurd x e⟩
    · have far (f : Fin n) (hf : forced s f (s f b)) (ne : s i b ≠ s f b) :
          ∃ y x, Anchor s m i y x := by
        obtain ⟨x,h1,h2,h3⟩ := share i fi im _ ⟨f,hf⟩
        exact ⟨_,x,h1,fun e => absurd e ne,fun _ => h2,fun _ => h3⟩
      by_cases e : s i b = s f1 b
      · exact far f2 hf2 fun x => f12 (e.symm.trans x)
      · exact far f1 hf1 e
  · intro y z ht r fr
    obtain ⟨f,hf,_⟩ := (ht z).1.mpr rfl
    by_cases rm : s r a = s m a
    · rw [rm]; exact (ht z).2.mpr rfl
    · obtain ⟨x,h1,h2,_⟩ := share r fr rm y ⟨f,hf⟩
      rw [← (ht x).1.mp h1]; exact h2

/-- The statement of the note: two B values, both with a forced label. The other flexible
labels share a public value with `m` on both sides; there may be none. -/
theorem single_pivot_two (p q : X b) (two : ∀ i, s i b = p ∨ s i b = q)
    (_diff : p ≠ q) (_fp : ∃ f, forced s f p) (_fq : ∃ f, forced s f q)
    (m : Fin n) (fm : flex s m)
    (share : ∀ i, flex s i → s i a ≠ s m a → ∀ y, y = p ∨ y = q →
      ∃ x, Public s y x ∧ available s (s i a) y x ∧ available s (s m a) y x) :
    Realizes G32 s :=
  single_pivot s m fm fun i fi ne y ⟨f,hf⟩ => share i fi ne y (hf f rfl ▸ two f)

end Figure32a.PanelGCases

/-! Three B values, all with a forced label. The pivot 3 has only public values, so neither
`one_forced`, `one_home` nor `case_b` applies at the pivot. -/
namespace Figure32a.PanelGCases.Examples
open ProfileTest Node Mixed Color Columns

/-- Labels 0, 1, 2 are forced at 0, 1, 2 with value 0. Labels 3 and 4 use all three sides,
and 4 also has a private value at 1. -/
def three : Fin 10 → Nat × Nat × Nat := fun i =>
  [(0,0,0),(1,1,0),(2,2,0),(3,0,0),(3,1,0),(3,2,0),(4,0,0),(4,1,0),(4,1,1),(4,2,0)][i]

theorem three_realizes : Realizes G32 (ofList three) := by
  apply single_pivot (ofList three) 3
  · unfold flex forced; decide
  · have h : ∀ i, ofList three i a ≠ ofList three 3 a → flex (ofList three) i →
        ∀ f, forced (ofList three) f (ofList three f b) →
        ∃ k, Public (ofList three) (ofList three f b) (ofList three k c) ∧
          available (ofList three) (ofList three i a) (ofList three f b) (ofList three k c) ∧
          available (ofList three) (ofList three 3 a) (ofList three f b) (ofList three k c) := by
      unfold flex Public available forced; decide
    intro i fi ne y ⟨f,hf⟩
    obtain rfl := hf f rfl
    exact (h i ne fi f hf).imp' _ fun _ x => x

end Figure32a.PanelGCases.Examples

/-! Fourth case of claim C17: section I of Codex's note. C is prescribed at every side where
all values are public, and flexible labels are separated by side at the other sides. -/

namespace Figure32a.PanelGCases
open ProfileTest Node Mixed Color Columns Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

/-- Some label has a value at `y` that is not public. This includes every observed side
without a forced label. -/
def Owned (y : X b) : Prop := ∃ i, s i b = y ∧ ¬ Public s y (s i c)

/-- `side` is a choice of sides for all labels that puts the label of `w` at the side of `w`. -/
def Sides (w : Fin n) (side : X a → X b) : Prop :=
  (∀ i, ∃ j, s j a = s i a ∧ s j b = side (s i a)) ∧ side (s w a) = s w b

/-- A plan for the event `w`. Flexible labels sent to the same owned side `y` share the value
`q y` there. It is not public if the owner of `y` is one of them. -/
structure Plan (own : X b → Fin n) (w : Fin n) (side : X a → X b) (q : X b → X c) : Prop where
  sides : Sides s w side
  shared : ∀ i, flex s i → Owned s (side (s i a)) →
    available s (s i a) (side (s i a)) (q (side (s i a)))
  owner : ∀ y, Owned s y → side (s (own y) a) = y → ¬ Public s y (q y)
  target : ¬ Public s (s w b) (s w c) → q (s w b) = s w c

/-- General form of section I. No bound on any alphabet, and no assumption that a side has a
forced label. -/
theorem shared_plans (e : Fin n) (own : X b → Fin n)
    (howner : ∀ y, Owned s y → s (own y) b = y ∧ ¬ Public s y (s (own y) c))
    (plans : ∀ w, flex s w → ∃ side q, Plan s own w side q) : Realizes G32 s := by
  by_cases none : ∀ i, ¬ flex s i
  · refine chain e_to_f f_to_g X n e s (functionalB_realize s e fun i j h => ?_)
    exact Classical.not_not.mp (none j) i h
  obtain ⟨i0,fi0⟩ : ∃ i, flex s i := Classical.byContradiction fun h => none fun i hi => h ⟨i,hi⟩
  -- A forced request can use any plan.
  have pl (w : Fin n) : ∃ side q, Plan s own w side q := by
    by_cases fw : flex s w
    · exact plans w fw
    · obtain ⟨side,q,h⟩ := plans i0 fi0
      have fu : forced s w (s w b) := Classical.not_not.mp fw
      refine ⟨side,q,⟨h.sides.1,?_⟩,h.shared,h.owner,fun np => absurd ⟨w,fu,rfl⟩ np⟩
      obtain ⟨j,ja,jb⟩ := h.sides.1 w
      exact jb.symm.trans (fu j ja)
  let side := fun w => choose (pl w)
  let q := fun w => choose (choose_spec (pl w))
  have hs (w) : Plan s own w (side w) (q w) := choose_spec (choose_spec (pl w))
  let fill := fun (y : X b) (x : X c) =>
    if h : Public s y x then s (choose h) a else s e a
  have hfill (y x) (h : Public s y x) : ∃ f, fill y x = s f a ∧ forced s f y ∧ s f c = x := by
    simp only [fill,dif_pos h]
    exact ⟨_,rfl,choose_spec h⟩
  have fillSide (w y x) (h : Public s y x) : side w (fill y x) = y ∧ available s (fill y x) y x := by
    obtain ⟨f,ef,hf,hc⟩ := hfill y x h
    obtain ⟨j,ja,jb⟩ := (hs w).sides.1 f
    rw [ef]
    exact ⟨jb.symm.trans (hf j ja),f,rfl,hf f rfl,hc⟩
  -- Column i prescribes its own value if public, and a public value at every side not owned.
  let Blank := fun (i : Fin n) (y : X b) => Owned s y ∧ ¬ (y = s i b ∧ Public s y (s i c))
  have ev (i : Fin n) (y : X b) : ∃ x, (y = s i b → Public s y (s i c) → x = s i c) ∧
      ((∃ j, s j b = y) → ¬ Blank i y → Public s y x) ∧
      ((∃ j, s j a = s i a ∧ s j b = y) → available s (s i a) y x) := by
    by_cases h : y = s i b ∧ Public s y (s i c)
    · exact ⟨s i c,fun _ _ => rfl,fun _ _ => h.2,fun _ => ⟨i,rfl,h.1.symm,rfl⟩⟩
    · have pub (j : Fin n) (hj : s j b = y) (nb : ¬ Blank i y) : Public s y (s j c) :=
        Classical.byContradiction fun np => nb ⟨⟨j,hj,np⟩,h⟩
      by_cases u : ∃ j, s j a = s i a ∧ s j b = y
      · obtain ⟨j,ja,jb⟩ := u
        exact ⟨s j c,fun x p => absurd ⟨x,p⟩ h,fun _ => pub j jb,fun _ => ⟨j,ja,jb,rfl⟩⟩
      · by_cases o : ∃ j, s j b = y
        · obtain ⟨j,jb⟩ := o
          exact ⟨s j c,fun x p => absurd ⟨x,p⟩ h,fun _ => pub j jb,fun x => absurd x u⟩
        · exact ⟨s i c,fun _ _ => rfl,fun x => absurd x o,fun x => absurd x u⟩
  let val := fun i y => choose (ev i y)
  have hval (i y) := choose_spec (ev i y)
  let Rej := fun (u i : Fin n) (y : X b) => (∃ j, s j a = s u a ∧ s j b = y) ∧
    ¬ Blank i y ∧ ¬ available s (s u a) y (val i y)
  let flexCell := fun (u i : Fin n) =>
    if h : ∃ y, Rej u i y then fill (choose h) (val i (choose h)) else s u a
  let same := fun (u : Fin n) (x : X c) => if x = s u c then s u a else fill (s u b) x
  let cell := fun (u i : Fin n) =>
    if flex s u then flexCell u i else
      if Blank i (s u b) then flexCell (own (s u b)) i else same u (val i (s u b))
  let out := fun (w : Fin n) (y : X b) (i : Fin n) => if Blank i y then q w y else val i y
  have rowFlex (w u) (fu : flex s u) (i) :
      let l := flexCell u i; let y := side w l; let x := out w y i
      available s l y x ∧ ((l = s u a ∧ (Blank i y → x = q w y)) ∨
        (l = fill y x ∧ ¬ available s (s u a) y x ∧ ¬ Blank i y)) := by
    by_cases h : ∃ y, Rej u i y
    · have ce : flexCell u i = fill (choose h) (val i (choose h)) := by
        simp only [flexCell,dif_pos h]
      obtain ⟨⟨j,_,jb⟩,nb,rej⟩ := choose_spec h
      have hf : side w (fill (choose h) (val i (choose h))) = choose h ∧
          available s (fill (choose h) (val i (choose h))) (choose h) (val i (choose h)) :=
        fillSide w _ _ ((hval i _).2.1 ⟨j,jb⟩ nb)
      simp only [ce,hf.1,out,if_neg nb]
      exact ⟨hf.2,Or.inr ⟨trivial,rej,nb⟩⟩
    · have ce : flexCell u i = s u a := by simp only [flexCell,dif_neg h]
      simp only [ce,out]
      by_cases bl : Blank i (side w (s u a))
      · simp only [if_pos bl]
        exact ⟨(hs w).shared u fu bl.1,Or.inl ⟨trivial,fun _ => trivial⟩⟩
      · simp only [if_neg bl]
        exact ⟨Classical.byContradiction fun na => h ⟨_,(hs w).sides.1 u,bl,na⟩,
          Or.inl ⟨trivial,fun x => absurd x bl⟩⟩
  have ownFlex (y) (hy : Owned s y) : flex s (own y) := by
    intro hf
    obtain ⟨hb,hp⟩ := howner y hy
    rw [hb] at hf
    exact hp ⟨own y,hf,rfl⟩
  -- In the row of a forced event at b, a public pair at b determines the label, and the
  -- other entries are the owner of b or fillers that the owner does not accept.
  have rowForced (w u) (nf : ¬ flex s u) (i) :
      let l := cell u i; let y := side w l; let x := out w y i
      available s l y x ∧ ((y = s u b ∧ Public s y x ∧ l = same u x) ∨
        (¬ (y = s u b ∧ Public s y x) ∧ (l = s (own (s u b)) a ∨
          (l = fill y x ∧ ¬ available s (s (own (s u b)) a) y x)))) := by
    have fu : forced s u (s u b) := Classical.not_not.mp nf
    by_cases bl : Blank i (s u b)
    · have ce : cell u i = flexCell (own (s u b)) i := by simp only [cell,if_neg nf,if_pos bl]
      have h := rowFlex w _ (ownFlex _ bl.1) i
      simp only [ce] at h ⊢
      refine ⟨h.1,Or.inr ?_⟩
      rcases h.2 with ⟨h1,h2⟩ | ⟨h1,h2,h3⟩
      · refine ⟨fun x => ?_,Or.inl h1⟩
        have np := (hs w).owner _ bl.1 (by rw [← h1]; exact x.1)
        rw [h2 (x.1.symm ▸ bl),x.1] at x
        exact np x.2
      · exact ⟨fun x => h3 (x.1.symm ▸ bl),Or.inr ⟨h1,h2⟩⟩
    · have ce : cell u i = same u (val i (s u b)) := by simp only [cell,if_neg nf,if_neg bl]
      have pub := (hval i _).2.1 ⟨u,rfl⟩ bl
      have hx : side w (same u (val i (s u b))) = s u b ∧
          available s (same u (val i (s u b))) (s u b) (val i (s u b)) := by
        simp only [same]
        split
        · next ex =>
          obtain ⟨j,ja,jb⟩ := (hs w).sides.1 u
          exact ⟨jb.symm.trans (fu j ja),u,rfl,rfl,ex.symm⟩
        · exact fillSide w _ _ pub
      simp only [ce,hx.1,out,if_neg bl]
      exact ⟨hx.2,Or.inl ⟨trivial,pub,trivial⟩⟩
  apply table_realizes s e cell side out
  · intro w u i
    by_cases fu : flex s u
    · have ce : cell u i = flexCell u i := by simp only [cell,if_pos fu]
      rw [ce]; exact (rowFlex w u fu i).1
    · exact (rowForced w u fu i).1
  · intro w u i i' eb ec
    by_cases fu : flex s u
    · have ce (i) : cell u i = flexCell u i := by simp only [cell,if_pos fu]
      rw [ce,ce] at eb ec ⊢
      obtain ⟨av,h⟩ := rowFlex w u fu i
      obtain ⟨av',h'⟩ := rowFlex w u fu i'
      rw [← ec,← eb] at av'
      rcases h with ⟨h,_⟩ | ⟨h,r,_⟩ <;> rcases h' with ⟨h',_⟩ | ⟨h',r',_⟩
      · exact h.trans h'.symm
      · rw [← ec,← eb] at r'; rw [h] at av r'; exact absurd av r'
      · rw [h'] at av'; exact absurd av' r
      · rw [← ec,← eb] at h'; exact h.trans h'.symm
    · obtain ⟨av,h⟩ := rowForced w u fu i
      obtain ⟨av',h'⟩ := rowForced w u fu i'
      rw [← ec,← eb] at av' h'
      rcases h with ⟨h1,h2,h⟩ | ⟨np,h⟩ <;> rcases h' with ⟨h1',h2',h'⟩ | ⟨np',h'⟩
      · exact h.trans h'.symm
      · exact absurd ⟨h1,h2⟩ np'
      · exact absurd ⟨h1',h2'⟩ np
      · rcases h with h | ⟨h,r⟩ <;> rcases h' with h' | ⟨h',r'⟩
        · exact h.trans h'.symm
        · rw [h] at av r'; exact absurd av r'
        · rw [h'] at av'; exact absurd av' r
        · exact h.trans h'.symm
  · intro k
    refine ⟨k,k,k,?_,(hs k).sides.2,?_⟩
    · by_cases fk : flex s k
      · have no : ¬ ∃ y, Rej k k y := fun ⟨y,used,_,rej⟩ => rej ((hval k y).2.2 used)
        simp only [cell,if_pos fk,flexCell,dif_neg no]
      · have fu : forced s k (s k b) := Classical.not_not.mp fk
        have pub : Public s (s k b) (s k c) := ⟨k,fu,rfl⟩
        have nb : ¬ Blank k (s k b) := fun x => x.2 ⟨rfl,pub⟩
        simp only [cell,if_neg fk,if_neg nb,same]
        exact if_pos ((hval k _).1 rfl pub)
    · by_cases pub : Public s (s k b) (s k c)
      · have nb : ¬ Blank k (s k b) := fun x => x.2 ⟨rfl,pub⟩
        simp only [out,if_neg nb]
        exact (hval k _).1 rfl pub
      · have bl : Blank k (s k b) := ⟨⟨k,rfl,pub⟩,fun x => pub x.2⟩
        simp only [out,if_pos bl]
        exact (hs k).target pub

/-- Section I as stated in the note, with injectivity needed only at owned sides: every
flexible event has a choice of sides in which different flexible labels do not meet there. -/
theorem injective_sides (e : Fin n)
    (inj : ∀ w, flex s w → ∃ side, Sides s w side ∧ ∀ i j, flex s i → flex s j →
      Owned s (side (s i a)) → side (s i a) = side (s j a) → s i a = s j a) :
    Realizes G32 s := by
  let own := fun y => if h : Owned s y then choose h else e
  have howner (y) (hy : Owned s y) : s (own y) b = y ∧ ¬ Public s y (s (own y) c) := by
    simp only [own,dif_pos hy]; exact choose_spec hy
  have ownFlex (y) (hy : Owned s y) : flex s (own y) := by
    intro hf
    obtain ⟨hb,hp⟩ := howner y hy
    rw [hb] at hf
    exact hp ⟨own y,hf,rfl⟩
  apply shared_plans s e own howner
  intro w fw
  obtain ⟨side,hs,hi⟩ := inj w fw
  -- The one label at an owned side emits the request, else a private value if it owns it.
  have each (y : X b) : ∃ x, (∀ i, flex s i → Owned s y → side (s i a) = y →
      available s (s i a) y x) ∧ (Owned s y → side (s (own y) a) = y → ¬ Public s y x) ∧
      (y = s w b → ¬ Public s y (s w c) → x = s w c) := by
    by_cases o : Owned s y
    · by_cases t : y = s w b ∧ ¬ Public s y (s w c)
      · refine ⟨s w c,fun i fi _ hy => ⟨w,?_,t.1.symm,rfl⟩,fun _ _ => t.2,fun _ _ => rfl⟩
        exact hi w i fw fi (by rw [hs.2,← t.1]; exact o) (by rw [hs.2,hy,t.1])
      · have t' (x : X c) : y = s w b → ¬ Public s y (s w c) → x = s w c :=
          fun h1 h2 => absurd ⟨h1,h2⟩ t
        by_cases m : side (s (own y) a) = y
        · refine ⟨s (own y) c,fun i fi _ hy => ⟨own y,?_,(howner y o).1,rfl⟩,
            fun _ _ => (howner y o).2,t' _⟩
          exact hi _ i (ownFlex y o) fi (by rw [m]; exact o) (m.trans hy.symm)
        · by_cases h : ∃ i, flex s i ∧ side (s i a) = y
          · obtain ⟨i,fi,hy⟩ := h
            obtain ⟨j,ja,jb⟩ := hs.1 i
            refine ⟨s j c,fun k fk _ ky => ⟨j,ja.trans ?_,jb.trans hy,rfl⟩,
              fun _ x => absurd x m,t' _⟩
            exact hi i k fi fk (by rw [hy]; exact o) (hy.trans ky.symm)
          · exact ⟨s w c,fun i fi _ hy => absurd ⟨i,fi,hy⟩ h,fun _ x => absurd x m,t' _⟩
    · exact ⟨s w c,fun _ _ x => absurd x o,fun x => absurd x o,fun _ _ => rfl⟩
  have hq (y) := choose_spec (each y)
  exact ⟨side,fun y => choose (each y),hs,fun i fi o => (hq _).1 i fi o rfl,
    fun y => (hq y).2.1,(hq _).2.2 rfl⟩

/-- At most two flexible labels. No other hypothesis, and no bound on any alphabet. -/
theorem two_flexible (e : Fin n)
    (two : ∀ i j k, flex s i → flex s j → flex s k →
      s i a = s j a ∨ s i a = s k a ∨ s j a = s k a) : Realizes G32 s := by
  apply injective_sides s e
  intro w fw
  obtain ⟨side,h1,h2,h3,_⟩ := pivot_plan s w w fw
  refine ⟨side,⟨h1,h2⟩,fun i j fi fj _ eq => ?_⟩
  by_cases iw : s i a = s w a
  · by_cases jw : s j a = s w a
    · exact iw.trans jw.symm
    · exact absurd (eq.symm.trans (by rw [iw])) (h3 j fj jw)
  · by_cases jw : s j a = s w a
    · exact absurd (eq.trans (by rw [jw])) (h3 i fi iw)
    · exact (two i j w fi fj fw).resolve_right (fun x => x.elim iw jw)

end Figure32a.PanelGCases

/-! Two flexible labels with no common value anywhere, and a side without forced labels. -/
namespace Figure32a.PanelGCases.Examples
open ProfileTest Node Mixed Color

/-- Labels 0 and 1 are forced at 0 and 1, each with values 0 and 1. Label 2 has value 0 at
sides 0, 1, 2 and label 3 has value 1 there. -/
def apart : Fin 10 → Nat × Nat × Nat := fun i =>
  [(0,0,0),(0,0,1),(1,1,0),(1,1,1),(2,0,0),(2,1,0),(2,2,0),(3,0,1),(3,1,1),(3,2,1)][i]

theorem apart_realizes : Realizes G32 (ofList apart) := by
  apply two_flexible (ofList apart) 0
  unfold flex forced; decide

end Figure32a.PanelGCases.Examples

/-! Fifth case of claim C17. All flexible labels use one side `o`, the hub. By default they
all sit there, and a plan moves at most one of them away. -/

namespace Figure32a.PanelGCases
open ProfileTest Node Mixed Color Columns Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

/-- The label of `i` occurs at `y`. -/
def Uses (i : Fin n) (y : X b) : Prop := ∃ j, s j a = s i a ∧ s j b = y

/-- The label of `i` has a value at `o` that is not public. -/
def PrivAt (o : X b) (i : Fin n) : Prop := ∃ j, s j a = s i a ∧ s j b = o ∧ ¬ Public s o (s j c)

/-- Labels with private values at `o` can emit pairwise different ones there. -/
def Apart (o : X b) (val : X a → X c) : Prop :=
  (∀ i, flex s i → PrivAt s o i →
    available s (s i a) o (val (s i a)) ∧ ¬ Public s o (val (s i a))) ∧
  ∀ i j, flex s i → flex s j → PrivAt s o i → PrivAt s o j →
    val (s i a) = val (s j a) → s i a = s j a

inductive HubCol (o : X b) where
  | hub (x : X c) (h : Public s o x)
  | solo (i : Fin n) (h : flex s i) (p : PrivAt s o i)
  | full (k : Fin n) (h : forced s k (s k b))

/-- Hub theorem. No bound on any alphabet or on the number of labels. -/
theorem hub (e : Fin n) (o : X b) (fo : ∃ f, forced s f o)
    (uses : ∀ i, flex s i → Uses s i o)
    (back : ∀ i, flex s i → s i b ≠ o → ¬ Public s (s i b) (s i c) →
      ∃ x, Public s o x ∧ available s (s i a) o x)
    (fwd : ∀ i, flex s i → PrivAt s o i → ∀ y, y ≠ o → (∃ f, forced s f y) → Uses s i y →
      ∃ x, Public s y x ∧ available s (s i a) y x)
    (apart : ∀ w, flex s w → s w b = o → ¬ Public s o (s w c) →
      ∃ val, Apart s o val ∧ val (s w a) = s w c) : Realizes G32 s := by
  by_cases one : ∀ i j, forced s i (s i b) → forced s j (s j b) → s i b = s j b
  · exact OneForced.one_forced s e one
  obtain ⟨o',fo',oo⟩ : ∃ y, (∃ f, forced s f y) ∧ y ≠ o := by
    apply Classical.byContradiction
    intro none
    have all (i) (hi : forced s i (s i b)) : s i b = o :=
      Classical.byContradiction fun ne => none ⟨_,⟨i,hi⟩,ne⟩
    exact one fun i j hi hj => (all i hi).trans (all j hj).symm
  -- Plans: only the requested label may leave o.
  have pl (w : Fin n) : ∃ (side : X a → X b) (val : X a → X c),
      ((∀ i, ∃ j, s j a = s i a ∧ s j b = side (s i a)) ∧ side (s w a) = s w b ∧
        ∀ i, flex s i → s i a ≠ s w a → side (s i a) = o) ∧
      Apart s o val ∧ (flex s w → s w b = o → ¬ Public s o (s w c) → val (s w a) = s w c) := by
    have each (v : X a) : ∃ y, (∀ i, s i a = v → ∃ j, s j a = v ∧ s j b = y) ∧
        (v = s w a → y = s w b) ∧ (∀ i, s i a = v → flex s i → v ≠ s w a → y = o) := by
      by_cases ew : v = s w a
      · exact ⟨s w b,fun _ _ => ⟨w,ew.symm,rfl⟩,fun _ => rfl,fun _ _ _ ne => absurd ew ne⟩
      by_cases f : ∃ i, s i a = v ∧ flex s i
      · obtain ⟨i,rfl,fi⟩ := f
        exact ⟨o,fun _ _ => uses i fi,fun x => absurd x ew,fun _ _ _ _ => rfl⟩
      by_cases g : ∃ i, s i a = v
      · obtain ⟨i,hi⟩ := g
        exact ⟨s i b,fun _ _ => ⟨i,hi,rfl⟩,fun x => absurd x ew,
          fun k hk fk _ => absurd ⟨k,hk,fk⟩ f⟩
      · exact ⟨o,fun i hi => absurd ⟨i,hi⟩ g,fun x => absurd x ew,fun _ _ _ _ => rfl⟩
    have hq (v) := choose_spec (each v)
    have plan : (∀ i, ∃ j, s j a = s i a ∧ s j b = choose (each (s i a))) ∧
        choose (each (s w a)) = s w b ∧
        ∀ i, flex s i → s i a ≠ s w a → choose (each (s i a)) = o :=
      ⟨fun i => (hq _).1 i rfl,(hq _).2.1 rfl,fun i fi ne => (hq _).2.2 i rfl fi ne⟩
    by_cases h : flex s w ∧ s w b = o ∧ ¬ Public s o (s w c)
    · obtain ⟨val,h1,h2⟩ := apart w h.1 h.2.1 h.2.2
      exact ⟨fun v => choose (each v),val,plan,h1,fun _ _ _ => h2⟩
    · have no : ∀ val : X a → X c, flex s w → s w b = o → ¬ Public s o (s w c) →
          val (s w a) = s w c := fun _ x y z => absurd ⟨x,y,z⟩ h
      by_cases g : ∃ i, flex s i ∧ PrivAt s o i
      · obtain ⟨i,fi,j,ja,jb,jp⟩ := g
        have fj : flex s j := fun hj => fi (fun k hk =>
          (hj k (hk.trans ja.symm)).trans (hj i ja.symm).symm)
        obtain ⟨val,h1,_⟩ := apart j fj jb jp
        exact ⟨fun v => choose (each v),val,plan,h1,no _⟩
      · exact ⟨fun v => choose (each v),fun _ => s w c,plan,
          ⟨fun i fi p => absurd ⟨i,fi,p⟩ g,fun i _ fi _ p => absurd ⟨i,fi,p⟩ g⟩,fun _ _ _ => rfl⟩
  let side := fun w => choose (pl w)
  let val := fun w => choose (choose_spec (pl w))
  have hs (w) : (∀ i, ∃ j, s j a = s i a ∧ s j b = side w (s i a)) ∧ side w (s w a) = s w b ∧
      ∀ i, flex s i → s i a ≠ s w a → side w (s i a) = o := (choose_spec (choose_spec (pl w))).1
  have hv (w) : Apart s o (val w) ∧
      (flex s w → s w b = o → ¬ Public s o (s w c) → val w (s w a) = s w c) :=
    (choose_spec (choose_spec (pl w))).2
  let fill := fun (y : X b) (x : X c) =>
    if h : Public s y x then s (choose h) a else s e a
  have hfill (y x) (h : Public s y x) : ∃ f, fill y x = s f a ∧ forced s f y ∧ s f c = x := by
    simp only [fill,dif_pos h]
    exact ⟨_,rfl,choose_spec h⟩
  have fillSide (w y x) (h : Public s y x) : side w (fill y x) = y ∧ available s (fill y x) y x := by
    obtain ⟨f,ef,hf,hc⟩ := hfill y x h
    obtain ⟨j,ja,jb⟩ := (hs w).1 f
    rw [ef]
    exact ⟨jb.symm.trans (hf j ja),f,rfl,hf f rfl,hc⟩
  -- A public value at every forced side, chosen for the event i.
  have ev (i : Fin n) (y : X b) : ∃ x, ((∃ f, forced s f y) → Public s y x) ∧
      (y = s i b → Public s (s i b) (s i c) → x = s i c) ∧
      (flex s i → PrivAt s o i → y ≠ o → (∃ f, forced s f y) → Uses s i y →
        available s (s i a) y x) := by
    by_cases h : y = s i b ∧ Public s (s i b) (s i c)
    · refine ⟨s i c,fun _ => by rw [h.1]; exact h.2,fun _ _ => rfl,fun _ _ _ _ _ => ⟨i,rfl,h.1.symm,rfl⟩⟩
    by_cases g : flex s i ∧ PrivAt s o i ∧ y ≠ o ∧ (∃ f, forced s f y) ∧ Uses s i y
    · obtain ⟨x,h1,h2⟩ := fwd i g.1 g.2.1 y g.2.2.1 g.2.2.2.1 g.2.2.2.2
      exact ⟨x,fun _ => h1,fun p q => absurd ⟨p,q⟩ h,fun _ _ _ _ _ => h2⟩
    by_cases t : ∃ f, forced s f y
    · obtain ⟨f,hf⟩ := t
      exact ⟨s f c,fun _ => ⟨f,hf,rfl⟩,fun p q => absurd ⟨p,q⟩ h,
        fun p1 p2 p3 p4 p5 => absurd ⟨p1,p2,p3,p4,p5⟩ g⟩
    · exact ⟨s i c,fun p => absurd p t,fun _ _ => rfl,
        fun p1 p2 p3 p4 p5 => absurd ⟨p1,p2,p3,p4,p5⟩ g⟩
  let vec := fun i y => choose (ev i y)
  have hvec (i y) := choose_spec (ev i y)
  let RejSolo := fun (u i : Fin n) (y : X b) =>
    y ≠ o ∧ (∃ f, forced s f y) ∧ Uses s i y ∧ ¬ available s (s u a) y (vec i y)
  let RejFull := fun (u k : Fin n) (y : X b) =>
    (∃ f, forced s f y) ∧ Uses s u y ∧ ¬ available s (s u a) y (vec k y)
  let same := fun (u : Fin n) (y : X b) (x : X c) =>
    if y = s u b ∧ x = s u c then s u a else fill y x
  let at' := fun (u : Fin n) => if s u b = o then o' else s u b
  let cell := fun (u : Fin n) (col : HubCol s o) =>
    if flex s u then
      match col with
      | .hub x _ => if available s (s u a) o x then s u a else fill o x
      | .solo i _ _ => if h : ∃ y, RejSolo u i y then fill (choose h) (vec i (choose h)) else s i a
      | .full k _ => if h : ∃ y, RejFull u k y then fill (choose h) (vec k (choose h)) else s u a
    else
      match col with
      | .hub x _ => same u o x
      | .solo i _ _ => same u (at' u) (vec i (at' u))
      | .full k _ => same u (s u b) (vec k (s u b))
  let out := fun (w : Fin n) (y : X b) (col : HubCol s o) =>
    match col with
    | .hub x _ => if y = o then x else s w c
    | .solo i _ _ => if y = o then val w (s i a) else if ∃ f, forced s f y then vec i y else s w c
    | .full k _ => if ∃ f, forced s f y then vec k y else s w c
  have away (w i : Fin n) (fi : flex s i) (ne : side w (s i a) ≠ o) : s i a = s w a :=
    Classical.byContradiction fun x => ne ((hs w).2.2 i fi x)
  have reqd (w i : Fin n) (h : s i a = s w a) : available s (s i a) (side w (s i a)) (s w c) :=
    ⟨w,h.symm,by rw [h]; exact (hs w).2.1.symm,rfl⟩
  -- Entries in the row of a flexible label: a flexible label or a filler.
  let Entry := fun (w u : Fin n) (l : X a) (y : X b) (x : X c) => available s l y x ∧
    ((∃ i, flex s i ∧ l = s i a ∧ ((y = o ∧ Public s o x ∧ l = s u a) ∨
        (y = o ∧ PrivAt s o i ∧ x = val w (s i a)) ∨
        (y ≠ o ∧ (Public s y x → available s (s u a) y x)))) ∨
      (l = fill y x ∧ Public s y x ∧ ¬ available s (s u a) y x))
  have rowFlex (w u) (fu : flex s u) (col : HubCol s o) :
      Entry w u (cell u col) (side w (cell u col)) (out w (side w (cell u col)) col) := by
    cases col with
    | hub x h =>
      by_cases av : available s (s u a) o x
      · have ce : cell u (.hub x h) = s u a := by simp only [cell,if_pos fu,if_pos av]
        rw [ce]
        simp only [out]
        split
        · next eo =>
          exact ⟨by rw [eo]; exact av,Or.inl ⟨u,fu,rfl,Or.inl ⟨eo,h,rfl⟩⟩⟩
        · next eo =>
          have r := reqd w u (away w u fu eo)
          exact ⟨r,Or.inl ⟨u,fu,rfl,Or.inr (Or.inr ⟨eo,fun _ => r⟩)⟩⟩
      · have ce : cell u (.hub x h) = fill o x := by simp only [cell,if_pos fu,if_neg av]
        have hf := fillSide w _ _ h
        rw [ce,hf.1]
        simp only [out,if_pos]
        exact ⟨hf.2,Or.inr ⟨rfl,h,av⟩⟩
    | solo i fi pi =>
      by_cases r : ∃ y, RejSolo u i y
      · have ce : cell u (.solo i fi pi) = fill (choose r) (vec i (choose r)) := by
          simp only [cell,if_pos fu,dif_pos r]
        obtain ⟨h1,h2,_,h4⟩ := choose_spec r
        have pub := (hvec i (choose r)).1 h2
        have hf := fillSide w _ _ pub
        rw [ce,hf.1]
        simp only [out,if_neg h1,if_pos h2]
        exact ⟨hf.2,Or.inr ⟨rfl,pub,h4⟩⟩
      · have ce : cell u (.solo i fi pi) = s i a := by simp only [cell,if_pos fu,dif_neg r]
        rw [ce]
        simp only [out]
        split
        · next eo =>
          exact ⟨by rw [eo]; exact ((hv w).1.1 i fi pi).1,
            Or.inl ⟨i,fi,rfl,Or.inr (Or.inl ⟨eo,pi,rfl⟩)⟩⟩
        · next eo =>
          split
          · next ex =>
            refine ⟨(hvec i _).2.2 fi pi eo ex ((hs w).1 i),
              Or.inl ⟨i,fi,rfl,Or.inr (Or.inr ⟨eo,fun _ => ?_⟩)⟩⟩
            exact Classical.byContradiction fun na => r ⟨_,eo,ex,(hs w).1 i,na⟩
          · next ex =>
            exact ⟨reqd w i (away w i fi eo),Or.inl ⟨i,fi,rfl,Or.inr (Or.inr
              ⟨eo,fun ⟨f,hf,_⟩ => absurd ⟨f,hf⟩ ex⟩)⟩⟩
    | full k hk =>
      by_cases r : ∃ y, RejFull u k y
      · have ce : cell u (.full k hk) = fill (choose r) (vec k (choose r)) := by
          simp only [cell,if_pos fu,dif_pos r]
        obtain ⟨h1,_,h3⟩ := choose_spec r
        have pub := (hvec k (choose r)).1 h1
        have hf := fillSide w _ _ pub
        rw [ce,hf.1]
        simp only [out,if_pos h1]
        exact ⟨hf.2,Or.inr ⟨rfl,pub,h3⟩⟩
      · have ce : cell u (.full k hk) = s u a := by simp only [cell,if_pos fu,dif_neg r]
        rw [ce]
        simp only [out]
        split
        · next ex =>
          have av : available s (s u a) (side w (s u a)) (vec k (side w (s u a))) :=
            Classical.byContradiction fun na => r ⟨_,ex,(hs w).1 u,na⟩
          refine ⟨av,Or.inl ⟨u,fu,rfl,?_⟩⟩
          by_cases eo : side w (s u a) = o
          · exact Or.inl ⟨eo,by have := (hvec k _).1 ex; rw [eo] at this ⊢; exact this,rfl⟩
          · exact Or.inr (Or.inr ⟨eo,fun _ => av⟩)
        · next ex =>
          have eo : side w (s u a) ≠ o := fun x => ex (by rw [x]; exact fo)
          have r := reqd w u (away w u fu eo)
          exact ⟨r,Or.inl ⟨u,fu,rfl,Or.inr (Or.inr ⟨eo,fun _ => r⟩)⟩⟩
  -- In the row of a forced event the entry is a function of the emitted pair.
  have hsame (w u) (fu : forced s u (s u b)) (y x) (pub : Public s y x) :
      side w (same u y x) = y ∧ available s (same u y x) y x := by
    simp only [same]
    split
    · next h =>
      obtain ⟨j,ja,jb⟩ := (hs w).1 u
      rw [h.1,h.2]; exact ⟨jb.symm.trans (fu j ja),u,rfl,rfl,rfl⟩
    · exact fillSide w _ _ pub
  have rowForced (w u) (nf : ¬ flex s u) (col : HubCol s o) :
      available s (cell u col) (side w (cell u col)) (out w (side w (cell u col)) col) ∧
        cell u col = same u (side w (cell u col)) (out w (side w (cell u col)) col) := by
    have fu : forced s u (s u b) := Classical.not_not.mp nf
    cases col with
    | hub x h =>
      have ce : cell u (.hub x h) = same u o x := by simp only [cell,if_neg nf]
      have hx := hsame w u fu o x h
      rw [ce,hx.1]
      simp only [out,if_pos]
      exact ⟨hx.2,trivial⟩
    | solo i fi pi =>
      have ce : cell u (.solo i fi pi) = same u (at' u) (vec i (at' u)) := by
        simp only [cell,if_neg nf]
      have ha : at' u ≠ o ∧ ∃ f, forced s f (at' u) := by
        simp only [at']
        split
        · exact ⟨oo,fo'⟩
        · next ne => exact ⟨ne,u,fu⟩
      have hx := hsame w u fu _ _ ((hvec i _).1 ha.2)
      rw [ce,hx.1]
      simp only [out,if_neg ha.1,if_pos ha.2]
      exact ⟨hx.2,trivial⟩
    | full k hk =>
      have ce : cell u (.full k hk) = same u (s u b) (vec k (s u b)) := by
        simp only [cell,if_neg nf]
      have ex : ∃ f, forced s f (s u b) := ⟨u,fu⟩
      have hx := hsame w u fu _ _ ((hvec k _).1 ex)
      rw [ce,hx.1]
      simp only [out,if_pos ex]
      exact ⟨hx.2,trivial⟩
  apply table_realizes s e cell side out
  · intro w u col
    by_cases fu : flex s u
    · exact (rowFlex w u fu col).1
    · exact (rowForced w u fu col).1
  · intro w u col col' eb ec
    by_cases fu : flex s u
    · have h1 := rowFlex w u fu col
      have h2 := rowFlex w u fu col'
      rw [← ec,← eb] at h2
      -- A flexible label never emits the pair of a filler of this row.
      have key (l l' y x) (h : Entry w u l y x) (h' : Entry w u l' y x)
          (hy : side w l = y) (hy' : side w l' = y) : l = l' := by
        obtain ⟨_,⟨i,fi,hl,k⟩ | ⟨hl,p,r⟩⟩ := h <;> obtain ⟨_,⟨j,fj,hl',k'⟩ | ⟨hl',p',r'⟩⟩ := h'
        · by_cases eo : y = o
          · rcases k with ⟨_,p,q⟩ | ⟨_,p,q⟩ | ⟨ne,_⟩
            · rcases k' with ⟨_,p',q'⟩ | ⟨_,p',q'⟩ | ⟨ne,_⟩
              · exact q.trans q'.symm
              · exact absurd (q' ▸ p) ((hv w).1.1 j fj p').2
              · exact absurd eo ne
            · rcases k' with ⟨_,p',q'⟩ | ⟨_,p',q'⟩ | ⟨ne,_⟩
              · exact absurd (q ▸ p') ((hv w).1.1 i fi p).2
              · rw [hl,hl']; exact (hv w).1.2 i j fi fj p p' (q.symm.trans q')
              · exact absurd eo ne
            · exact absurd eo ne
          · rw [hl] at hy; rw [hl'] at hy'
            rw [hl,hl',away w i fi (by rw [hy]; exact eo),away w j fj (by rw [hy']; exact eo)]
        · rcases k with ⟨eo,p,q⟩ | ⟨eo,p,q⟩ | ⟨_,q⟩
          · have av : available s l y x := by assumption
            rw [q] at av; exact absurd av r'
          · rw [eo,q] at p'; exact absurd p' ((hv w).1.1 i fi p).2
          · exact absurd (q p') r'
        · rcases k' with ⟨eo,p',q⟩ | ⟨eo,p',q⟩ | ⟨_,q⟩
          · have av : available s l' y x := by assumption
            rw [q] at av; exact absurd av r
          · rw [eo,q] at p; exact absurd p ((hv w).1.1 j fj p').2
          · exact absurd (q p) r
        · exact hl.trans hl'.symm
      exact key _ _ _ _ h1 h2 rfl eb.symm
    · rw [(rowForced w u fu col).2,(rowForced w u fu col').2,← ec,← eb]
  · intro k
    by_cases fk : flex s k
    · have hubHit (x) (h : Public s o x) (av : available s (s k a) o x)
          (hx : s k b = o → x = s k c) :
          ∃ w u col, cell u col = s k a ∧ side w (s k a) = s k b ∧ out w (s k b) col = s k c := by
        refine ⟨k,k,.hub x h,by simp only [cell,if_pos fk,if_pos av],(hs k).2.1,?_⟩
        simp only [out]
        split
        · next eo => exact hx eo
        · rfl
      by_cases eo : s k b = o
      · by_cases pub : Public s o (s k c)
        · exact hubHit _ pub ⟨k,rfl,eo,rfl⟩ fun _ => rfl
        · have pk : PrivAt s o k := ⟨k,rfl,eo,pub⟩
          have no : ¬ ∃ y, RejSolo k k y := fun ⟨y,h1,h2,h3,h4⟩ =>
            h4 ((hvec k y).2.2 fk pk h1 h2 h3)
          refine ⟨k,k,.solo k fk pk,by simp only [cell,if_pos fk,dif_neg no],(hs k).2.1,?_⟩
          simp only [out,if_pos eo]
          exact (hv k).2 fk eo pub
      · by_cases q : ∃ x, Public s o x ∧ available s (s k a) o x
        · obtain ⟨x,h,av⟩ := q
          exact hubHit x h av fun x => absurd x eo
        · have pub : Public s (s k b) (s k c) :=
            Classical.byContradiction fun np => q (back k fk eo np)
          obtain ⟨j,ja,jb⟩ := uses k fk
          have pk : PrivAt s o k := ⟨j,ja,jb,fun p => q ⟨_,p,j,ja,jb,rfl⟩⟩
          have no : ¬ ∃ y, RejSolo k k y := fun ⟨y,h1,h2,h3,h4⟩ =>
            h4 ((hvec k y).2.2 fk pk h1 h2 h3)
          have ex : ∃ f, forced s f (s k b) := pub.imp fun _ x => x.1
          refine ⟨k,k,.solo k fk pk,by simp only [cell,if_pos fk,dif_neg no],(hs k).2.1,?_⟩
          simp only [out,if_neg eo,if_pos ex]
          exact (hvec k _).2.1 rfl pub
    · have fu : forced s k (s k b) := Classical.not_not.mp fk
      have pub : Public s (s k b) (s k c) := ⟨k,fu,rfl⟩
      by_cases eo : s k b = o
      · refine ⟨k,k,.hub (s k c) (eo ▸ pub),?_,(hs k).2.1,by simp only [out,if_pos eo]⟩
        simp [cell,fk,same,eo]
      · have hk := (hvec k (s k b)).2.1 rfl pub
        refine ⟨k,k,.full k fu,?_,(hs k).2.1,?_⟩
        · have ce : cell k (.full k fu) = same k (s k b) (vec k (s k b)) := by
            simp only [cell,if_neg fk]
          rw [ce]
          exact if_pos ⟨rfl,hk⟩
        · have ex : ∃ f, forced s f (s k b) := ⟨k,fu⟩
          simp only [out,if_pos ex]
          exact hk

/-- Two B values: for each private event at `o`, the labels with private values there can
emit pairwise different ones, that event included. No other hypothesis. -/
theorem hub_two (e : Fin n) (o p : X b) (two : ∀ i, s i b = o ∨ s i b = p)
    (apart : ∀ w, flex s w → s w b = o → ¬ Public s o (s w c) →
      ∃ val, Apart s o val ∧ val (s w a) = s w c) :
    Realizes G32 s := by
  by_cases dbl : ∃ m, flex s m ∧ PrivateEverywhere s m
  · obtain ⟨m,fm,h⟩ := dbl
    exact case_b s m fm h
  by_cases single : ∀ i j, forced s i (s i b) → forced s j (s j b) → s i b = s j b
  · exact OneForced.one_forced s e single
  have both (i) (fi : flex s i) : Uses s i o ∧ Uses s i p := by
    constructor
    · apply Classical.byContradiction
      intro no
      have all : ∀ j, s j a = s i a → s j b = p := fun j hj =>
        (two j).resolve_left fun x => no ⟨j,hj,x⟩
      exact fi fun j hj => (all j hj).trans (all i rfl).symm
    · apply Classical.byContradiction
      intro no
      have all : ∀ j, s j a = s i a → s j b = o := fun j hj =>
        (two j).resolve_right fun x => no ⟨j,hj,x⟩
      exact fi fun j hj => (all j hj).trans (all i rfl).symm
  have fo : ∃ f, forced s f o := by
    apply Classical.byContradiction
    intro no
    have all (i) (hi : forced s i (s i b)) : s i b = p :=
      (two i).resolve_left fun x => no ⟨i,x ▸ hi⟩
    exact single fun i j hi hj => (all i hi).trans (all j hj).symm
  -- No label has a private value at both sides.
  have excl (i) (fi : flex s i) (h1 : PrivAt s o i) (h2 : PrivAt s p i) : False := by
    apply dbl
    refine ⟨i,fi,fun k _ => ?_⟩
    rcases two k with hk | hk
    · obtain ⟨j,ja,jb,jp⟩ := h1
      exact ⟨j,ja,jb.trans hk.symm,by rw [jb]; exact jp⟩
    · obtain ⟨j,ja,jb,jp⟩ := h2
      exact ⟨j,ja,jb.trans hk.symm,by rw [jb]; exact jp⟩
  apply hub s e o fo (fun i fi => (both i fi).1)
  · intro i fi ne np
    have eb := (two i).resolve_left ne
    obtain ⟨j,ja,jb⟩ := (both i fi).1
    refine ⟨s j c,Classical.byContradiction fun x => ?_,j,ja,jb,rfl⟩
    exact excl i fi ⟨j,ja,jb,x⟩ ⟨i,rfl,eb,by rw [← eb]; exact np⟩
  · intro i fi pi y ne _ uy
    obtain ⟨j,ja,jb⟩ := uy
    have ep : y = p := jb ▸ (two j).resolve_left (by rw [jb]; exact ne)
    refine ⟨s j c,Classical.byContradiction fun x => ?_,j,ja,jb,rfl⟩
    exact excl i fi pi ⟨j,ja,jb.trans ep,by rw [← ep]; exact x⟩
  · exact apart

/-- Two B values, and at one of them at most one flexible label has a private value.
No bound on the number of labels or on C and D. -/
theorem one_private_label (e : Fin n) (o p : X b) (two : ∀ i, s i b = o ∨ s i b = p)
    (one : ∀ i j, flex s i → flex s j → PrivAt s o i → PrivAt s o j → s i a = s j a) :
    Realizes G32 s := by
  apply hub_two s e o p two
  intro w fw wo np
  have pw : PrivAt s o w := ⟨w,rfl,wo,np⟩
  exact ⟨fun _ => s w c,⟨fun i fi pi => ⟨⟨w,one w i fw fi pw pi,wo,rfl⟩,np⟩,
    fun i j fi fj pi pj _ => one i j fi fj pi pj⟩,rfl⟩

/-- Two B values, and at one of them no private value belongs to two flexible labels. -/
theorem disjoint_private (e : Fin n) (o p : X b) (two : ∀ i, s i b = o ∨ s i b = p)
    (disj : ∀ i j, flex s i → flex s j → s i b = o → s j b = o → s i c = s j c →
      ¬ Public s o (s i c) → s i a = s j a) : Realizes G32 s := by
  apply hub_two s e o p two
  intro w fw wo np
  -- The requested value for the label of w, any private value for the others.
  have each (v : X a) : ∃ x, (v = s w a → x = s w c) ∧
      ∀ i, s i a = v → PrivAt s o i → available s v o x ∧ ¬ Public s o x := by
    by_cases ew : v = s w a
    · exact ⟨s w c,fun _ => rfl,fun _ _ _ => ⟨⟨w,ew.symm,wo,rfl⟩,np⟩⟩
    by_cases h : ∃ i, s i a = v ∧ PrivAt s o i
    · obtain ⟨i,rfl,j,ja,jb,jp⟩ := h
      exact ⟨s j c,fun x => absurd x ew,fun _ _ _ => ⟨⟨j,ja,jb,rfl⟩,jp⟩⟩
    · exact ⟨s w c,fun _ => rfl,fun i hi pi => absurd ⟨i,hi,pi⟩ h⟩
  have hq (v) := choose_spec (each v)
  refine ⟨fun v => choose (each v),⟨fun i _ pi => (hq _).2 i rfl pi,?_⟩,(hq _).1 rfl⟩
  intro i j fi fj pi pj eq
  obtain ⟨⟨k,ka,kb,kc⟩,kp⟩ := (hq (s i a)).2 i rfl pi
  obtain ⟨⟨l,la,lb,lc⟩,_⟩ := (hq (s j a)).2 j rfl pj
  have flexOf (i k : Fin n) (fi : flex s i) (h : s k a = s i a) : flex s k := fun hk =>
    fi fun r hr => (hk r (hr.trans h.symm)).trans (hk i h.symm).symm
  exact ka.symm.trans ((disj k l (flexOf i k fi ka) (flexOf j l fj la) kb lb
    (kc.trans (eq.trans lc.symm)) (by rw [kc]; exact kp)).trans la)

/-- Two B values and at most three flexible labels. No bound on C, D or the forced labels. -/
theorem three_flexible (e : Fin n) (p q : X b) (two : ∀ i, s i b = p ∨ s i b = q)
    (three : ∀ i j k l, flex s i → flex s j → flex s k → flex s l → s i a = s j a ∨
      s i a = s k a ∨ s i a = s l a ∨ s j a = s k a ∨ s j a = s l a ∨ s k a = s l a) :
    Realizes G32 s := by
  by_cases dbl : ∃ m, flex s m ∧ PrivateEverywhere s m
  · obtain ⟨m,fm,h⟩ := dbl
    exact case_b s m fm h
  by_cases h1 : ∀ i j, flex s i → flex s j → PrivAt s p i → PrivAt s p j → s i a = s j a
  · exact one_private_label s e p q two h1
  by_cases h2 : ∀ i j, flex s i → flex s j → PrivAt s q i → PrivAt s q j → s i a = s j a
  · exact one_private_label s e q p (fun i => (two i).symm) h2
  -- Two labels private at p and two others private at q.
  exfalso
  have get (y : X b)
      (h : ¬ ∀ i j, flex s i → flex s j → PrivAt s y i → PrivAt s y j → s i a = s j a) :
      ∃ i j, flex s i ∧ flex s j ∧ PrivAt s y i ∧ PrivAt s y j ∧ s i a ≠ s j a := by
    apply Classical.byContradiction
    intro no
    exact h fun i j fi fj pi pj => Classical.byContradiction fun ne =>
      no ⟨i,j,fi,fj,pi,pj,ne⟩
  obtain ⟨i,j,fi,fj,pi,pj,ij⟩ := get p h1
  obtain ⟨k,l,fk,fl,pk,pl,kl⟩ := get q h2
  have cross (i k) (fi : flex s i) (pi : PrivAt s p i) (pk : PrivAt s q k) : s i a ≠ s k a := by
    intro eq
    apply dbl
    refine ⟨i,fi,fun t _ => ?_⟩
    rcases two t with ht | ht
    · obtain ⟨r,ra,rb,rp⟩ := pi
      exact ⟨r,ra,rb.trans ht.symm,by rw [rb]; exact rp⟩
    · obtain ⟨r,ra,rb,rp⟩ := pk
      exact ⟨r,ra.trans eq.symm,rb.trans ht.symm,by rw [rb]; exact rp⟩
  rcases three i j k l fi fj fk fl with h | h | h | h | h | h
  · exact ij h
  · exact cross i k fi pi pk h
  · exact cross i l fi pi pl h
  · exact cross j k fj pj pk h
  · exact cross j l fj pj pl h
  · exact kl h

end Figure32a.PanelGCases

/-! The 27-event support F(3,2,0,3), for which two plans with fixed outputs do not suffice. -/
namespace Figure32a.PanelGCases.Examples
open ProfileTest Node Mixed Color

def hard : Fin 27 → Nat × Nat × Nat := fun i =>
  [(0,0,0),(1,1,0),(2,1,1),(3,0,0),(3,1,10),(4,0,0),(4,1,11),(5,0,0),(5,1,12),(6,0,0),
   (6,0,20),(6,1,0),(7,0,0),(7,0,21),(7,1,0),(8,0,0),(8,0,22),(8,1,0),(9,0,0),
   (9,0,23),(9,1,1),(10,0,0),(10,0,24),(10,1,1),(11,0,0),(11,0,25),(11,1,1)][i]

theorem hard_realizes : Realizes G32 (ofList hard) := by
  apply disjoint_private (ofList hard) 0 (0 : Nat) (1 : Nat)
  · decide +kernel
  · unfold flex Public forced; decide +kernel

end Figure32a.PanelGCases.Examples

/-! Theorems G and S for claim C17, from one table in which every row may show a stand-in
label in the columns that emit a private value at the home side `o`. -/

namespace Figure32a.PanelGCases
open ProfileTest Node Mixed Color Columns Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

/-- An observed side other than `o` at which every value is public. -/
def Full (o y : X b) : Prop := y ≠ o ∧ (∃ i, s i b = y) ∧ ∀ i, s i b = y → Public s y (s i c)

/-- Away from `o`, the label of `u` has every value that `vec` fixes at a side it uses. -/
def Admits (o : X b) (vec : X b → Option (X c)) (u : Fin n) : Prop :=
  ∀ y x, y ≠ o → Uses s u y → vec y = some x → available s (s u a) y x

/-- The rows in which a private column shows a stand-in: rows of flexible labels that use `o`
and accept the column, and rows of forced events if the column fixes nothing. -/
def Shows (o : X b) (vec : X b → Option (X c)) (u : Fin n) : Prop :=
  (flex s u ∧ Uses s u o ∧ Admits s o vec u) ∨ (¬ flex s u ∧ ∀ y, y ≠ o → vec y = none)

/-- Private columns. Column `j` fixes public values away from `o` by `vec j` and emits the
private value `em w j` at `o` under the plan of the event `w`. Row `u` shows `hold u j`. -/
structure StandIns (o : X b) (J : Type) (vec : J → X b → Option (X c))
    (em : Fin n → J → X c) (hold : Fin n → J → Fin n) : Prop where
  pub : ∀ j y x, y ≠ o → vec j y = some x → Public s y x
  full : ∀ j y, Full s o y → ∃ x, vec j y = some x
  flexible : ∀ j u, Shows s o (vec j) u → flex s (hold u j)
  home : ∀ w j u, Shows s o (vec j) u →
    available s (s (hold u j) a) o (em w j) ∧ ¬ Public s o (em w j)
  admits : ∀ j u, Shows s o (vec j) u → Admits s o (vec j) (hold u j)
  star : ∀ j u y, Shows s o (vec j) u → y ≠ o → vec j y = none → (∃ f, forced s f y) →
    Uses s (hold u j) y → PrivAt s y (hold u j)
  one : ∀ w u j j', Shows s o (vec j) u → Shows s o (vec j') u → em w j = em w j' →
    s (hold u j) a = s (hold u j') a
  homeHit : ∀ w, flex s w → s w b = o → ¬ Public s o (s w c) →
    ∃ j, Shows s o (vec j) w ∧ s (hold w j) a = s w a ∧ em w j = s w c
  awayHit : ∀ w, flex s w → s w b ≠ o → Uses s w o →
    (∀ x, available s (s w a) o x → ¬ Public s o x) →
    ∃ j, Shows s o (vec j) w ∧ s (hold w j) a = s w a ∧
      (vec j (s w b) = some (s w c) ∨ (vec j (s w b) = none ∧ ¬ Public s (s w b) (s w c)))

inductive StandCol (o : X b) (J : Type) where
  | pub (i : Fin n) (t : X c) (h : Public s o t)
  | priv (j : J)

/-- Stand-in theorem. By default a flexible label sits at `o`, or at a side with only public
values if it does not use `o`; a plan moves only the requested label. No bound on any
alphabet or on the number of labels. -/
theorem stand_ins (e : Fin n) (o : X b) (fo : ∃ f, forced s f o)
    (default : ∀ i, flex s i → Uses s i o ∨ ∃ y, Full s o y ∧ Uses s i y)
    {J : Type} {vec : J → X b → Option (X c)} {em : Fin n → J → X c}
    {hold : Fin n → J → Fin n} (H : StandIns s o J vec em hold) : Realizes G32 s := by
  obtain ⟨t0,ht0⟩ : ∃ t, Public s o t := fo.elim fun f hf => ⟨s f c,f,hf,rfl⟩
  -- Plans.
  have pl (w : Fin n) : ∃ side : X a → X b,
      (∀ i, ∃ j, s j a = s i a ∧ s j b = side (s i a)) ∧ side (s w a) = s w b ∧
      ∀ i, flex s i → s i a ≠ s w a → side (s i a) = o ∨
        (¬ Uses s i o ∧ Full s o (side (s i a))) := by
    have each (v : X a) : ∃ y, (∀ i, s i a = v → ∃ j, s j a = v ∧ s j b = y) ∧
        (v = s w a → y = s w b) ∧ (∀ i, s i a = v → flex s i → v ≠ s w a → y = o ∨
          (¬ Uses s i o ∧ Full s o y)) := by
      by_cases ew : v = s w a
      · exact ⟨s w b,fun _ _ => ⟨w,ew.symm,rfl⟩,fun _ => rfl,fun _ _ _ ne => absurd ew ne⟩
      by_cases f : ∃ i, s i a = v ∧ flex s i
      · obtain ⟨i,rfl,fi⟩ := f
        by_cases u : Uses s i o
        · exact ⟨o,fun _ _ => u,fun x => absurd x ew,fun _ _ _ _ => Or.inl rfl⟩
        · obtain ⟨y,hy,uy⟩ := (default i fi).resolve_left u
          refine ⟨y,fun _ _ => uy,fun x => absurd x ew,fun k hk _ _ => Or.inr ⟨?_,hy⟩⟩
          exact fun ⟨j,ja,jb⟩ => u ⟨j,ja.trans hk,jb⟩
      by_cases g : ∃ i, s i a = v
      · obtain ⟨i,hi⟩ := g
        exact ⟨s i b,fun _ _ => ⟨i,hi,rfl⟩,fun x => absurd x ew,
          fun k hk fk _ => absurd ⟨k,hk,fk⟩ f⟩
      · exact ⟨o,fun i hi => absurd ⟨i,hi⟩ g,fun x => absurd x ew,fun _ _ _ _ => Or.inl rfl⟩
    have hq (v) := choose_spec (each v)
    exact ⟨fun v => choose (each v),fun i => (hq _).1 i rfl,(hq _).2.1 rfl,
      fun i fi ne => (hq _).2.2 i rfl fi ne⟩
  let side := fun w => choose (pl w)
  have hs (w) : (∀ i, ∃ j, s j a = s i a ∧ s j b = side w (s i a)) ∧ side w (s w a) = s w b ∧
      ∀ i, flex s i → s i a ≠ s w a → side w (s i a) = o ∨
        (¬ Uses s i o ∧ Full s o (side w (s i a))) := choose_spec (pl w)
  -- What the moved label emits at a side the column leaves free.
  have es (w : Fin n) : ∃ x, available s (s w a) (s w b) x ∧
      (¬ Public s (s w b) (s w c) → x = s w c) ∧
      (PrivAt s (s w b) w → ¬ Public s (s w b) x) := by
    by_cases p : Public s (s w b) (s w c)
    · by_cases q : PrivAt s (s w b) w
      · obtain ⟨j,ja,jb,jp⟩ := q
        exact ⟨s j c,⟨j,ja,jb,rfl⟩,fun x => absurd p x,fun _ => jp⟩
      · exact ⟨s w c,⟨w,rfl,rfl,rfl⟩,fun _ => rfl,fun x => absurd x q⟩
    · exact ⟨s w c,⟨w,rfl,rfl,rfl⟩,fun _ => rfl,fun _ => p⟩
  let st := fun w => choose (es w)
  have hst (w) : available s (s w a) (s w b) (st w) ∧
      (¬ Public s (s w b) (s w c) → st w = s w c) ∧
      (PrivAt s (s w b) w → ¬ Public s (s w b) (st w)) := choose_spec (es w)
  let fill := fun (y : X b) (x : X c) =>
    if h : Public s y x then s (choose h) a else s e a
  have hfill (y x) (h : Public s y x) : ∃ f, fill y x = s f a ∧ forced s f y ∧ s f c = x := by
    simp only [fill,dif_pos h]
    exact ⟨_,rfl,choose_spec h⟩
  have fillSide (w y x) (h : Public s y x) : side w (fill y x) = y ∧ available s (fill y x) y x := by
    obtain ⟨f,ef,hf,hc⟩ := hfill y x h
    obtain ⟨j,ja,jb⟩ := (hs w).1 f
    rw [ef]
    exact ⟨jb.symm.trans (hf j ja),f,rfl,hf f rfl,hc⟩
  -- A public column fixes the value of its event, and a public value at every full side.
  have ev (i : Fin n) (y : X b) : ∃ r : Option (X c), (∀ x, r = some x → Public s y x ∧
        (Uses s i y → available s (s i a) y x)) ∧
      (Full s o y → ∃ x, r = some x) ∧
      (y = s i b → Public s y (s i c) → r = some (s i c)) ∧
      (y = s i b → ¬ Public s y (s i c) → r = none) := by
    by_cases h : y = s i b
    · by_cases p : Public s y (s i c)
      · refine ⟨some (s i c),fun x hx => ?_,fun _ => ⟨_,rfl⟩,fun _ _ => rfl,fun _ q => absurd p q⟩
        cases hx
        exact ⟨p,fun _ => ⟨i,rfl,h.symm,rfl⟩⟩
      · exact ⟨none,fun x hx => (by cases hx),fun f => absurd (f.2.2 i h.symm) p,
          fun _ q => absurd q p,fun _ _ => rfl⟩
    · by_cases f : Full s o y
      · have : ∃ j, s j b = y ∧ (Uses s i y → s j a = s i a) := by
          by_cases u : Uses s i y
          · obtain ⟨j,ja,jb⟩ := u
            exact ⟨j,jb,fun _ => ja⟩
          · obtain ⟨j,jb⟩ := f.2.1
            exact ⟨j,jb,fun x => absurd x u⟩
        obtain ⟨j,jb,ja⟩ := this
        refine ⟨some (s j c),fun x hx => ?_,fun _ => ⟨_,rfl⟩,fun x => absurd x h,
          fun x => absurd x h⟩
        cases hx
        exact ⟨f.2.2 j jb,fun u => ⟨j,ja u,jb,rfl⟩⟩
      · exact ⟨none,fun x hx => (by cases hx),fun x => absurd x f,fun x => absurd x h,
          fun x => absurd x h⟩
  let vp := fun i y => choose (ev i y)
  have hvp (i y) := choose_spec (ev i y)
  let V := fun (col : StandCol s o J) => match col with
    | .pub i _ _ => vp i
    | .priv j => vec j
  have Vpub (col y x) (ne : y ≠ o) (h : V col y = some x) : Public s y x := by
    cases col with
    | pub i t ht => exact ((hvp i y).1 x h).1
    | priv j => exact H.pub j y x ne h
  have Vfull (col y) (h : Full s o y) : ∃ x, V col y = some x := by
    cases col with
    | pub i t ht => exact (hvp i y).2.1 h
    | priv j => exact H.full j y h
  let Rej := fun (u : Fin n) (col : StandCol s o J) (p : X b × X c) =>
    p.1 ≠ o ∧ Uses s u p.1 ∧ V col p.1 = some p.2 ∧ ¬ available s (s u a) p.1 p.2
  let same := fun (u : Fin n) (y : X b) (x : X c) =>
    if y = s u b ∧ x = s u c then s u a else fill y x
  let flexCell := fun (u : Fin n) (col : StandCol s o J) =>
    match col with
    | .pub _ t _ => if Uses s u o ∧ ¬ available s (s u a) o t then fill o t else s u a
    | .priv j => if Uses s u o then s (hold u j) a else s u a
  let forcedCell := fun (u : Fin n) (col : StandCol s o J) =>
    match col with
    | .pub _ t _ => same u o t
    | .priv j => if h : ∃ p : X b × X c, p.1 ≠ o ∧ vec j p.1 = some p.2 then
        same u (choose h).1 (choose h).2 else s (hold u j) a
  let cell := fun (u : Fin n) (col : StandCol s o J) =>
    if flex s u then
      if h : ∃ p, Rej u col p then fill (choose h).1 (choose h).2 else flexCell u col
    else
      if h : ∃ x, s u b ≠ o ∧ V col (s u b) = some x then same u (s u b) (choose h)
      else forcedCell u col
  let out := fun (w : Fin n) (y : X b) (col : StandCol s o J) =>
    if y = o then (match col with
      | .pub _ t _ => t
      | .priv j => em w j) else (V col y).getD (st w)
  have outAt (w y col x) (ne : y ≠ o) (h : V col y = some x) : out w y col = x := by
    simp only [out,if_neg ne,h,Option.getD_some]
  have outFree (w y col) (ne : y ≠ o) (h : V col y = none) : out w y col = st w := by
    simp only [out,if_neg ne,h,Option.getD_none]
  -- A flexible label away from o is the requested one, or sits at a full side.
  have away (w i : Fin n) (fi : flex s i) (ne : side w (s i a) ≠ o) :
      s i a = s w a ∨ (¬ Uses s i o ∧ Full s o (side w (s i a))) := by
    by_cases x : s i a = s w a
    · exact Or.inl x
    · exact Or.inr (((hs w).2.2 i fi x).resolve_left ne)
  -- Output for a flexible label away from o in a column that it admits.
  have moved (w i : Fin n) (col) (fi : flex s i) (ad : Admits s o (V col) i)
      (ne : side w (s i a) ≠ o) :
      available s (s i a) (side w (s i a)) (out w (side w (s i a)) col) := by
    cases hv : V col (side w (s i a)) with
    | some x => rw [outAt w _ col x ne hv]; exact ad _ x ne ((hs w).1 i) hv
    | none =>
      rw [outFree w _ col ne hv]
      rcases away w i fi ne with h | ⟨_,h⟩
      · rw [h,(hs w).2.1]; exact (hst w).1
      · obtain ⟨x,hx⟩ := Vfull col _ h
        rw [hv] at hx; cases hx
  -- A stand-in in a private column.
  let Held := fun (w u : Fin n) (l : X a) (y : X b) (x : X c) => ∃ j, Shows s o (vec j) u ∧
    l = s (hold u j) a ∧ ((y = o ∧ x = em w j) ∨
      (y ≠ o ∧ l = s w a ∧ (Public s y x → vec j y = some x)))
  have held (w u j) (sh : Shows s o (vec j) u) :
      let l := s (hold u j) a; let y := side w l; let x := out w y (.priv j)
      available s l y x ∧ Held w u l y x := by
    intro l y x
    by_cases eo : y = o
    · have hx : x = em w j := by simp only [x,out,if_pos eo]
      refine ⟨?_,j,sh,rfl,Or.inl ⟨eo,hx⟩⟩
      rw [hx,eo]; exact (H.home w j u sh).1
    · have fh := H.flexible j u sh
      have useo : Uses s (hold u j) o := by
        obtain ⟨r,ra,rb,_⟩ := (H.home w j u sh).1
        exact ⟨r,ra,rb⟩
      have lw : l = s w a := (away w _ fh eo).resolve_right fun h => h.1 useo
      refine ⟨moved w _ (.priv j) fh (H.admits j u sh) eo,j,sh,rfl,Or.inr ⟨eo,lw,?_⟩⟩
      intro p
      cases hv : vec j y with
      | some z => rw [show x = z from outAt w y (.priv j) z eo hv]
      | none =>
        have hx : x = st w := outFree w y (.priv j) eo hv
        have yw : y = s w b := by simp only [y,lw]; exact (hs w).2.1
        obtain ⟨r,ra,rb,rp⟩ := H.star j u y sh eo hv (p.imp fun _ q => q.1) ((hs w).1 _)
        refine absurd ?_ ((hst w).2.2 ⟨r,ra.trans lw,rb.trans yw,by rw [← yw]; exact rp⟩)
        rw [← hx,← yw]; exact p
  let Entry := fun (w u : Fin n) (l : X a) (y : X b) (x : X c) => available s l y x ∧
    ((l = s u a ∧ (y = o → Public s o x)) ∨ (Uses s u o ∧ Held w u l y x) ∨
      (l = fill y x ∧ Public s y x ∧ Uses s u y ∧ ¬ available s (s u a) y x))
  have rowFlex (w u) (fu : flex s u) (col) :
      Entry w u (cell u col) (side w (cell u col)) (out w (side w (cell u col)) col) := by
    by_cases r : ∃ p, Rej u col p
    · have ce : cell u col = fill (choose r).1 (choose r).2 := by
        simp only [cell,if_pos fu,dif_pos r]
      obtain ⟨h1,h2,h3,h4⟩ := choose_spec r
      have pub := Vpub col _ _ h1 h3
      have hf := fillSide w _ _ pub
      rw [ce,hf.1,outAt w _ col _ h1 h3]
      exact ⟨hf.2,Or.inr (Or.inr ⟨rfl,pub,h2,h4⟩)⟩
    have ad : Admits s o (V col) u := fun y x ne uy hv =>
      Classical.byContradiction fun na => r ⟨(y,x),ne,uy,hv,na⟩
    have ce : cell u col = flexCell u col := by simp only [cell,if_pos fu,dif_neg r]
    rw [ce]
    have self (hc : flexCell u col = s u a)
        (ho : side w (s u a) = o → available s (s u a) o (out w o col) ∧
          Public s o (out w o col)) :
        Entry w u (flexCell u col) (side w (flexCell u col))
          (out w (side w (flexCell u col)) col) := by
      rw [hc]
      by_cases eo : side w (s u a) = o
      · rw [eo]; exact ⟨(ho eo).1,Or.inl ⟨rfl,fun _ => (ho eo).2⟩⟩
      · exact ⟨moved w u col fu ad eo,Or.inl ⟨rfl,fun x => absurd x eo⟩⟩
    have usesO (eo : side w (s u a) = o) : Uses s u o := by
      obtain ⟨j,ja,jb⟩ := (hs w).1 u
      exact ⟨j,ja,jb.trans eo⟩
    cases col with
    | pub i t ht =>
      by_cases q : Uses s u o ∧ ¬ available s (s u a) o t
      · have hc : flexCell u (.pub i t ht) = fill o t := by simp only [flexCell,if_pos q]
        have hf := fillSide w _ _ ht
        rw [hc,hf.1]
        have ho : out w o (.pub i t ht) = t := by simp only [out,if_pos]
        rw [ho]
        exact ⟨hf.2,Or.inr (Or.inr ⟨rfl,ht,q.1,q.2⟩)⟩
      · apply self (by simp only [flexCell,if_neg q])
        intro eo
        have ho : out w o (.pub i t ht) = t := by simp only [out,if_pos]
        rw [ho]
        exact ⟨Classical.byContradiction fun na => q ⟨usesO eo,na⟩,ht⟩
    | priv j =>
      by_cases q : Uses s u o
      · have hc : flexCell u (.priv j) = s (hold u j) a := by simp only [flexCell,if_pos q]
        rw [hc]
        have h := held w u j (Or.inl ⟨fu,q,ad⟩)
        exact ⟨h.1,Or.inr (Or.inl ⟨q,h.2⟩)⟩
      · exact self (by simp only [flexCell,if_neg q]) fun eo => absurd (usesO eo) q
  have hsame (w u) (fu : forced s u (s u b)) (y x) (pub : Public s y x) :
      side w (same u y x) = y ∧ available s (same u y x) y x := by
    simp only [same]
    split
    · next h =>
      obtain ⟨j,ja,jb⟩ := (hs w).1 u
      rw [h.1,h.2]; exact ⟨jb.symm.trans (fu j ja),u,rfl,rfl,rfl⟩
    · exact fillSide w _ _ pub
  let EntryF := fun (w u : Fin n) (l : X a) (y : X b) (x : X c) => available s l y x ∧
    ((Public s y x ∧ l = same u y x) ∨ (¬ Public s y x ∧ Held w u l y x))
  have rowForced (w u) (nf : ¬ flex s u) (col) :
      EntryF w u (cell u col) (side w (cell u col)) (out w (side w (cell u col)) col) := by
    have fu : forced s u (s u b) := Classical.not_not.mp nf
    have put (y x) (hc : cell u col = same u y x) (p : Public s y x) (ho : out w y col = x) :
        EntryF w u (cell u col) (side w (cell u col)) (out w (side w (cell u col)) col) := by
      have hx := hsame w u fu y x p
      rw [hc,hx.1,ho]
      exact ⟨hx.2,Or.inl ⟨p,rfl⟩⟩
    by_cases r : ∃ x, s u b ≠ o ∧ V col (s u b) = some x
    · obtain ⟨h1,h2⟩ := choose_spec r
      exact put _ _ (by simp only [cell,if_neg nf,dif_pos r]) (Vpub col _ _ h1 h2)
        (outAt w _ col _ h1 h2)
    have ce : cell u col = forcedCell u col := by simp only [cell,if_neg nf,dif_neg r]
    cases col with
    | pub i t ht => exact put o t ce ht (by simp only [out,if_pos])
    | priv j =>
      by_cases q : ∃ p : X b × X c, p.1 ≠ o ∧ vec j p.1 = some p.2
      · obtain ⟨h1,h2⟩ := choose_spec q
        exact put _ _ (by rw [ce]; simp only [forcedCell,dif_pos q]) (H.pub j _ _ h1 h2)
          (outAt w _ (.priv j) _ h1 h2)
      · have bare : ∀ y, y ≠ o → vec j y = none := by
          intro y ne
          cases hv : vec j y with
          | none => rfl
          | some x => exact absurd ⟨(y,x),ne,hv⟩ q
        have sh : Shows s o (vec j) u := Or.inr ⟨nf,bare⟩
        have hc : cell u (.priv j) = s (hold u j) a := by
          rw [ce]; simp only [forcedCell,dif_neg q]
        have h := held w u j sh
        rw [hc]
        refine ⟨h.1,Or.inr ⟨fun p => ?_,h.2⟩⟩
        by_cases eo : side w (s (hold u j) a) = o
        · have ho : out w o (.priv j) = em w j := by simp only [out,if_pos]
          rw [eo,ho] at p
          exact (H.home w j u sh).2 p
        · have fh := H.flexible j u sh
          have useo : Uses s (hold u j) o := by
            obtain ⟨r,ra,rb,_⟩ := (H.home w j u sh).1
            exact ⟨r,ra,rb⟩
          have lw := (away w _ fh eo).resolve_right fun h => h.1 useo
          have hx : out w (side w (s (hold u j) a)) (.priv j) = st w :=
            outFree w _ (.priv j) eo (bare _ eo)
          obtain ⟨r,ra,rb,rp⟩ :=
            H.star j u _ sh eo (bare _ eo) (p.imp fun _ q => q.1) ((hs w).1 _)
          rw [hx] at p
          rw [lw,(hs w).2.1] at p rb rp
          exact absurd p ((hst w).2.2 ⟨r,ra.trans lw,rb,rp⟩)
  have heldOne (w u l l' y x) (h : Held w u l y x) (h' : Held w u l' y x) : l = l' := by
    obtain ⟨j,sh,hl,k⟩ := h
    obtain ⟨j',sh',hl',k'⟩ := h'
    rcases k with ⟨eo,k⟩ | ⟨ne,k,_⟩ <;> rcases k' with ⟨eo',k'⟩ | ⟨ne',k',_⟩
    · rw [hl,hl']; exact H.one w u j j' sh sh' (k.symm.trans k')
    · exact absurd eo ne'
    · exact absurd eo' ne
    · exact k.trans k'.symm
  apply table_realizes s e cell side out
  · intro w u col
    by_cases fu : flex s u
    · exact (rowFlex w u fu col).1
    · exact (rowForced w u fu col).1
  · intro w u col col' eb ec
    by_cases fu : flex s u
    · have h1 := rowFlex w u fu col
      have h2 := rowFlex w u fu col'
      rw [← ec,← eb] at h2
      have selfHeld (l l' y x) (hy : side w l = y) (hl : l = s u a) (hp : y = o → Public s o x)
          (uo : Uses s u o) (h : Held w u l' y x) : l = l' := by
        obtain ⟨j,sh,hl',⟨eo,k⟩ | ⟨ne,k,_⟩⟩ := h
        · have p := hp eo
          rw [k] at p
          exact absurd p (H.home w j u sh).2
        · rw [k,hl]
          rw [hl] at hy
          exact (away w u fu (by rw [hy]; exact ne)).resolve_right fun h => h.1 uo
      have heldFill (l y x) (h : Held w u l y x) (p : Public s y x) (uy : Uses s u y)
          (na : ¬ available s (s u a) y x) : False := by
        obtain ⟨j,sh,_,⟨eo,k⟩ | ⟨ne,_,k⟩⟩ := h
        · rw [eo,k] at p; exact (H.home w j u sh).2 p
        · rcases sh with ⟨_,_,ad⟩ | ⟨nf,_⟩
          · exact na (ad y x ne uy (k p))
          · exact nf fu
      have key (l l' y x) (h : Entry w u l y x) (h' : Entry w u l' y x)
          (hy : side w l = y) (hy' : side w l' = y) : l = l' := by
        obtain ⟨av,⟨h,hp⟩ | ⟨uo,h⟩ | ⟨h,p,uy,na⟩⟩ := h <;>
          obtain ⟨av',⟨h',hp'⟩ | ⟨uo',h'⟩ | ⟨h',p',uy',na'⟩⟩ := h'
        · exact h.trans h'.symm
        · exact selfHeld _ _ _ _ hy h hp uo' h'
        · rw [h] at av; exact absurd av na'
        · exact (selfHeld _ _ _ _ hy' h' hp' uo h).symm
        · exact heldOne w u _ _ _ _ h h'
        · exact (heldFill _ _ _ h p' uy' na').elim
        · rw [h'] at av'; exact absurd av' na
        · exact (heldFill _ _ _ h' p uy na).elim
        · exact h.trans h'.symm
      exact key _ _ _ _ h1 h2 rfl eb.symm
    · have h1 := (rowForced w u fu col).2
      have h2 := (rowForced w u fu col').2
      rw [← ec,← eb] at h2
      rcases h1 with ⟨p,h⟩ | ⟨p,h⟩ <;> rcases h2 with ⟨p',h'⟩ | ⟨p',h'⟩
      · exact h.trans h'.symm
      · exact absurd p p'
      · exact absurd p' p
      · exact heldOne w u _ _ _ _ h h'
  · intro k
    by_cases fk : flex s k
    · -- In a public column of k with an accepted value at o, row k shows k.
      have pubHit (t) (ht : Public s o t) (av : Uses s k o → available s (s k a) o t)
          (h : s k b = o → t = s k c) :
          ∃ w u col, cell u col = s k a ∧ side w (s k a) = s k b ∧ out w (s k b) col = s k c := by
        have no : ¬ ∃ p, Rej k (.pub k t ht) p := fun ⟨p,_,h2,h3,h4⟩ =>
          h4 (((hvp k p.1).1 p.2 h3).2 h2)
        have q : ¬ (Uses s k o ∧ ¬ available s (s k a) o t) := fun x => x.2 (av x.1)
        refine ⟨k,k,.pub k t ht,by simp only [cell,if_pos fk,dif_neg no,flexCell,if_neg q],
          (hs k).2.1,?_⟩
        by_cases eo : s k b = o
        · rw [← h eo]; simp only [out,if_pos eo]
        · by_cases p : Public s (s k b) (s k c)
          · exact outAt k _ (.pub k t ht) _ eo ((hvp k _).2.2.1 rfl p)
          · rw [outFree k _ (.pub k t ht) eo ((hvp k _).2.2.2 rfl p)]
            exact (hst k).2.1 p
      have privHit (j) (sh : Shows s o (vec j) k) (hl : s (hold k j) a = s k a) :
          cell k (.priv j) = s k a := by
        obtain ⟨_,uo,ad⟩ := sh.resolve_right fun x => x.1 fk
        have no : ¬ ∃ p, Rej k (.priv j) p := fun ⟨p,h1,h2,h3,h4⟩ => h4 (ad _ _ h1 h2 h3)
        simp only [cell,if_pos fk,dif_neg no,flexCell,if_pos uo]
        exact hl
      by_cases eo : s k b = o
      · by_cases p : Public s o (s k c)
        · exact pubHit _ p (fun _ => ⟨k,rfl,eo,rfl⟩) fun _ => rfl
        · obtain ⟨j,sh,hl,he⟩ := H.homeHit k fk eo p
          exact ⟨k,k,.priv j,privHit j sh hl,(hs k).2.1,by simp only [out,if_pos eo]; exact he⟩
      · by_cases uo : Uses s k o
        · by_cases q : ∃ x, available s (s k a) o x ∧ Public s o x
          · obtain ⟨x,av,p⟩ := q
            exact pubHit x p (fun _ => av) fun h => absurd h eo
          · obtain ⟨j,sh,hl,hv⟩ := H.awayHit k fk eo uo fun x av p => q ⟨x,av,p⟩
            refine ⟨k,k,.priv j,privHit j sh hl,(hs k).2.1,?_⟩
            rcases hv with hv | ⟨hv,np⟩
            · exact outAt k _ (.priv j) _ eo hv
            · rw [outFree k _ (.priv j) eo hv]; exact (hst k).2.1 np
        · exact pubHit t0 ht0 (fun h => absurd h uo) fun h => absurd h eo
    · have fu : forced s k (s k b) := Classical.not_not.mp fk
      have pub : Public s (s k b) (s k c) := ⟨k,fu,rfl⟩
      by_cases eo : s k b = o
      · have ht : Public s o (s k c) := by rw [← eo]; exact pub
        have no : ¬ ∃ x, s k b ≠ o ∧ V (.pub k (s k c) ht) (s k b) = some x :=
          fun ⟨_,h,_⟩ => h eo
        refine ⟨k,k,.pub k (s k c) ht,?_,(hs k).2.1,by simp only [out,if_pos eo]⟩
        simp only [cell,if_neg fk,dif_neg no,forcedCell,same]
        exact if_pos ⟨eo.symm,trivial⟩
      · have hv : V (.pub k t0 ht0) (s k b) = some (s k c) := (hvp k _).2.2.1 rfl pub
        have r : ∃ x, s k b ≠ o ∧ V (.pub k t0 ht0) (s k b) = some x := ⟨_,eo,hv⟩
        have hr : choose r = s k c := Option.some.inj ((choose_spec r).2.symm.trans hv)
        refine ⟨k,k,.pub k t0 ht0,?_,(hs k).2.1,outAt k _ (.pub k t0 ht0) _ eo hv⟩
        simp only [cell,if_neg fk,dif_pos r,same]
        exact if_pos ⟨trivial,hr⟩

/-- Theorem G in a stronger form. Every flexible label uses the forced side `o` or a side with
only public values, and for each private request at `o` the labels with private values there can
emit pairwise different ones. This drops two hypotheses of `hub`. -/
theorem hub_apart (e : Fin n) (o : X b) (fo : ∃ f, forced s f o)
    (default : ∀ i, flex s i → Uses s i o ∨ ∃ y, Full s o y ∧ Uses s i y)
    (apart : ∀ w, flex s w → s w b = o → ¬ Public s o (s w c) →
      ∃ val, Apart s o val ∧ val (s w a) = s w c) : Realizes G32 s := by
  -- Private values for every plan.
  have ea (w : Fin n) : ∃ val, Apart s o val ∧
      (flex s w → s w b = o → ¬ Public s o (s w c) → val (s w a) = s w c) := by
    by_cases h : flex s w ∧ s w b = o ∧ ¬ Public s o (s w c)
    · obtain ⟨val,h1,h2⟩ := apart w h.1 h.2.1 h.2.2
      exact ⟨val,h1,fun _ _ _ => h2⟩
    by_cases g : ∃ i, flex s i ∧ PrivAt s o i
    · obtain ⟨i,fi,j,ja,jb,jp⟩ := g
      have fj : flex s j := fun hj => fi (fun k hk =>
        (hj k (hk.trans ja.symm)).trans (hj i ja.symm).symm)
      obtain ⟨val,h1,_⟩ := apart j fj jb jp
      exact ⟨val,h1,fun x y z => absurd ⟨x,y,z⟩ h⟩
    · exact ⟨fun _ => s w c,⟨fun i fi p => absurd ⟨i,fi,p⟩ g,
        fun i _ fi _ p => absurd ⟨i,fi,p⟩ g⟩,fun _ _ _ => rfl⟩
  let J := {i : Fin n // flex s i ∧ PrivAt s o i}
  -- The column of an event fixes its public value, and one at each other side where it can.
  have ev (i : Fin n) (y : X b) : ∃ r : Option (X c), (∀ x, r = some x → Public s y x ∧
        (Uses s i y → available s (s i a) y x)) ∧
      (Full s o y → ∃ x, r = some x) ∧ (r = none → Uses s i y → PrivAt s y i) ∧
      (y = s i b → r = some (s i c) ∨ (r = none ∧ ¬ Public s y (s i c))) := by
    by_cases h : y = s i b
    · by_cases p : Public s y (s i c)
      · refine ⟨some (s i c),fun x hx => ?_,fun _ => ⟨_,rfl⟩,fun x => (by cases x),fun _ => Or.inl rfl⟩
        cases hx
        exact ⟨p,fun _ => ⟨i,rfl,h.symm,rfl⟩⟩
      · exact ⟨none,fun x hx => (by cases hx),fun f => absurd (f.2.2 i h.symm) p,
          fun _ _ => ⟨i,rfl,h.symm,p⟩,fun _ => Or.inr ⟨rfl,p⟩⟩
    by_cases u : Uses s i y
    · by_cases q : ∃ x, Public s y x ∧ available s (s i a) y x
      · obtain ⟨x,h1,h2⟩ := q
        refine ⟨some x,fun z hz => ?_,fun _ => ⟨_,rfl⟩,fun x => (by cases x),fun x => absurd x h⟩
        cases hz
        exact ⟨h1,fun _ => h2⟩
      · obtain ⟨j,ja,jb⟩ := u
        have np : ¬ Public s y (s j c) := fun p => q ⟨_,p,j,ja,jb,rfl⟩
        exact ⟨none,fun x hx => (by cases hx),fun f => absurd (f.2.2 j jb) np,
          fun _ _ => ⟨j,ja,jb,np⟩,fun x => absurd x h⟩
    · by_cases f : Full s o y
      · obtain ⟨j,jb⟩ := f.2.1
        refine ⟨some (s j c),fun z hz => ?_,fun _ => ⟨_,rfl⟩,fun x => (by cases x),fun x => absurd x h⟩
        cases hz
        exact ⟨f.2.2 j jb,fun x => absurd x u⟩
      · exact ⟨none,fun x hx => (by cases hx),fun x => absurd x f,fun _ x => absurd x u,
          fun x => absurd x h⟩
  let vec := fun (j : J) (y : X b) => choose (ev j.1 y)
  have hvec (j : J) (y) := choose_spec (ev j.1 y)
  let em := fun (w : Fin n) (j : J) => choose (ea w) (s j.1 a)
  have hem (w) := choose_spec (ea w)
  have ad (j : J) : Admits s o (vec j) j.1 := fun y x _ u h => ((hvec j y).1 x h).2 u
  have usesO (i) (h : PrivAt s o i) : Uses s i o := h.imp fun _ x => ⟨x.1,x.2.1⟩
  have H : StandIns s o J vec em (fun _ j => j.1) :=
    { pub := fun j y x _ h => ((hvec j y).1 x h).1
      full := fun j y h => (hvec j y).2.1 h
      flexible := fun j _ _ => j.2.1
      home := fun w j _ _ => (hem w).1.1 j.1 j.2.1 j.2.2
      admits := fun j _ _ => ad j
      star := fun j _ y _ _ h _ u => (hvec j y).2.2.1 h u
      one := fun w _ j j' _ _ h => (hem w).1.2 j.1 j'.1 j.2.1 j'.2.1 j.2.2 j'.2.2 h
      homeHit := fun w fw eo np => by
        have pw : PrivAt s o w := ⟨w,rfl,eo,np⟩
        exact ⟨⟨w,fw,pw⟩,Or.inl ⟨fw,usesO w pw,ad ⟨w,fw,pw⟩⟩,rfl,(hem w).2 fw eo np⟩
      awayHit := fun w fw _ uo no => by
        obtain ⟨j,ja,jb⟩ := uo
        have pw : PrivAt s o w := ⟨j,ja,jb,no _ ⟨j,ja,jb,rfl⟩⟩
        exact ⟨⟨w,fw,pw⟩,Or.inl ⟨fw,usesO w pw,ad ⟨w,fw,pw⟩⟩,rfl,
          (hvec ⟨w,fw,pw⟩ _).2.2.2 rfl⟩ }
  exact stand_ins s e o fo default H

/-- Theorem G as in the note: each private value at `o` has one flexible holder. -/
theorem theorem_g (e : Fin n) (o : X b) (fo : ∃ f, forced s f o)
    (default : ∀ i, flex s i → Uses s i o ∨ ∃ y, Full s o y ∧ Uses s i y)
    (holder : ∀ i j, flex s i → flex s j → s i b = o → s j b = o → s i c = s j c →
      ¬ Public s o (s i c) → s i a = s j a) : Realizes G32 s := by
  apply hub_apart s e o fo default
  intro w fw wo np
  have each (v : X a) : ∃ x, (v = s w a → x = s w c) ∧
      ∀ i, s i a = v → PrivAt s o i → available s v o x ∧ ¬ Public s o x := by
    by_cases ew : v = s w a
    · exact ⟨s w c,fun _ => rfl,fun _ _ _ => ⟨⟨w,ew.symm,wo,rfl⟩,np⟩⟩
    by_cases h : ∃ i, s i a = v ∧ PrivAt s o i
    · obtain ⟨i,rfl,j,ja,jb,jp⟩ := h
      exact ⟨s j c,fun x => absurd x ew,fun _ _ _ => ⟨⟨j,ja,jb,rfl⟩,jp⟩⟩
    · exact ⟨s w c,fun _ => rfl,fun i hi pi => absurd ⟨i,hi,pi⟩ h⟩
  have hq (v) := choose_spec (each v)
  refine ⟨fun v => choose (each v),⟨fun i _ pi => (hq _).2 i rfl pi,?_⟩,(hq _).1 rfl⟩
  intro i j fi fj pi pj eq
  obtain ⟨⟨k,ka,kb,kc⟩,kp⟩ := (hq (s i a)).2 i rfl pi
  obtain ⟨⟨l,la,lb,lc⟩,_⟩ := (hq (s j a)).2 j rfl pj
  have flexOf (i k : Fin n) (fi : flex s i) (h : s k a = s i a) : flex s k := fun hk =>
    fi fun r hr => (hk r (hr.trans h.symm)).trans (hk i h.symm).symm
  exact ka.symm.trans ((holder k l (flexOf i k fi ka) (flexOf j l fj la) kb lb
    (kc.trans (eq.trans lc.symm)) (by rw [kc]; exact kp)).trans la)

/-- Theorem S: two B values, home side `o`, other side `p`. For each private value `x` at `o`
of a flexible label, `Q x` is a set of public values at `p`. The assumption of the note that no
label is private on both sides is not needed. -/
theorem theorem_s (e : Fin n) (o p : X b) (two : ∀ i, s i b = o ∨ s i b = p) (op : o ≠ p)
    (fo : ∃ f, forced s f o) (Q : X c → X c → Prop)
    (qpub : ∀ i, flex s i → s i b = o → ¬ Public s o (s i c) →
      ∀ q, Q (s i c) q → Public s p q)
    (meets : ∀ i, flex s i → s i b = o → ¬ Public s o (s i c) →
      ∃ q, Q (s i c) q ∧ available s (s i a) p q)
    (covers : ∀ i, flex s i → s i b = p → (∀ x, available s (s i a) o x → ¬ Public s o x) →
      ∃ x, available s (s i a) o x ∧ Q x (s i c))
    (stand : ∀ i, flex s i → s i b = o → ¬ Public s o (s i c) →
      ∀ u, flex s u → ¬ available s (s u a) o (s i c) →
      (∃ q, Q (s i c) q ∧ available s (s u a) p q) →
      ∃ g, flex s g ∧ available s (s g a) o (s i c) ∧
        ∀ q, Q (s i c) q → available s (s u a) p q → available s (s g a) p q) :
    Realizes G32 s := by
  have usesO (i) (fi : flex s i) : Uses s i o := by
    apply Classical.byContradiction
    intro no
    have all : ∀ j, s j a = s i a → s j b = p := fun j hj =>
      (two j).resolve_left fun x => no ⟨j,hj,x⟩
    exact fi fun j hj => (all j hj).trans (all i rfl).symm
  have usesP (i) (fi : flex s i) : Uses s i p := by
    apply Classical.byContradiction
    intro no
    have all : ∀ j, s j a = s i a → s j b = o := fun j hj =>
      (two j).resolve_right fun x => no ⟨j,hj,x⟩
    exact fi fun j hj => (all j hj).trans (all i rfl).symm
  have flexOf (i k : Fin n) (fi : flex s i) (h : s k a = s i a) : flex s k := fun hk =>
    fi fun r hr => (hk r (hr.trans h.symm)).trans (hk i h.symm).symm
  -- A column per private event at o and value q in its set.
  let J := {r : Fin n × {q : X c // ∃ i, s i c = q} //
    flex s r.1 ∧ s r.1 b = o ∧ ¬ Public s o (s r.1 c) ∧ Q (s r.1 c) r.2.1}
  -- The stand-in depends on the row and the private value only.
  let Good := fun (u : Fin n) (x : X c) (g : Fin n) => flex s g ∧ available s (s g a) o x ∧
    ∀ q, Q x q → available s (s u a) p q → available s (s g a) p q
  let pick := fun (u : Fin n) (x : X c) =>
    if available s (s u a) o x then u else if h : ∃ g, Good u x g then choose h else u
  let vec := fun (j : J) (y : X b) => if y = p then some j.1.2.1 else none
  have atp (j : J) : vec j p = some j.1.2.1 := if_pos rfl
  have only (j : J) (y x) (h : vec j y = some x) : y = p ∧ x = j.1.2.1 := by
    simp only [vec] at h
    split at h
    · next e => exact ⟨e,(Option.some.inj h).symm⟩
    · cases h
  have good (j : J) (u) (h : Shows s o (vec j) u) :
      Good u (s j.1.1 c) (pick u (s j.1.1 c)) ∧ available s (s u a) p j.1.2.1 := by
    rcases h with ⟨fu,_,ad⟩ | ⟨_,h⟩
    · have av := ad p _ op.symm (usesP u fu) (atp j)
      refine ⟨?_,av⟩
      simp only [pick]
      split
      · next h => exact ⟨fu,h,fun _ _ x => x⟩
      · next h =>
        have ex : ∃ g, Good u (s j.1.1 c) g :=
          stand j.1.1 j.2.1 j.2.2.1 j.2.2.2.1 u fu h ⟨j.1.2.1,j.2.2.2.2,av⟩
        rw [dif_pos ex]; exact choose_spec ex
    · have := h p op.symm
      rw [atp] at this; cases this
  have shows (j : J) (u) (fu : flex s u) (av : available s (s u a) p j.1.2.1) :
      Shows s o (vec j) u := by
    refine Or.inl ⟨fu,usesO u fu,fun y x _ _ h => ?_⟩
    obtain ⟨h1,h2⟩ := only j y x h
    rw [h1,h2]; exact av
  have own (u x) (h : available s (s u a) o x) : pick u x = u := if_pos h
  have H : StandIns s o J vec (fun _ j => s j.1.1 c) (fun u j => pick u (s j.1.1 c)) :=
    { pub := fun j y x _ h => by
        obtain ⟨h1,h2⟩ := only j y x h
        rw [h1,h2]; exact qpub j.1.1 j.2.1 j.2.2.1 j.2.2.2.1 _ j.2.2.2.2
      full := fun j y h => by
        obtain ⟨i,hi⟩ := h.2.1
        have : y = p := hi ▸ (two i).resolve_left (by rw [hi]; exact h.1)
        exact ⟨j.1.2.1,by rw [this]; exact atp j⟩
      flexible := fun j u h => (good j u h).1.1
      home := fun _ j u h => ⟨(good j u h).1.2.1,j.2.2.2.1⟩
      admits := fun j u h y x _ _ hv => by
        obtain ⟨h1,h2⟩ := only j y x hv
        rw [h1,h2]; exact (good j u h).1.2.2 _ j.2.2.2.2 (good j u h).2
      star := fun j u y _ ne h _ uy => by
        obtain ⟨i,_,hi⟩ := uy
        have : y = p := hi ▸ (two i).resolve_left (by rw [hi]; exact ne)
        rw [this,atp] at h; cases h
      one := fun _ u j j' _ _ h => congrArg (fun x => s (pick u x) a) h
      homeHit := fun w fw eo np => by
        obtain ⟨q,h1,h2⟩ := meets w fw eo np
        have av : available s (s w a) o (s w c) := ⟨w,rfl,eo,rfl⟩
        have hq : ∃ i, s i c = q := h2.imp fun _ x => x.2.2
        exact ⟨⟨(w,⟨q,hq⟩),fw,eo,np,h1⟩,shows _ w fw h2,
          congrArg (fun i => s i a) (own w _ av),rfl⟩
      awayHit := fun w fw ne _ no => by
        have ep := (two w).resolve_left ne
        obtain ⟨x,⟨i,ia,ib,ic⟩,hq⟩ := covers w fw ep no
        have np : ¬ Public s o (s i c) := by rw [ic]; exact no x ⟨i,ia,ib,ic⟩
        have av : available s (s w a) o (s i c) := ⟨i,ia,ib,rfl⟩
        exact ⟨⟨(i,⟨s w c,w,rfl⟩),flexOf w i fw ia,ib,np,by rw [ic]; exact hq⟩,
          shows _ w fw ⟨w,rfl,ep,rfl⟩,congrArg (fun i => s i a) (own w _ av),
          Or.inl (by rw [ep]; exact atp _)⟩ }
  exact stand_ins s e o fo (fun i fi => Or.inl (usesO i fi)) H

/-- `hub` follows: its hypotheses on public values are not needed. -/
theorem hub_of_apart (e : Fin n) (o : X b) (fo : ∃ f, forced s f o)
    (uses : ∀ i, flex s i → Uses s i o)
    (apart : ∀ w, flex s w → s w b = o → ¬ Public s o (s w c) →
      ∃ val, Apart s o val ∧ val (s w a) = s w c) : Realizes G32 s :=
  hub_apart s e o fo (fun i fi => Or.inl (uses i fi)) apart

/-- `hub_two` follows without `case_b`. -/
theorem hub_two_of_apart (e : Fin n) (o p : X b) (two : ∀ i, s i b = o ∨ s i b = p)
    (apart : ∀ w, flex s w → s w b = o → ¬ Public s o (s w c) →
      ∃ val, Apart s o val ∧ val (s w a) = s w c) : Realizes G32 s := by
  by_cases fo : ∃ f, forced s f o
  · refine hub_of_apart s e o fo (fun i fi => Classical.byContradiction fun no => ?_) apart
    have all : ∀ j, s j a = s i a → s j b = p := fun j hj =>
      (two j).resolve_left fun x => no ⟨j,hj,x⟩
    exact fi fun j hj => (all j hj).trans (all i rfl).symm
  · apply OneForced.one_forced s e
    have all (i) (hi : forced s i (s i b)) : s i b = p :=
      (two i).resolve_left fun x => fo ⟨i,x ▸ hi⟩
    exact fun i j hi hj => (all i hi).trans (all j hj).symm

end Figure32a.PanelGCases

/-! Two private values, each held by two flexible labels: 2 and 3 share the value 2 at side 1,
4 and 5 share the value 1 at side 0. So `hub_two` applies at neither side. -/
namespace Figure32a.PanelGCases.Examples
open ProfileTest Node Mixed Color Columns

def paired : Fin 12 → Nat × Nat × Nat := fun i =>
  [(0,0,0),(1,1,0),(1,1,1),(2,0,0),(2,1,2),(3,0,0),(3,1,0),(3,1,2),(4,0,1),(4,1,0),(5,0,1),
    (5,1,1)][i]

theorem paired_realizes : Realizes G32 (ofList paired) := by
  let t := ofList paired
  apply theorem_s t 0 (0 : Nat) (1 : Nat) (by decide +kernel) (by decide)
    (by unfold forced; decide +kernel) (fun x q => x = (1 : Nat) ∧ (q = (0 : Nat) ∨ q = (1 : Nat)))
  · rintro i - - - q ⟨-,h | h⟩
    · subst h; unfold Public forced; decide +kernel
    · subst h; unfold Public forced; decide +kernel
  · have h : ∀ i, flex t i → t i b = (0 : Nat) → ¬ Public t (0 : Nat) (t i c) →
        ∃ k, (t i c = (1 : Nat) ∧ (t k c = (0 : Nat) ∨ t k c = (1 : Nat))) ∧
          available t (t i a) (1 : Nat) (t k c) := by
      unfold flex Public available forced; decide +kernel
    exact fun i h1 h2 h3 => (h i h1 h2 h3).elim fun k hk => ⟨_,hk⟩
  · have h : ∀ i, flex t i → t i b = (1 : Nat) →
        (∃ j, available t (t i a) (0 : Nat) (t j c) ∧ Public t (0 : Nat) (t j c)) ∨
        ∃ j, available t (t i a) (0 : Nat) (t j c) ∧
          (t j c = (1 : Nat) ∧ (t i c = (0 : Nat) ∨ t i c = (1 : Nat))) := by
      unfold flex Public available forced; decide +kernel
    intro i h1 h2 h3
    rcases h i h1 h2 with ⟨j,h4,h5⟩ | ⟨j,h4⟩
    · exact absurd h5 (h3 _ h4)
    · exact ⟨_,h4⟩
  · -- Label 4 stands in for label 3, and nothing is needed for label 2.
    have h : ∀ u, flex t u → ¬ available t (t u a) (0 : Nat) (1 : Nat) →
        ¬ available t (t u a) (1 : Nat) (1 : Nat) := by
      unfold flex available forced; decide +kernel
    rintro i - - - u fu h3 ⟨q,⟨hq,-⟩,-⟩
    rw [hq] at h3 ⊢
    refine ⟨8,by unfold flex forced; decide +kernel,⟨8,rfl,rfl,rfl⟩,?_⟩
    rintro r ⟨-,h' | h'⟩ av
    · subst h'; exact ⟨9,rfl,rfl,rfl⟩
    · subst h'; exact absurd av (h u fu h3)

end Figure32a.PanelGCases.Examples

/-! Theorem V for claim C17: panel (g) of Figure 32 realizes every finite nonempty support. -/

namespace Figure32a.PanelGCases
open ProfileTest Node Mixed Color Columns Classical
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

theorem eraseDups_distinct {α : Type _} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind m ih =>
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups],ih _ ?_ _ rfl⟩
      rw [← h]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A list without repetitions maps onto any nonempty list that is not longer. -/
theorem list_onto {α : Type _} (l m : List α) (nd : l.Nodup) (le : m.length ≤ l.length)
    (x0 : α) (h0 : x0 ∈ m) : ∃ f : α → α, (∀ t, f t ∈ m) ∧ ∀ x, x ∈ m → ∃ t, t ∈ l ∧ f t = x := by
  refine ⟨fun t => m.getD (l.idxOf t) x0,fun t => ?_,fun x hx => ?_⟩
  · by_cases q : l.idxOf t < m.length
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem q,Option.getD_some]
      exact List.getElem_mem q
    · simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt q),Option.getD_none]
      exact h0
  · obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    have hj' : j < l.length := Nat.lt_of_lt_of_le hj le
    refine ⟨l[j],List.getElem_mem hj',?_⟩
    simp only [nd.idxOf_getElem j hj',List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj,Option.getD_some]

theorem list_max {α : Type _} (m : α → Nat) (l : List α) :
    (∃ j, j ∈ l) → ∃ j, j ∈ l ∧ ∀ k, k ∈ l → m k ≤ m j := by
  induction l with
  | nil => rintro ⟨_,h⟩; cases h
  | cons x l ih =>
    intro _
    by_cases t : ∃ j, j ∈ l
    · obtain ⟨j,hl,hj⟩ := ih t
      by_cases q : m j ≤ m x
      · refine ⟨x,List.mem_cons_self,fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_refl _
        · exact Nat.le_trans (hj k hk) q
      · refine ⟨j,List.mem_cons_of_mem _ hl,fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_of_lt (Nat.lt_of_not_le q)
        · exact hj k hk
    · refine ⟨x,List.mem_cons_self,fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Nat.le_refl _
      · exact absurd ⟨k,hk⟩ t

/-- The only counting step. Some observed side `h` has public values that can be mapped onto
the public values of any other side that has some. -/
theorem home_side (e : Fin n) : ∃ (i : Fin n) (al : X b → X c → X c),
    ∀ y, (∃ x, Public s y x) → (∀ p, Public s y (al y p)) ∧
      ∀ x, Public s y x → ∃ p, Public s (s i b) p ∧ al y p = x := by
  let pubs := fun y : X b =>
    (((List.finRange n).filter fun i => decide (forced s i y)).map fun i => s i c).eraseDups
  have mem (y x) : x ∈ pubs y ↔ Public s y x := by
    simp only [pubs,List.mem_eraseDups,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
      decide_eq_true_eq,Public]
  obtain ⟨i,_,hi⟩ := list_max (fun i => (pubs (s i b)).length) (List.finRange n)
    ⟨e,List.mem_finRange e⟩
  have one (y : X b) : ∃ f : X c → X c, (∃ x, Public s y x) → (∀ p, Public s y (f p)) ∧
      ∀ x, Public s y x → ∃ p, Public s (s i b) p ∧ f p = x := by
    by_cases h : ∃ x, Public s y x
    case neg => exact ⟨id,fun x => absurd x h⟩
    obtain ⟨x,hx⟩ := h
    have le : (pubs y).length ≤ (pubs (s i b)).length := by
      obtain ⟨f,hf,_⟩ := hx
      rw [← hf f rfl]; exact hi f (List.mem_finRange f)
    obtain ⟨f,h1,h2⟩ := list_onto _ _ (eraseDups_distinct _) le x ((mem y x).mpr hx)
    exact ⟨f,fun _ => ⟨fun p => (mem _ _).mp (h1 p),fun x hx =>
      (h2 x ((mem _ _).mpr hx)).imp fun p hp => ⟨(mem _ _).mp hp.1,hp.2⟩⟩⟩
  exact ⟨i,fun y => choose (one y),fun y => choose_spec (one y)⟩

/-- `x` is public at `y` and accepted there by every label that has the value `t` at `h`. -/
def Com (h : X b) (t : X c) (y : X b) (x : X c) : Prop :=
  Public s y x ∧ ∀ v, available s v h t → available s v y x

/-- Every label with the value `t` at `h` has exactly the common values at `y`. -/
def TightAt (h : X b) (t : X c) (y : X b) : Prop :=
  (∃ x, Com s h t y x) ∧ ∀ v, available s v h t → ∀ x, available s v y x → Com s h t y x

/-- Columns: a value `t` at `h` and values `vec` at some other sides. A guest is a label
that does not use `h`. -/
structure VCol (h : X b) (al : X b → X c → X c) where
  t : X c
  vec : X b → Option (X c)
  guest : Option (Fin n)
  off : vec h = none
  pub : Public s h t → (∀ y, vec y = none) ∨
    ∀ y, y ≠ h → (∃ x, Public s y x) → vec y = some (al y t)
  isPub : ∀ y x, vec y = some x → Public s y x
  held : ∃ v, available s v h t
  com : ¬ Public s h t → ∀ y x, vec y = some x → Com s h t y x
  tight : ¬ Public s h t → ∀ y, y ≠ h → TightAt s h t y → ∃ x, vec y = some x
  guestOk : ∀ g, guest = some g → flex s g ∧ ¬ Uses s g h ∧ ∀ y, vec y = none

/-- Rows: a choice of forced labels, at most one value `E` at `h` shown by the label of `u`,
at most one pair `phi` away from `h` shown by a forced label, and at most one guest. -/
structure VRow (h : X b) (al : X b → X c → X c) where
  fill : X b → X c → X a
  fillOk : ∀ y x, Public s y x → ∃ f, fill y x = s f a ∧ forced s f y ∧ s f c = x
  u : Fin n
  E : Option (X c)
  phi : Option (X b × X c)
  guest : Option (Fin n)
  acc : ∀ x, E = some x → available s (s u a) h x
  phiOk : ∀ p, phi = some p → p.1 ≠ h ∧ Public s p.1 p.2
  priv : ∀ x, E = some x → ¬ Public s h x → phi = none
  all : ∀ x, E = some x → Public s h x → phi = none → ∀ y, y ≠ h → Uses s u y →
    (∃ z, Public s y z) → available s (s u a) y (al y x)
  bad : ∀ x p, E = some x → Public s h x → phi = some p →
    p.2 = al p.1 x ∧ ¬ available s (s u a) p.1 p.2
  guestOk : ∀ g, guest = some g → phi = none

/-- Theorem V, claim C17. Panel (g) realizes every finite nonempty support, for every alphabet
and every number of events. The event `e` says that the support is nonempty. -/
theorem every_support (e : Fin n) : Realizes G32 s := by
  obtain ⟨i0,al,hal⟩ := home_side s e
  generalize hh : s i0 b = h at hal
  have forcedSide {f y y'} (hf : forced s f y) (u : Uses s f y') : y' = y := by
    obtain ⟨j,ja,jb⟩ := u
    exact jb.symm.trans (hf j ja)
  have usesOf {i : Fin n} {y x} (h : available s (s i a) y x) : Uses s i y :=
    h.elim fun j hj => ⟨j,hj.1,hj.2.1⟩
  -- Public values at h are never common elsewhere.
  have noCom {t y x} (p : Public s h t) (ne : y ≠ h) : ¬ Com s h t y x := by
    rintro ⟨_,q⟩
    obtain ⟨f,hf,rfl⟩ := p
    exact ne (forcedSide hf (usesOf (q _ ⟨f,rfl,hf f rfl,rfl⟩)))
  -- Plans: the requested label moves, and guests leave its side.
  have pl (w : Fin n) (v : X a) : ∃ y, (∀ i, s i a = v → Uses s i y) ∧ (v = s w a → y = s w b) ∧
      (v ≠ s w a → ∀ i, s i a = v → Uses s i h → y = h) ∧
      (v ≠ s w a → ∀ i, s i a = v → ¬ Uses s i h → flex s i → y ≠ s w b) := by
    by_cases ew : v = s w a
    · exact ⟨s w b,fun i hi => ⟨w,(hi.trans ew).symm,rfl⟩,fun _ => rfl,fun x => absurd ew x,
        fun x => absurd ew x⟩
    by_cases ex : ∃ i, s i a = v
    case neg =>
      exact ⟨h,fun i hi => absurd ⟨i,hi⟩ ex,fun x => absurd x ew,fun _ _ _ _ => rfl,
        fun _ i hi => absurd ⟨i,hi⟩ ex⟩
    obtain ⟨i,rfl⟩ := ex
    have move {j} (hj : s j a = s i a) {y} (u : Uses s i y) : Uses s j y :=
      u.elim fun k hk => ⟨k,hk.1.trans hj.symm,hk.2⟩
    by_cases uh : Uses s i h
    · exact ⟨h,fun j hj => move hj uh,fun x => absurd x ew,fun _ _ _ _ => rfl,
        fun _ j hj nu => absurd (move hj uh) nu⟩
    have back {j} (hj : s j a = s i a) (u : Uses s j h) : Uses s i h :=
      u.elim fun k hk => ⟨k,hk.1.trans hj,hk.2⟩
    by_cases q : ∃ j, s j a = s i a ∧ s j b ≠ s w b
    · obtain ⟨j,ja,jb⟩ := q
      exact ⟨s j b,fun k hk => move hk ⟨j,ja,rfl⟩,fun x => absurd x ew,
        fun _ k hk u => absurd (back hk u) uh,fun _ _ _ _ _ => jb⟩
    · have all : ∀ j, s j a = s i a → s j b = s w b := fun j hj =>
        Classical.byContradiction fun ne => q ⟨j,hj,ne⟩
      refine ⟨s i b,fun k hk => move hk ⟨i,rfl,rfl⟩,fun x => absurd x ew,
        fun _ k hk u => absurd (back hk u) uh,fun _ k hk _ fk => ?_⟩
      exact absurd (fun j hj => (all j (hj.trans hk)).trans (all k hk).symm) fk
  let side := fun w v => choose (pl w v)
  have hs (w v) : (∀ i, s i a = v → Uses s i (side w v)) ∧ (v = s w a → side w v = s w b) ∧
      (v ≠ s w a → ∀ i, s i a = v → Uses s i h → side w v = h) ∧
      (v ≠ s w a → ∀ i, s i a = v → ¬ Uses s i h → flex s i → side w v ≠ s w b) :=
    choose_spec (pl w v)
  -- What the moved label emits in a free column of value t.
  have mv (w : Fin n) (t : X c) : ∃ x, available s (s w a) (s w b) x ∧
      (¬ Com s h t (s w b) (s w c) → x = s w c) ∧
      ((∃ z, available s (s w a) (s w b) z ∧ ¬ Com s h t (s w b) z) →
        ¬ Com s h t (s w b) x) := by
    by_cases p : Com s h t (s w b) (s w c) ∧
        ∃ z, available s (s w a) (s w b) z ∧ ¬ Com s h t (s w b) z
    · obtain ⟨p,z,h1,h2⟩ := p
      exact ⟨z,h1,fun q => absurd p q,fun _ => h2⟩
    · exact ⟨s w c,⟨w,rfl,rfl,rfl⟩,fun _ => rfl,fun q r => p ⟨r,q⟩⟩
  let em := fun w t => choose (mv w t)
  have hem (w t) : available s (s w a) (s w b) (em w t) ∧
      (¬ Com s h t (s w b) (s w c) → em w t = s w c) ∧
      ((∃ z, available s (s w a) (s w b) z ∧ ¬ Com s h t (s w b) z) →
        ¬ Com s h t (s w b) (em w t)) := choose_spec (mv w t)
  let val := fun (i : Fin n) (y : X b) => if q : ∃ x, available s (s i a) y x then choose q else s e c
  have hval (i y) (u : Uses s i y) : available s (s i a) y (val i y) := by
    have q : ∃ x, available s (s i a) y x := u.elim fun j hj => ⟨s j c,j,hj.1,hj.2,rfl⟩
    simp only [val,dif_pos q]; exact choose_spec q
  let At := fun (w : Fin n) (y : X b) (col : VCol s h al) =>
    ∃ g, col.guest = some g ∧ side w (s g a) = y
  let out := fun (w : Fin n) (y : X b) (col : VCol s h al) =>
    if y = h then col.t else (col.vec y).getD
      (if q : At w y col then (if s (choose q) a = s w a then s w c else val (choose q) y)
        else em w col.t)
  have outHome (w col) : out w h col = col.t := if_pos rfl
  have outAt (w y col x) (ne : y ≠ h) (hv : col.vec y = some x) : out w y col = x := by
    simp only [out,if_neg ne,hv,Option.getD_some]
  have outFree (w y col) (ne : y ≠ h) (hv : col.vec y = none) (q : ¬ At w y col) :
      out w y col = em w col.t := by
    simp only [out,if_neg ne,hv,Option.getD_none,dif_neg q]
  have outGuest (w y) (col : VCol s h al) (g) (ne : y ≠ h) (hg : col.guest = some g)
      (hy : side w (s g a) = y) :
      out w y col = if s g a = s w a then s w c else val g y := by
    have q : At w y col := ⟨g,hg,hy⟩
    have eq : choose q = g := Option.some.inj ((choose_spec q).1.symm.trans hg)
    simp only [out,if_neg ne,(col.guestOk g hg).2.2 y,Option.getD_none,dif_pos q,eq]
  -- Stand-ins for a private value t in a row with the pair phi.
  let Pick := fun (phi : Option (X b × X c)) (t : X c) (g : Fin n) => available s (s g a) h t ∧
    ∀ y x, phi = some (y,x) → available s (s g a) y x →
      (∀ v, available s v h t → available s v y x) ∧
      ((∃ v z, available s v h t ∧ available s v y z ∧ ¬ Com s h t y z) →
        ∃ z, available s (s g a) y z ∧ ¬ Com s h t y z)
  have ev {v y x} (h : available s v y x) : ∃ i, s i a = v := h.elim fun i hi => ⟨i,hi.1⟩
  have pick (phi t) (ex : ∃ v, available s v h t) : ∃ g, Pick phi t g := by
    obtain ⟨v,hv⟩ := ex
    obtain ⟨g,rfl⟩ := ev hv
    cases phi with
    | none => exact ⟨g,hv,fun _ _ x => (by cases x)⟩
    | some p =>
      by_cases q : ∃ v, available s v h t ∧ ¬ available s v p.1 p.2
      · obtain ⟨v,h1,h2⟩ := q
        obtain ⟨g,rfl⟩ := ev h1
        exact ⟨g,h1,fun y x eq av => absurd av (by cases eq; exact h2)⟩
      have all : ∀ v, available s v h t → available s v p.1 p.2 := fun v hv =>
        Classical.byContradiction fun na => q ⟨v,hv,na⟩
      by_cases r : ∃ v z, available s v h t ∧ available s v p.1 z ∧ ¬ Com s h t p.1 z
      · obtain ⟨v,z,h1,h2,h3⟩ := r
        obtain ⟨g,rfl⟩ := ev h1
        exact ⟨g,h1,fun y x eq _ => by cases eq; exact ⟨all,fun _ => ⟨z,h2,h3⟩⟩⟩
      · exact ⟨g,hv,fun y x eq _ => by cases eq; exact ⟨all,fun x => absurd x r⟩⟩
  let stand := fun phi t => if q : ∃ g, Pick phi t g then choose q else e
  have hstand (phi t) (ex : ∃ v, available s v h t) : Pick phi t (stand phi t) := by
    have q := pick phi t ex
    simp only [stand,dif_pos q]; exact choose_spec q
  -- Cells.
  let top := fun (r : VRow s h al) (t : X c) => if r.E = some t then s r.u a else
    if Public s h t then r.fill h t else s (stand r.phi t) a
  let Hit := fun (r : VRow s h al) (col : VCol s h al) =>
    ∃ p, r.phi = some p ∧ col.vec p.1 = some p.2
  let Seen := fun (r : VRow s h al) (col : VCol s h al) =>
    ∃ g, r.guest = some g ∧ col.guest = some g
  let cell := fun (r : VRow s h al) (col : VCol s h al) =>
    if q : Seen r col then s (choose q) a else
    if q : Hit r col then r.fill (choose q).1 (choose q).2 else top r col.t
  have fillSide (w) (r : VRow s h al) (y x) (p : Public s y x) :
      side w (r.fill y x) = y ∧ available s (r.fill y x) y x := by
    obtain ⟨f,ef,hf,hc⟩ := r.fillOk y x p
    rw [ef]
    exact ⟨forcedSide hf ((hs w _).1 f rfl),f,rfl,hf f rfl,hc⟩
  have topHome (r : VRow s h al) (t) (ex : ∃ v, available s v h t) : available s (top r t) h t := by
    simp only [top]
    split
    · next q => exact r.acc t q
    · split
      · next p => exact (fillSide e r h t p).2
      · exact (hstand r.phi t ex).1
  let Entry := fun (w : Fin n) (r : VRow s h al) (l : X a) (y : X b) (x : X c) =>
    available s l y x ∧ ((y = h ∧ l = top r x) ∨ (y ≠ h ∧ r.phi = some (y,x) ∧ l = r.fill y x) ∨
      (y ≠ h ∧ l = s w a ∧ y = s w b ∧ (∃ i, s i a = l ∧ Uses s i h) ∧ r.phi ≠ some (y,x)) ∨
      (y ≠ h ∧ r.phi = none ∧ y = side w l ∧
        ∃ g, r.guest = some g ∧ l = s g a ∧ flex s g ∧ ¬ Uses s g h))
  have entry (w) (r : VRow s h al) (col : VCol s h al) :
      Entry w r (cell r col) (side w (cell r col)) (out w (side w (cell r col)) col) := by
    by_cases seen : Seen r col
    · have ce : cell r col = s (choose seen) a := by simp only [cell,dif_pos seen]
      obtain ⟨h1,h2⟩ := choose_spec seen
      obtain ⟨fg,ng,_⟩ := col.guestOk _ h2
      have us := (hs w (s (choose seen) a)).1 _ rfl
      have ne : side w (s (choose seen) a) ≠ h := fun q => ng (by rw [q] at us; exact us)
      rw [ce]
      refine ⟨?_,Or.inr (Or.inr (Or.inr ⟨ne,r.guestOk _ h1,rfl,_,h1,rfl,fg,ng⟩))⟩
      rw [outGuest w _ col _ ne h2 rfl]
      split
      · next q => rw [(hs w _).2.1 q,q]; exact ⟨w,rfl,rfl,rfl⟩
      · exact hval _ _ us
    by_cases hit : Hit r col
    · have ce : cell r col = r.fill (choose hit).1 (choose hit).2 := by
        simp only [cell,dif_neg seen,dif_pos hit]
      obtain ⟨h1,h2⟩ := choose_spec hit
      obtain ⟨ne,p⟩ := r.phiOk _ h1
      have hf := fillSide w r _ _ p
      rw [ce,hf.1,outAt w _ col _ ne h2]
      exact ⟨hf.2,Or.inr (Or.inl ⟨ne,h1,rfl⟩)⟩
    have ce : cell r col = top r col.t := by simp only [cell,dif_neg seen,dif_neg hit]
    rw [ce]
    have ht := topHome r col.t col.held
    by_cases eo : side w (top r col.t) = h
    · rw [eo,outHome]; exact ⟨ht,Or.inl ⟨rfl,rfl⟩⟩
    -- The label shown has been moved away from h.
    obtain ⟨i,hi⟩ := ev ht
    have ui : Uses s i h := usesOf (by rw [hi]; exact ht)
    have lw : top r col.t = s w a := Classical.byContradiction fun q =>
      eo ((hs w _).2.2.1 q i hi ui)
    have yw : side w (top r col.t) = s w b := (hs w _).2.1 lw
    have sf := (hs w _).1 i hi
    -- It is the label of the row, or the stand-in of a private column.
    have kind : (r.E = some col.t ∧ top r col.t = s r.u a) ∨
        (¬ Public s h col.t ∧ top r col.t = s (stand r.phi col.t) a) := by
      by_cases q : r.E = some col.t
      · exact Or.inl ⟨q,if_pos q⟩
      by_cases p : Public s h col.t
      · have : top r col.t = r.fill h col.t := (if_neg q).trans (if_pos p)
        rw [this] at eo
        exact absurd (fillSide w r _ _ p).1 eo
      · exact Or.inr ⟨p,(if_neg q).trans (if_neg p)⟩
    have hv' : ∀ y x, r.phi = some (y,x) → col.vec y ≠ some x := fun y x q q' => hit ⟨_,q,q'⟩
    generalize hl : top r col.t = l at *
    generalize hy : side w l = y at *
    cases hv : col.vec y with
    | some z =>
      rw [outAt w y col z eo hv]
      refine ⟨?_,Or.inr (Or.inr (Or.inl ⟨eo,lw,yw,⟨i,hi,ui⟩,fun q => hv' _ _ q hv⟩))⟩
      by_cases p : Public s h col.t
      · obtain ⟨q,q'⟩ := kind.resolve_right fun x => x.1 p
        rcases col.pub p with none' | full
        · rw [none' y] at hv; cases hv
        have hz : z = al y col.t :=
          Option.some.inj (hv.symm.trans (full y eo ⟨z,col.isPub y z hv⟩))
        cases hp : r.phi with
        | none =>
          rw [hz,q']
          exact r.all _ q p hp y eo (sf.elim fun k hk =>
            ⟨k,hk.1.trans (hi.trans q'),hk.2⟩) ⟨z,col.isPub y z hv⟩
        | some pr =>
          obtain ⟨h1,h2⟩ := r.phiOk _ hp
          refine absurd ?_ (hv' pr.1 pr.2 hp)
          rw [(r.bad _ _ q p hp).1]
          exact full _ h1 ⟨_,h2⟩
      · exact (col.com p y z hv).2 _ ht
    | none =>
      have na : ¬ At w y col := by
        rintro ⟨g,hg,gy⟩
        obtain ⟨fg,ng,_⟩ := col.guestOk g hg
        have ne : s g a ≠ s w a := fun q => ng (by
          obtain ⟨k,ka,kb⟩ := ui
          exact ⟨k,ka.trans (hi.trans (lw.trans q.symm)),kb⟩)
        exact (hs w _).2.2.2 ne g rfl ng fg (gy.trans yw)
      rw [outFree w y col eo hv na]
      have hm := hem w col.t
      rw [← lw,← yw] at hm
      refine ⟨hm.1,Or.inr (Or.inr (Or.inl ⟨eo,lw,yw,⟨i,hi,ui⟩,fun q => ?_⟩))⟩
      rcases kind with ⟨k1,k2⟩ | ⟨k1,k2⟩
      · by_cases p : Public s h col.t
        · refine (r.bad _ _ k1 p q).2 ?_
          rw [← k2]; exact hm.1
        · rw [r.priv _ k1 p] at q; cases q
      · -- A stand-in that accepts the pair phi: the pair is common, and the side is not tight.
        have hp := (hstand r.phi col.t col.held).2 _ _ q (by rw [← k2]; exact hm.1)
        have cm : Com s h col.t y (em w col.t) := ⟨(r.phiOk _ q).2,hp.1⟩
        apply hm.2.2 ?_ cm
        rw [k2]
        apply hp.2
        apply Classical.byContradiction
        intro none'
        have ti : TightAt s h col.t y := ⟨⟨_,cm⟩,fun v h1 x h2 =>
          Classical.byContradiction fun h3 => none' ⟨v,x,h1,h2,h3⟩⟩
        obtain ⟨x,hx⟩ := col.tight k1 y eo ti
        rw [hv] at hx; cases hx
  apply table_realizes s e cell side out
  · exact fun w r col => (entry w r col).1
  · intro w r col col' eb ec
    have h1 := (entry w r col).2
    have h2 := (entry w r col').2
    rw [← ec,← eb] at h2
    generalize cell r col = l at *
    generalize cell r col' = l' at *
    generalize out w (side w l) col = x at *
    -- The moved label and a guest are at different sides.
    have apart (l l' : X a) (y : X b) (yw : y = s w b) (hl : l = s w a)
        (u : ∃ i, s i a = l ∧ Uses s i h) (hy : y = side w l')
        (g : ∃ g, r.guest = some g ∧ l' = s g a ∧ flex s g ∧ ¬ Uses s g h) : False := by
      obtain ⟨i,ia,k,ka,kb⟩ := u
      obtain ⟨g,_,rfl,fg,ng⟩ := g
      have ne : s g a ≠ s w a := fun q => ng ⟨k,ka.trans (ia.trans (hl.trans q.symm)),kb⟩
      exact (hs w _).2.2.2 ne g rfl ng fg (hy.symm.trans yw)
    rcases h1 with ⟨p,q⟩ | ⟨p,q,q'⟩ | ⟨p,q,q',q'',q3⟩ | ⟨p,q,q',q''⟩ <;>
      rcases h2 with ⟨p1,r1⟩ | ⟨p1,r1,r2⟩ | ⟨p1,r1,r2,r3,r4⟩ | ⟨p1,r1,r2,r3⟩
    · exact q.trans r1.symm
    · exact absurd p p1
    · exact absurd p p1
    · exact absurd p p1
    · exact absurd p1 p
    · exact q'.trans r2.symm
    · exact absurd q r4
    · rw [q] at r1; cases r1
    · exact absurd p1 p
    · exact absurd r1 q3
    · exact q.trans r1.symm
    · exact (apart _ _ _ q' q q'' eb r3).elim
    · exact absurd p1 p
    · rw [q] at r1; cases r1
    · exact (apart _ _ _ r2 r1 r3 q' q'').elim
    · obtain ⟨g,h1,h2,_⟩ := q''
      obtain ⟨g',h1',h2',_⟩ := r3
      cases Option.some.inj (h1.symm.trans h1')
      exact h2.trans h2'.symm
  · intro k
    let fill := fun (y : X b) (x : X c) =>
      if y = s k b ∧ x = s k c ∧ forced s k (s k b) then s k a else
      if h : Public s y x then s (choose h) a else s e a
    have hfill (y x) (h : Public s y x) : ∃ f, fill y x = s f a ∧ forced s f y ∧ s f c = x := by
      by_cases q : y = s k b ∧ x = s k c ∧ forced s k (s k b)
      · exact ⟨k,if_pos q,by rw [q.1]; exact q.2.2,q.2.1.symm⟩
      · exact ⟨choose h,(if_neg q).trans (dif_pos h),choose_spec h⟩
    have sideSelf : side k (s k a) = s k b := (hs k _).2.1 rfl
    have selfAv : available s (s k a) (s k b) (s k c) := ⟨k,rfl,rfl,rfl⟩
    -- A column with a public value and nothing fixed.
    let bare (t) (ht : Public s h t) : VCol s h al :=
      ⟨t,fun _ => none,none,rfl,fun _ => Or.inl fun _ => rfl,fun _ _ x => (by cases x),
        public_available s ht,fun np => absurd ht np,fun np => absurd ht np,
        fun _ x => (by cases x)⟩
    by_cases fk : flex s k
    · by_cases uh : Uses s k h
      · -- A row that shows k in every column with the public value t and nothing fixed.
        have pubRow (t) (at' : available s (s k a) h t) (pt : Public s h t) :
            ∃ r, cell r (bare t pt) = s k a := by
          have : ∃ phi : Option (X b × X c), (∀ p, phi = some p → p.1 ≠ h ∧ Public s p.1 p.2 ∧
              p.2 = al p.1 t ∧ ¬ available s (s k a) p.1 p.2) ∧ (phi = none → ∀ y, y ≠ h →
              Uses s k y → (∃ z, Public s y z) → available s (s k a) y (al y t)) := by
            by_cases q : ∃ y, y ≠ h ∧ (∃ z, Public s y z) ∧ ¬ available s (s k a) y (al y t)
            · obtain ⟨y,h1,h2,h3⟩ := q
              exact ⟨some (y,al y t),fun p hp => by
                cases hp; exact ⟨h1,(hal y h2).1 t,rfl,h3⟩,fun x => (by cases x)⟩
            · exact ⟨none,fun _ x => (by cases x),fun _ y h1 _ h2 =>
                Classical.byContradiction fun h3 => q ⟨y,h1,h2,h3⟩⟩
          obtain ⟨phi,h1,h2⟩ := this
          let r : VRow s h al := ⟨fill,hfill,k,some t,phi,none,
            fun x hx => by cases hx; exact at',fun p hp => ⟨(h1 p hp).1,(h1 p hp).2.1⟩,
            fun x hx np => by cases hx; exact absurd pt np,
            fun x hx _ => by cases hx; exact h2,
            fun x p hx _ hp => by cases hx; exact (h1 p hp).2.2,fun _ x => (by cases x)⟩
          refine ⟨r,?_⟩
          have n1 : ¬ Seen r (bare t pt) := by rintro ⟨_,x,_⟩; cases x
          have n2 : ¬ Hit r (bare t pt) := by rintro ⟨_,_,x⟩; cases x
          simp only [cell,dif_neg n1,dif_neg n2]
          exact if_pos rfl
        -- A row that shows k in every column with the private value t.
        have privRow (t) (at' : available s (s k a) h t) (np : ¬ Public s h t) :
            ∃ r, ∀ col : VCol s h al, col.t = t → cell r col = s k a := by
          let r : VRow s h al := ⟨fill,hfill,k,some t,none,none,
            fun x hx => by cases hx; exact at',fun _ x => (by cases x),fun _ _ _ => rfl,
            fun x hx p => by cases hx; exact absurd p np,
            fun _ _ _ _ x => (by cases x),fun _ x => (by cases x)⟩
          refine ⟨r,fun col hc => ?_⟩
          have n1 : ¬ Seen r col := by rintro ⟨_,x,_⟩; cases x
          have n2 : ¬ Hit r col := by rintro ⟨_,x,_⟩; cases x
          simp only [cell,dif_neg n1,dif_neg n2,hc]
          exact if_pos rfl
        -- A column with the private value t that fixes the tight sides and one more pair.
        have privCol (t) (at' : available s (s k a) h t) (np : ¬ Public s h t) :
            ∃ col : VCol s h al, col.t = t ∧ col.guest = none ∧
              (s k b ≠ h → Com s h t (s k b) (s k c) → col.vec (s k b) = some (s k c)) ∧
              (¬ Com s h t (s k b) (s k c) → col.vec (s k b) = none) := by
          let vec := fun y => if y = h then none else
            if y = s k b ∧ Com s h t (s k b) (s k c) then some (s k c) else
            if q : TightAt s h t y then some (choose q.1) else none
          have vc (y x) (hx : vec y = some x) : Com s h t y x := by
            by_cases q0 : y = h
            · simp only [vec,if_pos q0] at hx; cases hx
            by_cases q1 : y = s k b ∧ Com s h t (s k b) (s k c)
            · simp only [vec,if_neg q0,if_pos q1] at hx; cases hx
              rw [q1.1]; exact q1.2
            by_cases q2 : TightAt s h t y
            · simp only [vec,if_neg q0,if_neg q1,dif_pos q2] at hx; cases hx
              exact choose_spec q2.1
            · simp only [vec,if_neg q0,if_neg q1,dif_neg q2] at hx; cases hx
          refine ⟨⟨t,vec,none,if_pos rfl,fun p => absurd p np,fun y x hx => (vc y x hx).1,
            ⟨_,at'⟩,fun _ => vc,fun _ y ne ti => ?_,fun _ x => (by cases x)⟩,rfl,rfl,?_,?_⟩
          · by_cases q1 : y = s k b ∧ Com s h t (s k b) (s k c)
            · exact ⟨_,(if_neg ne).trans (if_pos q1)⟩
            · exact ⟨_,(if_neg ne).trans ((if_neg q1).trans (dif_pos ti))⟩
          · exact fun ne cm => (if_neg ne).trans (if_pos ⟨rfl,cm⟩)
          · intro nc
            by_cases q0 : s k b = h
            · exact if_pos q0
            · exact (if_neg q0).trans ((if_neg fun q => nc q.2).trans
                (dif_neg fun ti => nc (ti.2 _ at' _ selfAv)))
        by_cases eo : s k b = h
        · have at' : available s (s k a) h (s k c) := eo ▸ selfAv
          by_cases p : Public s h (s k c)
          · obtain ⟨r,hr⟩ := pubRow _ at' p
            exact ⟨k,r,bare _ p,hr,sideSelf,by rw [eo]; exact outHome k _⟩
          · obtain ⟨r,hr⟩ := privRow _ at' p
            obtain ⟨col,hc,_⟩ := privCol _ at' p
            exact ⟨k,r,col,hr col hc,sideSelf,by rw [eo]; exact (outHome k _).trans hc⟩
        · have noGuest (col : VCol s h al) (hg : col.guest = none) : ¬ At k (s k b) col := by
            rintro ⟨_,x,_⟩; rw [hg] at x; cases x
          by_cases q : ∃ t, available s (s k a) h t ∧ Public s h t
          · obtain ⟨t,at',p⟩ := q
            obtain ⟨r,hr⟩ := pubRow t at' p
            refine ⟨k,r,bare t p,hr,sideSelf,?_⟩
            rw [outFree k _ _ eo rfl (noGuest _ rfl)]
            exact (hem k t).2.1 (noCom p eo)
          · obtain ⟨j,ja,jb⟩ := uh
            have at' : available s (s k a) h (s j c) := ⟨j,ja,jb,rfl⟩
            have np : ¬ Public s h (s j c) := fun p => q ⟨_,at',p⟩
            obtain ⟨r,hr⟩ := privRow _ at' np
            obtain ⟨col,hc,hg,h1,h2⟩ := privCol _ at' np
            refine ⟨k,r,col,hr col hc,sideSelf,?_⟩
            by_cases cm : Com s h (s j c) (s k b) (s k c)
            · exact outAt k _ col _ eo (h1 eo cm)
            · rw [outFree k _ col eo (h2 cm) (noGuest col hg),hc]
              exact (hem k _).2.1 cm
      · -- A label that does not use h is shown in its guest column.
        have t0 : ∃ t, (∃ v, available s v h t) ∧
            (Public s h t ∨ ∀ y x, ¬ Public s y x) := by
          by_cases q : ∃ t, Public s h t
          · obtain ⟨t,ht⟩ := q
            exact ⟨t,public_available s ht,Or.inl ht⟩
          · exact ⟨s i0 c,⟨_,i0,rfl,hh,rfl⟩,Or.inr fun y x p =>
              q (((hal y ⟨x,p⟩).2 x p).imp fun _ hp => hp.1)⟩
        obtain ⟨t,held,ht⟩ := t0
        let col : VCol s h al := ⟨t,fun _ => none,some k,rfl,fun _ => Or.inl fun _ => rfl,
          fun _ _ x => (by cases x),held,fun _ _ _ x => (by cases x),
          fun np y _ ti => ti.1.elim fun x hx => absurd hx.1 (ht.resolve_left np y x),
          fun g hg => by cases hg; exact ⟨fk,uh,fun _ => rfl⟩⟩
        let r : VRow s h al := ⟨fill,hfill,k,none,none,some k,fun _ x => (by cases x),
          fun _ x => (by cases x),fun _ x => (by cases x),fun _ x => (by cases x),
          fun _ _ x => (by cases x),fun _ _ => rfl⟩
        have q : Seen r col := ⟨k,rfl,rfl⟩
        have eq : choose q = k := (Option.some.inj (choose_spec q).1).symm
        refine ⟨k,r,col,by simp only [cell,dif_pos q,eq],sideSelf,?_⟩
        rw [outGuest k _ col k (fun x => uh ⟨k,rfl,x⟩) rfl sideSelf]
        exact if_pos rfl
    · -- Forced events.
      have fu : forced s k (s k b) := Classical.not_not.mp fk
      have pk : Public s (s k b) (s k c) := ⟨k,fu,rfl⟩
      have fself : fill (s k b) (s k c) = s k a := if_pos ⟨rfl,rfl,fu⟩
      by_cases eo : s k b = h
      · have pt : Public s h (s k c) := eo ▸ pk
        let r : VRow s h al := ⟨fill,hfill,k,none,none,none,fun _ x => (by cases x),
          fun _ x => (by cases x),fun _ x => (by cases x),fun _ x => (by cases x),
          fun _ _ x => (by cases x),fun _ _ => rfl⟩
        refine ⟨k,r,bare _ pt,?_,sideSelf,by rw [eo]; exact outHome k _⟩
        have n1 : ¬ Seen r (bare _ pt) := by rintro ⟨_,x,_⟩; cases x
        have n2 : ¬ Hit r (bare _ pt) := by rintro ⟨_,x,_⟩; cases x
        simp only [cell,dif_neg n1,dif_neg n2]
        have n3 : r.E ≠ some (s k c) := fun x => (by cases x)
        refine (if_neg n3).trans ((if_pos pt).trans ?_)
        show fill h (s k c) = _
        rw [← eo]; exact fself
      · obtain ⟨p,hp,ap⟩ := (hal _ ⟨_,pk⟩).2 _ pk
        let vec := fun y => if y ≠ h ∧ ∃ x, Public s y x then some (al y p) else none
        have hv : vec (s k b) = some (s k c) := by
          rw [← ap]; exact if_pos ⟨eo,_,pk⟩
        have vp (y x) (hx : vec y = some x) : Public s y x := by
          by_cases q : y ≠ h ∧ ∃ x, Public s y x
          · simp only [vec,if_pos q] at hx; cases hx; exact (hal y q.2).1 p
          · simp only [vec,if_neg q] at hx; cases hx
        let col : VCol s h al := ⟨p,vec,none,if_neg fun x => x.1 rfl,
          fun _ => Or.inr fun y h1 h2 => if_pos ⟨h1,h2⟩,vp,
          public_available s hp,fun np => absurd hp np,fun np => absurd hp np,
          fun _ x => (by cases x)⟩
        let r : VRow s h al := ⟨fill,hfill,k,none,some (s k b,s k c),none,
          fun _ x => (by cases x),fun q hq => by cases hq; exact ⟨eo,pk⟩,
          fun _ x => (by cases x),fun _ x => (by cases x),fun _ _ x => (by cases x),
          fun _ x => (by cases x)⟩
        refine ⟨k,r,col,?_,sideSelf,outAt k _ col _ eo hv⟩
        have n1 : ¬ Seen r col := by rintro ⟨_,x,_⟩; cases x
        have q : Hit r col := ⟨_,rfl,hv⟩
        have eq : choose q = (s k b,s k c) := (Option.some.inj (choose_spec q).1).symm
        simp only [cell,dif_neg n1,dif_pos q,eq]
        exact fself

/-- The same for a set `S` of assignments given by a finite list. The model has three
independent latents with the finite range `Fin m`, which the shape `G32` gives to A and D, to
A and C, and to B, C and D. Every node is a function of its latents and its parents, and the
outputs over all latent values are exactly the members of `S`. -/
theorem every_finite_support (S : Assignment X → Prop) (l : List (Assignment X))
    (hl : ∀ x, S x ↔ x ∈ l) (ne : ∃ x, S x) :
    ∃ (m : Nat) (out : Grid (fun _ : Fin 3 => Fin m) → Assignment X)
      (f : (i : Node) → Input G32 (fun _ => Fin m) X i → X i),
      (∀ t i, f i (input G32 i t (out t)) = out t i) ∧ ∀ x, (∃ t, out t = x) ↔ S x := by
  obtain ⟨x0,h0⟩ := ne
  obtain ⟨j0,hj0,_⟩ := List.getElem_of_mem ((hl x0).mp h0)
  let s : Fin l.length → Assignment X := fun i => l[i]
  obtain ⟨r,diag,locality⟩ := toTest G32 s (every_support s ⟨j0,hj0⟩)
  let out := fun t : Grid (fun _ : Fin 3 => Fin l.length) => s (r t)
  have node (i : Node) : ∃ f : Input G32 (fun _ => Fin l.length) X i → X i,
      ∀ t, f (input G32 i t (out t)) = out t i := by
    have loc : ∀ t u, input G32 i t (out t) = input G32 i u (out u) → out t i = out u i := ?_
    · refine ⟨fun q => if e : ∃ t, input G32 i t (out t) = q then out (choose e) i else x0 i,
        fun t => ?_⟩
      have e : ∃ u, input G32 i u (out u) = input G32 i t (out t) := ⟨t,rfl⟩
      simp only [dif_pos e]
      exact loc _ _ (choose_spec e)
    intro t u eq
    apply locality
    · intro k hk
      exact congrFun (congrArg Prod.fst eq) ⟨k,hk⟩
    · intro j hj
      exact congrFun (congrArg Prod.snd eq) ⟨j,hj⟩
  refine ⟨l.length,out,fun i => choose (node i),fun t i => choose_spec (node i) t,fun x => ?_⟩
  rw [hl]
  constructor
  · rintro ⟨t,rfl⟩
    exact List.getElem_mem (r t).isLt
  · intro hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    exact ⟨fun _ => ⟨j,hj⟩,diag ⟨j,hj⟩⟩

end Figure32a.PanelGCases

-- Claim C22 (Conjecture 2). Panel (g) does not dominate the graph with no arrows in
-- which a shares one latent with each of b, c and d. The separating law: b is a fair
-- coin, c and d are uniform on five values, all three are independent, and
-- a = (c,d) when b = false, a = (d,c) when b = true.
namespace Figure32a.SwapLaw
open Lean.Grind Both Paper Refute

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

-- No arrows; latents P {a,b}, Q {a,c}, R {a,d}; a private error at every node.
structure Spokes (K α β γ δ : Type) [Field K] [LE K] where
  P : Type
  Q : Type
  R : Type
  EA : Type
  EB : Type
  EC : Type
  ED : Type
  p : Source K P
  q : Source K Q
  r : Source K R
  ea : Source K EA
  eb : Source K EB
  ec : Source K EC
  ed : Source K ED
  A : P → Q → R → EA → α
  B : P → EB → β
  C : Q → EC → γ
  D : R → ED → δ

def Spokes.law {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (m : Spokes K α β γ δ) (x : α × β × γ × δ) : K :=
  m.p.sum fun p => m.q.sum fun q => m.r.sum fun r => m.ea.sum fun i => m.eb.sum fun j =>
    m.ec.sum fun k => m.ed.sum fun l =>
      if (m.A p q r i,m.B p j,m.C q k,m.D r l) = x then 1 else 0

def spokes : Interpretations.Model K := fun α β γ δ _ _ _ _ p =>
  ∃ m : Spokes K α β γ δ, ∀ x, m.law x = p x

abbrev Label := Fin 5 × Fin 5

def Good : Label × Bool × Fin 5 × Fin 5 → Prop
  | (a,false,c,d) => a = (c,d)
  | (a,true,c,d) => a = (d,c)

instance : DecidablePred Good := fun ⟨a,b,c,d⟩ => by
  cases b <;> (simp only [Good]; infer_instance)

def swap (x : Label × Bool × Fin 5 × Fin 5) : K := if Good x then 1/50 else 0

def five : List (Fin 5) := [0,1,2,3,4]

def fifth : Source K (Fin 5) :=
  ⟨five,fun _ => 1/5,by intro; grind,by simp only [five,weighted]; grind⟩

theorem fifth_point (c : Fin 5) : (fifth (K := K)).sum (fun x => ind (x = c)) = 1/5 := by
  have e : ∀ c : Fin 5, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by decide
  simp only [Source.sum,fifth,five,weighted]
  rcases e c with rfl | rfl | rfl | rfl | rfl <;> simp [ind] <;> grind

theorem half_point (b : Bool) : (Alphabets.half (K := K)).sum (fun x => ind (x = b)) = 1/2 := by
  simp only [Source.sum,Alphabets.half,weighted]
  cases b <;> simp [ind] <;> grind

def swapModel : Spokes K Label Bool (Fin 5) (Fin 5) :=
  ⟨Bool,Fin 5,Fin 5,Unit,Unit,Unit,Unit,Alphabets.half,fifth,fifth,ThreeNode.unit,
    ThreeNode.unit,ThreeNode.unit,ThreeNode.unit,
    fun b c d _ => if b then (d,c) else (c,d),fun b _ => b,fun c _ => c,fun d _ => d⟩

theorem swap_realized : spokes (K := K) Label Bool (Fin 5) (Fin 5) swap := by
  refine ⟨swapModel,?_⟩
  rintro ⟨a,b,c,d⟩
  have e : ∀ b' c' d', (ind (((if b' = true then (d',c') else (c',d')),b',c',d') = (a,b,c,d)) : K) =
      swap (a,b,c,d) * 50 * (ind (d' = d) * (ind (c' = c) * ind (b' = b))) := by
    intro b' c' d'
    by_cases hb : b' = b
    · by_cases hc : c' = c
      · by_cases hd : d' = d
        · subst hb; subst hc; subst hd
          rw [ind_true rfl,ind_true rfl,ind_true rfl]
          by_cases g : Good (a,b',c',d')
          · have : ((if b' = true then (d',c') else (c',d')),b',c',d') = (a,b',c',d') := by
              cases b' <;> simp only [Good] at g <;> simp [g]
            rw [ind_true this]; simp only [swap,g,if_true]; grind
          · have : ¬ ((if b' = true then (d',c') else (c',d')),b',c',d') = (a,b',c',d') := by
              intro h; apply g
              have := congrArg Prod.fst h
              cases b' <;> simp at this <;> simp [Good,this]
            rw [ind_false this]; simp only [swap,g,if_false]; grind
        · rw [ind_false hd,ind_false fun h => hd (congrArg (fun z => z.2.2.2) h)]; grind
      · rw [ind_false hc,ind_false fun h => hc (congrArg (fun z => z.2.2.1) h)]; grind
    · rw [ind_false hb,ind_false fun h => hb (congrArg (fun z => z.2.1) h)]; grind
  show (Alphabets.half.sum fun b' : Bool => fifth.sum fun c' => fifth.sum fun d' =>
    ThreeNode.unit.sum fun _ => ThreeNode.unit.sum fun _ => ThreeNode.unit.sum fun _ =>
      ThreeNode.unit.sum fun _ => if ((if b' = true then (d',c') else (c',d')),b',c',d') =
        (a,b,c,d) then (1:K) else 0) = _
  simp only [unit_sum,ite_ind]
  simp only [e,sum_mul,sum_mul_right,fifth_point,half_point]
  grind

section counting
variable {X : Type}

-- Plain sums over a list.
def lsum (xs : List X) (f : X → K) : K := weighted (fun _ => 1) xs f

theorem lsum_le (xs : List X) (f g : X → K) (h : ∀ x ∈ xs, f x ≤ g x) :
    lsum xs f ≤ lsum xs g :=
  weighted_le _ (fun _ => by grind) _ _ _ fun x hx _ => h x hx

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lsum_swap {Z : Type} (s : Source K Z) (xs : List X) (g : X → Z → K) :
    lsum xs (fun x => s.sum (g x)) = s.sum fun z => lsum xs fun x => g x z := by
  induction xs with
  | nil => simp only [lsum,weighted,sum_const]
  | cons x xs ih =>
    simp only [lsum,weighted] at ih ⊢
    rw [ih,sum_add,sum_mul]

theorem at_most_zero (xs : List X) (P : X → Prop) (h : ∀ x ∈ xs, ¬ P x) :
    lsum xs (fun x => (ind (P x) : K)) ≤ 0 := by
  induction xs with
  | nil => simp only [lsum,weighted]; grind
  | cons x xs ih =>
    have t := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have z : (ind (P x) : K) = 0 := ind_false (h x List.mem_cons_self)
    simp only [lsum,weighted] at t ⊢
    rw [z]; grind

theorem at_most_one (xs : List X) (nd : xs.Nodup) (P : X → Prop)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, P x → P y → x = y) :
    lsum xs (fun x => (ind (P x) : K)) ≤ 1 := by
  induction xs with
  | nil => simp only [lsum,weighted]; grind
  | cons x xs ih =>
    have nx := List.nodup_cons.mp nd
    by_cases p : P x
    · have t := at_most_zero (K := K) xs P fun y hy q =>
        nx.1 (h x List.mem_cons_self y (List.mem_cons_of_mem _ hy) p q ▸ hy)
      simp only [lsum,weighted] at t ⊢
      rw [ind_true p]; grind
    · have t := ih nx.2 fun y hy z hz =>
        h y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)
      simp only [lsum,weighted] at t ⊢
      rw [ind_false p]; grind

theorem at_most_two (xs : List X) (nd : xs.Nodup) (P : X → Prop)
    (h : ∀ x y z, P x → P y → P z → x = y ∨ x = z ∨ y = z) :
    lsum xs (fun x => (ind (P x) : K)) ≤ 2 := by
  induction xs with
  | nil => simp only [lsum,weighted]; grind
  | cons x xs ih =>
    have nx := List.nodup_cons.mp nd
    by_cases p : P x
    · have t := at_most_one (K := K) xs nx.2 P fun y hy z hz q r => by
        rcases h x y z p q r with e | e | e
        · exact absurd (e ▸ hy) nx.1
        · exact absurd (e ▸ hz) nx.1
        · exact e
      simp only [lsum,weighted] at t ⊢
      rw [ind_true p]; grind
    · have t := ih nx.2
      simp only [lsum,weighted] at t ⊢
      rw [ind_false p]; grind

-- The two-variable mean inequality at the scale needed below, without roots.
theorem mean (r q : K) (hr : 0 ≤ r) (hq : 0 ≤ q) (h : 1 ≤ 25 * (r * q)) :
    4/5 ≤ 4 * r + q := by
  apply Classical.byContradiction
  intro no
  have sq : ∀ t : K, 0 ≤ t * t := by
    intro t
    by_cases p : 0 ≤ t
    · exact OrderedRing.mul_nonneg p p
    · have := OrderedRing.mul_nonneg (by grind : 0 ≤ -t) (by grind : 0 ≤ -t)
      grind
  have s := sq (4 * r - q)
  have m := OrderedRing.mul_nonneg (by grind : 0 ≤ 4/5 - (4 * r + q))
    (by grind : 0 ≤ 4/5 + (4 * r + q))
  have pos : (0:K) < 4/5 - (4 * r + q) := by grind
  have m' := OrderedRing.mul_pos pos (by grind : 0 < 4/5 + (4 * r + q))
  have e1 : (4/5 - (4 * r + q)) * (4/5 + (4 * r + q)) =
      16/25 - (4 * r - q) * (4 * r - q) - 16 * (r * q) := by grind
  rw [e1] at m'
  generalize (4 * r - q) * (4 * r - q) = x at *
  generalize r * q = y at *
  grind

end counting

section exclusion
variable {U V W L : Type} (su : Source K U) (sv : Source K V) (sw : Source K W)

-- Two fair coins that never both show the side s always differ.
theorem opposite (p q : W → Bool) (hp : 2 * sw.sum (fun w => (ind (p w = false) : K)) = 1)
    (hq : 2 * sw.sum (fun w => (ind (q w = false) : K)) = 1) (s : Bool)
    (h : ∀ w, Live sw w → ¬ (p w = s ∧ q w = s)) (w : W) (hw : Live sw w) : p w ≠ q w := by
  have zero : sw.sum (fun w => ind (p w = q w)) = (0:K) := by
    have ad := sum_add sw (fun w => (ind (p w = false) : K)) (fun w => ind (q w = false))
    cases s
    · have e := sum_add sw (fun w => (ind (p w = q w) : K))
        (fun w => ind (p w = false) + ind (q w = false))
      have one : sw.sum (fun w => ind (p w = q w) +
          (ind (p w = false) + ind (q w = false))) = (1:K) := by
        rw [← sum_one sw]
        refine sum_congr _ _ _ fun w hw => ?_
        have := h w hw
        cases a : p w <;> cases b : q w <;> simp [a,b] at this <;> simp [ind] <;> grind
      grind
    · have e := sum_add sw (fun w => (ind (p w = q w) : K)) (fun _ => (1:K))
      have one : sw.sum (fun w => ind (p w = q w) + (1:K)) =
          sw.sum (fun w => ind (p w = false) + ind (q w = false)) := by
        refine sum_congr _ _ _ fun w hw => ?_
        have := h w hw
        cases a : p w <;> cases b : q w <;> simp [a,b] at this <;> simp [ind] <;> grind
      rw [sum_one] at e
      grind
  intro eq
  have := (sum_live_iff sw (fun w => (ind (p w = q w) : K)) fun _ => ind_nonneg _).mpr
    ⟨w,hw,ind_pos.mpr eq⟩
  grind

-- The mass of a label is at most (chance its column is hit) * (chance its row is hit).
theorem box (a : U → V → L) (x : L) :
    (su.sum fun u => sv.sum fun v => (ind (a u v = x) : K)) ≤
      (sv.sum fun v => ind (∃ u, Live su u ∧ a u v = x)) *
      (su.sum fun u => ind (∃ v, Live sv v ∧ a u v = x)) := by
  have e : (sv.sum fun v => (ind (∃ u, Live su u ∧ a u v = x) : K)) *
      (su.sum fun u => ind (∃ v, Live sv v ∧ a u v = x)) =
      su.sum fun u => sv.sum fun v =>
        ind (∃ v, Live sv v ∧ a u v = x) * ind (∃ u, Live su u ∧ a u v = x) := by
    simp only [sum_mul,sum_mul_right]; grind
  rw [e]
  refine sum_le _ _ _ fun u hu => sum_le _ _ _ fun v hv => ?_
  by_cases h : a u v = x
  · rw [ind_true h,ind_true ⟨v,hv,h⟩,ind_true ⟨u,hu,h⟩]; grind
  · rw [ind_false h]
    exact OrderedRing.mul_nonneg (ind_nonneg _) (ind_nonneg _)

-- No 25 labels of mass 1/25: a fixed v allows at most two labels, and a fixed u at
-- most two for each first coordinate.
theorem no_table (a : U → V → Label)
    (mass : ∀ x, 25 * (su.sum fun u => sv.sum fun v => (ind (a u v = x) : K)) = 1)
    (thin : ∀ v, Live sv v → ∀ x y z, (∃ u, Live su u ∧ a u v = x) →
      (∃ u, Live su u ∧ a u v = y) → (∃ u, Live su u ∧ a u v = z) → x = y ∨ x = z ∨ y = z)
    (wide : ∀ u, Live su u → ∀ i j k l : Fin 5, (∃ v, Live sv v ∧ a u v = (i,j)) →
      (∃ v, Live sv v ∧ a u v = (i,k)) → (∃ v, Live sv v ∧ a u v = (i,l)) →
      j = k ∨ j = l ∨ k = l) : False := by
  let q : Label → K := fun x => sv.sum fun v => ind (∃ u, Live su u ∧ a u v = x)
  let r : Label → K := fun x => su.sum fun u => ind (∃ v, Live sv v ∧ a u v = x)
  let g : Fin 5 → Fin 5 → K := fun i j => 4 * q (i,j) + r (i,j)
  have low : ∀ i j, 4/5 ≤ g i j := by
    intro i j
    refine mean _ _ (sum_ind_nonneg _ _ fun _ => ind_nonneg _)
      (sum_ind_nonneg _ _ fun _ => ind_nonneg _) ?_
    have b := box su sv a (i,j)
    have m := mass (i,j)
    show 1 ≤ 25 * (q (i,j) * r (i,j))
    change _ ≤ q (i,j) * r (i,j) at b
    generalize q (i,j) * r (i,j) = t at *
    grind
  have low' : (20:K) ≤ lsum five fun i => lsum five fun j => g i j := by
    have := lsum_le (K := K) five (fun _ => lsum five fun _ => 4/5) (fun i => lsum five (g i))
      fun i _ => lsum_le five _ _ fun j _ => low i j
    have e : lsum five (fun _ => lsum five fun _ => (4/5 : K)) = 20 := by
      simp only [lsum,five,weighted]; grind
    rw [e] at this; exact this
  have cut : (lsum five fun i => lsum five fun j => g i j) =
      4 * (lsum (cross five five) q) + lsum five fun i => lsum five fun j => r (i,j) := by
    simp only [lsum,five,cross,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,weighted,g]
    grind
  have hq : lsum (cross five five) q ≤ 2 := by
    have e : lsum (cross five five) q = sv.sum fun v => lsum (cross five five) fun x =>
        (ind (∃ u, Live su u ∧ a u v = x) : K) := lsum_swap _ _ _
    rw [e,← sum_const sv (2:K)]
    exact sum_le _ _ _ fun v hv => at_most_two _ (by decide) _ (thin v hv)
  have hr : (lsum five fun i => lsum five fun j => r (i,j)) ≤ 10 := by
    have := lsum_le (K := K) five (fun i => lsum five fun j => r (i,j)) (fun _ => 2) fun i _ => by
      have e : (lsum five fun j => r (i,j)) = su.sum fun u => lsum five fun j =>
          (ind (∃ v, Live sv v ∧ a u v = (i,j)) : K) := lsum_swap _ _ _
      rw [e,← sum_const su (2:K)]
      exact sum_le _ _ _ fun u hu => at_most_two _ (by decide) _ (wide u hu i)
    have e : lsum five (fun _ => (2:K)) = 10 := by simp only [lsum,five,weighted]; grind
    rw [e] at this; exact this
  rw [cut] at low'
  grind

end exclusion

-- No panel (g) mechanism, with any finite sources, has this law.
theorem swap_excluded : ¬ panelG (K := K) Label Bool (Fin 5) (Fin 5) swap := by
  rintro ⟨m,hm⟩
  let su := prod m.u (prod m.ea m.ed)
  let sv := prod m.v m.ec
  let sw := prod m.w m.eb
  let a : m.U × m.EA × m.ED → m.V × m.EC → Label := fun u v => m.A u.1 v.1 u.2.1
  let b : Label → m.W × m.EB → Bool := fun x w => m.B x w.1 w.2
  let c : Bool → m.V × m.EC → m.W × m.EB → Fin 5 := fun y v w => m.C y v.1 w.1 v.2
  let d : Bool → Fin 5 → m.U × m.EA × m.ED → m.W × m.EB → Fin 5 :=
    fun y z u w => m.D y z u.1 w.1 u.2.2
  let out := fun w u v => let x := a u v; let y := b x w; let z := c y v w; (x,y,z,d y z u w)
  have law : ∀ x, (sw.sum fun w => su.sum fun u => sv.sum fun v => (ind (out w u v = x) : K))
      = swap x := by
    intro x
    rw [← hm x]
    simp only [sw,su,sv,sum_prod,PanelG.law,ite_ind]
    rfl
  have good : ∀ w u v, Live sw w → Live su u → Live sv v → Good (out w u v) := by
    intro w u v hw hu hv
    apply Classical.byContradiction
    intro no
    have pos : (0:K) < swap (out w u v) := by
      rw [← law]
      refine (sum_live_iff _ _ fun _ => sum_ind_nonneg _ _ fun _ => sum_ind_nonneg _ _
        fun _ => ind_nonneg _).mpr ⟨w,hw,?_⟩
      refine (sum_live_iff _ _ fun _ => sum_ind_nonneg _ _ fun _ => ind_nonneg _).mpr ⟨u,hu,?_⟩
      exact (sum_live_iff _ _ fun _ => ind_nonneg _).mpr ⟨v,hv,ind_pos.mpr rfl⟩
    simp only [swap,no,if_false] at pos
    grind
  -- c and d as read off from the label.
  have readC : ∀ w u v, Live sw w → Live su u → Live sv v →
      c (b (a u v) w) v w = if b (a u v) w then (a u v).2 else (a u v).1 := by
    intro w u v hw hu hv
    have t := good w u v hw hu hv
    simp only [out] at t
    revert t
    cases b (a u v) w <;> intro t <;> simp only [Good] at t <;> rw [t] <;> rfl
  have readD : ∀ w u v, Live sw w → Live su u → Live sv v → b (a u v) w = false →
      d false (a u v).1 u w = (a u v).2 := by
    intro w u v hw hu hv e
    have t := good w u v hw hu hv
    have h := readC w u v hw hu hv
    simp only [out,e,Good] at t h
    have t2 := congrArg Prod.snd t
    simp only [h] at t2
    exact t2.symm
  let mass : Label → K := fun x => su.sum fun u => sv.sum fun v => ind (a u v = x)
  have split : ∀ x y, (sw.sum fun w => (ind (b x w = y) : K)) * mass x = 1/50 := by
    intro x y
    let t : Label × Bool × Fin 5 × Fin 5 := (x,y,if y then x.2 else x.1,if y then x.1 else x.2)
    have g : Good t := by cases y <;> simp [t,Good]
    have e := law t
    simp only [swap,g,if_true] at e
    rw [← e,← sum_mul_right]
    refine sum_congr _ _ _ fun w hw => ?_
    simp only [mass]
    rw [← sum_mul]
    refine sum_congr _ _ _ fun u hu => ?_
    rw [← sum_mul]
    refine sum_congr _ _ _ fun v hv => ?_
    have k := good w u v hw hu hv
    by_cases hx : a u v = x
    · by_cases hy : b x w = y
      · have : out w u v = t := by
          simp only [out,hx,hy,t] at k ⊢
          cases y <;> simp only [Good] at k <;> rw [k] <;> rfl
        rw [ind_true hx,ind_true hy,ind_true this]; grind
      · have : ¬ out w u v = t := by
          intro h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg (fun z => z.2.1) h
          simp only [out,t] at h1 h2
          rw [h1] at h2; exact hy h2
        rw [ind_false hy,ind_false this]; grind
    · have : ¬ out w u v = t := fun h => hx (congrArg Prod.fst h)
      rw [ind_false hx,ind_false this]; grind
  have both : ∀ x, (sw.sum fun w => (ind (b x w = false) : K)) +
      (sw.sum fun w => (ind (b x w = true) : K)) = 1 := by
    intro x
    rw [← sum_add,← sum_one sw]
    refine sum_congr _ _ _ fun w _ => ?_
    cases b x w <;> simp [ind] <;> grind
  have mass' : ∀ x, 25 * mass x = (1:K) := by
    intro x
    have h0 := split x false; have h1 := split x true; have h := both x
    generalize (sw.sum fun w => (ind (b x w = false) : K)) = p at *
    generalize (sw.sum fun w => (ind (b x w = true) : K)) = q at *
    grind
  have half : ∀ x, 2 * sw.sum (fun w => (ind (b x w = false) : K)) = 1 := by
    intro x
    have h0 := split x false; have h := mass' x
    generalize (sw.sum fun w => (ind (b x w = false) : K)) = p at *
    grind
  obtain ⟨w0,hw0⟩ := live_exists sw
  have three : ∀ x y z, b x w0 ≠ b y w0 → b x w0 ≠ b z w0 → b y w0 ≠ b z w0 → False := by
    intro x y z
    cases b x w0 <;> cases b y w0 <;> cases b z w0 <;> simp
  -- Labels that share v differ in the coordinate that c reads on one of the sides.
  have col : ∀ v, Live sv v → ∀ x y, (∃ u, Live su u ∧ a u v = x) →
      (∃ u, Live su u ∧ a u v = y) → x ≠ y → b x w0 ≠ b y w0 := by
    rintro v hv x y ⟨u,hu,rfl⟩ ⟨u',hu',rfl⟩ ne
    have key : ∀ s : Bool, (if s then (a u v).2 else (a u v).1) ≠ (if s then (a u' v).2 else (a u' v).1) →
        b (a u v) w0 ≠ b (a u' v) w0 := by
      intro s hs
      refine opposite sw _ _ (half _) (half _) s (fun w hw ⟨p,q⟩ => hs ?_) w0 hw0
      have h1 := readC w u v hw hu hv
      have h2 := readC w u' v hw hu' hv
      rw [p] at h1; rw [q] at h2
      exact h1.symm.trans h2
    by_cases e : (a u v).1 = (a u' v).1
    · exact key true (by simpa using fun e' => ne (Prod.ext e e'))
    · exact key false (by simpa using e)
  -- Labels that share u and the first coordinate.
  have row : ∀ u, Live su u → ∀ i j k : Fin 5, (∃ v, Live sv v ∧ a u v = (i,j)) →
      (∃ v, Live sv v ∧ a u v = (i,k)) → j ≠ k → b (i,j) w0 ≠ b (i,k) w0 := by
    rintro u hu i j k ⟨v,hv,e⟩ ⟨v',hv',e'⟩ ne
    refine opposite sw _ _ (half _) (half _) false (fun w hw ⟨p,q⟩ => ne ?_) w0 hw0
    have h1 := readD w u v hw hu hv (by rw [e]; exact p)
    have h2 := readD w u v' hw hu hv' (by rw [e']; exact q)
    rw [e] at h1; rw [e'] at h2
    exact h1.symm.trans h2
  refine no_table su sv a mass' (fun v hv x y z hx hy hz => ?_) fun u hu i j k l hj hk hl => ?_
  · apply Classical.byContradiction
    intro no
    simp only [_root_.not_or] at no
    exact three x y z (col v hv x y hx hy no.1) (col v hv x z hx hz no.2.1)
      (col v hv y z hy hz no.2.2)
  · apply Classical.byContradiction
    intro no
    simp only [_root_.not_or] at no
    exact three _ _ _ (row u hu i j k hj hk no.1) (row u hu i j l hj hl no.2.1)
      (row u hu i k l hk hl no.2.2)

theorem enum_five_mem : ∀ i : Fin 5, i ∈ five := by decide
theorem enum_five : Interpretations.Enum (Fin 5) := ⟨five,enum_five_mem⟩
theorem enum_label : Interpretations.Enum Label := ⟨cross five five,fun ⟨i,j⟩ =>
  mem_cross (enum_five_mem i) (enum_five_mem j)⟩

-- Panel (g) does not dominate the spokes graph, already at alphabet sizes (25,2,5,5).
theorem panelG_not_dominates_spokes :
    ∃ (α β γ δ : Type) (_ : DecidableEq α) (_ : DecidableEq β) (_ : DecidableEq γ)
      (_ : DecidableEq δ), Interpretations.Enum α ∧ Interpretations.Enum β ∧
      Interpretations.Enum γ ∧ Interpretations.Enum δ ∧
      ¬ Interpretations.LawIncl (spokes (K := K)) panelG α β γ δ :=
  ⟨Label,Bool,Fin 5,Fin 5,inferInstance,inferInstance,inferInstance,inferInstance,enum_label,
    Interpretations.enum_bool,enum_five,enum_five,fun h => swap_excluded (h swap swap_realized)⟩

end Figure32a.SwapLaw

-- Conjecture 2 of arXiv:2502.07891v3, stated for all marginalized DAGs (claim C20).
-- This block states the conjecture and checks the definitions. It does not decide it.
namespace Figure32a.Conjecture2
open Lean.Grind Both Paper Refute

-- A marginalized DAG on n visible nodes: an acyclic arrow relation and a simplicial
-- complex of node sets that may share a latent.
structure MDAG (n : Nat) where
  edge : Fin n → Fin n → Prop
  acyclic : ∃ rank : Fin n → Nat, ∀ i j, edge i j → rank i < rank j
  face : (Fin n → Prop) → Prop
  single : ∀ i, face fun j => j = i
  nonempty : ∀ S, face S → ∃ i, S i
  down : ∀ S T, face S → (∀ i, T i → S i) → (∃ i, T i) → face T

-- Expectation over m independent finite sources.
def expect {K : Type} [Field K] [LE K] :
    (m : Nat) → (Z : Fin m → Type) → ((l : Fin m) → Source K (Z l)) →
      (((l : Fin m) → Z l) → K) → K
  | 0, _, _, f => f fun l => l.elim0
  | m + 1, Z, s, f => (s 0).sum fun z =>
      expect m (fun l => Z l.succ) (fun l => s l.succ) fun r => f fun l => Fin.cases z r l

-- A causal model for G: finitely many independent finite latents, each read only by the
-- nodes of a face, and one function per node of its latents and its parents. Private
-- errors are the latents on one-node faces.
structure Mechanism {n : Nat} (K : Type) [Field K] [LE K] (G : MDAG n) (X : Fin n → Type) where
  m : Nat
  Z : Fin m → Type
  source : (l : Fin m) → Source K (Z l)
  reads : Fin m → Fin n → Prop
  is_face : ∀ l, G.face (reads l)
  f : (i : Fin n) → ((l : Fin m) → reads l i → Z l) → ((j : Fin n) → G.edge j i → X j) → X i

section
variable {K : Type} [Field K] [LE K] {n : Nat}

-- The chance that x solves every structural equation. As the arrows are acyclic, each
-- value of the latents has exactly one solution (`solution_exists`, `solution_unique`).
noncomputable def Mechanism.law {G : MDAG n} {X : Fin n → Type} (M : Mechanism K G X)
    (x : (i : Fin n) → X i) : K :=
  expect M.m M.Z M.source fun z => ind (∀ i, M.f i (fun l _ => z l) (fun j _ => x j) = x i)

def Realizes (K : Type) [Field K] [LE K] (G : MDAG n) (X : Fin n → Type)
    (p : ((i : Fin n) → X i) → K) : Prop :=
  ∃ M : Mechanism K G X, ∀ x, M.law x = p x

-- Observational dominance: at all finite alphabets, every law of H is a law of G.
def Dominates (K : Type) [Field K] [LE K] (G H : MDAG n) : Prop :=
  ∀ X : Fin n → Type, (∀ i, Interpretations.Enum (X i)) →
    ∀ p, Realizes K H X p → Realizes K G X p

def Equivalent (K : Type) [Field K] [LE K] (G H : MDAG n) : Prop :=
  Dominates K G H ∧ Dominates K H G

def Strict (K : Type) [Field K] [LE K] (G H : MDAG n) : Prop :=
  Dominates K G H ∧ ¬ Dominates K H G

-- Structural dominance: H arises from G by removing arrows and faces.
def Structural (G H : MDAG n) : Prop :=
  (∀ i j, H.edge i j → G.edge i j) ∧ ∀ S, H.face S → G.face S

-- A sequence in which each step is an equivalence or a structural dominance.
inductive Chain (K : Type) [Field K] [LE K] : MDAG n → MDAG n → Prop where
  | refl (G) : Chain K G G
  | equivalent {G H J} : Equivalent K G H → Chain K H J → Chain K G J
  | structural {G H J} : Structural G H → Chain K H J → Chain K G J

-- Conjecture 2 at n visible nodes, and in general, over an ordered field K. The order
-- instances are required because without them there may be no sources at all, and the
-- statement would hold for no good reason. The paper uses the real numbers; no
-- equivalence between different fields is claimed. Latents are finite here, while the
-- paper allows any latents and cites a reduction to finite ones, not formalized here.
def Conjecture2At (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] (n : Nat) : Prop :=
  ∀ G H : MDAG n, Strict K G H → Chain K G H

def Conjecture2 (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] : Prop := ∀ n, Conjecture2At K n

-- Checks of the definitions.

theorem dominates_refl (G : MDAG n) : Dominates K G G := fun _ _ _ h => h

theorem dominates_trans {G H J : MDAG n} (a : Dominates K G H) (b : Dominates K H J) :
    Dominates K G J := fun X e p h => a X e p (b X e p h)

-- Lemma 3 of the paper: structural dominance implies observational dominance.
theorem structural_dominates {G H : MDAG n} (s : Structural G H) : Dominates K G H := by
  rintro X _ p ⟨M,hM⟩
  exact ⟨⟨M.m,M.Z,M.source,M.reads,fun l => s.2 _ (M.is_face l),
    fun i z x => M.f i z fun j e => x j (s.1 j i e)⟩,hM⟩

-- The converse of the conjecture holds: every chain gives a dominance.
theorem chain_dominates {G H : MDAG n} (c : Chain K G H) : Dominates K G H := by
  induction c with
  | refl G => exact dominates_refl G
  | equivalent e _ ih => exact dominates_trans e.1 ih
  | structural s _ ih => exact dominates_trans (structural_dominates s) ih

-- So the conjecture says exactly that dominance and chains coincide.
theorem conjecture2_iff [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] : Conjecture2At K n ↔
    ∀ G H : MDAG n, Dominates K G H ↔ Chain K G H := by
  constructor
  · intro h G H
    refine ⟨fun d => ?_,chain_dominates⟩
    by_cases b : Dominates K H G
    · exact .equivalent ⟨d,b⟩ (.refl H)
    · exact h G H ⟨d,b⟩
  · exact fun h G H s => (h G H).mp s.1

-- What a refutation needs: a dominance with no chain.
theorem refutes [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {G H : MDAG n} (d : Dominates K G H) (c : ¬ Chain K G H) :
    ¬ Conjecture2 K := fun h => c ((conjecture2_iff.mp (h n) G H).mp d)

-- The structural equations determine the visible values.
theorem solution_unique {G : MDAG n} {X : Fin n → Type} (M : Mechanism K G X)
    (z : (l : Fin M.m) → M.Z l) (x y : (i : Fin n) → X i)
    (hx : ∀ i, M.f i (fun l _ => z l) (fun j _ => x j) = x i)
    (hy : ∀ i, M.f i (fun l _ => z l) (fun j _ => y j) = y i) : x = y := by
  obtain ⟨rank,h⟩ := G.acyclic
  have key : ∀ r i, rank i < r → x i = y i := by
    intro r
    induction r with
    | zero => intro i hi; omega
    | succ r ih =>
      intro i hi
      rw [← hx i,← hy i]
      congr 1
      funext j e
      exact ih j (by have := h j i e; omega)
  funext i
  exact key _ i (Nat.lt_succ_self _)

theorem bounded : ∀ {n : Nat} (rank : Fin n → Nat), ∃ b, ∀ i, rank i < b
  | 0, _ => ⟨0,fun i => i.elim0⟩
  | n + 1, rank => by
    obtain ⟨b,h⟩ := bounded fun i : Fin n => rank i.succ
    refine ⟨b + rank 0 + 1,fun i => ?_⟩
    refine Fin.cases (by omega) (fun j => ?_) i
    have := h j; omega

theorem solution_exists {G : MDAG n} {X : Fin n → Type} (M : Mechanism K G X)
    (z : (l : Fin M.m) → M.Z l) :
    ∃ x : (i : Fin n) → X i, ∀ i, M.f i (fun l _ => z l) (fun j _ => x j) = x i := by
  obtain ⟨rank,h⟩ := G.acyclic
  have ne : ∀ r i, rank i < r → Nonempty (X i) := by
    intro r
    induction r with
    | zero => intro i hi; omega
    | succ r ih =>
      intro i hi
      have p : ∀ j, G.edge j i → Nonempty (X j) :=
        fun j e => ih j (by have := h j i e; omega)
      exact ⟨M.f i (fun l _ => z l) fun j e => Classical.choice (p j e)⟩
  have key : ∀ r, ∃ x : (i : Fin n) → X i, ∀ i, rank i < r →
      M.f i (fun l _ => z l) (fun j _ => x j) = x i := by
    intro r
    induction r with
    | zero => exact ⟨fun i => Classical.choice (ne _ i (Nat.lt_succ_self _)),fun i hi => by omega⟩
    | succ r ih =>
      obtain ⟨x,hx⟩ := ih
      let y : (i : Fin n) → X i := fun i =>
        if rank i < r then x i else M.f i (fun l _ => z l) fun j _ => x j
      refine ⟨y,fun i hi => ?_⟩
      have e : (fun (j : Fin n) (_ : G.edge j i) => y j) = fun j _ => x j := by
        funext j e
        have : rank j < r := by have := h j i e; omega
        simp only [y,this,if_true]
      rw [e]
      by_cases q : rank i < r
      · simp only [y,q,if_true]; exact hx i q
      · simp only [y,q,if_false]
  obtain ⟨b,hb⟩ := bounded rank
  obtain ⟨x,hx⟩ := key b
  exact ⟨x,fun i => hx i (hb i)⟩

theorem expect_one : ∀ (m : Nat) (Z : Fin m → Type) (s : (l : Fin m) → Source K (Z l)),
    expect m Z s (fun _ => 1) = 1
  | 0, _, _ => rfl
  | m + 1, Z, s => by
    simp only [expect,expect_one m]
    exact sum_one _

end
end Figure32a.Conjecture2

-- Panel (g) and the spokes graph as marginalized DAGs, and claim C22 in the terms of
-- Conjecture 2. Nodes 0, 1, 2, 3 are a, b, c, d.
namespace Figure32a.Conjecture2
open Lean.Grind Both Paper Refute SwapLaw

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

theorem four {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ i
    have e : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases e i with rfl | rfl | rfl | rfl <;> assumption

-- The arrows a→b, b→c, b→d, c→d.
def gEdge (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)

-- Nonempty subsets of three given node sets, each given by its missing nodes.
def under (F G H : Fin 4 → Prop) (S : Fin 4 → Prop) : Prop :=
  (∃ i, S i) ∧ ((∀ i, S i → F i) ∨ (∀ i, S i → G i) ∨ (∀ i, S i → H i))

theorem under_down {F G H S T : Fin 4 → Prop} (s : under F G H S) (t : ∀ i, T i → S i)
    (ne : ∃ i, T i) : under F G H T :=
  ⟨ne,s.2.imp (fun h i q => h i (t i q)) (Or.imp (fun h i q => h i (t i q))
    fun h i q => h i (t i q))⟩

-- Panel (g): latents {a,d}, {a,c}, {b,c,d}.
def panelGraph : MDAG 4 where
  edge := gEdge
  acyclic := ⟨fun i => i.val,by unfold gEdge; decide⟩
  face := under (fun i => i = 0 ∨ i = 3) (fun i => i = 0 ∨ i = 2) (fun i => i ≠ 0)
  single i := by
    refine ⟨⟨i,rfl⟩,?_⟩
    by_cases h : i = 0
    · exact .inl fun j e => .inl (e.trans h)
    · exact .inr (.inr fun j e => e ▸ h)
  nonempty _ h := h.1
  down _ _ := under_down

-- The spokes graph: no arrows, latents {a,b}, {a,c}, {a,d}.
def spokesGraph : MDAG 4 where
  edge _ _ := False
  acyclic := ⟨fun _ => 0,fun _ _ h => h.elim⟩
  face := under (fun i => i = 0 ∨ i = 1) (fun i => i = 0 ∨ i = 2) (fun i => i = 0 ∨ i = 3)
  single i := by
    refine ⟨⟨i,rfl⟩,?_⟩
    have e : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases e i with rfl | rfl | rfl | rfl
    · exact .inl fun j e => .inl e
    · exact .inl fun j e => .inr e
    · exact .inr (.inl fun j e => .inr e)
    · exact .inr (.inr fun j e => .inr e)
  nonempty _ h := h.1
  down _ _ := under_down

-- Four alphabets, and four values, indexed by the nodes.
def vis (α β γ δ : Type) : Fin 4 → Type
  | 0 => α
  | 1 => β
  | 2 => γ
  | 3 => δ

def tup {α β γ δ : Type} (a : α) (b : β) (c : γ) (d : δ) : (i : Fin 4) → vis α β γ δ i
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

section product

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_map' {X Y : Type} (p : Y → K) (g : X → Y) (xs : List X) (f : Y → K) :
    weighted p (xs.map g) f = weighted (fun x => p (g x)) xs fun x => f (g x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,weighted,ih]

def glue {m : Nat} {Z : Fin (m + 1) → Type} (x : Z 0 × ((l : Fin m) → Z l.succ)) :
    (l : Fin (m + 1)) → Z l := fun l => Fin.cases x.1 x.2 l

-- All latents of a mechanism as one source.
def joint : (m : Nat) → (Z : Fin m → Type) → ((l : Fin m) → Source K (Z l)) →
    Source K ((l : Fin m) → Z l)
  | 0, _, _ => ⟨[fun l => l.elim0],fun _ => 1,fun _ => by grind,by simp only [weighted]; grind⟩
  | m + 1, Z, s =>
    let t := prod (s 0) (joint m (fun l => Z l.succ) fun l => s l.succ)
    ⟨t.states.map glue,fun r => t.prob (r 0,fun l => r l.succ),fun _ => t.nn _,by
      rw [weighted_map']; exact t.total⟩

theorem joint_succ (m : Nat) (Z : Fin (m + 1) → Type) (s : (l : Fin (m + 1)) → Source K (Z l))
    (f : ((l : Fin (m + 1)) → Z l) → K) : (joint (m + 1) Z s).sum f =
      (s 0).sum fun z => (joint m (fun l => Z l.succ) fun l => s l.succ).sum fun r =>
        f (glue (z,r)) := by
  exact (weighted_map' _ _ _ _).trans (sum_prod _ _ fun z => f (glue z))

theorem joint_expect : ∀ (m : Nat) (Z : Fin m → Type) (s : (l : Fin m) → Source K (Z l))
    (f : ((l : Fin m) → Z l) → K), (joint m Z s).sum f = expect m Z s f
  | 0, _, _, f => by simp only [joint,Source.sum,weighted,expect]; grind
  | m + 1, Z, s, f => by
    rw [joint_succ]
    simp only [expect,joint_expect m]
    rfl

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_comm {X Y : Type} (s : Source K X) (t : Source K Y) (f : X → Y → K) :
    (s.sum fun x => t.sum fun y => f x y) = t.sum fun y => s.sum fun x => f x y := by
  unfold Source.sum
  induction s.states with
  | nil =>
    simp only [weighted]
    exact (sum_const t 0).symm
  | cons x xs ih =>
    simp only [weighted]
    rw [ih]
    exact ((sum_add t _ _).trans (by rw [sum_mul]; rfl)).symm

-- Reading each latent from one of two independent copies changes nothing.
theorem two_copies : ∀ (m : Nat) (Z : Fin m → Type) (s : (l : Fin m) → Source K (Z l))
    (c : Fin m → Bool) (f : ((l : Fin m) → Z l) → K),
    ((joint m Z s).sum fun u => (joint m Z s).sum fun v => f fun l => if c l then u l else v l) =
      (joint m Z s).sum f
  | 0, Z, s, c, f => by
    have e : ∀ x y : (l : Fin 0) → Z l, x = y := fun x y => funext fun l => l.elim0
    have h : ∀ u v : (l : Fin 0) → Z l, f (fun l => if c l then u l else v l) = f u :=
      fun u v => congrArg f (e _ _)
    simp only [h,sum_const]
  | m + 1, Z, s, c, f => by
    have ih := two_copies m (fun l => Z l.succ) (fun l => s l.succ) fun l => c l.succ
    have g : ∀ (x y : Z 0) (r t : (l : Fin m) → Z l.succ),
        (fun l => if c l then glue (Z := Z) (x,r) l else glue (y,t) l) =
        glue (if c 0 then x else y,fun l => if c l.succ then r l else t l) := by
      intro x y r t
      funext l
      refine Fin.cases rfl (fun _ => rfl) l
    simp only [joint_succ,g]
    have step : ∀ x, ((joint m (fun l => Z l.succ) fun l => s l.succ).sum fun r =>
        (s 0).sum fun y => (joint m (fun l => Z l.succ) fun l => s l.succ).sum fun t =>
          f (glue (if c 0 then x else y,fun l => if c l.succ then r l else t l))) =
        (s 0).sum fun y => (joint m (fun l => Z l.succ) fun l => s l.succ).sum fun r =>
          f (glue (if c 0 then x else y,r)) := by
      intro x
      rw [sum_comm]
      congr 1
      funext y
      exact ih fun r => f (glue (if c 0 then x else y,r))
    simp only [step]
    cases c 0
    · simp only [Bool.false_eq_true,if_false,sum_const]
    · simp only [if_true,sum_const]

end product

-- Every law of the marginalized DAG of panel (g) is a law of the panel (g) model used
-- in the exclusion proofs.
theorem to_panelG {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] {p : ((i : Fin 4) → vis α β γ δ i) → K}
    (h : Realizes K panelGraph (vis α β γ δ) p) :
    panelG α β γ δ fun x => p (tup x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  classical
  obtain ⟨M,hM⟩ := h
  -- cu: read from the {a,d} copy. cv: read from the {a,c} copy. Otherwise {b,c,d}.
  let cu : Fin M.m → Bool := fun l => decide (∀ i, M.reads l i → i = 0 ∨ i = 3)
  let cv : Fin M.m → Bool := fun l => decide (∀ i, M.reads l i → i = 0 ∨ i = 2)
  let mix : ((l : Fin M.m) → M.Z l) → ((l : Fin M.m) → M.Z l) → ((l : Fin M.m) → M.Z l) →
    (l : Fin M.m) → M.Z l := fun u v w l => if cu l then u l else if cv l then v l else w l
  have face : ∀ l, cu l = false → cv l = false → ¬ M.reads l 0 := by
    intro l h1 h2 h0
    rcases (M.is_face l).2 with f | f | f
    · exact absurd (decide_eq_true f) (by rw [show decide _ = cu l from rfl,h1]; decide)
    · exact absurd (decide_eq_true f) (by rw [show decide _ = cv l from rfl,h2]; decide)
    · exact f 0 h0 rfl
  let J := joint M.m M.Z M.source
  let A : ((l : Fin M.m) → M.Z l) → ((l : Fin M.m) → M.Z l) → Unit → α := fun u v _ =>
    M.f 0 (fun l _ => mix u v u l) fun j e => absurd e (by revert j; unfold panelGraph gEdge; decide)
  let B : α → ((l : Fin M.m) → M.Z l) → Unit → β := fun a w _ =>
    M.f 1 (fun l _ => w l) fun j e =>
      (show j = 0 by revert e; revert j; unfold panelGraph gEdge; decide) ▸ a
  let C : β → ((l : Fin M.m) → M.Z l) → ((l : Fin M.m) → M.Z l) → Unit → γ := fun b v w _ =>
    M.f 2 (fun l _ => mix w v w l) fun j e =>
      (show j = 1 by revert e; revert j; unfold panelGraph gEdge; decide) ▸ b
  let D : β → γ → ((l : Fin M.m) → M.Z l) → ((l : Fin M.m) → M.Z l) → Unit → δ :=
    fun b c u w _ => M.f 3 (fun l _ => mix u w w l) fun j e =>
      if h : j = 1 then h ▸ b else
        (show j = 2 by revert h; revert e; revert j; unfold panelGraph gEdge; decide) ▸ c
  let N : PanelG K α β γ δ := ⟨_,_,_,Unit,Unit,Unit,Unit,J,J,J,ThreeNode.unit,ThreeNode.unit,
    ThreeNode.unit,ThreeNode.unit,A,B,C,D⟩
  refine ⟨N,?_⟩
  rintro ⟨a,b,c,d⟩
  have key : ∀ u v w, (N.out w () u () () v () = (a,b,c,d)) ↔
      ∀ i, M.f i (fun l _ => mix u v w l) (fun j _ => tup a b c d j) = tup a b c d i := by
    intro u v w
    have h0 : M.f 0 (fun l _ => mix u v w l) (fun j _ => tup a b c d j) = A u v () := by
      show _ = M.f 0 _ _
      congr 1
      · funext l r
        simp only [mix]
        cases h1 : cu l <;> cases h2 : cv l <;> simp
        exact absurd r (face l h1 h2)
      · funext j e
        exact absurd e (by revert j; unfold panelGraph gEdge; decide)
    have h1 : M.f 1 (fun l _ => mix u v w l) (fun j _ => tup a b c d j) = B a w () := by
      show _ = M.f 1 _ _
      congr 1
      · funext l r
        have n1 : cu l = false := decide_eq_false fun f => absurd (f 1 r) (by decide)
        have n2 : cv l = false := decide_eq_false fun f => absurd (f 1 r) (by decide)
        simp [mix,n1,n2]
      · funext j e
        have q : j = 0 := by revert e; revert j; unfold panelGraph gEdge; decide
        subst q; rfl
    have h2 : M.f 2 (fun l _ => mix u v w l) (fun j _ => tup a b c d j) = C b v w () := by
      show _ = M.f 2 _ _
      congr 1
      · funext l r
        have n1 : cu l = false := decide_eq_false fun f => absurd (f 2 r) (by decide)
        simp [mix,n1]
      · funext j e
        have q : j = 1 := by revert e; revert j; unfold panelGraph gEdge; decide
        subst q; rfl
    have h3 : M.f 3 (fun l _ => mix u v w l) (fun j _ => tup a b c d j) = D b c u w () := by
      show _ = M.f 3 _ _
      congr 1
      · funext l r
        have n2 : cv l = false := decide_eq_false fun f => absurd (f 3 r) (by decide)
        simp [mix,n2]
      · funext j e
        by_cases q : j = 1
        · subst q; rfl
        · have q' : j = 2 := by revert q; revert e; revert j; unfold panelGraph gEdge; decide
          subst q'; rfl
    rw [four,h0,h1,h2,h3]
    show (A u v (),B (A u v ()) w (),C (B (A u v ()) w ()) v w (),
      D (B (A u v ()) w ()) (C (B (A u v ()) w ()) v w ()) u w ()) = (a,b,c,d) ↔
      A u v () = a ∧ B a w () = b ∧ C b v w () = c ∧ D b c u w () = d
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨e0,e1,e2,e3⟩
      rw [e0] at e1 e2 e3; rw [e1] at e2 e3; rw [e2] at e3
      exact ⟨e0,e1,e2,e3⟩
    · rintro ⟨e0,e1,e2,e3⟩
      rw [e0,e1,e2]; exact ⟨rfl,rfl,rfl,e3⟩
  have lhs : N.law (a,b,c,d) = J.sum fun w => J.sum fun u => J.sum fun v =>
      ind (N.out w () u () () v () = (a,b,c,d)) := by
    show (J.sum fun w => ThreeNode.unit.sum fun _ => J.sum fun u => ThreeNode.unit.sum fun _ =>
      ThreeNode.unit.sum fun _ => J.sum fun v => ThreeNode.unit.sum fun _ =>
        if N.out w () u () () v () = (a,b,c,d) then (1:K) else 0) = _
    simp only [unit_sum,ite_ind]
  rw [lhs]
  show _ = p (tup a b c d)
  rw [← hM (tup a b c d)]
  simp only [key]
  let F : ((l : Fin M.m) → M.Z l) → K := fun z =>
    ind (∀ i, M.f i (fun l _ => z l) (fun j _ => tup a b c d j) = tup a b c d i)
  show (J.sum fun w => J.sum fun u => J.sum fun v => F (mix u v w)) = expect _ _ _ F
  rw [← joint_expect,sum_comm]
  have inner : ∀ u, (J.sum fun w => J.sum fun v => F (mix u v w)) =
      J.sum fun z => F fun l => if cu l then u l else z l := by
    intro u
    rw [sum_comm]
    exact two_copies _ _ _ cv fun z => F fun l => if cu l then u l else z l
  simp only [inner]
  exact two_copies _ _ _ cu F

theorem tuple_iff {α β γ δ : Type} (a a' : α) (b b' : β) (c c' : γ) (d d' : δ) :
    (a',b',c',d') = (a,b,c,d) ↔ a' = a ∧ b' = b ∧ c' = c ∧ d' = d := by
  simp only [Prod.mk.injEq]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_rotate {X Y Z : Type} (s : Source K X) (t : Source K Y) (r : Source K Z)
    (f : X → Y → Z → K) : (s.sum fun x => t.sum fun y => r.sum fun z => f x y z) =
      r.sum fun z => s.sum fun x => t.sum fun y => f x y z := by
  have e : (fun x => t.sum fun y => r.sum fun z => f x y z) =
      fun x => r.sum fun z => t.sum fun y => f x y z := funext fun _ => sum_comm _ _ _
  rw [e,sum_comm]

-- Every law of the spokes model is a law of the marginalized DAG.
theorem from_spokes {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] {q : α × β × γ × δ → K} (h : spokes α β γ δ q) :
    Realizes K spokesGraph (vis α β γ δ) fun x => q (x 0,x 1,x 2,x 3) := by
  obtain ⟨m,hm⟩ := h
  let Z : Fin 3 → Type := fun
    | 0 => m.P × m.EA × m.EB
    | 1 => m.Q × m.EC
    | 2 => m.R × m.ED
  let src : (l : Fin 3) → Source K (Z l) := fun
    | 0 => prod m.p (prod m.ea m.eb)
    | 1 => prod m.q m.ec
    | 2 => prod m.r m.ed
  let reads : Fin 3 → Fin 4 → Prop := fun l i => i = 0 ∨ i.val = l.val + 1
  let f : (i : Fin 4) → ((l : Fin 3) → reads l i → Z l) →
      ((j : Fin 4) → spokesGraph.edge j i → vis α β γ δ j) → vis α β γ δ i := fun
    | 0 => fun z _ => m.A (z 0 (.inl rfl)).1 (z 1 (.inl rfl)).1 (z 2 (.inl rfl)).1
        (z 0 (.inl rfl)).2.1
    | 1 => fun z _ => m.B (z 0 (.inr rfl)).1 (z 0 (.inr rfl)).2.2
    | 2 => fun z _ => m.C (z 1 (.inr rfl)).1 (z 1 (.inr rfl)).2
    | 3 => fun z _ => m.D (z 2 (.inr rfl)).1 (z 2 (.inr rfl)).2
  have faces : ∀ l, spokesGraph.face (reads l) := by
    intro l
    refine ⟨⟨0,.inl rfl⟩,?_⟩
    show (∀ i : Fin 4, (i = 0 ∨ i.val = l.val + 1) → (i = 0 ∨ i = 1)) ∨
      (∀ i : Fin 4, (i = 0 ∨ i.val = l.val + 1) → (i = 0 ∨ i = 2)) ∨
      (∀ i : Fin 4, (i = 0 ∨ i.val = l.val + 1) → (i = 0 ∨ i = 3))
    revert l; decide
  refine ⟨⟨3,Z,src,reads,faces,f⟩,fun x => ?_⟩
  show _ = q (x 0,x 1,x 2,x 3)
  rw [← hm]
  have lhs : Mechanism.law ⟨3,Z,src,reads,faces,f⟩ x =
      m.p.sum fun p => m.ea.sum fun i => m.eb.sum fun j => m.q.sum fun q => m.ec.sum fun k =>
        m.r.sum fun r => m.ed.sum fun l =>
          ind ((m.A p q r i,m.B p j,m.C q k,m.D r l) = (x 0,x 1,x 2,x 3)) := by
    show ((prod m.p (prod m.ea m.eb)).sum fun z0 => (prod m.q m.ec).sum fun z1 =>
      (prod m.r m.ed).sum fun z2 => ind (∀ i, _)) = _
    simp only [sum_prod]
    refine congrArg _ (funext fun p => congrArg _ (funext fun i => congrArg _ (funext fun j =>
      congrArg _ (funext fun q => congrArg _ (funext fun k => congrArg _ (funext fun r =>
        congrArg _ (funext fun l => ?_)))))))
    refine congrArg ind (propext ?_)
    rw [four]
    exact (tuple_iff (x 0 : α) _ (x 1 : β) _ (x 2 : γ) _ (x 3 : δ) _).symm
  rw [lhs]
  simp only [Spokes.law,ite_ind]
  refine congrArg _ (funext fun p => ?_)
  rw [sum_rotate m.q m.r m.ea]
  refine congrArg _ (funext fun i => ?_)
  rw [sum_rotate m.q m.r m.eb]
  refine congrArg _ (funext fun j => congrArg _ (funext fun q => ?_))
  exact sum_comm _ _ _

-- Claim C22 for marginalized DAGs: panel (g) does not observationally dominate the
-- spokes graph. So this pair is no counterexample to Conjecture 2.
theorem panelGraph_not_dominates : ¬ Dominates K panelGraph spokesGraph := by
  intro h
  have e : ∀ i, Interpretations.Enum (vis Label Bool (Fin 5) (Fin 5) i) :=
    four.mpr ⟨enum_label,Interpretations.enum_bool,enum_five,enum_five⟩
  exact swap_excluded (to_panelG (h _ e _ (from_spokes swap_realized)))

end Figure32a.Conjecture2

-- Claim C24: a necessary condition for the laws of the marginalized DAG X4 with arrows
-- c→a, d→a, c→b, d→b, c→d and latents {b,c}, {b,d}, {a,c,d}, and four graphs that X4
-- therefore does not dominate. Nodes 0, 1, 2, 3 are a, b, c, d.
namespace Figure32a.Matching
open Lean.Grind Both Paper Refute SwapLaw Conjecture2

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

-- A marginalized DAG on four nodes from its arrows and its latent groups.
def graph (E : List (Fin 4 × Fin 4)) (F : List (List (Fin 4))) (rank : Fin 4 → Nat)
    (h : ∀ i j, (i,j) ∈ E → rank i < rank j) : MDAG 4 where
  edge i j := (i,j) ∈ E
  acyclic := ⟨rank,h⟩
  face S := (∃ i, S i) ∧ ((∃ i, ∀ j, S j → j = i) ∨ ∃ T ∈ F, ∀ j, S j → j ∈ T)
  single i := ⟨⟨i,rfl⟩,.inl ⟨i,fun _ h => h⟩⟩
  nonempty _ h := h.1
  down _ _ h t ne := ⟨ne,h.2.imp (fun ⟨i,q⟩ => ⟨i,fun j s => q j (t j s)⟩)
    fun ⟨T,m,q⟩ => ⟨T,m,fun j s => q j (t j s)⟩⟩

def x4 : MDAG 4 := graph [(2,0),(3,0),(2,1),(3,1),(2,3)] [[1,2],[1,3],[0,2,3]]
  (fun | 0 => 2 | 1 => 2 | 2 => 0 | 3 => 1) (by decide)

section core
variable {P Q R : Type} (sp : Source K P) (sq : Source K Q) (sr : Source K R)

theorem chance (s : Source K P) (A : P → Prop) :
    0 ≤ s.sum (fun z => (ind (A z) : K)) ∧ s.sum (fun z => (ind (A z) : K)) ≤ 1 := by
  refine ⟨sum_ind_nonneg _ _ fun _ => ind_nonneg _,?_⟩
  have := sum_le s (fun z => (ind (A z) : K)) (fun _ => 1) fun z _ => ind_le_one _
  rw [sum_const] at this; exact this

theorem disjoint (s : Source K P) (A B : P → Prop) (h : ∀ z, Live s z → ¬ (A z ∧ B z)) :
    s.sum (fun z => (ind (A z) : K)) + s.sum (fun z => ind (B z)) ≤ 1 := by
  rw [← sum_add,← sum_one s]
  refine sum_le _ _ _ fun z hz => ?_
  by_cases a : A z
  · rw [ind_true a,ind_false fun b => h z hz ⟨a,b⟩]; grind
  · rw [ind_false a]
    have : (ind (B z) : K) ≤ 1 := ind_le_one _
    grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_times (f g : R → K) :
    sr.sum f * sr.sum g = sr.sum fun x => sr.sum fun y => f x * g y := by
  simp only [sum_mul,sum_mul_right]

-- Two rows on different sides of the matching meet in p or in q, but not in both.
theorem cell (x y a b : K) (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (a1 : a ≤ 1) (b1 : b ≤ 1) (h : x + y ≤ 1 ∨ a + b ≤ 1) :
    x * a * y + x * (y * b) ≤ x * y + (1 - x) * (1 - y) := by
  have xy := OrderedRing.mul_nonneg x0 y0
  have uv := OrderedRing.mul_nonneg (by grind : 0 ≤ 1 - x) (by grind : 0 ≤ 1 - y)
  have e1 : x * a * y + x * (y * b) = x * y * (a + b) := by grind
  have e2 : (1 - x) * (1 - y) = 1 - x - y + x * y := by grind
  rw [e1]
  rw [e2] at uv ⊢
  rcases h with h | h
  · have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : a + b ≤ 2) xy
    generalize x * y * (a + b) = t at *
    generalize x * y = m at *
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left h xy
    generalize x * y * (a + b) = t at *
    generalize x * y = m at *
    grind

-- The matching inequality for three independent sources. S is the event c = g, T the
-- event d = t given c = g, and α, β say on which side of the matching a and b are.
theorem core (S : P → R → Prop) (T : Q → R → Prop) (α : R → Prop) (β : P → Q → Prop)
    (h : ∀ p q r, Live sp p → Live sq q → Live sr r → S p r → T q r → (α r ↔ β p q))
    (s E0 E1 : K)
    (hs : s = sr.sum fun r => sp.sum fun p => ind (S p r))
    (h0 : E0 = sr.sum fun r => ind (α r) *
      ((sp.sum fun p => ind (S p r)) * sq.sum fun q => ind (T q r)))
    (h1 : E1 = sr.sum fun r => ind (¬ α r) *
      ((sp.sum fun p => ind (S p r)) * sq.sum fun q => ind (T q r))) :
    ∃ m, E0 ≤ m ∧ E1 ≤ s - m ∧
      E0 * (s - m) + E1 * m ≤ (1 - s) * (1 - s) / 4 + m * (s - m) := by
  let σ : R → K := fun r => sp.sum fun p => ind (S p r)
  let τ : R → K := fun r => sq.sum fun q => ind (T q r)
  let f : R → K := fun r => ind (α r)
  let g : R → K := fun r => ind (¬ α r)
  have hσ : ∀ r, 0 ≤ σ r ∧ σ r ≤ 1 := fun r => chance sp _
  have hτ : ∀ r, 0 ≤ τ r ∧ τ r ≤ 1 := fun r => chance sq _
  have fg : ∀ r, f r + g r = 1 := by
    intro r
    by_cases a : α r
    · show ind _ + ind _ = _
      rw [ind_true a,ind_false fun n => n a]; grind
    · show ind _ + ind _ = _
      rw [ind_false a,ind_true a]; grind
  have less : ∀ w : R → K, (∀ r, 0 ≤ w r) →
      sr.sum (fun r => w r * (σ r * τ r)) ≤ sr.sum fun r => w r * σ r := by
    intro w hw
    refine sum_le _ _ _ fun r _ => OrderedRing.mul_le_mul_of_nonneg_left ?_ (hw r)
    have := OrderedRing.mul_le_mul_of_nonneg_left (hτ r).2 (hσ r).1
    grind
  have split : sr.sum (fun r => f r * σ r) + sr.sum (fun r => g r * σ r) = s := by
    rw [hs,← sum_add]
    refine sum_congr _ _ _ fun r _ => ?_
    show _ = σ r
    have := fg r
    have e : f r * σ r + g r * σ r = (f r + g r) * σ r := by grind
    rw [e,this]; grind
  have rest : sr.sum (fun r => f r * (1 - σ r)) + sr.sum (fun r => g r * (1 - σ r)) = 1 - s := by
    have t : sr.sum (fun r => f r * (1 - σ r) + g r * (1 - σ r)) + s = 1 := by
      rw [hs,← sum_add]
      refine (sum_congr _ _ (fun _ => 1) fun r _ => ?_).trans (sum_one sr)
      show _ + σ r = 1
      have := fg r
      have e : f r * (1 - σ r) + g r * (1 - σ r) = (f r + g r) * (1 - σ r) := by grind
      rw [e,this]; grind
    rw [← sum_add]; grind
  have main : sr.sum (fun r => f r * (σ r * τ r)) * sr.sum (fun r => g r * σ r) +
      sr.sum (fun r => f r * σ r) * sr.sum (fun r => g r * (σ r * τ r)) ≤
      sr.sum (fun r => f r * σ r) * sr.sum (fun r => g r * σ r) +
      sr.sum (fun r => f r * (1 - σ r)) * sr.sum (fun r => g r * (1 - σ r)) := by
    simp only [sum_times,← sum_add]
    refine sum_le _ _ _ fun r hr => sum_le _ _ _ fun r' hr' => ?_
    by_cases a : α r
    · by_cases a' : α r'
      · have z : g r' = 0 := ind_false fun n => n a'
        rw [z]; grind
      · have u : f r = 1 := ind_true a
        have u' : g r' = 1 := ind_true a'
        have k : σ r + σ r' ≤ 1 ∨ τ r + τ r' ≤ 1 := by
          by_cases e : ∃ p, Live sp p ∧ S p r ∧ S p r'
          · obtain ⟨p,hp,s1,s2⟩ := e
            refine .inr (disjoint sq _ _ fun q hq ⟨t1,t2⟩ => a' ?_)
            exact (h p q r' hp hq hr' s2 t2).mpr ((h p q r hp hq hr s1 t1).mp a)
          · exact .inl (disjoint sp _ _ fun p hp ⟨s1,s2⟩ => e ⟨p,hp,s1,s2⟩)
        have := cell _ _ _ _ (hσ r).1 (hσ r).2 (hσ r').1 (hσ r').2 (hτ r).2 (hτ r').2 k
        rw [u,u']; grind
    · have z : f r = 0 := ind_false a
      rw [z]; grind
  have e0 : E0 = sr.sum fun r => f r * (σ r * τ r) := h0
  have e1 : E1 = sr.sum fun r => g r * (σ r * τ r) := h1
  have l0 := less f fun r => ind_nonneg _
  have l1 := less g fun r => ind_nonneg _
  rw [← e0] at main l0
  rw [← e1] at main l1
  refine ⟨sr.sum fun r => f r * σ r,l0,by grind,?_⟩
  have m1 : sr.sum (fun r => g r * σ r) = s - sr.sum fun r => f r * σ r := by grind
  have v1 : sr.sum (fun r => g r * (1 - σ r)) =
      1 - s - sr.sum fun r => f r * (1 - σ r) := by grind
  rw [m1,v1] at main
  generalize (sr.sum fun r => f r * σ r) = m at *
  generalize (sr.sum fun r => f r * (1 - σ r)) = u at *
  have sq : 0 ≤ (2 * u - (1 - s)) * (2 * u - (1 - s)) := by
    by_cases t : 0 ≤ 2 * u - (1 - s)
    · exact OrderedRing.mul_nonneg t t
    · have := OrderedRing.mul_nonneg (by grind : 0 ≤ -(2 * u - (1 - s)))
        (by grind : 0 ≤ -(2 * u - (1 - s)))
      grind
  have e : u * (1 - s - u) =
      (1 - s) * (1 - s) / 4 - (2 * u - (1 - s)) * (2 * u - (1 - s)) / 4 := by grind
  rw [e] at main
  generalize (2 * u - (1 - s)) * (2 * u - (1 - s)) = x at *
  generalize (1 - s) * (1 - s) = y at *
  have c : m * E1 = E1 * m := by grind
  rw [c] at main
  generalize E0 * (s - m) = z1 at *
  generalize E1 * m = z2 at *
  generalize m * (s - m) = z3 at *
  grind

end core

section reduction
variable {X : Fin 4 → Type}

theorem x4_ab : ∀ i j : Fin 4, i = 0 ∨ i = 1 → x4.edge j i → j ≠ 2 → j = 3 := by
  show ∀ i j : Fin 4, i = 0 ∨ i = 1 →
    (j,i) ∈ [((2:Fin 4),(0:Fin 4)),(3,0),(2,1),(3,1),(2,3)] → j ≠ 2 → j = 3
  decide

theorem x4_c : ∀ j : Fin 4, ¬ x4.edge j 2 := by
  show ∀ j : Fin 4, ¬ (j,2) ∈ [((2:Fin 4),(0:Fin 4)),(3,0),(2,1),(3,1),(2,3)]
  decide

theorem x4_d : ∀ j : Fin 4, x4.edge j 3 → j = 2 := by
  show ∀ j : Fin 4, (j,3) ∈ [((2:Fin 4),(0:Fin 4)),(3,0),(2,1),(3,1),(2,3)] → j = 2
  decide

-- Every law of X4 comes from three independent sources read by {b,c}, {b,d}, {a,c,d}.
theorem to_x4 {p : ((i : Fin 4) → X i) → K} (h : Realizes K x4 X p) :
    ∃ (Z : Type) (J : Source K Z) (A : X 2 → X 3 → Z → X 0) (B : X 2 → X 3 → Z → Z → X 1)
      (C : Z → Z → X 2) (D : X 2 → Z → Z → X 3), ∀ x, p x =
        J.sum fun u => J.sum fun v => J.sum fun w => ind (A (x 2) (x 3) w = x 0 ∧
          B (x 2) (x 3) u v = x 1 ∧ C u w = x 2 ∧ D (x 2) v w = x 3) := by
  classical
  obtain ⟨M,hM⟩ := h
  let cu : Fin M.m → Bool := fun l => decide (∀ i, M.reads l i → i = 1 ∨ i = 2)
  let cv : Fin M.m → Bool := fun l => decide (∀ i, M.reads l i → i = 1 ∨ i = 3)
  let mix : ((l : Fin M.m) → M.Z l) → ((l : Fin M.m) → M.Z l) → ((l : Fin M.m) → M.Z l) →
    (l : Fin M.m) → M.Z l := fun u v w l => if cu l then u l else if cv l then v l else w l
  have face : ∀ l, cu l = false → cv l = false → ¬ M.reads l 1 := by
    intro l h1 h2 r1
    have k1 : ¬ ∀ i, M.reads l i → i = 1 ∨ i = 2 := of_decide_eq_false h1
    have k2 : ¬ ∀ i, M.reads l i → i = 1 ∨ i = 3 := of_decide_eq_false h2
    rcases (M.is_face l).2 with ⟨i,f⟩ | ⟨T,m,f⟩
    · exact k1 fun j r => .inl ((f j r).trans (f 1 r1).symm)
    · have m' : T = [1,2] ∨ T = [1,3] ∨ T = [0,2,3] := by simpa using m
      rcases m' with rfl | rfl | rfl
      · exact k1 fun j r => by simpa using f j r
      · exact k2 fun j r => by simpa using f j r
      · exact absurd (f 1 r1) (by decide)
  let J := joint M.m M.Z M.source
  let A : X 2 → X 3 → ((l : Fin M.m) → M.Z l) → X 0 := fun c d w =>
    M.f 0 (fun l _ => w l) fun j e => if h : j = 2 then h ▸ c else
      x4_ab _ j (.inl rfl) e h ▸ d
  let B : X 2 → X 3 → ((l : Fin M.m) → M.Z l) → ((l : Fin M.m) → M.Z l) → X 1 := fun c d u v =>
    M.f 1 (fun l _ => mix u v u l) fun j e => if h : j = 2 then h ▸ c else
      x4_ab _ j (.inr rfl) e h ▸ d
  let C : ((l : Fin M.m) → M.Z l) → ((l : Fin M.m) → M.Z l) → X 2 := fun u w =>
    M.f 2 (fun l _ => mix u w w l) fun j e =>
      absurd e (x4_c j)
  let D : X 2 → ((l : Fin M.m) → M.Z l) → ((l : Fin M.m) → M.Z l) → X 3 := fun c v w =>
    M.f 3 (fun l _ => mix w v w l) fun j e =>
      x4_d j e ▸ c
  refine ⟨_,J,A,B,C,D,fun x => ?_⟩
  have key : ∀ u v w, (∀ i, M.f i (fun l _ => mix u v w l) (fun j _ => x j) = x i) ↔
      (A (x 2) (x 3) w = x 0 ∧ B (x 2) (x 3) u v = x 1 ∧ C u w = x 2 ∧ D (x 2) v w = x 3) := by
    intro u v w
    have pick : ∀ {i : Fin 4} (hi : i = 0 ∨ i = 1),
        ∀ (j : Fin 4) (e : x4.edge j i), x j = if h : j = 2 then h ▸ x 2 else
          x4_ab i j hi e h ▸ x 3 := by
      intro i hi j e
      by_cases q : j = 2
      · subst q; rfl
      · have q' : j = 3 := x4_ab i j hi e q
        subst q'; rfl
    have h0 : M.f 0 (fun l _ => mix u v w l) (fun j _ => x j) = A (x 2) (x 3) w := by
      show _ = M.f 0 _ _
      congr 1
      · funext l r
        have n1 : cu l = false := decide_eq_false fun f => absurd (f 0 r) (by decide)
        have n2 : cv l = false := decide_eq_false fun f => absurd (f 0 r) (by decide)
        simp [mix,n1,n2]
      · funext j e
        exact pick (.inl rfl) j e
    have h1 : M.f 1 (fun l _ => mix u v w l) (fun j _ => x j) = B (x 2) (x 3) u v := by
      show _ = M.f 1 _ _
      congr 1
      · funext l r
        simp only [mix]
        cases h1 : cu l <;> cases h2 : cv l <;> simp
        exact absurd r (face l h1 h2)
      · funext j e
        exact pick (.inr rfl) j e
    have h2 : M.f 2 (fun l _ => mix u v w l) (fun j _ => x j) = C u w := by
      show _ = M.f 2 _ _
      congr 1
      · funext l r
        have n2 : cv l = false := decide_eq_false fun f => absurd (f 2 r) (by decide)
        simp [mix,n2]
      · funext j e
        exact absurd e (x4_c j)
    have h3 : M.f 3 (fun l _ => mix u v w l) (fun j _ => x j) = D (x 2) v w := by
      show _ = M.f 3 _ _
      congr 1
      · funext l r
        have n1 : cu l = false := decide_eq_false fun f => absurd (f 3 r) (by decide)
        simp [mix,n1]
      · funext j e
        have q : j = 2 := x4_d j e
        subst q; rfl
    rw [four,h0,h1,h2,h3]
  simp only [← key]
  let F : ((l : Fin M.m) → M.Z l) → K := fun z => ind (∀ i, M.f i (fun l _ => z l)
    (fun j _ => x j) = x i)
  rw [← hM x]
  show expect _ _ _ F = J.sum fun u => J.sum fun v => J.sum fun w => F (mix u v w)
  have inner : ∀ u, (J.sum fun v => J.sum fun w => F (mix u v w)) =
      J.sum fun z => F fun l => if cu l then u l else z l :=
    fun u => two_copies _ _ _ cv fun z => F fun l => if cu l then u l else z l
  simp only [inner]
  exact ((two_copies _ _ _ cu F).trans (joint_expect _ _ _ F)).symm

end reduction

section masses
variable {X : Fin 4 → Type}

abbrev Point (X : Fin 4 → Type) := X 0 × X 1 × X 2 × X 3

def pt (x : Point X) : (i : Fin 4) → X i
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | 3 => x.2.2.2

-- The probability of an event, summed over a list of all points.
noncomputable def mass (xs : List (Point X)) (p : ((i : Fin 4) → X i) → K)
    (E : Point X → Prop) : K := lsum xs fun x => ind (E x) * p (pt x)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem no_pick {Y : Type} (xs : List Y) (y : Y) (f : Y → K) (h : y ∉ xs) :
    lsum xs (fun x => ind (y = x) * f x) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have t := ih fun m => h (List.mem_cons_of_mem _ m)
    have z : (ind (y = x) : K) = 0 := ind_false fun e => h (e ▸ List.mem_cons_self)
    simp only [lsum,weighted] at t ⊢
    rw [t,z]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pick {Y : Type} (xs : List Y) (nd : xs.Nodup) (y : Y) (f : Y → K) (h : y ∈ xs) :
    lsum xs (fun x => ind (y = x) * f x) = f y := by
  induction xs with
  | nil => exact absurd h (by simp)
  | cons x xs ih =>
    have nx := List.nodup_cons.mp nd
    by_cases e : y = x
    · subst e
      have t := no_pick (K := K) xs y f nx.1
      simp only [lsum,weighted] at t ⊢
      rw [t,ind_true trivial]; grind
    · have t := ih nx.2 ((List.mem_cons.mp h).resolve_left e)
      simp only [lsum,weighted] at t ⊢
      rw [t,ind_false e]; grind

-- The matching inequality for every law of X4, at every finite alphabet.
theorem matching_inequality {p : ((i : Fin 4) → X i) → K} (h : Realizes K x4 X p)
    (xs : List (Point X)) (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (g : X 2) (t : X 3)
    (α : X 0 → Prop) (β : X 1 → Prop)
    (match' : ∀ a b, 0 < p (pt (a,b,g,t)) → (α a ↔ β b)) :
    ∃ m, mass xs p (fun x => x.2.2 = (g,t) ∧ α x.1) ≤ m ∧
      mass xs p (fun x => x.2.2 = (g,t) ∧ ¬ α x.1) ≤ mass xs p (fun x => x.2.2.1 = g) - m ∧
      mass xs p (fun x => x.2.2 = (g,t) ∧ α x.1) * (mass xs p (fun x => x.2.2.1 = g) - m) +
        mass xs p (fun x => x.2.2 = (g,t) ∧ ¬ α x.1) * m ≤
      (1 - mass xs p fun x => x.2.2.1 = g) * (1 - mass xs p fun x => x.2.2.1 = g) / 4 +
        m * (mass xs p (fun x => x.2.2.1 = g) - m) := by
  obtain ⟨Z,J,A,B,C,D,hp⟩ := to_x4 h
  let out : Z → Z → Z → Point X := fun u v w =>
    (A (C u w) (D (C u w) v w) w,B (C u w) (D (C u w) v w) u v,C u w,D (C u w) v w)
  have hp' : ∀ x, p (pt x) = J.sum fun u => J.sum fun v => J.sum fun w =>
      ind (out u v w = x) := by
    rintro ⟨a,b,c,d⟩
    rw [hp]
    refine congrArg _ (funext fun u => congrArg _ (funext fun v => congrArg _ (funext fun w =>
      congrArg ind (propext ?_))))
    show (A c d w = a ∧ B c d u v = b ∧ C u w = c ∧ D c v w = d) ↔ _
    simp only [out,Prod.mk.injEq]
    constructor
    · rintro ⟨e0,e1,e2,e3⟩
      rw [e2,e3]; exact ⟨e0,e1,rfl,rfl⟩
    · rintro ⟨e0,e1,e2,e3⟩
      rw [e2] at e0 e1 e3; rw [e3] at e0 e1
      exact ⟨e0,e1,e2,e3⟩
  have mass_eq : ∀ E : Point X → Prop, mass xs p E =
      J.sum fun w => J.sum fun u => J.sum fun v => ind (E (out u v w)) := by
    intro E
    rw [← sum_rotate]
    have e : mass xs p E = lsum xs fun x => J.sum fun u => J.sum fun v => J.sum fun w =>
        ind (out u v w = x) * ind (E x) := by
      unfold mass
      refine congrArg _ (funext fun x => ?_)
      rw [hp']
      simp only [sum_mul_right]
      grind
    rw [e,lsum_swap]
    refine congrArg _ (funext fun u => ?_)
    rw [lsum_swap]
    refine congrArg _ (funext fun v => ?_)
    rw [lsum_swap]
    exact congrArg _ (funext fun w => pick xs nd _ _ (all _))
  have live : ∀ u v w, Live J u → Live J v → Live J w → 0 < p (pt (out u v w)) := by
    intro u v w hu hv hw
    rw [hp']
    have nn : ∀ P : Prop, (0:K) ≤ ind P := ind_nonneg
    refine (sum_live_iff J _ fun _ => sum_ind_nonneg _ _ fun _ =>
      sum_ind_nonneg _ _ fun _ => nn _).mpr ⟨u,hu,?_⟩
    refine (sum_live_iff J _ fun _ => sum_ind_nonneg _ _ fun _ => nn _).mpr ⟨v,hv,?_⟩
    exact (sum_live_iff J _ fun _ => nn _).mpr ⟨w,hw,ind_pos.mpr rfl⟩
  have part : ∀ γ : X 0 → Prop, mass xs p (fun x => x.2.2 = (g,t) ∧ γ x.1) =
      J.sum fun w => ind (γ (A g t w)) *
        ((J.sum fun u => ind (C u w = g)) * J.sum fun v => ind (D g v w = t)) := by
    intro γ
    rw [mass_eq]
    refine congrArg _ (funext fun w => ?_)
    have e : ∀ (k : K) (f h : Z → K), k * (J.sum f * J.sum h) =
        J.sum fun u => J.sum fun v => k * (f u * h v) := by
      intro k f h
      simp only [sum_mul,sum_mul_right]
    rw [e]
    refine congrArg _ (funext fun u => congrArg _ (funext fun v => ?_))
    show ind ((C u w,D (C u w) v w) = (g,t) ∧ γ (A (C u w) (D (C u w) v w) w)) = _
    by_cases c : C u w = g
    · rw [c]
      by_cases d : D g v w = t
      · rw [d,ind_true rfl,ind_true (P := t = t) rfl]
        by_cases k : γ (A g t w)
        · rw [ind_true k,ind_true ⟨rfl,k⟩]; grind
        · rw [ind_false k,ind_false fun z => k z.2]; grind
      · rw [ind_false d,ind_false fun z => d (congrArg Prod.snd z.1)]; grind
    · rw [ind_false c,ind_false fun z => c (congrArg Prod.fst z.1)]; grind
  refine core J J J (fun u w => C u w = g) (fun v w => D g v w = t) (fun w => α (A g t w))
    (fun u v => β (B g t u v)) ?_ _ _ _ ?_ (part α) (part fun a => ¬ α a)
  · intro u v w hu hv hw c d
    have l := live u v w hu hv hw
    have c' : C u w = g := c
    have d' : D g v w = t := d
    have o : out u v w = (A g t w,B g t u v,g,t) := by simp only [out,c',d']
    rw [o] at l
    exact match' _ _ l
  · rw [mass_eq]
    refine congrArg _ (funext fun w => congrArg _ (funext fun u => ?_))
    exact sum_const J (ind (C u w = g))

end masses

section laws

abbrev Four : Fin 4 → Type := fun _ => Fin 4
abbrev Event4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

def grid : List Event4 :=
  let v : List (Fin 4) := [0,1,2,3]
  v.flatMap fun a => v.flatMap fun b => v.flatMap fun c => v.map fun d => (a,b,c,d)

-- The law that gives weight k to each listed event abcd.
noncomputable def flat (L : List Event4) (k : K) (x : (i : Fin 4) → Four i) : K :=
  ind ((x 0,x 1,x 2,x 3) ∈ L) * k

def times : Nat → K → K
  | 0, _ => 0
  | n + 1, k => k + times n k

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mass_flat (L : List Event4) (k : K) (E : Event4 → Prop) [DecidablePred E]
    (xs : List Event4) : mass (X := Four) xs (flat L k) E =
      times (xs.countP fun x => decide (E x) && decide (x ∈ L)) k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e : (flat L k (pt (X := Four) x) : K) = ind (x ∈ L) * k := rfl
    simp only [mass,lsum,weighted] at ih ⊢
    rw [ih,e,List.countP_cons]
    by_cases a : E x
    · by_cases b : x ∈ L
      · simp [a,b,ind_true,times]; grind
      · simp [a,b,ind_false]; grind
    · simp [a,ind_false]; grind

-- A uniform law breaks the inequality once a quadratic in m has no real root.
theorem flat_excluded (L : List Event4) (k : K) (g t : Fin 4) (α β : Fin 4 → Bool)
    (h : ∀ a b, (a,b,g,t) ∈ L → α a = β b) (s E0 E1 : K)
    (hs : times (grid.countP fun x => decide (x.2.2.1 = g) && decide (x ∈ L)) k = s)
    (h0 : times (grid.countP fun x => decide (x.2.2 = (g,t) ∧ α x.1 = true) &&
      decide (x ∈ L)) k = E0)
    (h1 : times (grid.countP fun x => decide (x.2.2 = (g,t) ∧ ¬ α x.1 = true) &&
      decide (x ∈ L)) k = E1)
    (bad : (s + E0 - E1) * (s + E0 - E1) < 4 * (E0 * s) - (1 - s) * (1 - s)) :
    ¬ Realizes K x4 Four (flat L k) := by
  intro r
  have nd : grid.Nodup := by decide +kernel
  have all : ∀ x : Event4, x ∈ grid := by
    rintro ⟨a,b,c,d⟩; revert a b c d; decide +kernel
  obtain ⟨m,-,-,i⟩ := matching_inequality r grid nd all g t (fun a => α a = true)
    (fun b => β b = true) fun a b p => by
      by_cases q : (a,b,g,t) ∈ L
      · rw [h a b q]
      · have z : (flat L k (pt (X := Four) (a,b,g,t)) : K) = 0 := by
          show ind ((a,b,g,t) ∈ L) * k = 0
          rw [ind_false q]; grind
        rw [z] at p; grind
  rw [mass_flat,mass_flat,mass_flat,hs,h0,h1] at i
  have sq : 0 ≤ (2 * m - (s + E0 - E1)) * (2 * m - (s + E0 - E1)) := by
    by_cases t : 0 ≤ 2 * m - (s + E0 - E1)
    · exact OrderedRing.mul_nonneg t t
    · have := OrderedRing.mul_nonneg (by grind : 0 ≤ -(2 * m - (s + E0 - E1)))
        (by grind : 0 ≤ -(2 * m - (s + E0 - E1)))
      grind
  have e : (2 * m - (s + E0 - E1)) * (2 * m - (s + E0 - E1)) =
      (s + E0 - E1) * (s + E0 - E1) - 4 * (E0 * s) + (1 - s) * (1 - s) +
      4 * ((E0 * (s - m) + E1 * m) - ((1 - s) * (1 - s) / 4 + m * (s - m))) := by grind
  rw [e] at sq
  generalize E0 * (s - m) + E1 * m = z1 at *
  generalize (1 - s) * (1 - s) / 4 + m * (s - m) = z2 at *
  generalize (s + E0 - E1) * (s + E0 - E1) = z3 at *
  generalize 4 * (E0 * s) = z4 at *
  generalize (1 - s) * (1 - s) = z5 at *
  grind

def sources (s t : Source K (Fin 3)) : (l : Fin 2) → Source K (Fin 3)
  | 0 => s
  | 1 => t

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lsum_append {Y : Type} (xs ys : List Y) (f : Y → K) :
    lsum (xs ++ ys) f = lsum xs f + lsum ys f := by
  induction xs with
  | nil => simp only [List.nil_append,lsum,weighted]; grind
  | cons x xs ih =>
    simp only [List.cons_append,lsum,weighted] at ih ⊢
    rw [ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lsum_mul {Y : Type} (k : K) (xs : List Y) (f : Y → K) :
    lsum xs (fun x => k * f x) = k * lsum xs f := by
  induction xs with
  | nil => simp only [lsum,weighted]; grind
  | cons x xs ih =>
    simp only [lsum,weighted] at ih ⊢
    rw [ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lsum_table {Y Z W : Type} (xs : List Y) (ys : List Z) (g : Y → Z → W) (f : W → K) :
    lsum (xs.flatMap fun a => ys.map (g a)) f = lsum xs fun a => lsum ys fun b => f (g a b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,lsum_append,ih]
    simp only [lsum,weighted_map',weighted]; grind

def two (a b : Fin 3) : Fin 2 → Fin 3
  | 0 => a
  | 1 => b

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lsum_mem (L : List Event4) (nd : L.Nodup) (x : Event4) :
    lsum L (fun y => (ind (y = x) : K)) = ind (x ∈ L) := by
  have c : (fun y => (ind (y = x) : K)) = fun y => ind (x = y) * 1 := by
    funext y
    rw [show (y = x) = (x = y) from propext ⟨Eq.symm,Eq.symm⟩]; grind
  rw [c]
  by_cases m : x ∈ L
  · rw [pick L nd x _ m,ind_true m]
  · rw [no_pick L x _ m,ind_false m]

-- If two uniform latents run a mechanism of the graph onto a list of distinct events,
-- the flat law on that list is a law of the graph.
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem flat_realized (E : List (Fin 4 × Fin 4)) (F : List (List (Fin 4)))
    (rank : Fin 4 → Nat) (hr : ∀ i j, (i,j) ∈ E → rank i < rank j)
    (grp : Fin 2 → List (Fin 4)) (hg : ∀ l, grp l ∈ F ∧ ∃ i, i ∈ grp l)
    (s0 s1 : Source K (Fin 3)) (l0 l1 : List (Fin 3)) (k0 k1 : K)
    (h0 : ∀ f, s0.sum f = k0 * lsum l0 f) (h1 : ∀ f, s1.sum f = k1 * lsum l1 f)
    (f : (i : Fin 4) → ((l : Fin 2) → i ∈ grp l → Fin 3) →
      ((j : Fin 4) → (j,i) ∈ E → Fin 4) → Fin 4)
    (sol : Fin 3 → Fin 3 → Event4)
    (hf : ∀ a b i, f i (fun l _ => two a b l) (fun j _ => pt (X := Four) (sol a b) j) =
      pt (X := Four) (sol a b) i)
    (L : List Event4) (hL : (l0.flatMap fun a => l1.map (sol a)) = L) (nd : L.Nodup) :
    Realizes K (graph E F rank hr) Four (flat L (k0 * k1)) := by
  let M : Mechanism K (graph E F rank hr) Four :=
    ⟨2,fun _ => Fin 3,sources s0 s1,fun l i => i ∈ grp l,
      fun l => ⟨(hg l).2,.inr ⟨grp l,(hg l).1,fun _ h => h⟩⟩,f⟩
  refine ⟨M,fun x => ?_⟩
  have uniq : ∀ a b, (∀ i, f i (fun l _ => two a b l) (fun j _ => x j) = x i) ↔
      sol a b = (x 0,x 1,x 2,x 3) := by
    intro a b
    constructor
    · intro h
      have e := solution_unique M (two a b) x (pt (X := Four) (sol a b)) h (hf a b)
      rw [e]; rfl
    · intro h
      have e : pt (X := Four) (sol a b) = x := by
        rw [h]
        exact funext (four.mpr ⟨rfl,rfl,rfl,rfl⟩)
      rw [← e]; exact hf a b
  have z : ∀ a b : Fin 3, (fun l : Fin 2 => (Fin.cases a (fun m : Fin 1 =>
      Fin.cases b (fun q : Fin 0 => q.elim0) m) l : Fin 3)) = two a b := by
    intro a b
    funext l
    revert l
    have e : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
    intro l
    rcases e l with rfl | rfl <;> rfl
  let G : (Fin 2 → Fin 3) → K := fun z => ind (∀ i, f i (fun l _ => z l) (fun j _ => x j) = x i)
  have step : M.law x = s0.sum fun a => s1.sum fun b => ind (sol a b = (x 0,x 1,x 2,x 3)) := by
    show (s0.sum fun a => s1.sum fun b => G fun l => Fin.cases a (fun m : Fin 1 =>
      Fin.cases b (fun q : Fin 0 => q.elim0) m) l) = _
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
    rw [z]
    exact congrArg ind (propext (uniq a b))
  rw [step,h0]
  simp only [h1,lsum_mul]
  rw [← lsum_table l0 l1 sol fun y => ind (y = (x 0,x 1,x 2,x 3)),hL,lsum_mem L nd]
  show _ = ind _ * _
  grind

-- Uniform sources on the first two values, and on all three.
def coin : Source K (Fin 3) :=
  ⟨[0,1],fun _ => 1/2,by intro; grind,by simp only [weighted]; grind⟩

def die : Source K (Fin 3) :=
  ⟨[0,1,2],fun _ => 1/3,by intro; grind,by simp only [weighted]; grind⟩

theorem coin_sum (f : Fin 3 → K) : coin.sum f = 1/2 * lsum [0,1] f := by
  simp only [Source.sum,coin,lsum,weighted]; grind

theorem die_sum (f : Fin 3 → K) : die.sum f = 1/3 * lsum [0,1,2] f := by
  simp only [Source.sum,die,lsum,weighted]; grind

-- The four graphs. y1: a→d, b→d with latents {a,c}, {b,c}. The others have latents
-- {a,d}, {b,d} and arrows d→a, a→c (y2), d→c (y3), d→b, b→c (y4).
def y1 : MDAG 4 := graph [(0,3),(1,3)] [[0,2],[1,2]] (fun | 3 => 1 | _ => 0) (by decide)
def y2 : MDAG 4 := graph [(3,0),(0,2)] [[0,3],[1,3]] (fun | 0 => 1 | 2 => 2 | _ => 0) (by decide)
def y3 : MDAG 4 := graph [(3,2)] [[0,3],[1,3]] (fun | 2 => 1 | _ => 0) (by decide)
def y4 : MDAG 4 := graph [(3,1),(1,2)] [[0,3],[1,3]] (fun | 1 => 1 | 2 => 2 | _ => 0) (by decide)

-- Their separating laws: the listed events abcd are equally likely.
def law1 : List Event4 := [(0,0,0,0),(0,1,1,0),(0,2,2,1),(1,0,2,1),(1,1,2,1),(1,2,2,0)]
def law2 : List Event4 := [(0,0,0,0),(1,1,0,1),(0,2,0,0),(2,0,1,1),(1,1,0,0),(2,2,1,1)]
def law3 : List Event4 := [(0,0,1,3),(0,2,1,1),(1,0,1,3),(1,2,1,1),(2,0,1,1),(2,2,0,2)]
def law4 : List Event4 := [(0,0,2,1),(0,2,2,0),(1,1,3,0),(1,2,2,1)]

theorem law1_y1 : Realizes K y1 Four (flat law1 (1/2 * (1/3))) := by
  refine flat_realized _ _ _ _ (fun | 0 => [0,2] | 1 => [1,2]) (by decide) coin die
    [0,1] [0,1,2] _ _ coin_sum die_sum
    (fun
      | 0 => fun z _ => (z 0 (by decide)).castSucc
      | 1 => fun z _ => (z 1 (by decide)).castSucc
      | 2 => fun z _ => if z 0 (by decide) = 0 then (z 1 (by decide)).castSucc else 2
      | 3 => fun _ x => if (x 0 (by decide) = 0) = (x 1 (by decide) = 2) then 1 else 0)
    (fun a b => (a.castSucc,b.castSucc,if a = 0 then b.castSucc else 2,
      if (a = 0) = (b = 2) then 1 else 0)) ?_ _ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem law2_y2 : Realizes K y2 Four (flat law2 (1/2 * (1/3))) := by
  let d : Fin 3 → Fin 3 → Fin 4 := fun s b => if (s = 0) = (b = 1) then 1 else 0
  let a : Fin 3 → Fin 4 → Fin 4 := fun s d => if (s = 0) = (d = 1) then 1 else
    if d = 1 then 2 else 0
  refine flat_realized _ _ _ _ (fun | 0 => [0,3] | 1 => [1,3]) (by decide) coin die
    [0,1] [0,1,2] _ _ coin_sum die_sum
    (fun
      | 0 => fun z x => a (z 0 (by decide)) (x 3 (by decide))
      | 1 => fun z _ => (z 1 (by decide)).castSucc
      | 2 => fun _ x => if x 0 (by decide) = 2 then 1 else 0
      | 3 => fun z _ => d (z 0 (by decide)) (z 1 (by decide)))
    (fun s b => (a s (d s b),b.castSucc,if a s (d s b) = 2 then 1 else 0,d s b)) ?_ _ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem law3_y3 : Realizes K y3 Four (flat law3 (1/3 * (1/2))) := by
  let d : Fin 3 → Fin 3 → Fin 4 := fun a b => if b = 0 then if a = 2 then 1 else 3 else
    if a = 2 then 2 else 1
  refine flat_realized _ _ _ _ (fun | 0 => [0,3] | 1 => [1,3]) (by decide) die coin
    [0,1,2] [0,1] _ _ die_sum coin_sum
    (fun
      | 0 => fun z _ => (z 0 (by decide)).castSucc
      | 1 => fun z _ => if z 1 (by decide) = 0 then 0 else 2
      | 2 => fun _ x => if x 3 (by decide) = 2 then 0 else 1
      | 3 => fun z _ => d (z 0 (by decide)) (z 1 (by decide)))
    (fun a b => (a.castSucc,if b = 0 then 0 else 2,if d a b = 2 then 0 else 1,d a b)) ?_ _ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem law4_y4 : Realizes K y4 Four (flat law4 (1/2 * (1/2))) := by
  let d : Fin 3 → Fin 3 → Fin 4 := fun a e => if a = e then 1 else 0
  let b : Fin 3 → Fin 4 → Fin 4 := fun e d => if e = 1 then 2 else if d = 1 then 0 else 1
  refine flat_realized _ _ _ _ (fun | 0 => [0,3] | 1 => [1,3]) (by decide) coin coin
    [0,1] [0,1] _ _ coin_sum coin_sum
    (fun
      | 0 => fun z _ => (z 0 (by decide)).castSucc
      | 1 => fun z x => b (z 1 (by decide)) (x 3 (by decide))
      | 2 => fun _ x => if x 1 (by decide) = 1 then 3 else 2
      | 3 => fun z _ => d (z 0 (by decide)) (z 1 (by decide)))
    (fun a e => (a.castSucc,b e (d a e),if b e (d a e) = 1 then 3 else 2,d a e)) ?_ _ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem law1_not_x4 : ¬ Realizes K x4 Four (flat law1 (1/2 * (1/3))) := by
  refine flat_excluded law1 _ 2 1 (fun a => decide (a = 0)) (fun b => decide (b = 2))
    (by decide +kernel) (2/3) (1/6) (1/3) ?_ ?_ ?_ (by grind)
  · rw [show (grid.countP _) = 4 by decide +kernel]; simp only [times]; grind
  · rw [show (grid.countP _) = 1 by decide +kernel]; simp only [times]; grind
  · rw [show (grid.countP _) = 2 by decide +kernel]; simp only [times]; grind

theorem law2_not_x4 : ¬ Realizes K x4 Four (flat law2 (1/2 * (1/3))) := by
  refine flat_excluded law2 _ 0 0 (fun a => decide (a = 1)) (fun b => decide (b = 1))
    (by decide +kernel) (2/3) (1/6) (1/3) ?_ ?_ ?_ (by grind)
  · rw [show (grid.countP _) = 4 by decide +kernel]; simp only [times]; grind
  · rw [show (grid.countP _) = 1 by decide +kernel]; simp only [times]; grind
  · rw [show (grid.countP _) = 2 by decide +kernel]; simp only [times]; grind

theorem law3_not_x4 : ¬ Realizes K x4 Four (flat law3 (1/3 * (1/2))) := by
  refine flat_excluded law3 _ 1 1 (fun a => decide (a = 2)) (fun b => decide (b = 0))
    (by decide +kernel) (5/6) (1/6) (1/3) ?_ ?_ ?_ (by grind)
  · rw [show (grid.countP _) = 5 by decide +kernel]; simp only [times]; grind
  · rw [show (grid.countP _) = 1 by decide +kernel]; simp only [times]; grind
  · rw [show (grid.countP _) = 2 by decide +kernel]; simp only [times]; grind

theorem law4_not_x4 : ¬ Realizes K x4 Four (flat law4 (1/2 * (1/2))) := by
  refine flat_excluded law4 _ 2 1 (fun a => decide (a = 0)) (fun b => decide (b = 0))
    (by decide +kernel) (3/4) (1/4) (1/4) ?_ ?_ ?_ (by grind)
  · rw [show (grid.countP _) = 3 by decide +kernel]; simp only [times]; grind
  · rw [show (grid.countP _) = 1 by decide +kernel]; simp only [times]; grind
  · rw [show (grid.countP _) = 1 by decide +kernel]; simp only [times]; grind

-- Claim C24: X4 observationally dominates none of the four graphs.
theorem x4_not_dominates : ¬ Dominates K x4 y1 ∧ ¬ Dominates K x4 y2 ∧
    ¬ Dominates K x4 y3 ∧ ¬ Dominates K x4 y4 := by
  have e : ∀ i, Interpretations.Enum (Four i) := fun _ =>
    (⟨[0,1,2,3],by decide⟩ : Interpretations.Enum (Fin 4))
  exact ⟨fun h => law1_not_x4 (h _ e _ law1_y1),fun h => law2_not_x4 (h _ e _ law2_y2),
    fun h => law3_not_x4 (h _ e _ law3_y3),fun h => law4_not_x4 (h _ e _ law4_y4)⟩

end laws

end Figure32a.Matching

-- Claim C28, the Lean version of C25: the uneven law is not a law of X4, although two
-- more marginalized DAGs realize it. Nodes 0, 1, 2, 3 are a, b, c, d.
namespace Figure32a.Uneven
open Lean.Grind Both Paper Refute SwapLaw Conjecture2 Matching

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

-- The six 2-element subsets of {0,1,2,3}. Label z < 3 is {0,1,2} without z, and label
-- z + 3 is {z,3}.
def has (a : Fin 6) (x : Fin 4) : Bool :=
  if a.val < 3 then decide (x ≠ 3 ∧ x.val ≠ a.val) else decide (x = 3 ∨ x.val + 3 = a.val)

-- Every 2-element subset has exactly one label, and every label is such a subset.
theorem has_pairs : (∀ x y : Fin 4, x ≠ y → ∃ a, (∀ t, has a t = true ↔ t = x ∨ t = y) ∧
    ∀ a', (∀ t, has a' t = true ↔ t = x ∨ t = y) → a' = a) ∧
    ∀ a, ∃ x y : Fin 4, x ≠ y ∧ ∀ t, has a t = true ↔ t = x ∨ t = y := by decide +kernel

-- The events of the law: c = 1 iff b is in a, and d = 1 iff c = 0 and b = 3.
def Good (a : Fin 6) (b : Fin 4) (c d : Bool) : Prop :=
  c = has a b ∧ d = (!has a b && decide (b = 3))

instance (a : Fin 6) (b : Fin 4) (c d : Bool) : Decidable (Good a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

abbrev Vis : Fin 4 → Type := vis (Fin 6) (Fin 4) Bool Bool

-- The uneven law: a and b are uniform and independent, so there are 24 equal events.
noncomputable def uneven (x : (i : Fin 4) → Vis i) : K :=
  ind (Good (x 0) (x 1) (x 2) (x 3)) * (1/24)

section events
variable {P Q R : Type} (sp : Source K P) (sq : Source K Q) (sr : Source K R)

-- The chance of an event of three independent sources.
noncomputable def pr3 (E : P → Q → R → Prop) : K :=
  sp.sum fun p => sq.sum fun q => sr.sum fun r => ind (E p q r)

theorem ind_mono {A B : Prop} (h : A → B) : (ind A : K) ≤ ind B := by
  by_cases a : A
  · rw [ind_true a,ind_true (h a)]; grind
  · rw [ind_false a]; exact ind_nonneg _

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ind_and (A B : Prop) : (ind (A ∧ B) : K) = ind A * ind B := by
  by_cases a : A
  · by_cases b : B
    · rw [ind_true ⟨a,b⟩,ind_true a,ind_true b]; grind
    · rw [ind_false fun h => b h.2,ind_false b]; grind
  · rw [ind_false fun h => a h.1,ind_false a]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ind_or {A B : Prop} (h : ¬ (A ∧ B)) : (ind (A ∨ B) : K) = ind A + ind B := by
  by_cases a : A
  · rw [ind_true (.inl a),ind_true a,ind_false fun b => h ⟨a,b⟩]; grind
  · by_cases b : B
    · rw [ind_true (.inr b),ind_false a,ind_true b]; grind
    · rw [ind_false fun q => q.elim a b,ind_false a,ind_false b]; grind

theorem pr3_le (E F : P → Q → R → Prop)
    (h : ∀ p q r, Live sp p → Live sq q → Live sr r → E p q r → F p q r) :
    pr3 sp sq sr E ≤ pr3 sp sq sr F :=
  sum_le _ _ _ fun p hp => sum_le _ _ _ fun q hq => sum_le _ _ _ fun r hr =>
    ind_mono (h p q r hp hq hr)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pr3_or (E F : P → Q → R → Prop) (h : ∀ p q r, ¬ (E p q r ∧ F p q r)) :
    pr3 sp sq sr (fun p q r => E p q r ∨ F p q r) = pr3 sp sq sr E + pr3 sp sq sr F := by
  simp only [pr3,ind_or (h _ _ _),sum_add]

theorem pr3_pos (E : P → Q → R → Prop) {p : P} {q : Q} {r : R} (hp : Live sp p)
    (hq : Live sq q) (hr : Live sr r) (h : E p q r) : 0 < pr3 sp sq sr E := by
  have nn : ∀ A : Prop, (0:K) ≤ ind A := ind_nonneg
  refine (sum_live_iff sp _ fun _ => sum_ind_nonneg _ _ fun _ =>
    sum_ind_nonneg _ _ fun _ => nn _).mpr ⟨p,hp,?_⟩
  refine (sum_live_iff sq _ fun _ => sum_ind_nonneg _ _ fun _ => nn _).mpr ⟨q,hq,?_⟩
  exact (sum_live_iff sr _ fun _ => nn _).mpr ⟨r,hr,ind_pos.mpr h⟩

-- An event inside another one of no larger chance agrees with it on live points.
theorem pr3_eq (E F : P → Q → R → Prop) (le : pr3 sp sq sr F ≤ pr3 sp sq sr E)
    (sub : ∀ p q r, E p q r → F p q r) {p : P} {q : Q} {r : R} (hp : Live sp p)
    (hq : Live sq q) (hr : Live sr r) (h : F p q r) : E p q r := by
  apply Classical.byContradiction
  intro n
  have pos := pr3_pos sp sq sr (fun p q r => F p q r ∧ ¬ E p q r) hp hq hr ⟨h,n⟩
  have e := pr3_or sp sq sr E (fun p q r => F p q r ∧ ¬ E p q r) fun _ _ _ z => z.2.2 z.1
  have l := pr3_le sp sq sr (fun p q r => E p q r ∨ F p q r ∧ ¬ E p q r) F
    fun p q r _ _ _ z => z.elim (sub p q r) And.left
  grind

-- The arithmetic-geometric mean inequality at 1, with its equality case.
theorem mean_one (x y : K) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 1 ≤ x * y) :
    2 ≤ x + y ∧ (x + y = 2 → x = 1 ∧ y = 1) := by
  have sq : ∀ t : K, 0 ≤ t * t := by
    intro t
    by_cases p : 0 ≤ t
    · exact OrderedRing.mul_nonneg p p
    · have := OrderedRing.mul_nonneg (by grind : 0 ≤ -t) (by grind : 0 ≤ -t)
      grind
  constructor
  · apply Classical.byContradiction
    intro no
    have s := sq (x - y)
    have m := OrderedRing.mul_pos (by grind : 0 < 2 - (x + y)) (by grind : 0 < 2 + (x + y))
    have e : (2 - (x + y)) * (2 + (x + y)) = 4 - (x - y) * (x - y) - 4 * (x * y) := by grind
    rw [e] at m
    generalize (x - y) * (x - y) = a at *
    generalize x * y = b at *
    grind
  · intro e
    have y' : y = 2 - x := by grind
    subst y'
    have e1 : x * (2 - x) = 1 - (x - 1) * (x - 1) := by grind
    rw [e1] at h
    have x1 : x = 1 := by
      apply Classical.byContradiction
      intro ne
      by_cases p : 0 < x - 1
      · have := OrderedRing.mul_pos p p
        generalize (x - 1) * (x - 1) = a at *
        grind
      · have p' : 0 < 1 - x := by grind
        have := OrderedRing.mul_pos p' p'
        have e2 : (1 - x) * (1 - x) = (x - 1) * (x - 1) := by grind
        rw [e2] at this
        generalize (x - 1) * (x - 1) = a at *
        grind
    grind

theorem four_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
theorem six_cases : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem total_four (g : P → Fin 4) : sp.sum (fun p => (ind (g p = 0) : K)) +
    sp.sum (fun p => ind (g p = 1)) + sp.sum (fun p => ind (g p = 2)) +
    sp.sum (fun p => ind (g p = 3)) = 1 := by
  simp only [← sum_add]
  rw [← sum_one sp]
  refine congrArg _ (funext fun p => ?_)
  rcases four_cases (g p) with e | e | e | e <;> rw [e] <;> simp [ind] <;> grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem total_six (g : P → Fin 6) : sp.sum (fun p => (ind (g p = 0) : K)) +
    sp.sum (fun p => ind (g p = 1)) + sp.sum (fun p => ind (g p = 2)) +
    sp.sum (fun p => ind (g p = 3)) + sp.sum (fun p => ind (g p = 4)) +
    sp.sum (fun p => ind (g p = 5)) = 1 := by
  simp only [← sum_add]
  rw [← sum_one sp]
  refine congrArg _ (funext fun p => ?_)
  rcases six_cases (g p) with e | e | e | e | e | e <;> rw [e] <;> simp [ind] <;> grind

end events

section finite

-- The labels {0,1,2} without z, and {z,3}.
def L : Fin 3 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 2

theorem L_ne : ∀ i j, i ≠ j → L i ≠ L j := by decide

theorem others : ∀ i : Fin 3, ∃ j j', j ≠ i ∧ j' ≠ i ∧ j ≠ j' := by decide

def M : Fin 3 → Fin 6
  | 0 => 3
  | 1 => 4
  | 2 => 5

def quad (a b c d : Fin 3) : Fin 4 → Fin 3
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

-- The value z is taken at least twice by y.
def Rep (y : Fin 4 → Fin 3) (z : Fin 3) : Prop := ∃ i j, i ≠ j ∧ y i = z ∧ y j = z

instance (y : Fin 4 → Fin 3) (z : Fin 3) : Decidable (Rep y z) :=
  inferInstanceAs (Decidable (∃ _, _))

-- Off the pair s, the map y avoids the pair a.
def Fits (y : Fin 4 → Fin 3) (s a : Fin 6) : Prop :=
  ∀ x, has s x = false → has a (y x).castSucc = false

instance (y : Fin 4 → Fin 3) (s a : Fin 6) : Decidable (Fits y s a) :=
  inferInstanceAs (Decidable (∀ _, _))

-- A label {0,1,2} without z needs z repeated.
theorem fits_rep : ∀ y0 y1 y2 y3 s z, Fits (quad y0 y1 y2 y3) s (L z) →
    Rep (quad y0 y1 y2 y3) z := by decide +kernel

-- Four labels go to three values, so two values are repeated or just one is.
theorem maps : ∀ y0 y1 y2 y3,
    (∃ i, (∀ z, Rep (quad y0 y1 y2 y3) z ↔ z ≠ i) ∧ ∃ s1 s2, ∀ s a,
      Fits (quad y0 y1 y2 y3) s a → a = M i ∨ s = s1 ∨ s = s2) ∨
    ∃ i, (∀ z, Rep (quad y0 y1 y2 y3) z ↔ z = i) := by decide +kernel

theorem quad_eq (y : Fin 4 → Fin 3) : quad (y 0) (y 1) (y 2) (y 3) = y :=
  funext (four.mpr ⟨rfl,rfl,rfl,rfl⟩)

def clamp (x : Fin 4) : Fin 3 := if h : x.val < 3 then ⟨x.val,h⟩ else 0

theorem clamp_eq : ∀ x : Fin 4, x ≠ 3 → (clamp x).castSucc = x := by decide

-- Two labels are told apart by a pair, and a pair misses exactly two labels.
theorem apart : ∀ x y : Fin 4, x ≠ y → ∃ s, has s x = true ∧ has s y = false := by decide

theorem outside : ∀ s, ∃ x y : Fin 4, ∀ t, has s t = false → t = x ∨ t = y := by decide

end finite

-- Twelve lower bounds whose sum is attained are all attained.
theorem squeeze (ρ : Fin 6 → K) (β : Fin 4 → K) (tρ : ρ 0 + ρ 1 + ρ 2 + ρ 3 + ρ 4 + ρ 5 = 1)
    (tβ : β 0 + β 1 + β 2 + β 3 = 1) (low : ∀ s x, has s x = true → 2 ≤ 6 * ρ s + 4 * β x)
    (s : Fin 6) (x : Fin 4) (m : has s x = true) : 6 * ρ s + 4 * β x = 2 := by
  have a01 := low 0 1 rfl; have a02 := low 0 2 rfl
  have a10 := low 1 0 rfl; have a12 := low 1 2 rfl
  have a20 := low 2 0 rfl; have a21 := low 2 1 rfl
  have a30 := low 3 0 rfl; have a33 := low 3 3 rfl
  have a41 := low 4 1 rfl; have a43 := low 4 3 rfl
  have a52 := low 5 2 rfl; have a53 := low 5 3 rfl
  clear low
  rcases six_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases four_cases x with rfl | rfl | rfl | rfl <;>
    first | exact absurd m (by decide) | grind

section core
variable {P Q R : Type} (sp : Source K P) (sq : Source K Q) (sr : Source K R)
  (A : Bool → Bool → R → Fin 6) (B : Bool → Bool → P → Q → Fin 4) (C : P → R → Bool)
  (D : Bool → Q → R → Bool)

-- The three sources run the equations of X4 onto the uneven law.
def Runs : Prop := ∀ a b c d, pr3 sp sq sr (fun p q r => A c d r = a ∧ B c d p q = b ∧
  C p r = c ∧ D c q r = d) = ind (Good a b c d) * (1/24 : K)

variable {sp sq sr A B C D}

theorem runs_good (h : Runs sp sq sr A B C D) {p : P} {q : Q} {r : R} (hp : Live sp p)
    (hq : Live sq q) (hr : Live sr r) {c d : Bool} (hc : C p r = c) (hd : D c q r = d) :
    Good (A c d r) (B c d p q) c d := by
  apply Classical.byContradiction
  intro n
  have pos := pr3_pos sp sq sr (fun p' q' r' => A c d r' = A c d r ∧ B c d p' q' = B c d p q ∧
    C p' r' = c ∧ D c q' r' = d) hp hq hr ⟨rfl,rfl,hc,hd⟩
  rw [h,ind_false n] at pos
  grind

-- Step 1. For c = 1 the inequalities 1/24 ≤ P(a = s) P(b = x) are all tight.
theorem tight (h : Runs sp sq sr A B C D) :
    (∀ s, sr.sum (fun r => (ind (A true false r = s) : K)) = 1/6) ∧
    (∀ x, sp.sum (fun p => sq.sum fun q => (ind (B true false p q = x) : K)) = 1/4) ∧
    ∀ p q r, Live sp p → Live sq q → Live sr r →
      (C p r = true ↔ has (A true false r) (B true false p q) = true) := by
  let ρ : Fin 6 → K := fun s => sr.sum fun r => ind (A true false r = s)
  let β : Fin 4 → K := fun x => sp.sum fun p => sq.sum fun q => ind (B true false p q = x)
  have box : ∀ s x, pr3 sp sq sr (fun p q r => A true false r = s ∧ B true false p q = x) =
      ρ s * β x := by
    intro s x
    simp only [pr3,ind_and,sum_mul_right,sum_mul,ρ,β]
  have ρ0 : ∀ s, 0 ≤ ρ s := fun s => sum_ind_nonneg _ _ fun _ => ind_nonneg _
  have β0 : ∀ x, 0 ≤ β x := fun x => sum_ind_nonneg _ _ fun _ =>
    sum_ind_nonneg _ _ fun _ => ind_nonneg _
  have cell : ∀ s x, has s x = true → pr3 sp sq sr (fun p q r => A true false r = s ∧
      B true false p q = x ∧ C p r = true ∧ D true q r = false) = (1/24 : K) := by
    intro s x m
    rw [h,ind_true (by simp [Good,m])]; grind
  have low : ∀ s x, has s x = true → 1/24 ≤ ρ s * β x := by
    intro s x m
    rw [← cell s x m,← box]
    exact pr3_le _ _ _ _ _ fun _ _ _ _ _ _ z => ⟨z.1,z.2.1⟩
  have mean' : ∀ s x, has s x = true → 2 ≤ 6 * ρ s + 4 * β x ∧
      (6 * ρ s + 4 * β x = 2 → 6 * ρ s = 1 ∧ 4 * β x = 1) := by
    intro s x m
    refine mean_one _ _ (by have := ρ0 s; grind) (by have := β0 x; grind) ?_
    have l := low s x m
    have e : 6 * ρ s * (4 * β x) = 24 * (ρ s * β x) := by grind
    rw [e]
    generalize ρ s * β x = t at *
    grind
  have tρ : ρ 0 + ρ 1 + ρ 2 + ρ 3 + ρ 4 + ρ 5 = 1 := total_six sr (A true false)
  have tβ : β 0 + β 1 + β 2 + β 3 = 1 := by
    have e := total_four (prod sp sq) fun z => B true false z.1 z.2
    simp only [sum_prod] at e
    exact e
  have all : ∀ s x, has s x = true → 6 * ρ s = 1 ∧ 4 * β x = 1 := by
    intro s x m
    exact (mean' s x m).2 (squeeze ρ β tρ tβ (fun s x m => (mean' s x m).1) s x m)
  have hρ : ∀ s, ρ s = 1/6 := by
    intro s
    obtain ⟨x,m⟩ : ∃ x, has s x = true := by revert s; decide
    have := (all s x m).1; grind
  have hβ : ∀ x, β x = 1/4 := by
    intro x
    obtain ⟨s,m⟩ : ∃ s, has s x = true := by revert x; decide
    have := (all s x m).2; grind
  refine ⟨hρ,hβ,fun p q r hp hq hr => ⟨fun c => ?_,fun m => ?_⟩⟩
  · cases d : D true q r with
    | false => exact (runs_good h hp hq hr c d).1.symm
    | true =>
      obtain ⟨g1,g2⟩ := runs_good h hp hq hr c d
      rw [← g1] at g2; exact absurd g2 (by simp)
  · refine (pr3_eq sp sq sr (fun p' q' r' => A true false r' = A true false r ∧
      B true false p' q' = B true false p q ∧ C p' r' = true ∧ D true q' r' = false)
      (fun p' q' r' => A true false r' = A true false r ∧ B true false p' q' = B true false p q)
      ?_ (fun _ _ _ z => ⟨z.1,z.2.1⟩) hp hq hr ⟨rfl,rfl⟩).2.2.1
    rw [cell _ _ m,box,hρ,hβ]; grind

-- Steps 2 and 3: the half c = 0 has no room for the uneven split of b.
theorem no_run (h : Runs sp sq sr A B C D) : False := by
  obtain ⟨hρ,hβ,hC⟩ := tight h
  obtain ⟨q0,hq0⟩ := live_exists sq
  let s : R → Fin 6 := A true false
  let a : R → Fin 6 := A false false
  let b : P → Fin 4 := fun p => B true false p q0
  -- For c = 1 the value b does not depend on q.
  have hb : ∀ p q, Live sp p → Live sq q → B true false p q = b p := by
    intro p q hp hq
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,t1,t2⟩ := apart _ _ ne
    have pos : 0 < sr.sum fun r => (ind (A true false r = t) : K) := by rw [hρ]; grind
    obtain ⟨r,hr,e⟩ := (sum_live_iff sr _ fun _ => ind_nonneg _).mp pos
    have e' := ind_pos.mp e
    have c1 := (hC p q r hp hq hr).mpr (by rw [e']; exact t1)
    have c2 := (hC p q0 r hp hq0 hr).mp c1
    rw [e'] at c2
    exact absurd (c2.symm.trans t2) (by decide)
  have hC' : ∀ p r, Live sp p → Live sr r → (C p r = false ↔ has (s r) (b p) = false) := by
    intro p r hp hr
    have := hC p q0 r hp hq0 hr
    show _ ↔ has (A true false r) (B true false p q0) = false
    cases x : C p r <;> cases y : has (A true false r) (B true false p q0) <;> simp_all
  have hβ' : ∀ x, sp.sum (fun p => (ind (b p = x) : K)) = 1/4 := by
    intro x
    rw [← hβ x]
    refine sum_congr _ _ _ fun p hp => ?_
    rw [← sum_const sq (ind (b p = x))]
    exact sum_congr _ _ _ fun q hq => by rw [hb p q hp hq]
  -- Given r, the event c = 0 has chance at most one half.
  have half : ∀ r, Live sr r → sp.sum (fun p => (ind (C p r = false) : K)) ≤ 1/2 := by
    intro r hr
    obtain ⟨x,y,o⟩ := outside (s r)
    have l : sp.sum (fun p => (ind (C p r = false) : K)) ≤
        sp.sum fun p => ind (b p = x) + ind (b p = y) := by
      refine sum_le _ _ _ fun p hp => ?_
      by_cases c : C p r = false
      · have n1 : (0:K) ≤ ind (b p = x) := ind_nonneg _
        have n2 : (0:K) ≤ ind (b p = y) := ind_nonneg _
        rw [ind_true c]
        rcases o _ ((hC' p r hp hr).mp c) with e | e
        · rw [ind_true e]; grind
        · rw [ind_true e]; grind
      · rw [ind_false c]
        have n1 : (0:K) ≤ ind (b p = x) := ind_nonneg _
        have n2 : (0:K) ≤ ind (b p = y) := ind_nonneg _
        grind
    rw [sum_add,hβ',hβ'] at l
    grind
  -- A live p for every value of b, and the map y that q defines.
  have reach : ∀ x, ∃ p, Live sp p ∧ b p = x := by
    intro x
    have pos : 0 < sp.sum fun p => (ind (b p = x) : K) := by rw [hβ']; grind
    obtain ⟨p,hp,e⟩ := (sum_live_iff sp _ fun _ => ind_nonneg _).mp pos
    exact ⟨p,hp,ind_pos.mp e⟩
  let at' : Fin 4 → P := fun x => Classical.choose (reach x)
  have hat : ∀ x, Live sp (at' x) ∧ b (at' x) = x := fun x => Classical.choose_spec (reach x)
  let y : Q → Fin 4 → Fin 3 := fun q x => clamp (B false false (at' x) q)
  have fits : ∀ q r, Live sq q → Live sr r → D false q r = false → Fits (y q) (s r) (a r) := by
    intro q r hq hr d x m
    obtain ⟨hp,e⟩ := hat x
    have c : C (at' x) r = false := (hC' _ r hp hr).mpr (by rw [e]; exact m)
    obtain ⟨g1,g2⟩ := runs_good h hp hq hr c d
    rw [← g1] at g2
    have ne : B false false (at' x) q ≠ 3 := by
      intro z; rw [z] at g2; exact absurd g2 (by decide)
    show has (A false false r) (clamp (B false false (at' x) q)).castSucc = false
    rw [clamp_eq _ ne]; exact g1.symm
  -- The masses for c = d = 0, seen from q and r.
  let G : Fin 6 → K := fun t => sq.sum fun q => sr.sum fun r => ind (D false q r = false ∧ a r = t)
  have mass0 : ∀ t, pr3 sp sq sr (fun p q r => C p r = false ∧ D false q r = false ∧ a r = t) ≤
      1/2 * G t := by
    intro t
    have e := (sum_rotate sq sr sp fun q r p =>
      (ind (C p r = false ∧ D false q r = false ∧ a r = t) : K)).symm
    refine Std.le_trans (Std.le_of_eq e) ?_
    simp only [G,← sum_mul]
    refine sum_le _ _ _ fun q _ => sum_le _ _ _ fun r hr => ?_
    simp only [ind_and (C _ _ = false),sum_mul_right]
    exact OrderedRing.mul_le_mul_of_nonneg_right (half r hr) (ind_nonneg _)
  have cell : ∀ t x, Good t x false false → pr3 sp sq sr (fun p q r => a r = t ∧
      B false false p q = x ∧ C p r = false ∧ D false q r = false) = (1/24 : K) := by
    intro t x g
    refine (h t x false false).trans ?_
    rw [ind_true g]; grind
  have one : ∀ t x, Good t x false false → 1/12 ≤ G t := by
    intro t x g
    have l := pr3_le sp sq sr _ (fun p q r => C p r = false ∧ D false q r = false ∧ a r = t)
      fun p q r _ _ _ (z : a r = t ∧ B false false p q = x ∧ C p r = false ∧
        D false q r = false) => ⟨z.2.2.1,z.2.2.2,z.1⟩
    rw [cell t x g] at l
    have := mass0 t
    grind
  have two' : ∀ t x x', x ≠ x' → Good t x false false → Good t x' false false → 1/6 ≤ G t := by
    intro t x x' ne g g'
    have l := pr3_le sp sq sr (fun p q r => (a r = t ∧ B false false p q = x ∧ C p r = false ∧
        D false q r = false) ∨ (a r = t ∧ B false false p q = x' ∧ C p r = false ∧
        D false q r = false)) (fun p q r => C p r = false ∧ D false q r = false ∧ a r = t)
      fun p q r _ _ _ z => z.elim (fun z => ⟨z.2.2.1,z.2.2.2,z.1⟩)
        fun z => ⟨z.2.2.1,z.2.2.2,z.1⟩
    rw [pr3_or _ _ _ _ _ fun p q r z => ne (z.1.2.1.symm.trans z.2.2.1),cell t x g,
      cell t x' g'] at l
    have := mass0 t
    grind
  let H : Fin 6 → K := fun t => sr.sum fun r => ind (a r = t)
  let f : Fin 3 → K := fun z => sq.sum fun q => ind (Rep (y q) z)
  let T : Q → K := fun q => sr.sum fun r => ind (D false q r = false)
  have tH : H 0 + H 1 + H 2 + H 3 + H 4 + H 5 = 1 := total_six sr a
  have GT : G 0 + G 1 + G 2 + G 3 + G 4 + G 5 ≤ sq.sum T := by
    simp only [G,T,← sum_add]
    refine sum_le _ _ _ fun q _ => sum_le _ _ _ fun r _ => ?_
    by_cases d : D false q r = false
    · rcases six_cases (a r) with e | e | e | e | e | e <;> rw [e,d] <;> simp [ind] <;> grind
    · simp [ind,d]; grind
  have GH : ∀ t, G t ≤ H t := by
    intro t
    have e : sq.sum (fun _ => H t) = H t := sum_const sq _
    rw [← e]
    exact sum_le _ _ _ fun q _ => sum_le _ _ _ fun r _ => ind_mono And.right
  have Gf : ∀ z, G (L z) ≤ f z * H (L z) := by
    intro z
    simp only [f,← sum_mul_right]
    refine sum_le _ _ _ fun q hq => ?_
    simp only [H,← sum_mul]
    refine sum_le _ _ _ fun r hr => ?_
    rw [← ind_and]
    refine ind_mono fun ⟨d,e⟩ => ⟨?_,e⟩
    have k := fits q r hq hr d
    rw [e,← quad_eq (y q)] at k
    have := fits_rep _ _ _ _ _ _ k
    rwa [quad_eq] at this
  have f0 : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => chance sq _
  have H0 : ∀ t, 0 ≤ H t := fun t => sum_ind_nonneg _ _ fun _ => ind_nonneg _
  have gL : ∀ z, 1/12 ≤ G (L z) := fun z => one _ z.castSucc (by revert z; decide)
  have gM : ∀ z, 1/6 ≤ G (M z) := by
    intro z
    obtain ⟨x,x',ne,g,g'⟩ : ∃ x x', x ≠ x' ∧ Good (M z) x false false ∧
      Good (M z) x' false false := by revert z; decide
    exact two' _ x x' ne g g'
  -- Tangent lines of 1/12 ≤ f z * H (L z) at f z = 1/2 and f z = 2/3.
  have tan1 : ∀ z, 2 ≤ 6 * H (L z) + 2 * f z := by
    intro z
    refine (mean_one _ _ (by have := H0 (L z); grind) (by have := (f0 z).1; grind) ?_).1
    have e : 6 * H (L z) * (2 * f z) = 12 * (f z * H (L z)) := by grind
    have l1 := Gf z; have l2 := gL z
    rw [e]
    generalize f z * H (L z) = t at *
    grind
  have tan2 : ∀ z, 2 ≤ 8 * H (L z) + 3/2 * f z := by
    intro z
    refine (mean_one _ _ (by have := H0 (L z); grind) (by have := (f0 z).1; grind) ?_).1
    have e : 8 * H (L z) * (3/2 * f z) = 12 * (f z * H (L z)) := by grind
    have l1 := Gf z; have l2 := gL z
    rw [e]
    generalize f z * H (L z) = t at *
    grind
  have hL : ∀ z, 1/12 ≤ H (L z) := fun z => Std.le_trans (gL z) (GH _)
  have hM : ∀ z, 1/6 ≤ H (M z) := fun z => Std.le_trans (gM z) (GH _)
  have three : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  -- One or two values are repeated.
  let ν : Q → K := fun q => ind (Rep (y q) 0) + ind (Rep (y q) 1) + ind (Rep (y q) 2)
  have cases' : ∀ q, (∃ i, (∀ z, Rep (y q) z ↔ z ≠ i) ∧ ∃ s1 s2, ∀ s a, Fits (y q) s a →
      a = M i ∨ s = s1 ∨ s = s2) ∨ ∃ i, (∀ z, Rep (y q) z ↔ z = i) := by
    intro q
    have := maps (y q 0) (y q 1) (y q 2) (y q 3)
    rwa [quad_eq] at this
  have ν2 : ∀ q, ν q ≤ 2 := by
    intro q
    rcases cases' q with ⟨i,k,-⟩ | ⟨i,k⟩ <;> simp only [ν,k] <;>
      rcases three i with rfl | rfl | rfl <;> simp [ind] <;> grind
  have sν : sq.sum ν = f 0 + f 1 + f 2 := by simp only [ν,f,sum_add]
  have ν2' : sq.sum ν ≤ 2 := by
    have := sum_le sq ν (fun _ => 2) fun q _ => ν2 q
    rwa [sum_const] at this
  have t10 := tan1 0; have t11 := tan1 1; have t12 := tan1 2
  have t20 := tan2 0; have t21 := tan2 1; have t22 := tan2 2
  have l0 := hL 0; have l1 := hL 1; have l2 := hL 2
  have m0 := hM 0; have m1 := hM 1; have m2 := hM 2
  simp only [L,M] at t10 t11 t12 t20 t21 t22 l0 l1 l2 m0 m1 m2
  rw [sν] at ν2'
  have top : ∀ i, H (M i) ≤ 7/24 := by
    intro i
    rcases three i with rfl | rfl | rfl <;> simp only [M] <;> grind
  have bound : ∀ q, Live sq q → T q ≤ 5/6 - 5/24 * (ν q - 1) := by
    intro q hq
    rcases cases' q with ⟨i,k,s1,s2,k'⟩ | ⟨i,k⟩
    · have n : ν q = 2 := by
        simp only [ν,k]
        rcases three i with rfl | rfl | rfl <;> simp [ind] <;> grind
      have l : T q ≤ sr.sum fun r => ind (a r = M i) + ind (s r = s1) + ind (s r = s2) := by
        refine sum_le _ _ _ fun r hr => ?_
        have n1 : (0:K) ≤ ind (a r = M i) := ind_nonneg _
        have n2 : (0:K) ≤ ind (s r = s1) := ind_nonneg _
        have n3 : (0:K) ≤ ind (s r = s2) := ind_nonneg _
        by_cases d : D false q r = false
        · rw [ind_true d]
          rcases k' _ _ (fits q r hq hr d) with e | e | e
          · rw [ind_true e]; grind
          · rw [ind_true e]; grind
          · rw [ind_true e]; grind
        · rw [ind_false d]; grind
      have r1 : sr.sum (fun r => (ind (s r = s1) : K)) = 1/6 := hρ s1
      have r2 : sr.sum (fun r => (ind (s r = s2) : K)) = 1/6 := hρ s2
      rw [sum_add,sum_add,r1,r2] at l
      have := top i
      have l' : T q ≤ H (M i) + 1/6 + 1/6 := l
      rw [n]; grind
    · have n : ν q = 1 := by
        simp only [ν,k]
        rcases three i with rfl | rfl | rfl <;> simp [ind] <;> grind
      have out : ∀ j j', j ≠ i → j' ≠ i → j ≠ j' → T q + H (L j) + H (L j') ≤ 1 := by
        intro j j' h1 h2 h3
        simp only [T,H,← sum_add]
        rw [← sum_one sr]
        refine sum_le _ _ _ fun r hr => ?_
        have no : ∀ z, z ≠ i → D false q r = false → a r ≠ L z := by
          intro z hz d e
          have w := fits q r hq hr d
          rw [e,← quad_eq (y q)] at w
          have w' := fits_rep _ _ _ _ _ _ w
          rw [quad_eq] at w'
          exact hz ((k z).mp w')
        have ne := L_ne j j' h3
        by_cases d : D false q r = false
        · rw [ind_true d,ind_false (no j h1 d),ind_false (no j' h2 d)]; grind
        · rw [ind_false d]
          by_cases e : a r = L j
          · rw [ind_true e,ind_false fun e' => ne (e.symm.trans e')]; grind
          · rw [ind_false e]
            have : (ind (a r = L j') : K) ≤ 1 := ind_le_one _
            grind
      rw [n]
      obtain ⟨j,j',h1,h2,h3⟩ := others i
      have := out j j' h1 h2 h3
      have := hL j; have := hL j'
      grind
  have fin := sum_le sq T _ bound
  have e : sq.sum (fun q => 5/6 - 5/24 * (ν q - 1)) = 25/24 - 5/24 * (f 0 + f 1 + f 2) := by
    rw [← sν]
    have e1 : (fun q => 5/6 - 5/24 * (ν q - 1)) = fun q => 25/24 + (-5/24) * ν q := by
      funext q; grind
    rw [e1,sum_add,sum_const,sum_mul]; grind
  rw [e] at fin
  have g0 := gL 0; have g1 := gL 1; have g2 := gL 2
  have g3 := gM 0; have g4 := gM 1; have g5 := gM 2
  simp only [L,M] at g0 g1 g2 g3 g4 g5
  grind

end core

section laws

-- X4 does not realize the uneven law.
theorem uneven_not_x4 : ¬ Realizes K x4 Vis uneven := by
  intro r
  obtain ⟨Z,J,A,B,C,D,h⟩ := to_x4 r
  exact no_run (sp := J) (sq := J) (sr := J) (A := A) (B := B) (C := C) (D := D)
    fun a b c d => (h (tup a b c d)).symm

-- The same law with c copied into b, needed for the second graph.
abbrev Vis' : Fin 4 → Type := vis (Fin 6) (Fin 4 × Bool) Bool Bool

noncomputable def uneven' (x : (i : Fin 4) → Vis' i) : K :=
  ind ((x 1 : Fin 4 × Bool).2 = x 2 ∧ Good (x 0) (x 1 : Fin 4 × Bool).1 (x 2) (x 3)) * (1/24)

-- Forgetting the copy turns a mechanism for this law into one for the uneven law.
theorem uneven'_not_x4 : ¬ Realizes K x4 Vis' uneven' := by
  intro r
  obtain ⟨Z,J,A,B,C,D,h⟩ := to_x4 r
  refine no_run (sp := J) (sq := J) (sr := J) (A := A)
    (B := fun c d u v => (B c d u v : Fin 4 × Bool).1) (C := C) (D := D) fun a b c d => ?_
  let E : Bool → Z → Z → Z → Prop := fun e u v w => A c d w = a ∧ B c d u v = (b,e) ∧
    C u w = c ∧ D c v w = d
  have m : ∀ e, pr3 J J J (E e) = ind (e = c ∧ Good a b c d) * (1/24 : K) :=
    fun e => (h (tup a (b,e) c d)).symm
  have s : (fun u v w => A c d w = a ∧ (B c d u v : Fin 4 × Bool).1 = b ∧ C u w = c ∧
      D c v w = d) = fun u v w => E true u v w ∨ E false u v w := by
    funext u v w
    refine propext ⟨fun ⟨h0,h1,h2⟩ => ?_,fun q => ?_⟩
    · cases e : (B c d u v : Fin 4 × Bool).2
      · exact .inr ⟨h0,Prod.ext h1 e,h2⟩
      · exact .inl ⟨h0,Prod.ext h1 e,h2⟩
    · rcases q with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
      · exact ⟨h0,congrArg Prod.fst h1,h2⟩
      · exact ⟨h0,congrArg Prod.fst h1,h2⟩
  refine (congrArg (pr3 J J J) s).trans ?_
  rw [pr3_or J J J _ _ fun u v w q =>
    absurd (show true = false from congrArg Prod.snd (q.1.2.1.symm.trans q.2.2.1))
      (by decide),m,m]
  by_cases g : Good a b c d
  · cases c <;> simp [ind,g] <;> grind
  · simp [ind,g]; grind

def pick2 (P Q : Type) : Fin 2 → Type
  | 0 => P
  | 1 => Q

def pair2 {P Q : Type} (p : P) (q : Q) : (l : Fin 2) → pick2 P Q l
  | 0 => p
  | 1 => q

def sources2 {P Q : Type} (s : Source K P) (t : Source K Q) :
    (l : Fin 2) → Source K (pick2 P Q l)
  | 0 => s
  | 1 => t

-- Two latents that run a mechanism of the graph onto sol give the law of sol.
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem two_realized {X : Fin 4 → Type} {P Q : Type} (E : List (Fin 4 × Fin 4))
    (F : List (List (Fin 4))) (rank : Fin 4 → Nat) (hr : ∀ i j, (i,j) ∈ E → rank i < rank j)
    (grp : Fin 2 → List (Fin 4)) (hg : ∀ l, grp l ∈ F ∧ ∃ i, i ∈ grp l)
    (s : Source K P) (t : Source K Q)
    (f : (i : Fin 4) → ((l : Fin 2) → i ∈ grp l → pick2 P Q l) →
      ((j : Fin 4) → (j,i) ∈ E → X j) → X i)
    (sol : P → Q → (i : Fin 4) → X i)
    (hf : ∀ p q i, f i (fun l _ => pair2 p q l) (fun j _ => sol p q j) = sol p q i) :
    Realizes K (graph E F rank hr) X fun x => s.sum fun p => t.sum fun q => ind (sol p q = x) := by
  let N : Mechanism K (graph E F rank hr) X :=
    ⟨2,pick2 P Q,sources2 s t,fun l i => i ∈ grp l,
      fun l => ⟨(hg l).2,.inr ⟨grp l,(hg l).1,fun _ h => h⟩⟩,f⟩
  refine ⟨N,fun x => ?_⟩
  let V : ((l : Fin 2) → pick2 P Q l) → K := fun z =>
    ind (∀ i, f i (fun l _ => z l) (fun j _ => x j) = x i)
  show (s.sum fun p => t.sum fun q => V fun l => Fin.cases p (fun m : Fin 1 =>
    Fin.cases q (fun o : Fin 0 => o.elim0) m) l) = _
  refine congrArg _ (funext fun p => congrArg _ (funext fun q => ?_))
  have z : (fun l : Fin 2 => (Fin.cases p (fun m : Fin 1 =>
      Fin.cases q (fun o : Fin 0 => o.elim0) m) l : pick2 P Q l)) = pair2 p q := by
    funext l
    have e : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
    rcases e l with rfl | rfl <;> rfl
  rw [z]
  refine congrArg ind (propext ⟨fun h => ?_,fun h => ?_⟩)
  · exact solution_unique N (pair2 p q) (sol p q) x (hf p q) h
  · rw [← h]; exact hf p q

-- Uniform sources on six and on four values.
def sixth : Source K (Fin 6) :=
  ⟨[0,1,2,3,4,5],fun _ => 1/6,by intro; grind,by simp only [weighted]; grind⟩

def quarter : Source K (Fin 4) :=
  ⟨[0,1,2,3],fun _ => 1/4,by intro; grind,by simp only [weighted]; grind⟩

theorem sixth_point (a : Fin 6) : (sixth (K := K)).sum (fun x => ind (x = a)) = 1/6 := by
  simp only [Source.sum,sixth,weighted]
  rcases six_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ind] <;> grind

theorem quarter_point (b : Fin 4) : (quarter (K := K)).sum (fun x => ind (x = b)) = 1/4 := by
  simp only [Source.sum,quarter,weighted]
  rcases four_cases b with rfl | rfl | rfl | rfl <;> simp [ind] <;> grind

-- If the event fixes both uniform values, it has chance 1/24 or 0.
theorem point (S : Fin 6 → Fin 4 → Prop) (a : Fin 6) (b : Fin 4) (G : Prop)
    (h : ∀ p q, S p q ↔ (p = a ∧ q = b) ∧ G) :
    (sixth.sum fun p => quarter.sum fun q => (ind (S p q) : K)) = ind G * (1/24) := by
  have e : ∀ p q, (ind (S p q) : K) = ind (p = a) * ind (q = b) * ind G := by
    intro p q
    rw [show S p q = ((p = a ∧ q = b) ∧ G) from propext (h p q),ind_and,ind_and]
  simp only [e,sum_mul_right,sum_mul,sixth_point,quarter_point]
  grind

-- The two graphs, both with latents {a,c}, {b,c}. z1: b→d, c→d. z2: c→b, b→d.
def z1 : MDAG 4 := graph [(1,3),(2,3)] [[0,2],[1,2]] (fun | 3 => 1 | _ => 0) (by decide)
def z2 : MDAG 4 := graph [(2,1),(1,3)] [[0,2],[1,2]]
  (fun | 1 => 1 | 3 => 2 | _ => 0) (by decide)

theorem uneven_z1 : Realizes K z1 Vis uneven := by
  have r := two_realized (K := K) (X := Vis) [(1,3),(2,3)] [[0,2],[1,2]]
    (fun | 3 => 1 | _ => 0) (by decide) (fun | 0 => [0,2] | 1 => [1,2]) (by decide)
    sixth quarter
    (fun
      | 0 => fun z _ => (z 0 (by decide) : Fin 6)
      | 1 => fun z _ => (z 1 (by decide) : Fin 4)
      | 2 => fun z _ => has (z 0 (by decide)) (z 1 (by decide))
      | 3 => fun _ x =>
        let b : Fin 4 := x 1 (by decide)
        !(x 2 (by decide) : Bool) && decide (b = 3))
    (fun a b => tup a b (has a b) (!has a b && decide (b = 3)))
    (fun p q => four.mpr ⟨rfl,rfl,rfl,rfl⟩)
  obtain ⟨N,hN⟩ := r
  refine ⟨N,fun x => (hN x).trans ?_⟩
  refine point _ (x 0) (x 1) _ fun p q => ⟨fun h => ?_,fun ⟨⟨h0,h1⟩,h2,h3⟩ => ?_⟩
  · subst h; exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  · subst h0; subst h1
    exact funext (four.mpr ⟨rfl,rfl,h2.symm,h3.symm⟩)

theorem uneven_z2 : Realizes K z2 Vis' uneven' := by
  have r := two_realized (K := K) (X := Vis') [(2,1),(1,3)] [[0,2],[1,2]]
    (fun | 1 => 1 | 3 => 2 | _ => 0) (by decide) (fun | 0 => [0,2] | 1 => [1,2]) (by decide)
    sixth quarter
    (fun
      | 0 => fun z _ => (z 0 (by decide) : Fin 6)
      | 1 => fun z x => ((z 1 (by decide) : Fin 4),(x 2 (by decide) : Bool))
      | 2 => fun z _ => has (z 0 (by decide)) (z 1 (by decide))
      | 3 => fun _ x =>
        let b : Fin 4 × Bool := x 1 (by decide)
        !b.2 && decide (b.1 = 3))
    (fun a b => tup a (b,has a b) (has a b) (!has a b && decide (b = 3)))
    (fun p q => four.mpr ⟨rfl,rfl,rfl,rfl⟩)
  obtain ⟨N,hN⟩ := r
  refine ⟨N,fun x => (hN x).trans ?_⟩
  refine point _ (x 0) (x 1 : Fin 4 × Bool).1 _ fun p q =>
    ⟨fun h => ?_,fun ⟨⟨h0,h1⟩,h2,h3,h4⟩ => ?_⟩
  · subst h; exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩
  · subst h0; subst h1
    exact funext (four.mpr ⟨rfl,Prod.ext rfl (h3.symm.trans h2.symm),h3.symm,h4.symm⟩)

-- Claim C28: X4 observationally dominates neither of the two graphs.
theorem x4_not_dominates_uneven : ¬ Dominates K x4 z1 ∧ ¬ Dominates K x4 z2 := by
  have e6 : Interpretations.Enum (Fin 6) := ⟨[0,1,2,3,4,5],by decide⟩
  have e4 : Interpretations.Enum (Fin 4) := ⟨[0,1,2,3],by decide⟩
  have e8 : Interpretations.Enum (Fin 4 × Bool) :=
    ⟨[(0,false),(1,false),(2,false),(3,false),(0,true),(1,true),(2,true),(3,true)],by
      rintro ⟨x,y⟩; revert x y; decide⟩
  have eb := Interpretations.enum_bool
  exact ⟨fun h => uneven_not_x4 (h Vis (four.mpr ⟨e6,e4,eb,eb⟩) _ uneven_z1),
    fun h => uneven'_not_x4 (h Vis' (four.mpr ⟨e6,e8,eb,eb⟩) _ uneven_z2)⟩

end laws

end Figure32a.Uneven

-- Claim C29, the Lean version of C26: for N ≥ 4000 the two-guess law is not a law of X4,
-- although the graph b→d with latents {a,c}, {b,c}, {a,d} realizes it for every N.
-- Nodes 0, 1, 2, 3 are a, b, c, d.
namespace Figure32a.TwoGuess
open Lean.Grind Both Paper Refute SwapLaw Conjecture2 Matching Uneven

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

variable {N : Nat} {P Q R : Type}

-- u stands for 1/N: N copies of u add up to 1.
def Share (N : Nat) (u : K) : Prop := lsum (List.finRange N) (fun _ => u) = 1

-- The number 1/N, with N written as a sum of N ones.
noncomputable def share (N : Nat) : K := 1 / lsum (List.finRange N) fun _ => 1

-- Sums over a list, and averages over one source.
theorem a_nonneg {X : Type} (xs : List X) (f : X → K) (h : ∀ x, 0 ≤ f x) : 0 ≤ lsum xs f := by
  induction xs with
  | nil => simp only [lsum,weighted]; grind
  | cons x xs ih =>
    have := h x
    simp only [lsum,weighted] at ih ⊢
    grind

theorem a_term {X : Type} (xs : List X) (f : X → K) (h : ∀ x, 0 ≤ f x) (y : X) (m : y ∈ xs) :
    f y ≤ lsum xs f := by
  induction xs with
  | nil => exact absurd m (by simp)
  | cons x xs ih =>
    have hx := h x
    have t := a_nonneg xs f h
    rcases List.mem_cons.mp m with e | m
    · subst e
      simp only [lsum,weighted] at t ⊢
      grind
    · have := ih m
      simp only [lsum,weighted] at this ⊢
      grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem a_add {X : Type} (xs : List X) (f g : X → K) :
    lsum xs (fun x => f x + g x) = lsum xs f + lsum xs g := by
  induction xs with
  | nil => simp only [lsum,weighted]; grind
  | cons x xs ih =>
    simp only [lsum,weighted] at ih ⊢
    rw [ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem a_share {u : K} (hu : Share N u) (k : K) :
    lsum (List.finRange N) (fun _ => k * u) = k := by
  have e : lsum (List.finRange N) (fun _ => u) = 1 := hu
  rw [lsum_mul,e]; grind

theorem a_square (t : K) : 0 ≤ t * t := by
  by_cases p : 0 ≤ t
  · exact OrderedRing.mul_nonneg p p
  · have := OrderedRing.mul_nonneg (by grind : 0 ≤ -t) (by grind : 0 ≤ -t)
    grind

-- Some state does no worse than the average.
theorem a_best (s : Source K P) (f : P → K) (k : K) (h : s.sum f ≤ k) : ∃ x, f x ≤ k := by
  apply Classical.byContradiction
  intro no
  have big : ∀ x, 0 < f x - k := by
    intro x
    apply Classical.byContradiction
    intro n
    exact no ⟨x,by grind⟩
  obtain ⟨x,hx⟩ := live_exists s
  have pos := (sum_live_iff s (fun x => f x - k) fun x => by have := big x; grind).mpr
    ⟨x,hx,big x⟩
  have e := sum_add s (fun x => f x - k) (fun _ => k)
  have e' : (fun x => f x - k + k) = f := by funext x; grind
  rw [e',sum_const] at e
  grind

-- If all N products ρ x * μ x are almost u^2, then their sum is almost u and every ρ x and
-- μ x is of order u.
theorem balance {u : K} (hu : Share N u) (u0 : 0 < u) (u1 : 5 * u ≤ 1) (ρ μ : Fin N → K)
    (hρ : ∀ x, 0 ≤ ρ x) (hμ : ∀ x, 0 ≤ μ x) (sρ : lsum (List.finRange N) ρ ≤ 1)
    (sμ : lsum (List.finRange N) μ ≤ 1) (low : ∀ x, u * u * (1 - u) ≤ ρ x * μ x) :
    lsum (List.finRange N) (fun x => ρ x * μ x) ≤ u + u * u ∧
    ∀ x, ρ x ≤ 4 * u ∧ μ x ≤ 4 * u ∧ u ≤ 5 * ρ x ∧ u ≤ 5 * μ x := by
  have uu := OrderedRing.mul_nonneg (by grind : 0 ≤ u) (by grind : 0 ≤ u)
  have u5 : 5 * (u * u) ≤ u := by
    have := OrderedRing.mul_le_mul_of_nonneg_left u1 (by grind : 0 ≤ u)
    grind
  let m : K := u * (1 - u)
  have hm : m = u - u * u := by grind
  let t : Fin N → K := fun x => ρ x + μ x - 2 * m
  have four : ∀ x, 4 * (ρ x * μ x) ≤ (ρ x + μ x) * (ρ x + μ x) := by
    intro x
    have := a_square (ρ x - μ x)
    grind
  have t0 : ∀ x, 0 ≤ t x := by
    intro x
    apply Classical.byContradiction
    intro no
    have lt : ρ x + μ x < 2 * m := by grind
    have a := OrderedRing.mul_le_mul_of_nonneg_left (by grind : ρ x + μ x ≤ 2 * m)
      (by have := hρ x; have := hμ x; grind : 0 ≤ ρ x + μ x)
    have m0 : 0 < m := by grind
    have b := OrderedRing.mul_pos m0 (by grind : 0 < 2 * m - (ρ x + μ x))
    have c := OrderedRing.mul_nonneg (by grind : 0 ≤ m) uu
    have l := low x
    have f := four x
    have e : u * u * (1 - u) = m * m + m * (u * u) := by grind
    rw [e] at l
    generalize ρ x + μ x = s at *
    generalize ρ x * μ x = r at *
    grind
  have st : lsum (List.finRange N) t ≤ 2 * u := by
    have e := a_add (List.finRange N) t fun _ => 2 * (1 - u) * u
    have e' : (fun x => t x + 2 * (1 - u) * u) = fun x => ρ x + μ x := by
      funext x; grind
    rw [e',a_add,a_share hu] at e
    grind
  have tle : ∀ x, t x ≤ 2 * u := fun x => by
    have := a_term _ t t0 x (List.mem_finRange x)
    grind
  have top : ∀ x, ρ x ≤ 4 * u ∧ μ x ≤ 4 * u := by
    intro x
    have a := tle x; have b := hρ x; have c := hμ x
    grind
  refine ⟨?_,fun x => ⟨(top x).1,(top x).2,?_,?_⟩⟩
  · have le : ∀ x, ρ x * μ x ≤ m * (1 - u) * u + (m + u / 2) * t x := by
      intro x
      have f := four x
      have a := OrderedRing.mul_le_mul_of_nonneg_left (tle x) (t0 x)
      have e : (ρ x + μ x) * (ρ x + μ x) = 4 * (m * m) + 4 * (m * t x) + t x * t x := by grind
      have e1 : m * (1 - u) * u = m * m := by grind
      have e2 : (m + u / 2) * t x = m * t x + t x * (2 * u) / 4 := by grind
      rw [e] at f
      rw [e1,e2]
      generalize ρ x * μ x = r at *
      generalize t x * t x = r1 at *
      generalize t x * (2 * u) = r2 at *
      generalize m * t x = r3 at *
      generalize m * m = r4 at *
      grind
    have s := lsum_le (List.finRange N) _ _ fun x _ => le x
    rw [a_add,a_share hu,lsum_mul] at s
    have a := OrderedRing.mul_le_mul_of_nonneg_left st (by grind : 0 ≤ m + u / 2)
    have c := OrderedRing.mul_nonneg (by grind : 0 ≤ u) uu
    have e : m * (1 - u) + (m + u / 2) * (2 * u) = u + u * u - u * (u * u) := by grind
    generalize (m + u / 2) * lsum (List.finRange N) t = z at *
    grind
  · have a := OrderedRing.mul_le_mul_of_nonneg_left (top x).2 (hρ x)
    have l := low x
    apply Classical.byContradiction
    intro no
    have b := OrderedRing.mul_pos u0 (by grind : 0 < u - 5 * ρ x)
    have c := OrderedRing.mul_le_mul_of_nonneg_left u5 (by grind : 0 ≤ u)
    grind
  · have a := OrderedRing.mul_le_mul_of_nonneg_left (top x).1 (hμ x)
    have l := low x
    apply Classical.byContradiction
    intro no
    have b := OrderedRing.mul_pos u0 (by grind : 0 < u - 5 * μ x)
    have c := OrderedRing.mul_le_mul_of_nonneg_left u5 (by grind : 0 ≤ u)
    grind

-- What the law says about the three sources of X4. C is c = 1, D1 is d = 1 when c = 1,
-- D0 is d = 1 when c = 0. The pair (α,_) is a for c = 1, d = 0, (_,τ) is a for c = 0, d = 1,
-- (a0,t0) is a for c = d = 0. β, γ, β0 are b in the same three cases.
structure Facts (sp : Source K P) (sq : Source K Q) (sr : Source K R) (u : K)
    (C : P → R → Prop) (D1 D0 : Q → R → Prop) (α τ a0 t0 : R → Fin N)
    (β γ β0 : P → Q → Fin N) : Prop where
  cell1 : ∀ x, pr3 sp sq sr (fun p q r => (C p r ∧ ¬ D1 q r) ∧ α r = x ∧ β p q = x) =
    u * u * (1 - u)
  hit1 : ∀ p q r, Live sp p → Live sq q → Live sr r → C p r → ¬ D1 q r → β p q = α r
  mass1 : pr3 sp sq sr (fun p q r => C p r ∧ ¬ D1 q r) = u * (1 - u)
  both : pr3 sp sq sr (fun p q r => C p r ∧ D1 q r) = u * u
  cell2 : ∀ y, pr3 sp sq sr (fun p q r => (¬ C p r ∧ D0 q r) ∧ τ r = y ∧ γ p q = y) =
    u * u * (1 - u)
  hit2 : ∀ p q r, Live sp p → Live sq q → Live sr r → ¬ C p r → D0 q r → γ p q = τ r
  mass2 : pr3 sp sq sr (fun p q r => ¬ C p r ∧ D0 q r) = u * (1 - u)
  miss : ∀ p q r, Live sp p → Live sq q → Live sr r → ¬ C p r → ¬ D0 q r →
    β0 p q ≠ a0 r ∧ β0 p q ≠ t0 r
  wide : ∀ z, 2 * u - 5 * (u * u) ≤ sr.sum fun r => ind (z = a0 r ∨ z = t0 r)

-- At most two labels z are equal to s or to t.
theorem b_two (s t : Fin N) :
    lsum (List.finRange N) (fun z => (ind (z = s ∨ z = t) : K)) ≤ 2 := by
  have one : ∀ s : Fin N, lsum (List.finRange N) (fun z => (ind (z = s) : K)) ≤ 1 := fun s =>
    at_most_one _ (List.nodup_finRange N) _ fun x _ y _ a b => a.trans b.symm
  have le := lsum_le (List.finRange N) (fun z => (ind (z = s ∨ z = t) : K))
    (fun z => ind (z = s) + ind (z = t)) fun z _ => by
      by_cases a : z = s
      · rw [ind_true (.inl a),ind_true a]
        have : (0:K) ≤ ind (z = t) := ind_nonneg _
        grind
      · by_cases b : z = t
        · rw [ind_true (.inr b),ind_false a,ind_true b]; grind
        · rw [ind_false fun h => h.elim a b,ind_false a,ind_false b]; grind
  rw [a_add] at le
  have := one s
  have := one t
  grind

section steps
variable {sp : Source K P} {sq : Source K Q} {sr : Source K R} {u : K}
  {C : P → R → Prop} {D1 D0 : Q → R → Prop} {α τ a0 t0 : R → Fin N} {β γ β0 : P → Q → Fin N}

-- A label takes each value in turn, so its chances add up to at most 1.
theorem a_total (s : Source K R) (f : R → Fin N) :
    lsum (List.finRange N) (fun v => s.sum fun r => (ind (f r = v) : K)) ≤ 1 := by
  rw [lsum_swap,← sum_one s]
  refine sum_le _ _ _ fun r _ => ?_
  have e := pick (K := K) (List.finRange N) (List.nodup_finRange N) (f r) (fun _ => 1)
    (List.mem_finRange _)
  have e' : (fun x => (ind (f r = x) : K) * 1) = fun x => ind (f r = x) := by funext x; grind
  rw [e'] at e
  rw [e]; grind

-- An event E of chance u(1-u) on which two labels agree. Then the labels have small
-- chances, and they rarely agree outside E.
theorem a_labels (hu : Share N u) (u0 : 0 < u) (u1 : 4000 * u ≤ 1) (E : P → Q → R → Prop)
    (f : R → Fin N) (g : P → Q → Fin N)
    (cell : ∀ x, pr3 sp sq sr (fun p q r => E p q r ∧ f r = x ∧ g p q = x) = u * u * (1 - u))
    (hit : ∀ p q r, Live sp p → Live sq q → Live sr r → E p q r → g p q = f r)
    (mass : pr3 sp sq sr E = u * (1 - u)) :
    (∀ v, u ≤ 5 * sr.sum fun r => ind (f r = v)) ∧
    (∀ v, (sp.sum fun p => sq.sum fun q => (ind (g p q = v) : K)) ≤ 4 * u) ∧
    pr3 sp sq sr (fun p q r => g p q = f r ∧ ¬ E p q r) ≤ 2 * (u * u) := by
  let ρ : Fin N → K := fun v => sr.sum fun r => ind (f r = v)
  let μ : Fin N → K := fun v => sp.sum fun p => sq.sum fun q => ind (g p q = v)
  have box : ∀ v, pr3 sp sq sr (fun p q r => f r = v ∧ g p q = v) = ρ v * μ v := by
    intro v
    simp only [pr3,ind_and,sum_mul_right,sum_mul,ρ,μ]
  have sμ : lsum (List.finRange N) μ ≤ 1 := by
    have e := a_total (prod sp sq) fun z => g z.1 z.2
    simp only [sum_prod] at e
    exact e
  obtain ⟨b1,b2⟩ := balance hu u0 (by grind) ρ μ
    (fun v => sum_ind_nonneg _ _ fun _ => ind_nonneg _)
    (fun v => sum_ind_nonneg _ _ fun _ => sum_ind_nonneg _ _ fun _ => ind_nonneg _)
    (a_total sr f) sμ fun v => by
      rw [← cell v,← box]
      exact pr3_le _ _ _ _ _ fun _ _ _ _ _ _ z => z.2
  refine ⟨fun v => (b2 v).2.2.1,fun v => (b2 v).2.1,?_⟩
  have diag : pr3 sp sq sr (fun p q r => g p q = f r) ≤
      lsum (List.finRange N) fun v => ρ v * μ v := by
    simp only [← box,pr3,lsum_swap]
    refine sum_le _ _ _ fun p _ => sum_le _ _ _ fun q _ => sum_le _ _ _ fun r _ => ?_
    by_cases e : g p q = f r
    · have t := a_term (List.finRange N) (fun v => (ind (f r = v ∧ g p q = v) : K))
        (fun _ => ind_nonneg _) (f r) (List.mem_finRange _)
      simp only [e,and_self] at t ⊢
      rw [ind_true trivial] at t
      rw [ind_true trivial]; exact t
    · rw [ind_false e]
      exact a_nonneg _ _ fun _ => ind_nonneg _
  have s := pr3_or sp sq sr E (fun p q r => g p q = f r ∧ ¬ E p q r) fun _ _ _ z => z.2.2 z.1
  have l := pr3_le sp sq sr (fun p q r => E p q r ∨ g p q = f r ∧ ¬ E p q r)
    (fun p q r => g p q = f r) fun p q r hp hq hr z => z.elim (hit p q r hp hq hr) And.left
  grind

-- Source p guesses α: for some q0, the event c = 1 is almost the event β p q0 = α r, and
-- β p q0 takes each value rarely.
theorem step1 (hu : Share N u) (u0 : 0 < u) (u1 : 4000 * u ≤ 1)
    (F : Facts sp sq sr u C D1 D0 α τ a0 t0 β γ β0) :
    (∃ q0, (sp.sum fun p => sr.sum fun r => ind (C p r ∧ β p q0 ≠ α r) +
        ind (¬ C p r ∧ β p q0 = α r)) ≤ 3 * (u * u) ∧
      ∀ v, sp.sum (fun p => (ind (β p q0 = v) : K)) ≤ 34 * u) ∧
    (∀ v, u ≤ 5 * sr.sum fun r => ind (α r = v)) ∧
    (∀ v, (sp.sum fun p => sq.sum fun q => (ind (β p q = v) : K)) ≤ 4 * u) ∧
    pr3 sp sq sr (fun p q r => C p r ∧ β p q ≠ α r) ≤ u * u := by
  obtain ⟨hα,top,rest⟩ := a_labels hu u0 u1 (fun p q r => C p r ∧ ¬ D1 q r) α β F.cell1
    (fun p q r hp hq hr z => F.hit1 p q r hp hq hr z.1 z.2) F.mass1
  have off : pr3 sp sq sr (fun p q r => C p r ∧ β p q ≠ α r) ≤ u * u := by
    rw [← F.both]
    refine pr3_le _ _ _ _ _ fun p q r hp hq hr z => ⟨z.1,Classical.byContradiction fun n => ?_⟩
    exact z.2 (F.hit1 p q r hp hq hr z.1 n)
  refine ⟨?_,hα,top,off⟩
  have over : pr3 sp sq sr (fun p q r => ¬ C p r ∧ β p q = α r) ≤ 2 * (u * u) := by
    have := pr3_le sp sq sr (fun p q r => ¬ C p r ∧ β p q = α r)
      (fun p q r => β p q = α r ∧ ¬ (C p r ∧ ¬ D1 q r))
      fun _ _ _ _ _ _ z => ⟨z.2,fun h => z.1 h.1⟩
    grind
  have sum : (sq.sum fun q => sp.sum fun p => sr.sum fun r => ind (C p r ∧ β p q ≠ α r) +
      ind (¬ C p r ∧ β p q = α r)) ≤ 3 * (u * u) := by
    rw [← sum_comm]
    simp only [sum_add]
    simp only [pr3] at off over
    grind
  obtain ⟨q0,h0⟩ := a_best sq _ _ sum
  refine ⟨q0,h0,fun v => ?_⟩
  let ρ : K := sr.sum fun r => ind (α r = v)
  let x : K := sp.sum fun p => ind (β p q0 = v)
  have hρ : u ≤ 5 * ρ := hα v
  -- The event C with α = v is little more likely than α = v = β.
  have c1 : (sp.sum fun p => sr.sum fun r => (ind (C p r ∧ α r = v) : K)) ≤
      u * u + ρ * (4 * u) := by
    have a := pr3_le sp sq sr (fun p q r => C p r ∧ α r = v)
      (fun p q r => (C p r ∧ β p q ≠ α r) ∨ (α r = v ∧ β p q = v ∧ β p q = α r))
      fun p q r _ _ _ z => by
        by_cases e : β p q = α r
        · exact .inr ⟨z.2,e.trans z.2,e⟩
        · exact .inl ⟨z.1,e⟩
    rw [pr3_or _ _ _ _ _ fun _ _ _ z => z.1.2 z.2.2.2] at a
    have b := pr3_le sp sq sr (fun p q r => α r = v ∧ β p q = v ∧ β p q = α r)
      (fun p q r => α r = v ∧ β p q = v) fun _ _ _ _ _ _ z => ⟨z.1,z.2.1⟩
    have e : pr3 sp sq sr (fun p q r => α r = v ∧ β p q = v) =
        ρ * sp.sum fun p => sq.sum fun q => ind (β p q = v) := by
      simp only [pr3,ind_and,sum_mul_right,sum_mul,ρ]
    have e' : pr3 sp sq sr (fun p q r => C p r ∧ α r = v) =
        sp.sum fun p => sr.sum fun r => (ind (C p r ∧ α r = v) : K) := by
      simp only [pr3,sum_const]
    have t := OrderedRing.mul_le_mul_of_nonneg_left (top v) (by grind : 0 ≤ ρ)
    rw [e] at b
    rw [e'] at a
    grind
  have c2 : ρ * x ≤ (sp.sum fun p => sr.sum fun r => (ind (C p r ∧ α r = v) : K)) +
      sp.sum fun p => sr.sum fun r => ind (C p r ∧ β p q0 ≠ α r) +
        ind (¬ C p r ∧ β p q0 = α r) := by
    have e : ρ * x = sp.sum fun p => sr.sum fun r => ind (α r = v ∧ β p q0 = v) := by
      simp only [ind_and,sum_mul_right,sum_mul,ρ,x]
    rw [e]
    simp only [← sum_add]
    refine sum_le _ _ _ fun p _ => sum_le _ _ _ fun r _ => ?_
    have n1 : (0:K) ≤ ind (C p r ∧ α r = v) := ind_nonneg _
    have n2 : (0:K) ≤ ind (C p r ∧ β p q0 ≠ α r) := ind_nonneg _
    have n3 : (0:K) ≤ ind (¬ C p r ∧ β p q0 = α r) := ind_nonneg _
    by_cases h : α r = v ∧ β p q0 = v
    · rw [ind_true h]
      by_cases c : C p r
      · rw [ind_true ⟨c,h.1⟩]; grind
      · rw [ind_true (P := ¬ C p r ∧ β p q0 = α r) ⟨c,h.2.trans h.1.symm⟩]; grind
    · rw [ind_false h]; grind
  show x ≤ 34 * u
  apply Classical.byContradiction
  intro no
  have a := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 34 * u ≤ x) (by grind : 0 ≤ ρ)
  have b := OrderedRing.mul_le_mul_of_nonneg_left hρ (by grind : 0 ≤ u)
  have c := OrderedRing.mul_pos u0 u0
  grind

-- Source q guesses τ: for some p0, the event D0 is almost the event γ p0 q = τ r.
theorem step2 (hu : Share N u) (u0 : 0 < u) (u1 : 4000 * u ≤ 1)
    (F : Facts sp sq sr u C D1 D0 α τ a0 t0 β γ β0)
    (top : ∀ v, (sp.sum fun p => sq.sum fun q => (ind (β p q = v) : K)) ≤ 4 * u)
    (off : pr3 sp sq sr (fun p q r => C p r ∧ β p q ≠ α r) ≤ u * u) :
    (∃ p0, (sq.sum fun q => sr.sum fun r => ind (D0 q r ∧ γ p0 q ≠ τ r) +
        ind (¬ D0 q r ∧ γ p0 q = τ r)) ≤ 9 * (u * u)) ∧
    (∀ v, u ≤ 5 * sr.sum fun r => ind (τ r = v)) ∧
    (sq.sum fun q => sr.sum fun r => (ind (D0 q r) : K)) ≤ u + 6 * (u * u) := by
  obtain ⟨hτ,_,rest⟩ := a_labels hu u0 u1 (fun p q r => ¬ C p r ∧ D0 q r) τ γ F.cell2
    (fun p q r hp hq hr z => F.hit2 p q r hp hq hr z.1 z.2) F.mass2
  let d : K := sq.sum fun q => sr.sum fun r => ind (D0 q r)
  let X : K := pr3 sp sq sr fun p q r => C p r ∧ D0 q r
  have hd : d = X + u * (1 - u) := by
    rw [← F.mass2]
    show _ = pr3 _ _ _ _ + _
    rw [← pr3_or _ _ _ _ _ fun _ _ _ z => z.2.1 z.1.1]
    have e : (fun p q r => C p r ∧ D0 q r ∨ ¬ C p r ∧ D0 q r) = fun _ q r => D0 q r := by
      funext p q r
      refine propext ⟨fun z => z.elim And.right And.right,fun z => ?_⟩
      by_cases c : C p r
      · exact .inl ⟨c,z⟩
      · exact .inr ⟨c,z⟩
    rw [e]
    simp only [pr3,sum_const,d]
  -- Given r, the events C and D0 are independent, and C is unlikely.
  have hX : X ≤ 4 * u * d + u * u := by
    let c : R → K := fun r => sp.sum fun p => ind (C p r)
    let e : R → K := fun r => sq.sum fun q => ind (D0 q r)
    let w : R → K := fun r => sp.sum fun p => sq.sum fun q => ind (C p r ∧ β p q ≠ α r)
    have eX : X = sr.sum fun r => c r * e r := by
      simp only [X,pr3]
      rw [sum_rotate]
      simp only [ind_and,sum_mul_right,sum_mul,c,e]
    have ed : d = sr.sum e := sum_comm _ _ _
    have ew : sr.sum w ≤ u * u := by
      have := off
      simp only [pr3] at this
      rw [sum_rotate] at this
      exact this
    have le : ∀ r, c r * e r ≤ 4 * u * e r + w r := by
      intro r
      have h : c r ≤ 4 * u + w r := by
        have a : c r ≤ (sp.sum fun p => sq.sum fun q => (ind (β p q = α r) : K)) + w r := by
          have i : c r = sp.sum fun p => sq.sum fun _ => ind (C p r) := by
            simp only [sum_const,c]
          rw [i]
          simp only [w,← sum_add]
          refine sum_le _ _ _ fun p _ => sum_le _ _ _ fun q _ => ?_
          have n1 : (0:K) ≤ ind (C p r ∧ β p q ≠ α r) := ind_nonneg _
          have n2 : (ind (C p r) : K) ≤ 1 := ind_le_one _
          by_cases h : β p q = α r
          · rw [ind_true h]; grind
          · rw [ind_false h]
            have := ind_mono (K := K) (fun z : C p r => And.intro z h)
            grind
        have := top (α r)
        grind
      have e0 : 0 ≤ e r ∧ e r ≤ 1 := chance sq _
      have w0 : 0 ≤ w r := sum_ind_nonneg _ _ fun _ => sum_ind_nonneg _ _ fun _ => ind_nonneg _
      have a := OrderedRing.mul_le_mul_of_nonneg_left h e0.1
      have b := OrderedRing.mul_le_mul_of_nonneg_left e0.2 w0
      grind
    have s := sum_le sr _ _ fun r _ => le r
    rw [sum_add,sum_mul,← ed,← eX] at s
    grind
  have uu := OrderedRing.mul_pos u0 u0
  have X0 : 0 ≤ X := sum_ind_nonneg _ _ fun _ => sum_ind_nonneg _ _ fun _ =>
    sum_ind_nonneg _ _ fun _ => ind_nonneg _
  have X6 : X ≤ 6 * (u * u) := by
    have a := OrderedRing.mul_le_mul_of_nonneg_left u1 X0
    have b := OrderedRing.mul_nonneg (by grind : 0 ≤ u) (by grind : 0 ≤ u * u)
    rw [hd] at hX
    have e : 4 * u * (X + u * (1 - u)) = X * (4000 * u) / 1000 + 4 * (u * u) - 4 * (u * (u * u)) := by
      grind
    rw [e] at hX
    generalize X * (4000 * u) = z at *
    generalize u * (u * u) = z' at *
    grind
  refine ⟨?_,hτ,by show d ≤ _; grind⟩
  have one : pr3 sp sq sr (fun p q r => D0 q r ∧ γ p q ≠ τ r) ≤ X :=
    pr3_le _ _ _ _ _ fun p q r hp hq hr z => ⟨Classical.byContradiction fun n =>
      z.2 (F.hit2 p q r hp hq hr n z.1),z.1⟩
  have two := pr3_le sp sq sr (fun p q r => ¬ D0 q r ∧ γ p q = τ r)
    (fun p q r => γ p q = τ r ∧ ¬ (¬ C p r ∧ D0 q r))
    fun _ _ _ _ _ _ z => ⟨z.2,fun h => z.1 h.2⟩
  refine a_best sp _ _ ?_
  simp only [sum_add]
  simp only [pr3] at one two rest
  grind

-- Every r lies in at most two of the N sets, and each of the others has its share.
theorem slim (hu : Share N u) (u0 : 0 < u)
    (wide : ∀ z : Fin N, 2 * u - 5 * (u * u) ≤ sr.sum fun r => ind (z = a0 r ∨ z = t0 r))
    (z : Fin N) : sr.sum (fun r => (ind (z = a0 r ∨ z = t0 r) : K)) ≤ 7 * u := by
  let f : Fin N → K := fun z => sr.sum fun r => ind (z = a0 r ∨ z = t0 r)
  have tot : lsum (List.finRange N) f ≤ 2 := by
    show lsum (List.finRange N) (fun z => sr.sum fun r => ind (z = a0 r ∨ z = t0 r)) ≤ 2
    rw [lsum_swap]
    have := sum_le sr _ (fun _ => (2:K)) fun r _ => b_two (a0 r) (t0 r)
    rw [sum_const] at this
    exact this
  have low : lsum (List.finRange N) (fun _ : Fin N => 2 * u - 5 * (u * u)) = 2 - 5 * u := by
    have e : (fun _ : Fin N => 2 * u - 5 * (u * u)) = fun _ => (2 - 5 * u) * u := by
      funext _; grind
    have h : lsum (List.finRange N) (fun _ => u) = 1 := hu
    rw [e,lsum_mul,h]; grind
  have t := a_term (List.finRange N) (fun z => f z - (2 * u - 5 * (u * u)))
    (fun z => by have : _ ≤ f z := wide z; grind) z (List.mem_finRange z)
  have e := a_add (List.finRange N) (fun z => f z - (2 * u - 5 * (u * u)))
    fun _ => 2 * u - 5 * (u * u)
  have e' : (fun z => f z - (2 * u - 5 * (u * u)) + (2 * u - 5 * (u * u))) = f := by
    funext z; grind
  rw [e',low] at e
  have sq := OrderedRing.mul_pos u0 u0
  show f z ≤ 7 * u
  generalize u * u = w at *
  grind

-- If r is in the set of β0 p q then c = 1 or d = 1, so the two events cover that set.
theorem step3 (F : Facts sp sq sr u C D1 D0 α τ a0 t0 β γ β0) (x : P → Fin N) (y : Q → Fin N)
    (h1 : (sp.sum fun p => sr.sum fun r => ind (C p r ∧ x p ≠ α r) +
      ind (¬ C p r ∧ x p = α r)) ≤ 3 * (u * u))
    (h2 : (sq.sum fun q => sr.sum fun r => ind (D0 q r ∧ y q ≠ τ r) +
      ind (¬ D0 q r ∧ y q = τ r)) ≤ 9 * (u * u))
    (hD : (sq.sum fun q => sr.sum fun r => (ind (D0 q r) : K)) ≤ u + 6 * (u * u)) :
    ∃ q1, (sp.sum fun p =>
      sr.sum (fun r => ind (α r = x p ∧ ¬ (β0 p q1 = a0 r ∨ β0 p q1 = t0 r))) +
      sr.sum (fun r => ind (τ r = y q1 ∧ ¬ (β0 p q1 = a0 r ∨ β0 p q1 = t0 r)))) ≤
      36 * (u * u) := by
  let G : P → Q → R → Prop := fun p q r => β0 p q = a0 r ∨ β0 p q = t0 r
  let H : P → Q → R → K := fun p q r => ind (α r = x p ∧ ¬ G p q r) + ind (τ r = y q ∧ ¬ G p q r)
  let e1 : P → R → K := fun p r => ind (C p r ∧ x p ≠ α r) + ind (¬ C p r ∧ x p = α r)
  let e2 : Q → R → K := fun q r => ind (D0 q r ∧ y q ≠ τ r) + ind (¬ D0 q r ∧ y q = τ r)
  have point : ∀ p q r, Live sp p → Live sq q → Live sr r →
      H p q r + ind (G p q r) ≤ (ind (C p r) + e1 p r) + (ind (D0 q r) + e2 q r) := by
    intro p q r hp hq hr
    have m := F.miss p q r hp hq hr
    simp only [H,e1,e2,G]
    rw [eq_comm (a := α r),eq_comm (a := τ r)]
    by_cases c : C p r <;> by_cases d : D0 q r <;> by_cases a : x p = α r <;>
      by_cases b : y q = τ r <;> by_cases g : β0 p q = a0 r ∨ β0 p q = t0 r <;>
      first
      | exact absurd g fun g => g.elim (m c d).1 (m c d).2
      | (simp [ind,c,d,a,b,g] <;> grind)
  have all : (sp.sum fun p => sq.sum fun q => sr.sum fun r => H p q r + ind (G p q r)) ≤
      sp.sum fun p => sq.sum fun q => sr.sum fun r =>
        (ind (C p r) + e1 p r) + (ind (D0 q r) + e2 q r) :=
    sum_le _ _ _ fun p hp => sum_le _ _ _ fun q hq => sum_le _ _ _ fun r hr =>
      point p q r hp hq hr
  simp only [sum_add,sum_const] at all
  have hC : (sp.sum fun p => sr.sum fun r => (ind (C p r) : K)) = u := by
    have e := pr3_or sp sq sr (fun p q r => C p r ∧ ¬ D1 q r) (fun p q r => C p r ∧ D1 q r)
      fun _ _ _ h => h.1.2 h.2.2
    rw [F.mass1,F.both] at e
    have e' : (fun p q r => (C p r ∧ ¬ D1 q r) ∨ (C p r ∧ D1 q r)) =
        fun p (_ : Q) r => C p r := by
      funext p q r; exact propext ⟨fun h => h.elim And.left And.left,fun h =>
        (Classical.em (D1 q r)).elim (fun d => .inr ⟨h,d⟩) fun d => .inl ⟨h,d⟩⟩
    rw [e'] at e
    simp only [pr3,sum_const] at e
    rw [e]; grind
  have hG : 2 * u - 5 * (u * u) ≤ sp.sum fun p => sq.sum fun q => sr.sum fun r =>
      (ind (G p q r) : K) := by
    have := sum_le sp (fun _ => 2 * u - 5 * (u * u)) (fun p => sq.sum fun q => sr.sum fun r =>
      (ind (G p q r) : K)) fun p _ => by
        have := sum_le sq (fun _ => 2 * u - 5 * (u * u)) (fun q => sr.sum fun r =>
          (ind (G p q r) : K)) fun q _ => F.wide (β0 p q)
        rwa [sum_const] at this
    rwa [sum_const] at this
  have k1 : (sp.sum fun p => sr.sum (e1 p)) ≤ 3 * (u * u) := h1
  have k2 : (sq.sum fun q => sr.sum (e2 q)) ≤ 9 * (u * u) := h2
  refine a_best sq _ _ ?_
  rw [sum_comm]
  have eH : (sp.sum fun p => sq.sum fun q => sr.sum fun r => H p q r) = sp.sum fun p =>
      sq.sum fun q => sr.sum (fun r => ind (α r = x p ∧ ¬ (β0 p q = a0 r ∨ β0 p q = t0 r))) +
        sr.sum (fun r => ind (τ r = y q ∧ ¬ (β0 p q = a0 r ∨ β0 p q = t0 r))) := by
    simp only [H,G,sum_add]
  rw [← eH]
  have nn : 0 ≤ sp.sum fun p => sr.sum (e1 p) := sum_ind_nonneg _ _ fun p =>
    sum_ind_nonneg _ _ fun r => by
      have a : (0:K) ≤ ind (C p r ∧ x p ≠ α r) := ind_nonneg _
      have b : (0:K) ≤ ind (¬ C p r ∧ x p = α r) := ind_nonneg _
      show 0 ≤ ind _ + ind _
      grind
  generalize u * u = w at *
  grind

-- Most p are good. Three good p with different b would leave too little room for B, so
-- the good p use at most two sets, and each set takes few of them.
theorem finish {X Z : Type} (sp : Source K P) (sr : Source K R) (u0 : 0 < u)
    (u1 : 4000 * u ≤ 1) (x : P → X) (b : P → Z) (α : R → X) (G : Z → R → Prop) (B : R → Prop)
    (two : ∀ r z1 z2 z3, G z1 r → G z2 r → G z3 r → z1 = z2 ∨ z1 = z3 ∨ z2 = z3)
    (hx : ∀ v, sp.sum (fun p => (ind (x p = v) : K)) ≤ 34 * u)
    (hα : ∀ v, u ≤ 5 * sr.sum fun r => ind (α r = v))
    (hB : u ≤ 5 * sr.sum fun r => ind (B r))
    (hG : ∀ z, sr.sum (fun r => (ind (G z r) : K)) ≤ 7 * u)
    (hd : (sp.sum fun p => sr.sum (fun r => ind (α r = x p ∧ ¬ G (b p) r)) +
      sr.sum (fun r => ind (B r ∧ ¬ G (b p) r))) ≤ 36 * (u * u)) : False := by
  let d : P → K := fun p => sr.sum (fun r => ind (α r = x p ∧ ¬ G (b p) r)) +
    sr.sum (fun r => ind (B r ∧ ¬ G (b p) r))
  have hd' : sp.sum d ≤ 36 * (u * u) := hd
  have d1 : ∀ p, sr.sum (fun r => (ind (α r = x p ∧ ¬ G (b p) r) : K)) ≤ d p := fun p => by
    have := (chance (K := K) sr fun r => B r ∧ ¬ G (b p) r).1
    show _ ≤ _ + _
    grind
  have d2 : ∀ p, sr.sum (fun r => (ind (B r ∧ ¬ G (b p) r) : K)) ≤ d p := fun p => by
    have := (chance (K := K) sr fun r => α r = x p ∧ ¬ G (b p) r).1
    show _ ≤ _ + _
    grind
  have d0 : ∀ p, 0 ≤ d p := fun p => by
    have := (chance (K := K) sr fun r => B r ∧ ¬ G (b p) r).1
    have := d2 p
    grind
  let ok : P → Prop := fun p => 20 * d p ≤ u
  have bad : sp.sum (fun p => (ind (¬ ok p) : K)) ≤ 720 * u := by
    have l := sum_le sp (fun p => u * ind (¬ ok p)) (fun p => 20 * d p) fun p _ => by
      have := d0 p
      by_cases h : ok p
      · rw [ind_false fun n => n h]; grind
      · rw [ind_true h]
        have : ¬ 20 * d p ≤ u := h
        grind
    rw [sum_mul,sum_mul] at l
    apply Classical.byContradiction
    intro n
    have := OrderedRing.mul_pos u0 (by grind :
      0 < sp.sum (fun p => (ind (¬ ok p) : K)) - 720 * u)
    grind
  have each : ∀ z, 3 * sp.sum (fun p => (ind (ok p ∧ b p = z) : K)) ≤ 4760 * u := by
    intro z
    have l := sum_le sp (fun p => (3 * u) * ind (ok p ∧ b p = z))
      (fun p => 20 * sr.sum fun r => ind (x p = α r) * ind (G z r)) fun p _ => by
        by_cases h : ok p ∧ b p = z
        · rw [ind_true h]
          obtain ⟨h,e⟩ := h
          subst e
          have h : 20 * d p ≤ u := h
          have a := hα (x p)
          have c := d1 p
          have s := sum_add sr (fun r => (ind (α r = x p ∧ ¬ G (b p) r) : K))
            fun r => ind (x p = α r) * ind (G (b p) r)
          have s' := sum_le sr (fun r => (ind (α r = x p) : K))
            (fun r => ind (α r = x p ∧ ¬ G (b p) r) + ind (x p = α r) * ind (G (b p) r))
            fun r _ => by
              by_cases i : α r = x p
              · by_cases g : G (b p) r
                · rw [ind_true i,ind_true i.symm,ind_true g,ind_false fun n => n.2 g]; grind
                · rw [ind_true i,ind_true i.symm,ind_false g,ind_true ⟨i,g⟩]; grind
              · rw [ind_false i,ind_false fun n => i n.1,ind_false fun n => i n.symm]; grind
          grind
        · rw [ind_false h]
          have := sum_ind_nonneg sr (fun r => (ind (x p = α r) * ind (G z r) : K)) fun r =>
            OrderedRing.mul_nonneg (ind_nonneg _) (ind_nonneg _)
          grind
    rw [sum_mul,sum_mul,sum_comm] at l
    have m := sum_le sr (fun r => sp.sum fun p => (ind (x p = α r) * ind (G z r) : K))
      (fun r => (34 * u) * ind (G z r)) fun r _ => by
        rw [sum_mul_right]
        exact OrderedRing.mul_le_mul_of_nonneg_right (hx (α r)) (ind_nonneg _)
    rw [sum_mul] at m
    have g := OrderedRing.mul_le_mul_of_nonneg_left (hG z) (by grind : 0 ≤ 34 * u)
    apply Classical.byContradiction
    intro n
    have := OrderedRing.mul_pos u0 (by grind :
      0 < 3 * sp.sum (fun p => (ind (ok p ∧ b p = z) : K)) - 4760 * u)
    grind
  have three : ∀ p1 p2 p3, ok p1 → ok p2 → ok p3 →
      b p1 = b p2 ∨ b p1 = b p3 ∨ b p2 = b p3 := by
    intro p1 p2 p3 o1 o2 o3
    apply Classical.byContradiction
    intro n
    have l := sum_le sr (fun r => (ind (B r) : K)) (fun r => ind (B r ∧ ¬ G (b p1) r) +
      ind (B r ∧ ¬ G (b p2) r) + ind (B r ∧ ¬ G (b p3) r)) fun r _ => by
        have n1 : (0:K) ≤ ind (B r ∧ ¬ G (b p1) r) := ind_nonneg _
        have n2 : (0:K) ≤ ind (B r ∧ ¬ G (b p2) r) := ind_nonneg _
        have n3 : (0:K) ≤ ind (B r ∧ ¬ G (b p3) r) := ind_nonneg _
        by_cases k : B r
        · rw [ind_true k]
          by_cases g1 : G (b p1) r
          · by_cases g2 : G (b p2) r
            · by_cases g3 : G (b p3) r
              · exact absurd (two r _ _ _ g1 g2 g3) n
              · rw [ind_true (⟨k,g3⟩ : B r ∧ ¬ G (b p3) r)]; grind
            · rw [ind_true (⟨k,g2⟩ : B r ∧ ¬ G (b p2) r)]; grind
          · rw [ind_true (⟨k,g1⟩ : B r ∧ ¬ G (b p1) r)]; grind
        · rw [ind_false k]; grind
    rw [sum_add,sum_add] at l
    have := d2 p1
    have := d2 p2
    have := d2 p3
    have o1 : 20 * d p1 ≤ u := o1
    have o2 : 20 * d p2 ≤ u := o2
    have o3 : 20 * d p3 ≤ u := o3
    grind
  have cover : ∃ z1 z2, ∀ p, ok p → b p = z1 ∨ b p = z2 := by
    obtain ⟨p0,_⟩ := live_exists sp
    by_cases h1 : ∃ p1, ok p1
    · obtain ⟨p1,o1⟩ := h1
      by_cases h2 : ∃ p2, ok p2 ∧ b p2 ≠ b p1
      · obtain ⟨p2,o2,ne⟩ := h2
        refine ⟨b p1,b p2,fun p o => ?_⟩
        rcases three p p1 p2 o o1 o2 with e | e | e
        · exact .inl e
        · exact .inr e
        · exact absurd e.symm ne
      · exact ⟨b p1,b p1,fun p o => .inl (Classical.byContradiction fun e => h2 ⟨p,o,e⟩)⟩
    · exact ⟨b p0,b p0,fun p o => absurd ⟨p,o⟩ h1⟩
  obtain ⟨z1,z2,cov⟩ := cover
  have l := sum_le sp (fun _ => (1:K)) (fun p => ind (¬ ok p) + ind (ok p ∧ b p = z1) +
    ind (ok p ∧ b p = z2)) fun p _ => by
      have n1 : (0:K) ≤ ind (ok p ∧ b p = z1) := ind_nonneg _
      have n2 : (0:K) ≤ ind (ok p ∧ b p = z2) := ind_nonneg _
      by_cases o : ok p
      · rw [ind_false fun n : ¬ ok p => n o]
        rcases cov p o with e | e
        · rw [ind_true (⟨o,e⟩ : ok p ∧ b p = z1)]; grind
        · rw [ind_true (⟨o,e⟩ : ok p ∧ b p = z2)]; grind
      · rw [ind_true o]; grind
  rw [sum_one,sum_add,sum_add] at l
  have := each z1
  have := each z2
  grind

-- No three independent sources satisfy these facts when u ≤ 1/4000.
theorem no_facts (hu : Share N u) (u0 : 0 < u) (u1 : 4000 * u ≤ 1)
    (F : Facts sp sq sr u C D1 D0 α τ a0 t0 β γ β0) : False := by
  obtain ⟨⟨q0,h1,hx⟩,hα,top,off⟩ := step1 hu u0 u1 F
  obtain ⟨⟨p0,h2⟩,hτ,hD⟩ := step2 hu u0 u1 F top off
  obtain ⟨q1,hd⟩ := step3 F (fun p => β p q0) (fun q => γ p0 q) h1 h2 hD
  refine finish sp sr u0 u1 (fun p => β p q0) (fun p => β0 p q1) α
    (fun z r => z = a0 r ∨ z = t0 r) (fun r => τ r = γ p0 q1) ?_ hx hα (hτ _)
    (slim hu u0 F.wide) hd
  intro r z1 z2 z3 a b c
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> grind

end steps

-- The law: b, α, τ are uniform on N values, a = (α,τ), c says b = α, d says b = τ.
def Good (a : Fin N × Fin N) (b : Fin N) (c d : Bool) : Prop :=
  c = decide (b = a.1) ∧ d = decide (b = a.2)

abbrev Vis (N : Nat) : Fin 4 → Type := vis (Fin N × Fin N) (Fin N) Bool Bool

-- The two-guess law: each of the N^3 events has chance 1/N^3.
noncomputable def guess (N : Nat) (x : (i : Fin 4) → Vis N i) : K :=
  ind (Good (N := N) (x 0) (x 1) (x 2) (x 3)) * (share N * share N * share N)

section sums
variable {Y : Type}

-- The number N as an element of K.
def c_n (K : Type) [Field K] (N : Nat) : K := lsum (List.finRange N) fun _ => 1

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem c_const (k : K) : lsum (List.finRange N) (fun _ => k) = k * c_n K N := by
  rw [c_n,← lsum_mul]
  exact congrArg _ (funext fun _ => by grind)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem c_point (y : Fin N) (f : Fin N → K) :
    lsum (List.finRange N) (fun x => ind (y = x) * f x) = f y :=
  pick _ (List.nodup_finRange N) y f (List.mem_finRange y)

-- A sum over x, y, b, each in Fin N.
def c_sum3 (f : Fin N → Fin N → Fin N → K) : K :=
  lsum (List.finRange N) fun x => lsum (List.finRange N) fun y =>
    lsum (List.finRange N) fun b => f x y b

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem c_sum3_congr (f g : Fin N → Fin N → Fin N → K) (h : ∀ x y b, f x y b = g x y b) :
    c_sum3 f = c_sum3 g :=
  congrArg c_sum3 (funext fun x => funext fun y => funext fun b => h x y b)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem c_ind (A : Prop) : (A ∧ (ind A : K) = 1) ∨ (¬ A ∧ (ind A : K) = 0) := by
  by_cases h : A
  · exact .inl ⟨h,ind_true h⟩
  · exact .inr ⟨h,ind_false h⟩

-- A sum of equal weights.
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem c_weight (k : K) (xs : List Y) (f : Y → K) :
    weighted (fun _ => k) xs f = lsum xs fun x => k * f x := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [lsum,weighted] at ih ⊢
    rw [ih]; grind

end sums

section runs
variable (sp : Source K P) (sq : Source K Q) (sr : Source K R)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem c_ev (E F : P → Q → R → Prop) (h : ∀ p q r, E p q r ↔ F p q r) :
    pr3 sp sq sr E = pr3 sp sq sr F :=
  congrArg _ (funext fun p => funext fun q => funext fun r => propext (h p q r))

-- The chance of an event about a and b, as a sum over all their values.
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem c_mass (A : R → Fin N × Fin N) (B : P → Q → Fin N) (S : P → Q → R → Prop)
    (g : Fin N × Fin N → Fin N → K)
    (h : ∀ a b, pr3 sp sq sr (fun p q r => A r = a ∧ B p q = b ∧ S p q r) = g a b)
    (E : Fin N → Fin N → Fin N → Prop) :
    pr3 sp sq sr (fun p q r => S p q r ∧ E (A r).1 (A r).2 (B p q)) =
      c_sum3 fun x y b => ind (E x y b) * g (x,y) b := by
  have e : ∀ x y b p q r, (ind (E x y b) * ind (A r = (x,y) ∧ B p q = b ∧ S p q r) : K) =
      ind ((A r).1 = x) * (ind ((A r).2 = y) * (ind (B p q = b) *
        ind (S p q r ∧ E x y b))) := by
    intro x y b p q r
    simp only [← ind_and]
    refine congrArg ind (propext ⟨fun ⟨h0,h1,h2,h3⟩ => ?_,fun ⟨h0,h1,h2,h3,h4⟩ => ?_⟩)
    · exact ⟨congrArg Prod.fst h1,congrArg Prod.snd h1,h2,h3,h0⟩
    · exact ⟨h4,Prod.ext h0 h1,h2,h3⟩
  simp only [← h,pr3,c_sum3,← sum_mul,lsum_swap,e,lsum_mul,c_point]

end runs

-- With n * u = 1, a count of events times u * u * u.
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem c_share {u : K} (hu : Share N u) : u * c_n K N = 1 := by
  rw [← c_const]; exact hu

-- If the equations of X4 give the two-guess law, then all the facts hold.
theorem facts_of_runs (sp : Source K P) (sq : Source K Q) (sr : Source K R) {u : K}
    (hu : Share N u) (u0 : 0 < u)
    (A : Bool → Bool → R → Fin N × Fin N) (B : Bool → Bool → P → Q → Fin N)
    (C : P → R → Bool) (D : Bool → Q → R → Bool)
    (h : ∀ a b c d, pr3 sp sq sr (fun p q r => A c d r = a ∧ B c d p q = b ∧
      C p r = c ∧ D c q r = d) = ind (Good a b c d) * (u * u * u)) :
    Facts sp sq sr u (fun p r => C p r = true) (fun q r => D true q r = true)
      (fun q r => D false q r = true) (fun r => (A true false r).1) (fun r => (A false true r).2)
      (fun r => (A false false r).1) (fun r => (A false false r).2) (B true false) (B false true)
      (B false false) := by
  have hn := c_share hu
  have u3 : 0 < u * u * u := OrderedRing.mul_pos (OrderedRing.mul_pos u0 u0) u0
  have good : ∀ c d p q r, Live sp p → Live sq q → Live sr r → C p r = c → D c q r = d →
      Good (A c d r) (B c d p q) c d := by
    intro c d p q r hp hq hr h1 h2
    have pos := pr3_pos sp sq sr (fun p' q' r' => A c d r' = A c d r ∧ B c d p' q' = B c d p q ∧
      C p' r' = c ∧ D c q' r' = d) hp hq hr ⟨rfl,rfl,h1,h2⟩
    rw [h] at pos
    apply Classical.byContradiction
    intro n
    rw [ind_false n] at pos
    grind
  have mass := fun c d => c_mass sp sq sr (A c d) (B c d) (fun p q r => C p r = c ∧ D c q r = d)
    (fun a b => ind (Good a b c d) * (u * u * u)) fun a b => h a b c d
  have hc : ∀ (p : P) (_ : Q) (r : R), ¬ C p r = true ↔ C p r = false :=
    fun _ _ _ => Bool.eq_false_iff.symm
  have hD : ∀ (c : Bool) (q : Q) (r : R), ¬ D c q r = true ↔ D c q r = false :=
    fun _ _ _ => Bool.eq_false_iff.symm
  refine ⟨fun z => ?_,fun p q r hp hq hr h1 h2 => ?_,?_,?_,fun z => ?_,
    fun p q r hp hq hr h1 h2 => ?_,?_,fun p q r hp hq hr h1 h2 => ?_,fun z => ?_⟩
  · refine (c_ev sp sq sr _ _ fun p q r => by simp only [hD]).trans
      ((mass true false fun x _ b => x = z ∧ b = z).trans ?_)
    rw [c_sum3_congr _ (fun x y b => ind (z = x) * (ind (z = b) * (u * u * u +
      ind (z = y) * -(u * u * u)))) fun x y b => ?_]
    · simp only [c_sum3,lsum_mul,a_add,c_point,c_const]
      grind
    · simp only [Good]
      rcases c_ind (K := K) (z = x) with ⟨a,e⟩ | ⟨a,e⟩ <;>
      rcases c_ind (K := K) (z = b) with ⟨a',e'⟩ | ⟨a',e'⟩ <;>
      rcases c_ind (K := K) (z = y) with ⟨a2,e2⟩ | ⟨a2,e2⟩ <;>
      rw [e,e',e2] <;> simp [ind] <;> grind
  · exact of_decide_eq_true (good true false p q r hp hq hr h1 ((hD _ _ _).mp h2)).1.symm
  · refine (c_ev sp sq sr _ _ fun p q r => by simp only [hD,and_true]).trans
      ((mass true false fun _ _ _ => True).trans ?_)
    rw [c_sum3_congr _ (fun x y b => ind (x = b) * (u * u * u +
      ind (x = y) * -(u * u * u))) fun x y b => ?_]
    · simp only [c_sum3,lsum_mul,a_add,c_point,c_const]
      grind
    · simp only [Good]
      rcases c_ind (K := K) (x = b) with ⟨a,e⟩ | ⟨a,e⟩ <;>
      rcases c_ind (K := K) (x = y) with ⟨a',e'⟩ | ⟨a',e'⟩ <;>
      rw [e,e'] <;> simp [ind] <;> grind
  · refine (c_ev sp sq sr _ _ fun p q r => by simp only [and_true]).trans
      ((mass true true fun _ _ _ => True).trans ?_)
    rw [c_sum3_congr _ (fun x y b => ind (x = b) * (ind (x = y) * (u * u * u))) fun x y b => ?_]
    · simp only [c_sum3,lsum_mul,c_point,c_const]
      grind
    · simp only [Good]
      rcases c_ind (K := K) (x = b) with ⟨a,e⟩ | ⟨a,e⟩ <;>
      rcases c_ind (K := K) (x = y) with ⟨a',e'⟩ | ⟨a',e'⟩ <;>
      rw [e,e'] <;> simp [ind] <;> grind
  · refine (c_ev sp sq sr _ _ fun p q r => by simp only [hc p q r]).trans
      ((mass false true fun _ y b => y = z ∧ b = z).trans ?_)
    rw [c_sum3_congr _ (fun x y b => ind (z = y) * (ind (z = b) * (u * u * u +
      ind (z = x) * -(u * u * u)))) fun x y b => ?_]
    · simp only [c_sum3,lsum_mul,a_add,c_point,c_const]
      grind
    · simp only [Good]
      rcases c_ind (K := K) (z = x) with ⟨a,e⟩ | ⟨a,e⟩ <;>
      rcases c_ind (K := K) (z = b) with ⟨a',e'⟩ | ⟨a',e'⟩ <;>
      rcases c_ind (K := K) (z = y) with ⟨a2,e2⟩ | ⟨a2,e2⟩ <;>
      rw [e,e',e2] <;> simp [ind] <;> grind
  · exact of_decide_eq_true (good false true p q r hp hq hr ((hc p q r).mp h1) h2).2.symm
  · refine (c_ev sp sq sr _ _ fun p q r => by simp only [hc p q r,and_true]).trans
      ((mass false true fun _ _ _ => True).trans ?_)
    rw [c_sum3_congr _ (fun x y b => ind (y = b) * (u * u * u +
      ind (x = y) * -(u * u * u))) fun x y b => ?_]
    · simp only [c_sum3,lsum_mul,a_add,c_point,c_const]
      grind
    · simp only [Good]
      rcases c_ind (K := K) (y = b) with ⟨a,e⟩ | ⟨a,e⟩ <;>
      rcases c_ind (K := K) (x = y) with ⟨a',e'⟩ | ⟨a',e'⟩ <;>
      rw [e,e'] <;> simp [ind] <;> grind
  · have g := good false false p q r hp hq hr ((hc p q r).mp h1) ((hD _ _ _).mp h2)
    exact ⟨of_decide_eq_false g.1.symm,of_decide_eq_false g.2.symm⟩
  · have le : pr3 sp sq sr (fun p q r => (C p r = false ∧ D false q r = false) ∧
        (z = (A false false r).1 ∨ z = (A false false r).2)) ≤
        sr.sum fun r => ind (z = (A false false r).1 ∨ z = (A false false r).2) := by
      refine Std.le_trans (pr3_le sp sq sr _ (fun _ _ r => z = (A false false r).1 ∨
        z = (A false false r).2) fun _ _ _ _ _ _ e => e.2) ?_
      simp only [pr3,sum_const]
      exact Std.le_refl _
    refine Std.le_trans ?_ le
    rw [mass false false fun x y _ => z = x ∨ z = y]
    rw [c_sum3_congr _ (fun x y b =>
      ind (z = x) * (u * u * u + (ind (z = b) * -(u * u * u) + (ind (y = b) * -(u * u * u) +
        ind (z = y) * (ind (z = b) * (u * u * u))))) +
      (ind (z = y) * (u * u * u + (ind (z = b) * -(u * u * u) + (ind (x = b) * -(u * u * u) +
        ind (z = x) * (ind (z = b) * (u * u * u))))) +
      ind (z = x) * (ind (z = y) * (-(u * u * u) + ind (z = b) * (u * u * u)))))
      fun x y b => ?_]
    · simp only [c_sum3,lsum_mul,a_add,c_point,c_const]
      have e1 : u * u * (u * (c_n K N * c_n K N)) = u := by grind
      have e2 : -(u * u * u) * c_n K N = -(u * u) := by grind
      rw [e1,e2]; grind
    · simp only [Good]
      rcases c_ind (K := K) (z = x) with ⟨a,e⟩ | ⟨a,e⟩ <;>
      rcases c_ind (K := K) (z = y) with ⟨a',e'⟩ | ⟨a',e'⟩ <;>
      rcases c_ind (K := K) (z = b) with ⟨a2,e2⟩ | ⟨a2,e2⟩ <;>
      rcases c_ind (K := K) (x = b) with ⟨a3,e3⟩ | ⟨a3,e3⟩ <;>
      rcases c_ind (K := K) (y = b) with ⟨a4,e4⟩ | ⟨a4,e4⟩ <;>
      rw [e,e',e2,e3,e4] <;> simp [ind] <;> grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem c_len {Y : Type} (xs : List Y) : lsum xs (fun _ => (1:K)) =
    Semiring.natCast.natCast xs.length := by
  induction xs with
  | nil => simp only [lsum,weighted,List.length_nil,Semiring.natCast_zero]
  | cons x xs ih =>
    simp only [lsum,weighted] at ih ⊢
    refine Eq.trans ?_ (Semiring.natCast_succ (α := K) xs.length).symm
    rw [ih]; grind

theorem c_big {m : Nat} (h : m ≤ N) : (Semiring.natCast.natCast m : K) ≤ c_n K N := by
  rw [c_n,c_len,List.length_finRange]
  exact OrderedRing.natCast_le_natCast_of_le _ _ h

theorem c_pos (hN : 0 < N) : 0 < c_n K N := by
  have h : (1:K) ≤ c_n K N :=
    Std.le_trans (Std.le_of_eq (Semiring.natCast_one (α := K)).symm) (c_big (K := K) (m := 1) hN)
  grind

-- For N > 0 the number 1/N is positive, and N copies of it add up to 1.
theorem share_ok (hN : 0 < N) : Share N (share N : K) ∧ 0 < (share N : K) := by
  have p := c_pos (K := K) hN
  have e : (share N : K) = 1 / c_n K N := rfl
  have one : (share N : K) * c_n K N = 1 := by rw [e]; grind
  refine ⟨(c_const _).trans one,?_⟩
  apply Classical.byContradiction
  intro n
  have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : (share N : K) ≤ 0) (Std.le_of_lt p)
  grind

theorem share_small (hN : 4000 ≤ N) : 4000 * (share N : K) ≤ 1 := by
  obtain ⟨a,p⟩ := share_ok (K := K) (N := N) (by omega)
  have s := c_share a
  have h := c_big (K := K) hN
  have h' : (4000 : K) ≤ c_n K N := by rw [Semiring.ofNat_eq_natCast]; exact h
  have := OrderedRing.mul_le_mul_of_nonneg_left h' (Std.le_of_lt p)
  grind

-- X4 does not realize the two-guess law when N ≥ 4000.
theorem guess_not_x4 (hN : 4000 ≤ N) : ¬ Realizes K x4 (Vis N) (guess N) := by
  intro real
  obtain ⟨Z,J,A,B,C,D,h⟩ := to_x4 real
  obtain ⟨a,p⟩ := share_ok (K := K) (N := N) (by omega)
  exact no_facts a p (share_small hN) (facts_of_runs J J J a p A B C D
    fun a b c d => (h (tup a b c d)).symm)

-- The graph b→d with latents {a,c}, {b,c}, {a,d}.
def last : MDAG 4 := graph [(1,3)] [[0,2],[1,2],[0,3]] (fun | 3 => 1 | _ => 0) (by decide)

def c_three {Z : Type} (p q r : Z) : Fin 3 → Z
  | 0 => p
  | 1 => q
  | 2 => r

-- Three copies of a latent that run a mechanism of the graph onto sol give the law of sol.
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem c_three_realized {X : Fin 4 → Type} {Z : Type} (E : List (Fin 4 × Fin 4))
    (F : List (List (Fin 4))) (rank : Fin 4 → Nat) (hr : ∀ i j, (i,j) ∈ E → rank i < rank j)
    (grp : Fin 3 → List (Fin 4)) (hg : ∀ l, grp l ∈ F ∧ ∃ i, i ∈ grp l) (s : Source K Z)
    (f : (i : Fin 4) → ((l : Fin 3) → i ∈ grp l → Z) →
      ((j : Fin 4) → (j,i) ∈ E → X j) → X i)
    (sol : Z → Z → Z → (i : Fin 4) → X i)
    (hf : ∀ p q r i, f i (fun l _ => c_three p q r l) (fun j _ => sol p q r j) = sol p q r i) :
    Realizes K (graph E F rank hr) X fun x => pr3 s s s fun p q r => sol p q r = x := by
  let M : Mechanism K (graph E F rank hr) X :=
    ⟨3,fun _ => Z,fun _ => s,fun l i => i ∈ grp l,
      fun l => ⟨(hg l).2,.inr ⟨grp l,(hg l).1,fun _ h => h⟩⟩,f⟩
  refine ⟨M,fun x => ?_⟩
  let V : (Fin 3 → Z) → K := fun z => ind (∀ i, f i (fun l _ => z l) (fun j _ => x j) = x i)
  show (s.sum fun p => s.sum fun q => s.sum fun r => V fun l => Fin.cases p (fun m : Fin 2 =>
    Fin.cases q (fun o : Fin 1 => Fin.cases r (fun t : Fin 0 => t.elim0) o) m) l) = _
  refine c_ev s s s _ _ fun p q r => ?_
  have z : (fun l : Fin 3 => (Fin.cases p (fun m : Fin 2 => Fin.cases q (fun o : Fin 1 =>
      Fin.cases r (fun t : Fin 0 => t.elim0) o) m) l : Z)) = c_three p q r := by
    funext l
    have e : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
    rcases e l with rfl | rfl | rfl <;> rfl
  rw [z]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · exact solution_unique M (c_three p q r) (sol p q r) x (hf p q r) h
  · rw [← h]; exact hf p q r

-- The uniform source on N values.
noncomputable def c_flat (hN : 0 < N) : Source K (Fin N) :=
  ⟨List.finRange N,fun _ => share N,fun _ => Std.le_of_lt (share_ok hN).2,by
    refine Eq.trans ?_ (share_ok (K := K) hN).1
    exact (c_weight _ _ _).trans (congrArg _ (funext fun _ => by grind))⟩

theorem c_flat_sum (hN : 0 < N) (f : Fin N → K) :
    (c_flat hN).sum f = lsum (List.finRange N) fun x => share N * f x := c_weight _ _ _

theorem c_flat_point (hN : 0 < N) (a : Fin N) :
    (c_flat (K := K) hN).sum (fun x => ind (x = a)) = share N := by
  have e : ∀ x, (share N * ind (x = a) : K) = ind (a = x) * share N := by
    intro x
    rw [show (x = a) = (a = x) from propext ⟨Eq.symm,Eq.symm⟩]; grind
  simp only [c_flat_sum,e,c_point]

-- If the event fixes all three uniform values, it has chance 1/N^3 or 0.
theorem c_cell (hN : 0 < N) (S : Fin N → Fin N → Fin N → Prop) (a b c : Fin N) (G : Prop)
    (h : ∀ p q r, S p q r ↔ (p = a ∧ q = b ∧ r = c) ∧ G) :
    pr3 (c_flat (K := K) hN) (c_flat hN) (c_flat hN) S =
      ind G * (share N * share N * share N) := by
  rw [c_ev _ _ _ _ _ h]
  simp only [pr3,ind_and,sum_mul,sum_mul_right,c_flat_point]
  grind

-- The last graph realizes the two-guess law: α, b, τ are its three latents.
theorem guess_last (hN : 0 < N) : Realizes K last (Vis N) (guess N) := by
  have r := c_three_realized (K := K) (X := Vis N) [(1,3)] [[0,2],[1,2],[0,3]]
    (fun | 3 => 1 | _ => 0) (by decide) (fun | 0 => [0,2] | 1 => [1,2] | 2 => [0,3]) (by decide)
    (c_flat hN)
    (fun
      | 0 => fun z _ => ((z 0 (by decide),z 2 (by decide)) : Fin N × Fin N)
      | 1 => fun z _ => (z 1 (by decide) : Fin N)
      | 2 => fun z _ => decide (z 1 (by decide) = z 0 (by decide))
      | 3 => fun z x =>
        let b : Fin N := x 1 (by decide)
        decide (b = z 2 (by decide)))
    (fun p q r => tup (p,r) q (decide (q = p)) (decide (q = r)))
    (fun p q r => four.mpr ⟨rfl,rfl,rfl,rfl⟩)
  obtain ⟨M,hM⟩ := r
  refine ⟨M,fun x => (hM x).trans ?_⟩
  refine c_cell hN _ (x 0 : Fin N × Fin N).1 (x 1) (x 0 : Fin N × Fin N).2 _ fun p q r =>
    ⟨fun h => ?_,fun ⟨⟨h0,h1,h2⟩,h3,h4⟩ => ?_⟩
  · subst h; exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  · subst h0; subst h1; subst h2
    exact funext (four.mpr ⟨rfl,rfl,h3.symm,h4.symm⟩)

-- Claim C29: X4 does not observationally dominate the last open graph.
theorem x4_not_dominates_last : ¬ Dominates K x4 last := by
  intro h
  have e : Interpretations.Enum (Fin 4000) := ⟨List.finRange 4000,List.mem_finRange⟩
  have ee : Interpretations.Enum (Fin 4000 × Fin 4000) :=
    ⟨(List.finRange 4000).flatMap fun a => (List.finRange 4000).map (Prod.mk a),fun ⟨a,b⟩ =>
      List.mem_flatMap.mpr ⟨a,List.mem_finRange a,
        List.mem_map.mpr ⟨b,List.mem_finRange b,rfl⟩⟩⟩
  have eb := Interpretations.enum_bool
  exact guess_not_x4 (Nat.le_refl 4000) (h (Vis 4000) (four.mpr ⟨ee,e,eb,eb⟩) _
    (guess_last (by omega)))

end Figure32a.TwoGuess
