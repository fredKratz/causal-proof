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
