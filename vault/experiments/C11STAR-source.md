# C11STAR · Lean source at 21884bf
[[C11STAR-sharp-source-bound-for-binary-b-stars-in-panel-e]]
~~~lean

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
~~~
