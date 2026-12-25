# CBBZ certificates

Supplement for [[CBBZ-binary-w-and-z-via-compatible-rows]]. Extract the Lean block as Check106.lean outside the checkout. In proof/e-compatible at 0b4aa52 run lake build and then lake env lean -DwarningAsError=true /path/to/Check106.lean. Each proof checks the listed ABC support directly. The two-column and three-column plans pad to four by repeating the first column. Enumeration order matches [[CBB5-replay]]. Proof numbers start at zero.

~~~lean
import Figure32a

namespace Check106
open Figure32a.Compatible
abbrev A := Fin 5
abbrev V := Fin 4
abbrev X := A × Bool × Nat
structure Plan where
  alt : Bool
  roles : A → Role
  emit : Bool → V → Bool → Nat
  rows : List (V → A)
  target : List X
def side (p : Plan) (l : A) := schedule p.alt (p.roles l)
def seen (p : Plan) (r : V → A) (v : V) (w z : Bool) :=
  let y := side p (r v) w z
  (y,p.emit y v w)
def Check (p : Plan) :=
  (∀ r ∈ p.rows, ∀ v w z,
    (r v,seen p r v w z) ∈ p.target ∧
    ∀ v' w', seen p r v w z = seen p r v' w' z → r v = r v') ∧
  (∀ x ∈ p.target, ∃ r ∈ p.rows, ∃ v w z, (r v,seen p r v w z) = x)
theorem sound (p : Plan) (ok : Check p) :
    Covers (side p) p.emit (fun l y x => (l,y,x) ∈ p.target) := by
  intro l y x hx
  obtain ⟨r,hr,v,w,z,eq⟩ := ok.2 (l,y,x) hx
  refine ⟨r,⟨fun j k t => (ok.1 r hr j k t).1,?_⟩,v,w,z,?_⟩
  · intro i j i' j' t b c h h'
    apply (ok.1 r hr i j t).2 i' j'
    simp only [seen,h.1,h.2,h'.1,h'.2]
  · simp only [seen,Prod.mk.injEq] at eq
    exact ⟨eq.1,eq.2.1,by rw [← eq.2.1];exact eq.2.2⟩

def four {T : Type} (i j k l : T) (v : V) : T :=
  match v.val with
  | 0 => i
  | 1 => j
  | 2 => k
  | _ => l
def col (i j k l : Nat) (b w : Bool) := if b then (if w then l else k) else (if w then j else i)
def roles (a b c : Role) (i : A) := match i.val with
  | 0 => Role.forcedP
  | 1 => Role.forcedQ
  | 2 => a
  | 3 => b
  | _ => c

-- Each proof below can be supplied as h. D is unrestricted.
theorem apply_plan (p : Plan)
    (h : Covers (side p) p.emit (fun l y x => (l,y,x) ∈ p.target))
    {D : Type} {n : Nat}
    (s : Fin n → Figure32a.ProfileTest.Assignment (Visible A Bool Nat D)) (e : Fin n)
    (exactABC : ∀ l y x, (l,y,x) ∈ p.target ↔ Figure32a.Columns.available s l y x) :
    Figure32a.ProfileTest.Realizes Figure32a.ProfileTest.E s := by
  apply compatible_realizes (side p) p.emit (fun l y x => (l,y,x) ∈ p.target) s e
  · exact fun i => (exactABC _ _ _).mpr ⟨i,rfl,rfl,rfl⟩
  · exact fun l y x => (exactABC l y x).mp
  · exact h
def p0 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 0) (col 2 2 0 1) (col 0 0 0 1) v b w),
  [four 0 1 4 0,four 0 3 4 0,four 2 3 4 2,four 3 3 4 3,four 4 1 4 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,false,1),(3,true,0),(4,false,0),(4,false,2),(4,true,1)]⟩
theorem proof0 : Covers (side p0) p0.emit (fun l y x => (l,y,x) ∈ p0.target) := by
  apply sound
  unfold Check
  decide +kernel
def p1 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 1 2 0 0) (col 0 0 0 1) v b w),
  [four 0 3 3 0,four 0 4 1 0,four 2 3 3 2,four 4 3 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,true,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof1 : Covers (side p1) p1.emit (fun l y x => (l,y,x) ∈ p1.target) := by
  apply sound
  unfold Check
  decide +kernel
def p2 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 0 2 0 0) (col 1 1 0 1) (col 0 0 0 1) v b w),
  [four 0 1 4 0,four 3 3 2 3,four 4 1 4 4],
  [(0,false,0),(1,true,0),(2,false,1),(2,true,0),(3,false,0),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof2 : Covers (side p2) p2.emit (fun l y x => (l,y,x) ∈ p2.target) := by
  apply sound
  unfold Check
  decide +kernel
def p3 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 2 3 0,four 0 3 3 0,four 0 4 1 0,four 4 2 3 4],
  [(0,false,0),(1,true,0),(2,false,1),(2,true,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof3 : Covers (side p3) p3.emit (fun l y x => (l,y,x) ∈ p3.target) := by
  apply sound
  unfold Check
  decide +kernel
def p4 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 1 0 0) (col 2 2 1 0) (col 0 0 1 0) v b w),
  [four 0 1 4 0,four 2 2 4 2,four 3 1 4 3,four 4 1 4 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,true,1),(4,false,0),(4,false,2),(4,true,1)]⟩
theorem proof4 : Covers (side p4) p4.emit (fun l y x => (l,y,x) ∈ p4.target) := by
  apply sound
  unfold Check
  decide +kernel
def p5 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 1 2 0 0) (col 0 0 0 1) v b w),
  [four 0 3 3 0,four 0 4 1 0,four 2 3 3 2,four 3 3 3 3,four 4 3 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof5 : Covers (side p5) p5.emit (fun l y x => (l,y,x) ∈ p5.target) := by
  apply sound
  unfold Check
  decide +kernel
def p6 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 0 1) (col 1 1 0 1) (col 2 2 1 0) v b w),
  [four 0 0 3 4,four 1 0 3 4,four 1 3 3 4,four 2 2 3 4,four 4 4 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof6 : Covers (side p6) p6.emit (fun l y x => (l,y,x) ∈ p6.target) := by
  apply sound
  unfold Check
  decide +kernel
def p7 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 0 2 0 0) (col 1 1 0 1) (col 0 0 0 1) v b w),
  [four 0 1 4 0,four 3 3 2 3,four 3 3 3 3,four 4 1 4 4],
  [(0,false,0),(1,true,0),(2,false,1),(2,true,0),(3,false,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof7 : Covers (side p7) p7.emit (fun l y x => (l,y,x) ∈ p7.target) := by
  apply sound
  unfold Check
  decide +kernel
def p8 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 1 1) (col 0 2 0 0) (col 1 1 0 1) (col 0 0 1 1) v b w),
  [four 0 1 3 0,four 3 1 3 3,four 4 1 3 4,four 4 4 2 4],
  [(0,false,0),(1,true,0),(2,false,1),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof8 : Covers (side p8) p8.emit (fun l y x => (l,y,x) ∈ p8.target) := by
  apply sound
  unfold Check
  decide +kernel
def p9 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 2 3 0,four 0 4 1 0,four 2 2 3 2,four 3 2 3 3,four 4 2 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof9 : Covers (side p9) p9.emit (fun l y x => (l,y,x) ∈ p9.target) := by
  apply sound
  unfold Check
  decide +kernel
def p10 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 2 3 0,four 0 3 3 0,four 0 4 1 0,four 2 2 3 2,four 4 2 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof10 : Covers (side p10) p10.emit (fun l y x => (l,y,x) ∈ p10.target) := by
  apply sound
  unfold Check
  decide +kernel
def p11 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 0) (col 2 2 0 1) (col 0 0 0 1) v b w),
  [four 0 1 4 0,four 0 2 3 0,four 0 3 3 0,four 2 2 3 2,four 4 1 4 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,2),(4,true,1)]⟩
theorem proof11 : Covers (side p11) p11.emit (fun l y x => (l,y,x) ∈ p11.target) := by
  apply sound
  unfold Check
  decide +kernel
def p12 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 0 0) (col 2 2 1 0) v b w),
  [four 0 0 1 3,four 0 0 2 3,four 1 3 1 3,four 1 4 1 3,four 2 2 2 3,four 4 4 2 3],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,2),(3,true,1),(4,false,0),(4,true,0),(4,true,1)]⟩
theorem proof12 : Covers (side p12) p12.emit (fun l y x => (l,y,x) ∈ p12.target) := by
  apply sound
  unfold Check
  decide +kernel
def p13 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 1) (col 1 1 0 1) (col 1 2 0 0) v b w),
  [four 0 0 2 2,four 0 0 3 1,four 1 3 3 1,four 1 4 3 1,four 4 4 2 2],
  [(0,false,0),(1,true,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,true,0),(4,true,1)]⟩
theorem proof13 : Covers (side p13) p13.emit (fun l y x => (l,y,x) ∈ p13.target) := by
  apply sound
  unfold Check
  decide +kernel
def p14 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 0) v b w),
  [four 0 1 4 0,four 2 2 2 2,four 3 1 4 3,four 4 1 4 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,true,1),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof14 : Covers (side p14) p14.emit (fun l y x => (l,y,x) ∈ p14.target) := by
  apply sound
  unfold Check
  decide +kernel
def p15 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 1) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 1) v b w),
  [four 0 1 3 0,four 2 1 3 2,four 3 1 3 3,four 4 1 3 4,four 4 4 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,true,1),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof15 : Covers (side p15) p15.emit (fun l y x => (l,y,x) ∈ p15.target) := by
  apply sound
  unfold Check
  decide +kernel
def p16 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 0 3 0,four 0 4 1 0,four 2 0 3 2,four 3 0 3 3,four 4 0 1 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof16 : Covers (side p16) p16.emit (fun l y x => (l,y,x) ∈ p16.target) := by
  apply sound
  unfold Check
  decide +kernel
def p17 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 1 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 3 3 0,four 0 4 1 0,four 2 3 3 2,four 4 0 1 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof17 : Covers (side p17) p17.emit (fun l y x => (l,y,x) ∈ p17.target) := by
  apply sound
  unfold Check
  decide +kernel
def p18 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 0) (col 2 2 1 0) (col 0 0 0 1) v b w),
  [four 0 0 4 0,four 0 1 4 0,four 0 4 4 0,four 2 0 4 2,four 3 0 4 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof18 : Covers (side p18) p18.emit (fun l y x => (l,y,x) ∈ p18.target) := by
  apply sound
  unfold Check
  decide +kernel
def p19 : Plan := ⟨ true, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 0 2 0,four 0 4 2 0,four 3 0 2 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,2),(2,true,0),(3,false,0),(3,true,0),(3,true,1),(4,false,1),(4,true,0),(4,true,1)]⟩
theorem proof19 : Covers (side p19) p19.emit (fun l y x => (l,y,x) ∈ p19.target) := by
  apply sound
  unfold Check
  decide +kernel
def p20 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 0) v b w),
  [four 0 1 0 0,four 0 1 4 0,four 2 2 0 2,four 3 1 0 3,four 4 1 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,true,1),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof20 : Covers (side p20) p20.emit (fun l y x => (l,y,x) ∈ p20.target) := by
  apply sound
  unfold Check
  decide +kernel
def p21 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 0 2 0 0) (col 1 1 0 0) (col 1 1 1 0) v b w),
  [four 0 1 0 0,four 0 1 1 4,four 2 2 0 0,four 2 2 4 4,four 3 1 0 0],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,true,1),(4,false,1),(4,true,0),(4,true,1)]⟩
theorem proof21 : Covers (side p21) p21.emit (fun l y x => (l,y,x) ∈ p21.target) := by
  apply sound
  unfold Check
  decide +kernel
def p22 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 0) v b w),
  [four 0 1 0 0,four 0 1 4 0,four 2 2 0 2,four 2 2 2 2,four 3 1 0 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,true,1),(4,false,1),(4,true,1)]⟩
theorem proof22 : Covers (side p22) p22.emit (fun l y x => (l,y,x) ∈ p22.target) := by
  apply sound
  unfold Check
  decide +kernel
def p23 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 1) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 1) v b w),
  [four 0 1 0 0,four 0 1 3 0,four 2 1 0 2,four 4 1 0 4,four 4 4 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof23 : Covers (side p23) p23.emit (fun l y x => (l,y,x) ∈ p23.target) := by
  apply sound
  unfold Check
  decide +kernel
def p24 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 1 1) (col 1 2 0 0) (col 0 0 0 1) v b w),
  [four 0 3 1 0,four 0 4 1 0,four 0 4 4 0,four 2 4 4 2,four 3 3 1 3,four 4 4 4 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof24 : Covers (side p24) p24.emit (fun l y x => (l,y,x) ∈ p24.target) := by
  apply sound
  unfold Check
  decide +kernel
def p25 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 1 1) (col 0 2 0 0) (col 1 1 0 1) (col 0 0 1 1) v b w),
  [four 0 1 3 0,four 3 1 3 3,four 4 1 3 4,four 4 4 2 4,four 4 4 4 4],
  [(0,false,0),(1,true,0),(2,false,1),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof25 : Covers (side p25) p25.emit (fun l y x => (l,y,x) ∈ p25.target) := by
  apply sound
  unfold Check
  decide +kernel
def p26 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 2 3 0,four 0 3 3 0,four 0 4 1 0,four 2 2 3 2,four 3 2 3 3,four 4 2 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof26 : Covers (side p26) p26.emit (fun l y x => (l,y,x) ∈ p26.target) := by
  apply sound
  unfold Check
  decide +kernel
def p27 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 0 1 0 0) (col 2 2 0 1) (col 0 0 0 1) v b w),
  [four 0 1 4 0,four 2 2 3 2,four 3 3 3 3,four 4 1 4 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,2),(4,true,1)]⟩
theorem proof27 : Covers (side p27) p27.emit (fun l y x => (l,y,x) ∈ p27.target) := by
  apply sound
  unfold Check
  decide +kernel
def p28 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 0 1) (col 1 1 0 1) (col 2 2 1 0) v b w),
  [four 0 0 2 4,four 0 0 3 4,four 1 0 3 4,four 1 3 3 4,four 2 2 2 4,four 4 4 2 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof28 : Covers (side p28) p28.emit (fun l y x => (l,y,x) ∈ p28.target) := by
  apply sound
  unfold Check
  decide +kernel
def p29 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 1 0 0) (col 2 2 1 0) (col 0 0 1 0) v b w),
  [four 0 1 3 0,four 2 2 3 2,four 3 1 3 3,four 4 1 3 4,four 4 4 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,2),(3,true,1),(4,false,0),(4,false,1),(4,true,0),(4,true,1)]⟩
theorem proof29 : Covers (side p29) p29.emit (fun l y x => (l,y,x) ∈ p29.target) := by
  apply sound
  unfold Check
  decide +kernel
def p30 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 0) (col 2 2 1 1) (col 0 0 0 1) v b w),
  [four 0 1 3 0,four 0 1 4 0,four 0 2 3 0,four 2 2 3 2,four 3 1 3 3,four 4 2 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,2),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof30 : Covers (side p30) p30.emit (fun l y x => (l,y,x) ∈ p30.target) := by
  apply sound
  unfold Check
  decide +kernel
def p31 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 1 2 0 0) (col 0 0 0 1) v b w),
  [four 0 2 2 0,four 0 3 3 0,four 0 4 1 0,four 3 2 2 3,four 4 2 2 4],
  [(0,false,0),(1,true,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof31 : Covers (side p31) p31.emit (fun l y x => (l,y,x) ∈ p31.target) := by
  apply sound
  unfold Check
  decide +kernel
def p32 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 1 1) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 1 1) v b w),
  [four 0 2 2 0,four 0 3 1 0,four 0 4 2 0,four 3 2 2 3,four 4 2 2 4],
  [(0,false,0),(1,true,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,true,0),(4,true,1)]⟩
theorem proof32 : Covers (side p32) p32.emit (fun l y x => (l,y,x) ∈ p32.target) := by
  apply sound
  unfold Check
  decide +kernel
def p33 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 1 1) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 1 1) v b w),
  [four 0 2 2 0,four 0 2 4 0,four 0 3 1 0,four 3 2 2 3,four 4 2 2 4],
  [(0,false,0),(1,true,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof33 : Covers (side p33) p33.emit (fun l y x => (l,y,x) ∈ p33.target) := by
  apply sound
  unfold Check
  decide +kernel
def p34 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 1 0) (col 1 2 0 0) v b w),
  [four 0 0 2 2,four 0 0 3 1,four 1 3 3 1,four 1 4 3 1,four 2 2 2 2,four 4 4 2 2],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,true,0),(4,true,1)]⟩
theorem proof34 : Covers (side p34) p34.emit (fun l y x => (l,y,x) ∈ p34.target) := by
  apply sound
  unfold Check
  decide +kernel
def p35 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 1) (col 0 0 1 0) v b w),
  [four 0 1 3 0,four 0 1 4 0,four 2 1 3 2,four 3 1 3 3,four 4 4 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,true,1),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof35 : Covers (side p35) p35.emit (fun l y x => (l,y,x) ∈ p35.target) := by
  apply sound
  unfold Check
  decide +kernel
def p36 : Plan := ⟨ true, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 1 1 1 0) (col 2 2 0 0) (col 0 0 1 0) v b w),
  [four 0 2 1 0,four 0 2 4 0,four 2 2 1 2,four 3 2 4 3,four 4 2 4 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,true,0),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof36 : Covers (side p36) p36.emit (fun l y x => (l,y,x) ∈ p36.target) := by
  apply sound
  unfold Check
  decide +kernel
def p37 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 1 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 3 3 0,four 0 4 1 0,four 2 3 3 2,four 3 3 3 3,four 4 0 1 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof37 : Covers (side p37) p37.emit (fun l y x => (l,y,x) ∈ p37.target) := by
  apply sound
  unfold Check
  decide +kernel
def p38 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 0 1) (col 1 1 0 1) (col 2 2 1 0) v b w),
  [four 0 0 0 4,four 0 0 3 4,four 1 0 0 4,four 1 3 0 4,four 2 2 0 4,four 4 4 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof38 : Covers (side p38) p38.emit (fun l y x => (l,y,x) ∈ p38.target) := by
  apply sound
  unfold Check
  decide +kernel
def p39 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 1 1) (col 1 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 3 1 0,four 0 4 1 0,four 0 4 4 0,four 2 4 4 2,four 3 0 1 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof39 : Covers (side p39) p39.emit (fun l y x => (l,y,x) ∈ p39.target) := by
  apply sound
  unfold Check
  decide +kernel
def p40 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 0 1) (col 1 1 0 0) (col 2 2 1 0) v b w),
  [four 0 0 0 4,four 0 0 1 4,four 0 0 4 4,four 1 3 0 4,four 2 2 0 4,four 3 3 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof40 : Covers (side p40) p40.emit (fun l y x => (l,y,x) ∈ p40.target) := by
  apply sound
  unfold Check
  decide +kernel
def p41 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 1 1 0 0) (col 1 1 1 0) (col 2 2 0 1) v b w),
  [four 0 0 0 4,four 0 1 0 4,four 0 1 3 4,four 0 3 3 4,four 2 0 0 4,four 4 0 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(3,false,1),(3,true,0),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof41 : Covers (side p41) p41.emit (fun l y x => (l,y,x) ∈ p41.target) := by
  apply sound
  unfold Check
  decide +kernel
def p42 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 1 0 1) (col 0 2 0 0) (col 0 1 0 1) (col 0 1 0 1) v b w),
  [four 0 1 0 0,four 2 3 2 2,four 4 1 4 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof42 : Covers (side p42) p42.emit (fun l y x => (l,y,x) ∈ p42.target) := by
  apply sound
  unfold Check
  decide +kernel
def p43 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 0) (col 2 2 1 0) (col 0 0 0 1) v b w),
  [four 0 0 4 0,four 0 1 4 0,four 0 2 4 0,four 0 4 4 0,four 2 0 4 2,four 3 0 4 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof43 : Covers (side p43) p43.emit (fun l y x => (l,y,x) ∈ p43.target) := by
  apply sound
  unfold Check
  decide +kernel
def p44 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 0 0) (col 2 2 0 1) v b w),
  [four 0 0 0 2,four 0 0 0 4,four 0 0 1 4,four 0 0 4 4,four 1 3 0 4,four 3 3 0 2],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,2),(2,true,0),(3,false,0),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof44 : Covers (side p44) p44.emit (fun l y x => (l,y,x) ∈ p44.target) := by
  apply sound
  unfold Check
  decide +kernel
def p45 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 0 2 0,four 0 0 3 0,four 0 3 2 0,four 0 4 1 0,four 2 0 2 2,four 4 0 1 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof45 : Covers (side p45) p45.emit (fun l y x => (l,y,x) ∈ p45.target) := by
  apply sound
  unfold Check
  decide +kernel
def p46 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 1 0) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 0 2 0,four 0 0 4 0,four 0 4 1 0,four 2 0 2 2,four 3 0 1 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof46 : Covers (side p46) p46.emit (fun l y x => (l,y,x) ∈ p46.target) := by
  apply sound
  unfold Check
  decide +kernel
def p47 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 1 0) (col 2 2 0 0) v b w),
  [four 0 0 0 1,four 0 0 0 2,four 0 0 3 1,four 1 3 0 1,four 1 4 0 1,four 2 2 0 2,four 4 4 0 2],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,true,0),(4,true,1)]⟩
theorem proof47 : Covers (side p47) p47.emit (fun l y x => (l,y,x) ∈ p47.target) := by
  apply sound
  unfold Check
  decide +kernel
def p48 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 0 2 0 0) (col 1 1 0 0) (col 1 1 1 1) v b w),
  [four 0 1 0 0,four 0 1 1 3,four 0 1 1 4,four 2 2 0 0,four 2 2 4 4,four 3 1 0 0],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,1),(4,true,0),(4,true,1)]⟩
theorem proof48 : Covers (side p48) p48.emit (fun l y x => (l,y,x) ∈ p48.target) := by
  apply sound
  unfold Check
  decide +kernel
def p49 : Plan := ⟨ true, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 0 2 0,four 0 4 2 0,four 2 0 2 2,four 3 0 2 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,true,0),(3,true,1),(4,false,1),(4,true,0),(4,true,1)]⟩
theorem proof49 : Covers (side p49) p49.emit (fun l y x => (l,y,x) ∈ p49.target) := by
  apply sound
  unfold Check
  decide +kernel
def p50 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 0) v b w),
  [four 0 1 0 0,four 0 1 4 0,four 2 2 0 2,four 2 2 2 2,four 3 1 0 3,four 4 1 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,true,1),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof50 : Covers (side p50) p50.emit (fun l y x => (l,y,x) ∈ p50.target) := by
  apply sound
  unfold Check
  decide +kernel
def p51 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 0 0) (col 1 1 1 0) v b w),
  [four 0 1 0 0,four 0 1 1 4,four 2 2 0 0,four 2 2 2 2,four 2 2 4 4,four 3 1 0 0],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,true,1),(4,false,1),(4,true,0),(4,true,1)]⟩
theorem proof51 : Covers (side p51) p51.emit (fun l y x => (l,y,x) ∈ p51.target) := by
  apply sound
  unfold Check
  decide +kernel
def p52 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 1) (col 0 0 1 0) v b w),
  [four 0 1 0 0,four 0 1 3 0,four 0 1 4 0,four 2 1 0 2,four 4 4 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof52 : Covers (side p52) p52.emit (fun l y x => (l,y,x) ∈ p52.target) := by
  apply sound
  unfold Check
  decide +kernel
def p53 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 1) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 1) v b w),
  [four 0 1 0 0,four 0 1 3 0,four 2 1 0 2,four 3 1 0 3,four 4 1 0 4,four 4 4 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof53 : Covers (side p53) p53.emit (fun l y x => (l,y,x) ∈ p53.target) := by
  apply sound
  unfold Check
  decide +kernel
def p54 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 1 1 1 1) (col 1 2 0 0) (col 0 0 1 0) v b w),
  [four 0 0 1 0,four 0 3 1 0,four 0 4 1 0,four 0 4 4 0,four 2 0 1 2,four 3 0 1 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,0),(3,false,1),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof54 : Covers (side p54) p54.emit (fun l y x => (l,y,x) ∈ p54.target) := by
  apply sound
  unfold Check
  decide +kernel
def p55 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 0 1) (col 1 2 0 0) v b w),
  [four 0 0 0 1,four 0 0 4 1,four 0 0 4 4,four 1 2 0 1,four 1 3 0 1,four 3 3 4 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,0),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof55 : Covers (side p55) p55.emit (fun l y x => (l,y,x) ∈ p55.target) := by
  apply sound
  unfold Check
  decide +kernel
def p56 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 1) (col 0 2 0 0) (col 1 1 0 0) (col 1 1 1 0) v b w),
  [four 0 1 0 0,four 0 1 1 3,four 2 1 0 0,four 4 1 0 0,four 4 4 0 0,four 4 4 3 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,1),(3,true,0),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof56 : Covers (side p56) p56.emit (fun l y x => (l,y,x) ∈ p56.target) := by
  apply sound
  unfold Check
  decide +kernel
def p57 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 1 1 0 0) (col 1 1 1 1) (col 2 2 0 0) v b w),
  [four 0 0 0 1,four 0 0 0 4,four 0 1 3 1,four 0 1 4 1,four 0 3 3 4,four 2 0 0 1],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,1),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof57 : Covers (side p57) p57.emit (fun l y x => (l,y,x) ∈ p57.target) := by
  apply sound
  unfold Check
  decide +kernel
def p58 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 0 1) (col 1 1 0 1) (col 2 2 1 0) v b w),
  [four 0 0 2 4,four 0 0 3 4,four 0 0 4 4,four 1 0 3 4,four 1 3 3 4,four 2 2 2 4,four 4 4 2 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof58 : Covers (side p58) p58.emit (fun l y x => (l,y,x) ∈ p58.target) := by
  apply sound
  unfold Check
  decide +kernel
def p59 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 0 1 0 0) (col 2 2 1 1) (col 0 0 0 1) v b w),
  [four 0 1 3 0,four 0 1 4 0,four 2 2 3 2,four 3 1 3 3,four 4 4 3 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,2),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof59 : Covers (side p59) p59.emit (fun l y x => (l,y,x) ∈ p59.target) := by
  apply sound
  unfold Check
  decide +kernel
def p60 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 1 1) (col 1 1 0 1) (col 1 2 0 0) (col 0 0 1 1) v b w),
  [four 0 2 2 0,four 0 3 1 0,four 0 4 4 0,four 3 2 2 3,four 4 2 2 4],
  [(0,false,0),(1,true,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof60 : Covers (side p60) p60.emit (fun l y x => (l,y,x) ∈ p60.target) := by
  apply sound
  unfold Check
  decide +kernel
def p61 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 1 0) (col 1 2 0 0) v b w),
  [four 0 0 2 2,four 0 0 3 1,four 0 0 4 1,four 1 3 3 1,four 1 4 3 1,four 2 2 2 2,four 4 4 2 2],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,true,0),(4,true,1)]⟩
theorem proof61 : Covers (side p61) p61.emit (fun l y x => (l,y,x) ∈ p61.target) := by
  apply sound
  unfold Check
  decide +kernel
def p62 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 0) v b w),
  [four 0 1 3 0,four 2 2 2 2,four 3 1 3 3,four 4 1 3 4,four 4 4 2 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof62 : Covers (side p62) p62.emit (fun l y x => (l,y,x) ∈ p62.target) := by
  apply sound
  unfold Check
  decide +kernel
def p63 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 1 1) (col 1 2 0 0) v b w),
  [four 0 0 2 1,four 0 0 4 1,four 0 0 4 4,four 1 2 2 1,four 1 3 2 1,four 3 3 4 4,four 4 4 4 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,true,0),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof63 : Covers (side p63) p63.emit (fun l y x => (l,y,x) ∈ p63.target) := by
  apply sound
  unfold Check
  decide +kernel
def p64 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 1) (col 1 1 1 0) (col 2 2 0 0) v b w),
  [four 0 0 2 1,four 0 0 2 4,four 0 0 3 1,four 1 2 2 1,four 1 3 2 1,four 1 4 3 1,four 3 3 2 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,false,1),(3,true,0),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof64 : Covers (side p64) p64.emit (fun l y x => (l,y,x) ∈ p64.target) := by
  apply sound
  unfold Check
  decide +kernel
def p65 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 1 1) (col 1 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 3 1 0,four 0 4 1 0,four 0 4 4 0,four 2 4 4 2,four 3 0 1 3,four 4 4 4 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof65 : Covers (side p65) p65.emit (fun l y x => (l,y,x) ∈ p65.target) := by
  apply sound
  unfold Check
  decide +kernel
def p66 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 1 1 0 0) (col 2 2 1 1) (col 0 0 0 0) v b w),
  [four 0 0 3 0,four 0 0 4 0,four 0 1 3 0,four 0 4 3 0,four 2 0 3 2,four 3 0 3 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof66 : Covers (side p66) p66.emit (fun l y x => (l,y,x) ∈ p66.target) := by
  apply sound
  unfold Check
  decide +kernel
def p67 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 1 0 1) (col 0 2 0 0) (col 2 2 1 0) (col 0 1 0 1) v b w),
  [four 0 1 4 0,four 2 4 4 2,four 3 1 4 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof67 : Covers (side p67) p67.emit (fun l y x => (l,y,x) ∈ p67.target) := by
  apply sound
  unfold Check
  decide +kernel
def p68 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 0 1) (col 1 1 0 0) (col 2 2 1 0) v b w),
  [four 0 0 0 4,four 0 0 1 4,four 0 0 2 4,four 0 0 4 4,four 1 3 0 4,four 2 2 0 4,four 3 3 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof68 : Covers (side p68) p68.emit (fun l y x => (l,y,x) ∈ p68.target) := by
  apply sound
  unfold Check
  decide +kernel
def p69 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 1 1 0 0) (col 2 2 0 1) (col 0 0 1 0) v b w),
  [four 0 0 2 0,four 0 0 3 0,four 0 0 4 0,four 0 1 4 0,four 0 4 3 0,four 3 0 2 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,2),(2,true,0),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof69 : Covers (side p69) p69.emit (fun l y x => (l,y,x) ∈ p69.target) := by
  apply sound
  unfold Check
  decide +kernel
def p70 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 1 0 1) (col 0 2 0 0) (col 0 1 0 1) (col 0 1 0 1) v b w),
  [four 0 1 0 0,four 3 2 3 3,four 3 3 3 3,four 4 1 4 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,false,2),(3,true,0),(4,false,0),(4,false,1),(4,true,1)]⟩
theorem proof70 : Covers (side p70) p70.emit (fun l y x => (l,y,x) ∈ p70.target) := by
  apply sound
  unfold Check
  decide +kernel
def p71 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 1 1) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 0 2 0,four 0 3 1 0,four 0 4 1 0,four 2 0 2 2,four 3 0 1 3,four 4 0 2 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,true,0),(4,true,1)]⟩
theorem proof71 : Covers (side p71) p71.emit (fun l y x => (l,y,x) ∈ p71.target) := by
  apply sound
  unfold Check
  decide +kernel
def p72 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 0) v b w),
  [four 0 1 0 0,four 0 1 3 0,four 2 2 0 2,four 3 1 0 3,four 4 1 0 4,four 4 4 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof72 : Covers (side p72) p72.emit (fun l y x => (l,y,x) ∈ p72.target) := by
  apply sound
  unfold Check
  decide +kernel
def p73 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 1 1) (col 2 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 0 2 0,four 0 0 4 0,four 0 3 1 0,four 0 4 1 0,four 2 0 2 2,four 3 0 1 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof73 : Covers (side p73) p73.emit (fun l y x => (l,y,x) ∈ p73.target) := by
  apply sound
  unfold Check
  decide +kernel
def p74 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 0 1) (col 1 1 1 0) (col 2 2 0 0) v b w),
  [four 0 0 0 1,four 0 0 0 2,four 0 0 0 4,four 0 0 4 1,four 1 3 0 1,four 2 2 0 2,four 3 3 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof74 : Covers (side p74) p74.emit (fun l y x => (l,y,x) ∈ p74.target) := by
  apply sound
  unfold Check
  decide +kernel
def p75 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 1 1 0 0) (col 1 1 1 0) (col 2 2 0 1) v b w),
  [four 0 0 0 2,four 0 0 0 4,four 0 1 0 4,four 0 1 3 4,four 0 3 3 2,four 2 0 0 2,four 4 0 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,1),(3,true,0),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof75 : Covers (side p75) p75.emit (fun l y x => (l,y,x) ∈ p75.target) := by
  apply sound
  unfold Check
  decide +kernel
def p76 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 1 1 0 0) (col 2 2 1 0) (col 0 0 1 0) v b w),
  [four 0 0 2 0,four 0 0 4 0,four 0 1 4 0,four 0 2 2 0,four 0 4 2 0,four 2 0 2 2,four 3 0 2 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof76 : Covers (side p76) p76.emit (fun l y x => (l,y,x) ∈ p76.target) := by
  apply sound
  unfold Check
  decide +kernel
def p77 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 1 0) (col 1 2 0 0) v b w),
  [four 0 0 0 1,four 0 0 2 2,four 0 0 3 1,four 1 3 0 1,four 1 4 0 1,four 2 2 2 2,four 4 4 2 2],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,true,0),(4,true,1)]⟩
theorem proof77 : Covers (side p77) p77.emit (fun l y x => (l,y,x) ∈ p77.target) := by
  apply sound
  unfold Check
  decide +kernel
def p78 : Plan := ⟨ true, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 1) (col 1 1 0 1) (col 1 2 0 0) (col 0 0 0 1) v b w),
  [four 0 0 1 0,four 0 2 2 0,four 0 4 2 0,four 2 2 2 2,four 3 2 2 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,true,0),(3,true,1),(4,false,1),(4,true,0),(4,true,1)]⟩
theorem proof78 : Covers (side p78) p78.emit (fun l y x => (l,y,x) ∈ p78.target) := by
  apply sound
  unfold Check
  decide +kernel
def p79 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 1) (col 0 0 1 0) v b w),
  [four 0 1 0 0,four 0 1 3 0,four 0 1 4 0,four 2 1 0 2,four 3 1 0 3,four 4 4 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof79 : Covers (side p79) p79.emit (fun l y x => (l,y,x) ∈ p79.target) := by
  apply sound
  unfold Check
  decide +kernel
def p80 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 0 0) (col 1 1 1 1) v b w),
  [four 0 1 0 0,four 0 1 1 3,four 0 1 1 4,four 2 1 0 0,four 4 4 0 0,four 4 4 3 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,1),(3,true,0),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof80 : Covers (side p80) p80.emit (fun l y x => (l,y,x) ∈ p80.target) := by
  apply sound
  unfold Check
  decide +kernel
def p81 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 1 1 0 1) (col 2 2 0 0) (col 0 0 1 0) v b w),
  [four 0 0 1 0,four 0 0 4 0,four 0 3 4 0,four 0 4 1 0,four 2 0 1 2,four 3 0 1 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,0),(3,false,1),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof81 : Covers (side p81) p81.emit (fun l y x => (l,y,x) ∈ p81.target) := by
  apply sound
  unfold Check
  decide +kernel
def p82 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 1 1 0 0) (col 2 2 0 1) (col 0 0 1 0) v b w),
  [four 0 0 3 0,four 0 0 4 0,four 0 1 4 0,four 0 4 3 0,four 2 0 3 2,four 3 0 3 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof82 : Covers (side p82) p82.emit (fun l y x => (l,y,x) ∈ p82.target) := by
  apply sound
  unfold Check
  decide +kernel
def p83 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 1) (col 1 1 1 0) (col 2 2 0 0) v b w),
  [four 0 0 0 1,four 0 0 0 4,four 0 0 2 1,four 1 2 0 1,four 1 3 0 1,four 1 4 0 1,four 3 3 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,true,0),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof83 : Covers (side p83) p83.emit (fun l y x => (l,y,x) ∈ p83.target) := by
  apply sound
  unfold Check
  decide +kernel
def p84 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 1 1) (col 1 2 0 0) v b w),
  [four 0 0 0 1,four 0 0 2 1,four 0 0 4 1,four 0 0 4 4,four 1 2 0 1,four 1 3 0 1,four 3 3 4 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof84 : Covers (side p84) p84.emit (fun l y x => (l,y,x) ∈ p84.target) := by
  apply sound
  unfold Check
  decide +kernel
def p85 : Plan := ⟨ true, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 0 1) (col 2 2 1 1) v b w),
  [four 0 0 0 4,four 0 0 3 4,four 1 0 0 4,four 1 2 0 4,four 2 2 0 4,four 4 4 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(2,true,1),(3,false,1),(3,true,0),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof85 : Covers (side p85) p85.emit (fun l y x => (l,y,x) ∈ p85.target) := by
  apply sound
  unfold Check
  decide +kernel
def p86 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 0) v b w),
  [four 0 1 3 0,four 0 1 4 0,four 2 2 2 2,four 3 1 3 3,four 4 1 3 4,four 4 4 2 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof86 : Covers (side p86) p86.emit (fun l y x => (l,y,x) ∈ p86.target) := by
  apply sound
  unfold Check
  decide +kernel
def p87 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 1 1) (col 1 2 0 0) v b w),
  [four 0 0 2 1,four 0 0 3 1,four 0 0 4 1,four 0 0 4 4,four 1 2 2 1,four 1 3 2 1,four 3 3 4 4,four 4 4 4 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,false,1),(3,true,0),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof87 : Covers (side p87) p87.emit (fun l y x => (l,y,x) ∈ p87.target) := by
  apply sound
  unfold Check
  decide +kernel
def p88 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 1) (col 0 0 1 0) v b w),
  [four 0 1 2 0,four 0 1 4 0,four 2 1 2 2,four 3 1 2 3,four 3 3 2 3,four 4 4 2 4],
  [(0,false,0),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof88 : Covers (side p88) p88.emit (fun l y x => (l,y,x) ∈ p88.target) := by
  apply sound
  unfold Check
  decide +kernel
def p89 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 1 1 0 0) (col 2 2 1 1) (col 0 0 0 0) v b w),
  [four 0 0 3 0,four 0 0 4 0,four 0 1 3 0,four 0 2 3 0,four 0 4 3 0,four 2 0 3 2,four 3 0 3 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof89 : Covers (side p89) p89.emit (fun l y x => (l,y,x) ∈ p89.target) := by
  apply sound
  unfold Check
  decide +kernel
def p90 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 1 1 1) (col 0 2 0 0) (col 0 1 1 1) (col 0 1 1 1) v b w),
  [four 0 1 0 0,four 3 1 3 3,four 3 2 3 3,four 4 1 4 4,four 4 4 4 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof90 : Covers (side p90) p90.emit (fun l y x => (l,y,x) ∈ p90.target) := by
  apply sound
  unfold Check
  decide +kernel
def p91 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 0) (col 1 1 1 0) (col 2 2 0 1) (col 0 0 0 0) v b w),
  [four 0 0 2 0,four 0 0 3 0,four 0 0 4 0,four 0 4 2 0,four 1 0 3 1,four 2 0 2 2,four 3 0 3 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof91 : Covers (side p91) p91.emit (fun l y x => (l,y,x) ∈ p91.target) := by
  apply sound
  unfold Check
  decide +kernel
def p92 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 0) (col 0 0 1 0) v b w),
  [four 0 1 0 0,four 0 1 3 0,four 2 2 0 2,four 2 2 2 2,four 3 1 0 3,four 4 1 0 4,four 4 4 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,1),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof92 : Covers (side p92) p92.emit (fun l y x => (l,y,x) ∈ p92.target) := by
  apply sound
  unfold Check
  decide +kernel
def p93 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 0 0) (col 2 2 1 0) v b w),
  [four 0 0 0 2,four 0 0 0 4,four 0 0 1 4,four 0 0 2 2,four 0 0 4 2,four 1 3 0 4,four 2 2 0 2,four 3 3 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof93 : Covers (side p93) p93.emit (fun l y x => (l,y,x) ∈ p93.target) := by
  apply sound
  unfold Check
  decide +kernel
def p94 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 1 1 0 0) (col 2 2 1 1) (col 0 0 1 0) v b w),
  [four 0 0 3 0,four 0 0 4 0,four 0 1 3 0,four 0 3 3 0,four 0 4 3 0,four 2 0 3 2,four 4 0 3 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,1),(3,false,1),(3,false,2),(3,true,0),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof94 : Covers (side p94) p94.emit (fun l y x => (l,y,x) ∈ p94.target) := by
  apply sound
  unfold Check
  decide +kernel
def p95 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 1 1) (col 1 2 0 0) v b w),
  [four 0 0 0 1,four 0 0 2 1,four 0 0 4 1,four 0 0 4 4,four 1 2 0 1,four 1 3 0 1,four 3 3 4 4,four 4 4 4 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,true,0),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof95 : Covers (side p95) p95.emit (fun l y x => (l,y,x) ∈ p95.target) := by
  apply sound
  unfold Check
  decide +kernel
def p96 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 1) (col 1 1 1 0) (col 2 2 0 0) v b w),
  [four 0 0 0 1,four 0 0 0 4,four 0 0 2 1,four 0 0 3 1,four 1 2 0 1,four 1 3 0 1,four 1 4 0 1,four 3 3 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,false,1),(3,true,0),(3,true,1),(4,false,0),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof96 : Covers (side p96) p96.emit (fun l y x => (l,y,x) ∈ p96.target) := by
  apply sound
  unfold Check
  decide +kernel
def p97 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 1 1 1 1) (col 2 2 0 0) (col 0 0 1 0) v b w),
  [four 0 0 1 0,four 0 0 3 0,four 0 0 4 0,four 0 2 1 0,four 0 4 1 0,four 2 0 1 2,four 3 0 1 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof97 : Covers (side p97) p97.emit (fun l y x => (l,y,x) ∈ p97.target) := by
  apply sound
  unfold Check
  decide +kernel
def p98 : Plan := ⟨ true, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 0 1) (col 2 2 1 1) v b w),
  [four 0 0 0 4,four 0 0 3 4,four 0 0 4 4,four 1 0 0 4,four 1 2 0 4,four 2 2 0 4,four 4 4 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(2,true,1),(3,false,1),(3,true,0),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof98 : Covers (side p98) p98.emit (fun l y x => (l,y,x) ∈ p98.target) := by
  apply sound
  unfold Check
  decide +kernel
def p99 : Plan := ⟨ false, roles .first .third .second ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 0 1) (col 2 2 1 0) v b w),
  [four 0 0 0 4,four 0 0 3 4,four 0 0 4 4,four 1 0 0 4,four 1 2 0 4,four 2 2 0 4,four 3 3 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(2,true,1),(3,false,0),(3,false,1),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof99 : Covers (side p99) p99.emit (fun l y x => (l,y,x) ∈ p99.target) := by
  apply sound
  unfold Check
  decide +kernel
def p100 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 0 0) (col 2 2 0 1) v b w),
  [four 0 0 0 3,four 0 0 0 4,four 0 0 1 4,four 0 0 4 3,four 1 3 0 4,four 2 2 0 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(2,true,1),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof100 : Covers (side p100) p100.emit (fun l y x => (l,y,x) ∈ p100.target) := by
  apply sound
  unfold Check
  decide +kernel
def p101 : Plan := ⟨ false, roles .third .first .second ,
  (fun b v w => four (col 0 0 0 0) (col 1 1 0 0) (col 2 2 1 0) (col 0 0 0 0) v b w),
  [four 0 0 2 0,four 0 0 3 0,four 0 0 4 0,four 0 1 3 0,four 0 2 2 0,four 0 4 2 0,four 2 0 2 2,four 3 0 3 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,false,2),(2,true,0),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof101 : Covers (side p101) p101.emit (fun l y x => (l,y,x) ∈ p101.target) := by
  apply sound
  unfold Check
  decide +kernel
def p102 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 1 0) (col 0 2 0 0) (col 1 1 1 1) (col 0 0 1 0) v b w),
  [four 0 1 0 0,four 0 1 2 0,four 0 1 4 0,four 2 1 0 2,four 3 1 0 3,four 3 3 0 3,four 4 4 0 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,1),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof102 : Covers (side p102) p102.emit (fun l y x => (l,y,x) ∈ p102.target) := by
  apply sound
  unfold Check
  decide +kernel
def p103 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 0 0 1 0) (col 1 1 0 0) (col 2 2 1 1) v b w),
  [four 0 0 0 3,four 0 0 0 4,four 0 0 1 3,four 0 0 3 3,four 0 0 4 3,four 1 2 0 3,four 2 2 0 3,four 4 4 0 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,true,0),(2,true,1),(3,false,1),(3,false,2),(3,true,0),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof103 : Covers (side p103) p103.emit (fun l y x => (l,y,x) ∈ p103.target) := by
  apply sound
  unfold Check
  decide +kernel
def p104 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 1 1 1 0) (col 2 2 1 1) (col 0 0 0 0) v b w),
  [four 0 0 3 0,four 0 0 4 0,four 0 2 3 0,four 0 4 3 0,four 1 0 3 1,four 2 0 3 2,four 3 0 3 3],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,1),(2,true,0),(2,true,1),(3,false,0),(3,false,2),(3,true,0),(3,true,1),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof104 : Covers (side p104) p104.emit (fun l y x => (l,y,x) ∈ p104.target) := by
  apply sound
  unfold Check
  decide +kernel
def p105 : Plan := ⟨ false, roles .first .second .third ,
  (fun b v w => four (col 0 0 0 0) (col 1 1 0 0) (col 2 2 1 1) (col 0 0 0 0) v b w),
  [four 0 0 2 0,four 0 0 3 0,four 0 0 4 0,four 0 1 2 0,four 0 3 2 0,four 0 4 2 0,four 2 0 2 2,four 4 0 2 4],
  [(0,false,0),(0,false,1),(1,true,0),(2,false,0),(2,false,2),(2,true,0),(2,true,1),(3,false,1),(3,false,2),(3,true,0),(3,true,1),(4,false,0),(4,false,1),(4,false,2),(4,true,0),(4,true,1)]⟩
theorem proof105 : Covers (side p105) p105.emit (fun l y x => (l,y,x) ∈ p105.target) := by
  apply sound
  unfold Check
  decide +kernel
end Check106
#print axioms Check106.proof0
#print axioms Check106.proof1
#print axioms Check106.proof2
#print axioms Check106.proof3
#print axioms Check106.proof4
#print axioms Check106.proof5
#print axioms Check106.proof6
#print axioms Check106.proof7
#print axioms Check106.proof8
#print axioms Check106.proof9
#print axioms Check106.proof10
#print axioms Check106.proof11
#print axioms Check106.proof12
#print axioms Check106.proof13
#print axioms Check106.proof14
#print axioms Check106.proof15
#print axioms Check106.proof16
#print axioms Check106.proof17
#print axioms Check106.proof18
#print axioms Check106.proof19
#print axioms Check106.proof20
#print axioms Check106.proof21
#print axioms Check106.proof22
#print axioms Check106.proof23
#print axioms Check106.proof24
#print axioms Check106.proof25
#print axioms Check106.proof26
#print axioms Check106.proof27
#print axioms Check106.proof28
#print axioms Check106.proof29
#print axioms Check106.proof30
#print axioms Check106.proof31
#print axioms Check106.proof32
#print axioms Check106.proof33
#print axioms Check106.proof34
#print axioms Check106.proof35
#print axioms Check106.proof36
#print axioms Check106.proof37
#print axioms Check106.proof38
#print axioms Check106.proof39
#print axioms Check106.proof40
#print axioms Check106.proof41
#print axioms Check106.proof42
#print axioms Check106.proof43
#print axioms Check106.proof44
#print axioms Check106.proof45
#print axioms Check106.proof46
#print axioms Check106.proof47
#print axioms Check106.proof48
#print axioms Check106.proof49
#print axioms Check106.proof50
#print axioms Check106.proof51
#print axioms Check106.proof52
#print axioms Check106.proof53
#print axioms Check106.proof54
#print axioms Check106.proof55
#print axioms Check106.proof56
#print axioms Check106.proof57
#print axioms Check106.proof58
#print axioms Check106.proof59
#print axioms Check106.proof60
#print axioms Check106.proof61
#print axioms Check106.proof62
#print axioms Check106.proof63
#print axioms Check106.proof64
#print axioms Check106.proof65
#print axioms Check106.proof66
#print axioms Check106.proof67
#print axioms Check106.proof68
#print axioms Check106.proof69
#print axioms Check106.proof70
#print axioms Check106.proof71
#print axioms Check106.proof72
#print axioms Check106.proof73
#print axioms Check106.proof74
#print axioms Check106.proof75
#print axioms Check106.proof76
#print axioms Check106.proof77
#print axioms Check106.proof78
#print axioms Check106.proof79
#print axioms Check106.proof80
#print axioms Check106.proof81
#print axioms Check106.proof82
#print axioms Check106.proof83
#print axioms Check106.proof84
#print axioms Check106.proof85
#print axioms Check106.proof86
#print axioms Check106.proof87
#print axioms Check106.proof88
#print axioms Check106.proof89
#print axioms Check106.proof90
#print axioms Check106.proof91
#print axioms Check106.proof92
#print axioms Check106.proof93
#print axioms Check106.proof94
#print axioms Check106.proof95
#print axioms Check106.proof96
#print axioms Check106.proof97
#print axioms Check106.proof98
#print axioms Check106.proof99
#print axioms Check106.proof100
#print axioms Check106.proof101
#print axioms Check106.proof102
#print axioms Check106.proof103
#print axioms Check106.proof104
#print axioms Check106.proof105
~~~
