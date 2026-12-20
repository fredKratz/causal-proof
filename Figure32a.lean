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

