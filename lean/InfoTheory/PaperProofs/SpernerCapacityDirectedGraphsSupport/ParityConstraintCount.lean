import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerLemma

/-! Counting consistent parity systems on finite independent fair bits. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A signed constraint equates the second bit to the first bit flipped by
its sign. -/
def satisfiesParity {X : Type*} (tests : Finset (X × X × Bool)) (ω : X → Bool) : Prop :=
  ∀ c ∈ tests, ω c.2.1 = Bool.xor (ω c.1) c.2.2

/-- Components of the relation joining the endpoints of every constraint. -/
def parityComponents {X : Type*} (tests : Finset (X × X × Bool)) : Setoid X :=
  Relation.EqvGen.setoid (fun x y => ∃ b : Bool, (x, y, b) ∈ tests)

private theorem xor_flip_both (a b s : Bool) :
    Bool.xor (Bool.xor a s) (Bool.xor b s) = Bool.xor a b := by
  cases a <;> cases b <;> cases s <;> rfl

private theorem xor_flip_first (a b s : Bool) :
    Bool.xor a (Bool.xor b s) = Bool.xor (Bool.xor a b) s := by
  cases a <;> cases b <;> cases s <;> rfl

private theorem xor_cancel_right (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

/-- With one satisfying orientation fixed, each component contributes exactly
one independent bit that flips every bit in that component together. -/
def paritySatisfyingEquiv {X : Type*} (tests : Finset (X × X × Bool))
    (base : X → Bool) (hbase : satisfiesParity tests base) :
    {ω // satisfiesParity tests ω} ≃ (Quotient (parityComponents tests) → Bool) where
  toFun ω := Quotient.lift (fun x => Bool.xor (ω.1 x) (base x)) (by
    intro x y h
    change Relation.EqvGen (fun x y => ∃ b : Bool, (x, y, b) ∈ tests) x y at h
    induction h with
    | rel x y h =>
      obtain ⟨s, hs⟩ := h
      have h1 := ω.2 (x, y, s) hs
      have h2 := hbase (x, y, s) hs
      change ω.1 y = Bool.xor (ω.1 x) s at h1
      change base y = Bool.xor (base x) s at h2
      rw [h1, h2, xor_flip_both]
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂)
  invFun δ := ⟨fun x => Bool.xor (δ (Quotient.mk _ x)) (base x), by
    rintro ⟨x, y, s⟩ hs
    have hxy : Quotient.mk (parityComponents tests) x = Quotient.mk _ y :=
      Quotient.sound (Relation.EqvGen.rel x y ⟨s, hs⟩)
    have hb := hbase (x, y, s) hs
    change base y = Bool.xor (base x) s at hb
    change Bool.xor (δ (Quotient.mk _ y)) (base y) =
      Bool.xor (Bool.xor (δ (Quotient.mk _ x)) (base x)) s
    rw [← hxy, hb, xor_flip_first]⟩
  left_inv ω := by
    apply Subtype.ext
    funext x
    exact xor_cancel_right (ω.1 x) (base x)
  right_inv δ := by
    funext c
    refine Quotient.inductionOn c ?_
    intro x
    exact xor_cancel_right (δ (Quotient.mk _ x)) (base x)

/-- The exact probability of a consistent finite parity system. -/
theorem boolProb_satisfiesParity {X : Type*} [Fintype X] (tests : Finset (X × X × Bool))
    (base : X → Bool) (hbase : satisfiesParity tests base) :
    let Q := Quotient (parityComponents tests)
    boolProb X (satisfiesParity tests) = (2 : ℝ) ^ Fintype.card Q / (2 : ℝ) ^ Fintype.card X := by
  intro Q
  unfold boolProb boolExpect
  have hsum := Finset.sum_boole (R := ℝ) (satisfiesParity tests)
    (Finset.univ : Finset (X → Bool))
  change (∑ ω : X → Bool, if satisfiesParity tests ω then (1 : ℝ) else 0) /
    (2 : ℝ) ^ Fintype.card X = _
  rw [hsum]
  have hcard := Fintype.card_congr (paritySatisfyingEquiv tests base hbase)
  rw [Fintype.card_fun, Fintype.card_bool] at hcard
  have hset : Fintype.card {ω // satisfiesParity tests ω} =
      (Finset.univ.filter (satisfiesParity tests)).card := Fintype.card_of_subtype _ (by simp)
  rw [hset] at hcard
  congr 1
  exact_mod_cast hcard

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
