import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.ClassBound

/-!
# Proposition 2, Step 4: the equality case `|V| = 4(n-1)`

The extremal configuration is `localExt a Y = {±a ± y : y ∈ Y}` where `a` is a unit vector and
`Y` consists of `n-1` pairwise orthogonal vectors of squared norm `2` orthogonal to `a`
(equivalently `{a} ∪ {y/√2 : y ∈ Y}` is an orthonormal basis).
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `±1` from a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

theorem sgn_inj {b b' : Bool} (h : sgn b = sgn b') : b = b' := by
  revert h; cases b <;> cases b' <;> norm_num [sgn]

/-- The extremal local configuration `{±a ± y : y ∈ Y}`. -/
noncomputable def localExt [DecidableEq E] (a : E) (Y : Finset E) : Finset E :=
  ((Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Y)).image
    (fun p => sgn p.1 • a + sgn p.2.1 • p.2.2)

/-- Axis data: `a` is a unit vector and `Y` is a set of pairwise orthogonal vectors of squared
norm `2`, all orthogonal to `a`. -/
def IsAxisData (a : E) (Y : Finset E) : Prop :=
  ⟪a, a⟫ = 1 ∧ (∀ y ∈ Y, ⟪y, y⟫ = 2 ∧ ⟪y, a⟫ = 0) ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ⟪y, y'⟫ = 0)

theorem mem_localExt [DecidableEq E] {a v : E} {Y : Finset E} :
    v ∈ localExt a Y ↔ ∃ s t : Bool, ∃ y ∈ Y, v = sgn s • a + sgn t • y := by
  simp only [localExt, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨s, t, y⟩, hy, rfl⟩; exact ⟨s, t, y, hy, rfl⟩
  · rintro ⟨s, t, y, hy, rfl⟩; exact ⟨⟨s, t, y⟩, hy, rfl⟩

theorem card_localExt [DecidableEq E] {a : E} {Y : Finset E} (hY : IsAxisData a Y) :
    (localExt a Y).card = 4 * Y.card := by
  obtain ⟨ha, hY1, hY2⟩ := hY
  rw [localExt, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product]
  · simp; ring
  rintro ⟨s, t, y⟩ hp ⟨s', t', y'⟩ hp' heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
    Finset.mem_coe] at hp hp'
  simp only at heq
  have h1 : ⟪sgn s • a + sgn t • y, a⟫ = ⟪sgn s' • a + sgn t' • y', a⟫ := by rw [heq]
  simp only [inner_add_left, real_inner_smul_left, ha, (hY1 y hp).2, (hY1 y' hp').2,
    mul_one, mul_zero, add_zero] at h1
  have hs : s = s' := sgn_inj h1
  subst hs
  have heq' : sgn t • y = sgn t' • y' := add_left_cancel heq
  have h2 : ⟪sgn t • y, y⟫ = ⟪sgn t' • y', y⟫ := by rw [heq']
  rw [real_inner_smul_left, real_inner_smul_left, (hY1 y hp).1] at h2
  by_cases hyy : y = y'
  · subst hyy
    rw [(hY1 y hp).1] at h2
    have ht : t = t' := sgn_inj (by linarith)
    subst ht; rfl
  · rw [hY2 y' hp' y hp (Ne.symm hyy)] at h2
    rcases sgn_cases t with h | h <;> rw [h] at h2 <;> norm_num at h2

/-- The extremal configuration satisfies (V-hyp). -/
theorem localExt_isLocalCode [DecidableEq E] {a : E} {Y : Finset E} (hY : IsAxisData a Y) :
    IsLocalCode (localExt a Y) := by
  obtain ⟨ha, hY1, hY2⟩ := hY
  have key : ∀ s t s' t' : Bool, ∀ y ∈ Y, ∀ y' ∈ Y,
      ⟪sgn s • a + sgn t • y, sgn s' • a + sgn t' • y'⟫ =
        sgn s * sgn s' + sgn t * sgn t' * ⟪y, y'⟫ := by
    intro s t s' t' y hy y' hy'
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ha,
      real_inner_comm y' a, (hY1 y hy).2, (hY1 y' hy').2]
    ring
  constructor
  · intro v hv
    obtain ⟨s, t, y, hy, rfl⟩ := mem_localExt.1 hv
    rw [key s t s t y hy y hy, (hY1 y hy).1, sgn_sq, sgn_sq]; norm_num
  · intro v hv w hw hvw
    obtain ⟨s, t, y, hy, rfl⟩ := mem_localExt.1 hv
    obtain ⟨s', t', y', hy', rfl⟩ := mem_localExt.1 hw
    rw [key s t s' t' y hy y' hy']
    by_cases hyy : y = y'
    · subst hyy
      rw [(hY1 y hy).1]
      cases s <;> cases s' <;> cases t <;> cases t' <;>
        first
        | exact absurd rfl hvw
        | norm_num [sgn, Set.mem_union, Set.mem_Icc]
    · rw [hY2 y hy y' hy' hyy]
      cases s <;> cases s' <;> norm_num [sgn, Set.mem_union, Set.mem_Icc]

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
