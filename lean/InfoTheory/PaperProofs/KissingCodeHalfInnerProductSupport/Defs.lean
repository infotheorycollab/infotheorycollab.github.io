import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spherical codes, shells and unpaired points
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A spherical `L`-code: a finite set of unit vectors whose distinct pairs have inner
products in `L`. -/
def IsSphCode (L : Set ℝ) (C : Finset E) : Prop :=
  (∀ x ∈ C, ‖x‖ = 1) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ⟪x, y⟫ ∈ L

theorem IsSphCode.ip_self {L : Set ℝ} {C : Finset E} (hC : IsSphCode L C) {x : E}
    (hx : x ∈ C) : ⟪x, x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hC.1 x hx]; norm_num

/-- The local inner-product set `[-1,-1/3] ∪ {1/3}`. -/
noncomputable def L13 : Set ℝ := Set.Icc (-1) (-1 / 3) ∪ {1 / 3}

/-- The obtuse-plus-one-acute inner-product set `[-1,0] ∪ {s}`. -/
noncomputable def Lob (s : ℝ) : Set ℝ := Set.Icc (-1) 0 ∪ {s}

/-- The `s`-shell `N_s(x) = {y ∈ C : ⟪x,y⟫ = s}` (for `s < 1` it does not contain `x`). -/
noncomputable def shell [DecidableEq E] (s : ℝ) (C : Finset E) (x : E) : Finset E :=
  C.filter (fun y => ⟪x, y⟫ = s)

/-- The number `U(C)` of unpaired points (`-x ∉ C`). -/
noncomputable def unpaired [DecidableEq E] (C : Finset E) : ℕ :=
  (C.filter (fun x => -x ∉ C)).card

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
