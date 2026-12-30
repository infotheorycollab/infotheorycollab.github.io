import InfoTheory.PaperProofs.ShannonComplementProductC7

/-!
# Assumed published input

`LovaszThetaOddCycleComplUpper q` is Lovász's evaluation, used only in its upper-bound direction:
`ϑ(C̄_q) ≤ 1 + sec(π/q)` for odd `q`.

Source: L. Lovász, "On the Shannon capacity of a graph", IEEE Trans. Inf. Theory 25(1):1–7, 1979,
Corollary 5 (`ϑ(C_n) = n cos(π/n)/(1 + cos(π/n))` for odd `n`) together with Theorem 8
(`ϑ(G) ϑ(Ḡ) = n` for vertex-transitive `G`), which give `ϑ(C̄_n) = 1 + 1/cos(π/n)`.
The hypothesis is only the upper bound, i.e. no stronger than the source.

Non-vacuity: `lovaszThetaOddCycleComplUpper_seven` proves the instance `q = 7` from the
orthonormal representation constructed in `ShannonComplementProductC7`.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.CitedInputs

open InfoTheory

/-- Lovász (1979), Cor. 5 and Thm. 8, upper-bound direction: `ϑ(C̄_q) ≤ 1 + 1/cos(π/q)`. -/
def LovaszThetaOddCycleComplUpper (q : ℕ) [NeZero q] : Prop :=
  lovaszTheta (cycleGraph q)ᶜ ≤ 1 + 1 / Real.cos (Real.pi / q)

/-- Non-vacuity: the instance `q = 7` holds. -/
theorem lovaszThetaOddCycleComplUpper_seven : LovaszThetaOddCycleComplUpper 7 := by
  have h := InfoTheory.PaperProofs.ShannonComplementProductC7.lovaszTheta_compl_cycle7_le
  have e : InfoTheory.Problems.ShannonCapacityComplementProduct.graphCompl (cycleGraph 7) =
      (cycleGraph 7)ᶜ := by
    ext x y; rfl
  rw [e] at h
  unfold LovaszThetaOddCycleComplUpper
  have hc : 0 < Real.cos (Real.pi / 7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have : (1 + Real.cos (Real.pi / 7)) / Real.cos (Real.pi / 7) =
      1 + 1 / Real.cos (Real.pi / ((7 : ℕ) : ℝ)) := by
    push_cast; field_simp; ring
  rw [this] at h
  exact h

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.CitedInputs
