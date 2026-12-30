import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-! A positive stochastic derivative is strictly contractive on
zero-sum complex directions in the coordinate sum of norms. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A complex fixed direction of a positive stochastic matrix cannot
have zero mass unless it vanishes. -/
theorem complex_stochastic_fixedDirection_zero {s : ℕ} (hs : 0 < s)
    (A : Fin s → Fin s → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hFloor : ∀ i j, ε ≤ A i j) (hRow : ∀ i, ∑ j, A i j = 1)
    {v : Fin s → ℂ} (hMass : ∑ i, v i = 0)
    (hFix : ∀ j, v j = ∑ i, v i * (A i j : ℂ)) :
    v = 0 := by
  let R : Fin s → Fin s → ℝ := fun i j => A i j - ε
  let V := ∑ j, ‖v j‖
  have hR (i j : Fin s) : 0 ≤ R i j := sub_nonneg.mpr (hFloor i j)
  have hSum (i : Fin s) : ∑ j, R i j = 1 - (s : ℝ) * ε := by
    simp only [R, Finset.sum_sub_distrib, hRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hFixR (j : Fin s) : v j = ∑ i, v i * (R i j : ℂ) := by
    simp only [R, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMass, zero_mul, sub_zero]
    exact hFix j
  have hCoordinate (j : Fin s) : ‖v j‖ ≤ ∑ i, ‖v i‖ * R i j := by
    rw [hFixR j]
    calc
      _ ≤ ∑ i, ‖v i * (R i j : ℂ)‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR i j)]
  have hContraction : V ≤ V * (1 - (s : ℝ) * ε) := calc
    _ ≤ ∑ j, ∑ i, ‖v i‖ * R i j := Finset.sum_le_sum fun j _ => hCoordinate j
    _ = ∑ i, ∑ j, ‖v i‖ * R i j := Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, hSum, ← Finset.sum_mul, V]
  have hV : V ≤ 0 := by
    have hPositive : 0 < (s : ℝ) * ε := mul_pos (by exact_mod_cast hs) hε
    by_contra! hp
    have hProduct := mul_pos hp hPositive
    rw [mul_sub, mul_one] at hContraction
    linarith only [hContraction, hProduct]
  funext j
  have hNorm : ‖v j‖ ≤ V := Finset.single_le_sum
    (fun i _ => norm_nonneg (v i)) (Finset.mem_univ j)
  exact norm_eq_zero.mp (le_antisymm (hNorm.trans hV) (norm_nonneg _))

/-- The balance derivative is injective on the zero-sum directions. -/
theorem complex_stochastic_balanceDerivative_injOn {s : ℕ} (hs : 0 < s)
    (A : Fin s → Fin s → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hFloor : ∀ i j, ε ≤ A i j) (hRow : ∀ i, ∑ j, A i j = 1) :
    Set.InjOn (fun v : Fin s → ℂ => fun j => v j - ∑ i, v i * (A i j : ℂ))
      {v | ∑ i, v i = 0} := by
  intro v hv w hw hEq
  have hMass : (∑ i, (v - w) i) = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, (show (∑ i, v i) = 0 from hv),
      (show (∑ i, w i) = 0 from hw), sub_self]
  have hFix (j : Fin s) : (v - w) j = ∑ i, (v - w) i * (A i j : ℂ) := by
    have h := congrFun hEq j
    change v j - ∑ i, v i * (A i j : ℂ) = w j - ∑ i, w i * (A i j : ℂ) at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    linear_combination h
  exact sub_eq_zero.mp (complex_stochastic_fixedDirection_zero hs A hε hFloor hRow hMass hFix)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
