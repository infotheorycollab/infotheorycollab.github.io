import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxLimit
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteBinomialEnergy
import Lean.Util.CollectAxioms

/-! # Unconditional saturation of the Delsarte energy above the MRRW threshold -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set

/-- The first MRRW bound equals one at distance zero. -/
theorem mrrw1_zero : MRRW1 0 = 1 := by
  unfold MRRW1
  rw [zero_mul, Real.sqrt_zero, sub_zero, h2_half]

/-- At rates above the first LP threshold, the inverse distance is at most q. -/
theorem exists_mrrw_inverse_le_q {z R : ℝ} (hz₀ : 0 < z)
    (hR₀ : R1 z ≤ R) (hR₁ : R < 1) :
    ∃ d ∈ Icc (0 : ℝ) (qParam z), MRRW1 d = R := by
  have hq := qParam_pos hz₀
  have hRight := (R1_eq_MRRW1_q hz₀).symm
  rcases hR₀.eq_or_lt with rfl | hStrict
  · exact ⟨qParam z, ⟨hq.le, le_rfl⟩, hRight⟩
  · have hCont : Continuous MRRW1 := by
      unfold MRRW1
      exact continuous_h2.comp (by fun_prop)
    have hMem : R ∈ Ioo (MRRW1 (qParam z)) (MRRW1 0) := by
      rw [hRight, mrrw1_zero]
      exact ⟨hStrict, hR₁⟩
    obtain ⟨d, hd, hEq⟩ := intermediate_value_Ioo' hq.le hCont.continuousOn hMem
    exact ⟨d, Ioo_subset_Icc_self hd, hEq⟩

/-- Both Delsarte exponents attain the unconditional energy line above R₁. -/
theorem FD_christoffelDarboux_saturation {z R : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hR : R ∈ Ioo (0 : ℝ) 1) (hR₁ : R1 z ≤ R) :
    FD_minus z R = aParam z - R ∧ FD_plus z R = aParam z - R := by
  obtain ⟨d, hd, hEq⟩ := exists_mrrw_inverse_le_q hz₀ hR₁ hR.2
  have hUpper := FD_plus_christoffelDarboux_bound hz₀ hz₁ hR
    ⟨hd.1, hd.2.trans (qParam_lt_half hz₀ hz₁).le⟩ hEq
  rw [max_eq_left hd.2, Gz_at_q hz₀] at hUpper
  obtain ⟨hLower, hOrder⟩ := binomial_lower_Delsarte_exponents hz₀ hz₁.le hR.1 hR.2.le
  exact ⟨le_antisymm (hOrder.trans hUpper) hLower, le_antisymm hUpper (hLower.trans hOrder)⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``mrrw1_zero, ``exists_mrrw_inverse_le_q, ``FD_christoffelDarboux_saturation] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
