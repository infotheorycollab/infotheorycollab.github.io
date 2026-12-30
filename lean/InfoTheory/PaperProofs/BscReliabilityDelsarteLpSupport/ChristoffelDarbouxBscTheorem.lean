import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxCodeSaturation

/-! # The unconditional finite-certificate theorem for the binary symmetric channel -/

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set

/-- The actual inverse used in the paper exists and is unique at every interior rate. -/
theorem mrrw1_distance_inverse {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    ∃! d : ℝ, d ∈ Icc (0 : ℝ) (1 / 2) ∧ MRRW1 d = R := by
  have hCont : Continuous MRRW1 := by
    unfold MRRW1
    exact continuous_h2.comp (by fun_prop)
  have hImage : R ∈ Ioo (MRRW1 (1 / 2)) (MRRW1 0) := by rwa [mrrw1_zero, mrrw1_half]
  obtain ⟨d, hd, hEq⟩ := intermediate_value_Ioo'
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) hCont.continuousOn hImage
  have hd' := Ioo_subset_Icc_self hd
  exact ⟨d, ⟨hd', hEq⟩, fun x hx => mrrw1_strictAnti.injOn hx.1 hd' (hx.2.trans hEq.symm)⟩

/-- The exact unconditional BSC theorem includes the actual inverse of the
first MRRW rate bound and saturation of all four exponents above R₁. -/
theorem bsc_christoffelDarboux_energy {p R : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1 / 2) (hR : R ∈ Ioo (0 : ℝ) 1) :
    let z := zBSC p
    (∃! d : ℝ, d ∈ Icc (0 : ℝ) (1 / 2) ∧ MRRW1 d = R ∧
      FD_plus z R ≤ Gz z (max (qParam z) d) - R) ∧
    (R1 z ≤ R → FD_minus z R = aParam z - R ∧ FD_plus z R = aParam z - R ∧
      F_minus z R = aParam z - R ∧ F_plus z R = aParam z - R) := by
  let z := zBSC p
  have hz₀ : 0 < z := zBSC_pos hp₀ (hp₁.trans (by norm_num))
  have hz₁ : z < 1 := zBSC_lt_one hp₀ hp₁
  obtain ⟨d, ⟨hd, hEq⟩, hUnique⟩ := mrrw1_distance_inverse hR
  refine ⟨⟨d, ⟨hd, hEq, FD_plus_christoffelDarboux_bound hz₀ hz₁ hR hd hEq⟩, ?_⟩, ?_⟩
  · intro x hx
    exact hUnique x ⟨hx.1, hx.2.1⟩
  · intro hR₁
    exact christoffelDarboux_energy_saturation hz₀ hz₁ hR₁ hR.2

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``mrrw1_distance_inverse, ``bsc_christoffelDarboux_energy] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
