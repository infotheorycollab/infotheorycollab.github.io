import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteDeletionLimit
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxCappedSpectra

/-! # Comparing the conditional Salmon and MRRW hard-distance rates -/

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set

/-- The box-capped witnesses are feasible for the literal hard-distance LP,
so the published first MRRW bound also bounds the conditional Salmon rate. -/
theorem salmon_J_le_MRRW1 (H : SalmonHypothesisH1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hMRRW : limsup (fun n : ℕ => (1 / (n : ℝ)) *
      log2 (D_LP n ⌈δ * (n : ℝ)⌉₊)) atTop ≤ MRRW1 δ) : H.J δ ≤ MRRW1 δ := by
  by_contra! hGap
  have hδ : δ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hδ₀.le, hδ₁.le⟩
  have hJ₀ := H.J_strictAnti hδ (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) hδ₁
  rw [H.J_half] at hJ₀
  have hJ₁ := H.J_strictAnti (show (0 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) hδ hδ₀
  rw [H.J_zero] at hJ₁
  obtain ⟨r, hrL, hrJ⟩ := exists_between (max_lt hJ₀ hGap)
  have hr₀ := (le_max_left _ _).trans_lt hrL
  have hr₁ := hrJ.trans hJ₁
  obtain ⟨hD₀, hD₁⟩ := H.dInv_mem r hr₀ hr₁
  have hd : δ < H.dInv r := by
    by_contra! h
    have hDom : H.dInv r ∈ Icc (0 : ℝ) (1 / 2) := ⟨hD₀.le, hD₁.le⟩
    have hAnti := H.J_strictAnti.antitoneOn hDom hδ h
    rw [H.J_dInv r hr₀ hr₁] at hAnti
    exact hrJ.not_ge hAnti
  have hWitness : ∀ᶠ n : ℕ in atTop, ∃ A : Fin (n + 1) → ℝ,
      DelsarteFeasible n (Mn n r : ℝ) A ∧
        ∀ i : Fin (n + 1), 0 < i.val → i.val < ⌈δ * (n : ℝ)⌉₊ → A i = 0 := by
    filter_upwards [box_capped_spectra H.boxConcentration hr₀ hr₁ hδ₀ hd] with n ⟨A, hA, hZero, _⟩
    refine ⟨A, hA, fun i hi₀ hi => hZero i hi₀ ?_⟩
    rw [mul_comm]
    by_contra! h
    exact (not_le_of_gt hi) (Nat.ceil_le.mpr h)
  have hR := rate_le_hard_distance_limsup hr₀ _ hWitness
  exact ((le_max_right _ _).trans_lt hrL).not_ge (hR.trans hMRRW)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let extra := (← collectAxioms ``salmon_J_le_MRRW1).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "salmon_J_le_MRRW1 depends on disallowed axioms: {extra}"
