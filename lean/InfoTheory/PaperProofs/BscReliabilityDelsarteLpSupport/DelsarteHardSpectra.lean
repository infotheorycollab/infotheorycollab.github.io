import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteRateBounds
import Lean.Util.CollectAxioms

/-! # Energy lower exponent from hard-distance feasible spectra -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Filter
open scoped Topology

/-- Exact-count hard-distance witnesses apply to the weighted energy program
after scaling the off-diagonal spectrum by mixing with the singleton. -/
theorem FD_minus_ge_of_hard_spectra {z R δ : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1)
    (hR₀ : 0 < R) (hR₁ : R ≤ 1) (d : ℕ → ℕ)
    (hDist : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 δ))
    (hSpectra : ∀ᶠ n : ℕ in atTop, ∃ (M : ℝ) (A : Fin (n + 1) → ℝ),
      (Mn n R : ℝ) ≤ M ∧ DelsarteFeasible n M A ∧
        ∀ i : Fin (n + 1), 0 < i.1 → i.1 < d n → A i = 0) :
    bParam z * δ - R ≤ FD_minus z R := by
  let B (n : ℕ) := (2 : ℝ) ^ ((n : ℝ) * R) * z ^ d n
  apply FD_minus_ge_of_finite_energy_envelopes hz₀ hz₁ hR₀ hR₁ B
  · filter_upwards [hSpectra, eventually_gt_atTop (0 : ℕ)] with n ⟨M, A, hMass, hA, hZero⟩ hn
    have hTwo : (2 : ℝ) ≤ Mn n R := by exact_mod_cast Mn_ge_two hn hR₀
    obtain ⟨C, hC, hCA, _⟩ := delsarteFeasible_mix_singleton hA (by linarith) hMass
    let positiveShells := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1)
    have hTerms : ∀ i ∈ positiveShells, C i * z ^ i.1 ≤ C i * z ^ d n := by
      intro i hi
      have hi₀ := (mem_filter.mp hi).2
      rcases lt_or_ge i.1 (d n) with hiD | hiD
      · have hCi := le_antisymm ((hCA i hi₀).trans_eq (hZero i hi₀ hiD)) (hC.nonneg i)
        simp [hCi]
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz₀.le hz₁ hiD) (hC.nonneg i)
    have hSum : ∑ i ∈ positiveShells, C i ≤ Mn n R :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hC.nonneg i)).trans_eq hC.mass_eq
    have hCeil := Mn_upper (n := n) hR₀.le
    refine ⟨C, hC, ?_⟩
    calc
      delsarteEnergy z C ≤ (1 / 2 : ℝ) * ((Mn n R : ℝ) * z ^ d n) := by
        unfold delsarteEnergy
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (sum_le_sum hTerms).trans (by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right hSum (pow_nonneg hz₀.le _))
      _ ≤ B n := by
        dsimp only [B]
        linarith only [mul_le_mul_of_nonneg_right hCeil (pow_nonneg hz₀.le (d n))]
  · have hLimit : Tendsto (fun n : ℕ => bParam z * ((d n : ℝ) / (n : ℝ)) - R)
        atTop (𝓝 (bParam z * δ - R)) :=
      ((tendsto_const_nhds (x := bParam z)).mul hDist).sub tendsto_const_nhds
    refine hLimit.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp only [B]
    rw [log2_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (pow_ne_zero _ hz₀.ne'),
      log2_rpow (by norm_num), log2_two, mul_one, log2_pow, bParam]
    field_simp [hn']
    ring

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let extra := (← collectAxioms ``FD_minus_ge_of_hard_spectra).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "FD_minus_ge_of_hard_spectra depends on disallowed axioms: {extra}"
