import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianBinningExperiment
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.FiniteConverse
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ComparisonBinning
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StrictPower

/-! Positive-noise strong secrecy at every rate strictly below the printed scalar bound. -/

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- In the positive-noise, positive-power regime, every nonnegative
rate strictly below the scalar bound is achieved with the peak-power constraint. -/
theorem finite_strong_peak_achievable {P Q A B R : ℝ}
    (hP : 0 < P) (hQ : 0 ≤ Q) (hA : 0 < A) (hAB : A < B)
    (hR : 0 ≤ R) (hC : R < finiteConverseValue P Q A B / log 2) :
    ∃ code : ∀ n, GaussianWiretapBlockCode n P Q A B,
      (∀ᶠ n : ℕ in atTop, (2:ℝ)^((n:ℝ)*R) ≤ ((code n).extraMessages + 1 : ℕ)) ∧
      Tendsto (fun n => (code n).error) atTop (𝓝 0) ∧
      Tendsto (fun n => (code n).leakage) atTop (𝓝 0) ∧
      Tendsto (fun n => (blockMutualInformation (code n).eveLaw).toReal) atTop (𝓝 0) ∧
      ∀ n z, blockPower ((code n).signal z) ≤ (n:ℝ)*P := by
  have hlog : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hBits := (lt_div_iff₀ hlog).mp hC
  have hR' : 0 ≤ R * log 2 := mul_nonneg hR hlog.le
  have hA₀ : ¬ (B ≤ A ∨ P = 0) := not_or_intro hAB.not_ge hP.ne'
  unfold finiteConverseValue at hBits
  rw [if_neg hA₀] at hBits
  have hProfile : ∃ p ∈ feasible P Q,
      p.1+Q-2*p.2*sqrt Q < P ∧ 0 < residual p ∧ R*log 2 < phi A B p := by
    rcases hQ.eq_or_lt with hz | hQ'
    · subst Q
      rw [if_pos rfl] at hBits
      have hp : (P,0) ∈ feasible P 0 := by simp [feasible,hP.le,sqrt_nonneg]
      have hr : 0 < residual (P,0) := by simpa [residual] using hP
      have hh : phi A B (P,0) = wiretapRate A B P := by
        rw [phi, if_pos (by simp [tradeoff]; linarith)]
        simp [penalty,tradeoff,max_eq_right (show -P ≤ 0 by linarith),wiretapRate,gaussianRate]
      exact exists_strict_power_profile hP le_rfl hA hAB hp hr (hh.symm ▸ hBits)
    · rw [if_neg hQ'.ne'] at hBits
      exact exists_strict_power_below_scalarValue hP hQ' hA hAB hR' hBits
  obtain ⟨⟨v,k⟩,hp,hPow,hr,hRate⟩ := hProfile
  let ℓ := binningParameter A B (v,k)
  have hI := comparison_binning_value hA hAB hp hr
  obtain ⟨R₀,J,τ,hR₀,hJ,hτ,hBob⟩ := exists_binning_rates (hRate.trans_eq hI.symm)
  have hJS := (le_max_left (comparisonStateInfo v k ℓ) _).trans_lt hJ
  have hJE := (le_max_right _ (comparisonReceiverInfo B v k ℓ)).trans_lt hJ
  have hS₀ : 0 ≤ comparisonStateInfo v k ℓ := by
    unfold comparisonStateInfo
    apply div_nonneg (log_nonneg ?_) (by norm_num)
    exact (one_le_div hr).mpr (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨code,_,_,_,_,_,hSizes,_,hErr,hLeak,hPeak⟩ := gaussian_binning_codes hP.le hQ hA (hA.trans hAB)
    hp hr hPow ℓ (hR'.trans hR₀.le) (hS₀.trans hJS.le) hτ hJS hJE hBob
  have hFloor := gaussian_binning_rate hR hR₀
  have hM : ∀ᶠ n : ℕ in atTop, (2:ℝ)^((n:ℝ)*R) ≤ (((code n).extraMessages+1 : ℕ) : ℝ) := by
    filter_upwards [hFloor] with n hn
    rwa [hSizes]
  have hNorm (n : ℕ) : (code n).leakage ≤ (blockMutualInformation (code n).eveLaw).toReal := by
    cases n with
    | zero => simp [GaussianWiretapBlockCode.leakage, ENNReal.toReal_nonneg]
    | succ n =>
      exact div_le_self ENNReal.toReal_nonneg (by exact_mod_cast Nat.succ_pos n)
  have hLeak₀ (n : ℕ) : 0 ≤ (code n).leakage :=
    div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  exact ⟨code,hM,hErr,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLeak hLeak₀ hNorm,hLeak,hPeak⟩

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``finite_strong_peak_achievable
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "finite_strong_peak_achievable depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
