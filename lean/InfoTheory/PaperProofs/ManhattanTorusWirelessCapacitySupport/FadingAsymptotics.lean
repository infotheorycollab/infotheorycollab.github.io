import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBounds
import Mathlib.Analysis.Asymptotics.Lemmas

/-! The common small-fading expansion and its ratio to the no-LSI envelope. -/

open Asymptotics Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

def fadingThroughputTaylor (p : ℝ) : ℝ := 2*p - 6*p^2 + 22*p^3 - 89*p^4

private def upperTaylorRemainder (p : ℝ) : ℝ :=
  430 - 1810*p + 5462*p^2 - (23335/2)*p^3 + 18054*p^4 - 20598*p^5 + 17442*p^6 -
    (21817/2)*p^7 + 4950*p^8 - 1573*p^9 + 328*p^10 - (79/2)*p^11 + 2*p^12

private def lowerTaylorRemainder (p : ℝ) : ℝ :=
  230 - 424*p + 646*p^2 - 865*p^3 + 1016*p^4 - 1012*p^5 + 812*p^6 - 497*p^7 +
    220*p^8 - 66*p^9 + 12*p^10 - p^11

private theorem continuous_remainder_bigO (R : ℝ → ℝ) (hR : Continuous R) :
    (fun p : ℝ => p^5 * R p) =O[𝓝[>] 0] (fun p : ℝ => p^5) := by
  have h : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [mul_one] using (isBigO_refl (fun p : ℝ => p^5) (𝓝[>] 0)).mul (h.isBigO_one ℝ)

theorem fadingUpperBound_expansion :
    (fun p => fadingUpperBound p - fadingThroughputTaylor p) =O[𝓝[>] 0] (fun p : ℝ => p^5) := by
  apply (continuous_remainder_bigO upperTaylorRemainder (by unfold upperTaylorRemainder; fun_prop)).congr_left
  intro p
  unfold upperTaylorRemainder fadingUpperBound fadingLeafProbability fadingThroughputTaylor
  ring

theorem fadingLeafSquareBound_expansion :
    (fun p => fadingLeafSquareBound p - fadingThroughputTaylor p) =O[𝓝[>] 0] (fun p : ℝ => p^5) := by
  apply (continuous_remainder_bigO lowerTaylorRemainder (by unfold lowerTaylorRemainder; fun_prop)).congr_left
  intro p
  unfold lowerTaylorRemainder fadingLeafSquareBound fadingLeafProbability fadingThroughputTaylor
  ring

/-- The local-policy and collision-defect polynomials determine all four
coefficients of any throughput they sandwich near zero. -/
theorem fadingThroughput_expansion (throughput : ℝ → ℝ)
    (hs : ∀ᶠ p in 𝓝[>] (0 : ℝ), fadingLeafSquareBound p ≤ throughput p ∧ throughput p ≤ fadingUpperBound p) :
    (fun p => throughput p - fadingThroughputTaylor p) =O[𝓝[>] 0] (fun p : ℝ => p^5) := by
  obtain ⟨C₁, h₁⟩ := isBigO_iff.mp fadingLeafSquareBound_expansion
  obtain ⟨C₂, h₂⟩ := isBigO_iff.mp fadingUpperBound_expansion
  refine isBigO_iff.mpr ⟨max C₁ C₂, ?_⟩
  filter_upwards [hs, h₁, h₂] with p hp hl hu
  simp only [Real.norm_eq_abs] at hl hu ⊢
  apply abs_le.mpr
  have hC₁ := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (abs_nonneg (p^5))
  have hC₂ := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (abs_nonneg (p^5))
  exact ⟨(abs_le.mp (hl.trans hC₁)).1.trans (sub_le_sub_right hp.1 _),
    (sub_le_sub_right hp.2 _).trans (abs_le.mp (hu.trans hC₂)).2⟩

def fadingNoLsiEnvelope (p : ℝ) : ℝ :=
  max (max ((1/2)*p) ((2/3)*p*(1-p))) (max ((3/4)*p*(1-p)^2) ((4/5)*p*(1-p)^3))

theorem fadingNoLsiEnvelope_small {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ 1/16) :
    fadingNoLsiEnvelope p = (4/5)*p*(1-p)^3 := by
  have hx : 15/16 ≤ 1-p := by linarith
  have hnonneg : 0 ≤ 1-p := by linarith
  have hpow2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 15/16 by norm_num) hx 2
  have hpow3 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 15/16 by norm_num) hx 3
  norm_num at hpow2 hpow3
  have h₁ : (1/2 : ℝ) ≤ (4/5)*(1-p)^3 := by linarith
  have h₂ : (2/3 : ℝ) ≤ (4/5)*(1-p)^2 := by linarith
  have h₃ : (3/4 : ℝ) ≤ (4/5)*(1-p) := by linarith
  have hp₁ := mul_le_mul_of_nonneg_right h₁ hp₀
  have hp₂ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hp₀ hnonneg)
  have hp₃ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hp₀ (sq_nonneg (1-p)))
  unfold fadingNoLsiEnvelope
  refine le_antisymm (max_le (max_le ?_ ?_) (max_le ?_ le_rfl)) (le_max_of_le_right (le_max_right _ _))
  · nlinarith only [hp₁]
  · nlinarith only [hp₂]
  · nlinarith only [hp₃]

def fadingRatioTaylor (p : ℝ) : ℝ := 5/2 + 20*p^2 - (195/4)*p^3

/-- Exact small-fading ratio expansion when the no-LSI four-neighbor
schedule attains its envelope for sufficiently small positive `p`. -/
theorem fadingThroughput_ratio_expansion (throughput baseline : ℝ → ℝ)
    (hs : ∀ᶠ p in 𝓝[>] (0 : ℝ), fadingLeafSquareBound p ≤ throughput p ∧ throughput p ≤ fadingUpperBound p)
    (hb : baseline =ᶠ[𝓝[>] (0 : ℝ)] fadingNoLsiEnvelope) :
    (fun p => throughput p / baseline p - fadingRatioTaylor p) =O[𝓝[>] 0] (fun p : ℝ => p^4) := by
  let D := fun p : ℝ => (4/5)*p*(1-p)^3
  have hpolynomial : (fun p => fadingThroughputTaylor p - D p * fadingRatioTaylor p) =O[𝓝[>] 0]
      (fun p : ℝ => p^5) := by
    apply (continuous_remainder_bigO (fun p => -165 + 133*p - 39*p^2) (by fun_prop)).congr_left
    intro p
    unfold fadingThroughputTaylor fadingRatioTaylor D
    ring
  have hnum : (fun p => throughput p - D p * fadingRatioTaylor p) =O[𝓝[>] 0] (fun p : ℝ => p^5) := by
    apply ((fadingThroughput_expansion throughput hs).add hpolynomial).congr_left
    intro p
    ring
  obtain ⟨C, hC⟩ := isBigO_iff.mp hnum
  refine isBigO_iff.mpr ⟨10*C, ?_⟩
  filter_upwards [hC, hb, Ioo_mem_nhdsGT (show (0 : ℝ) < 1/16 by norm_num)] with p hp hEq hInterval
  have hp₀ : 0 < p := hInterval.1
  have hp₁ : p ≤ 1/16 := hInterval.2.le
  rw [hEq, fadingNoLsiEnvelope_small hp₀.le hp₁]
  change ‖throughput p / D p - fadingRatioTaylor p‖ ≤ (10*C) * ‖p^4‖
  have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1/2 by norm_num) (show 1/2 ≤ 1-p by linarith) 3
  norm_num at hpow
  have hD : p/10 ≤ D p := by
    have h := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (4/5)*p by positivity)
    unfold D
    nlinarith only [h]
  have hDpos : 0 < D p := (by positivity : 0 < p / 10).trans_le hD
  have he : (throughput p / D p - fadingRatioTaylor p) * D p =
      throughput p - D p * fadingRatioTaylor p := by
    rw [sub_mul, div_mul_cancel₀ _ hDpos.ne', mul_comm (fadingRatioTaylor p)]
  have hleft := mul_le_mul_of_nonneg_left hD (abs_nonneg (throughput p / D p - fadingRatioTaylor p))
  simp only [Real.norm_eq_abs, abs_of_pos (pow_pos hp₀ _)] at hp ⊢
  rw [← he, abs_mul, abs_of_pos hDpos] at hp
  apply (le_of_mul_le_mul_right ?_ hp₀)
  calc
    |throughput p / D p - fadingRatioTaylor p| * p ≤ 10 * (C*p^5) := by linarith only [hleft.trans hp]
    _ = 10*C*p^4*p := by ring

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingUpperBound_expansion, ``fadingLeafSquareBound_expansion,
      ``fadingThroughput_expansion, ``fadingNoLsiEnvelope_small, ``fadingThroughput_ratio_expansion] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
