import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tail domination for the cumulative paired entropy limit

A family of centered CDFs with the unit-variance Chebyshev tail bound has an
integrable cumulative-entropy envelope. This permits passage from pointwise CDF
convergence to convergence of the cumulative paired entropies.
-/

open Filter MeasureTheory Topology

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

private theorem binEnt_le_rpow_three_quarters {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    binEnt u ≤ 5 * u ^ (3 / 4 : ℝ) := by
  rcases hu₀.eq_or_lt with he | hu
  · subst u
    simp [binEnt, entTerm, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-1 / 4 : ℝ))
  rw [Real.log_rpow hu] at hlog
  have hp : u * u ^ (-1 / 4 : ℝ) = u ^ (3 / 4 : ℝ) := by
    calc
      u * u ^ (-1 / 4 : ℝ) = u ^ (1 : ℝ) * u ^ (-1 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hu]; norm_num
  have hterm : Real.negMulLog u ≤ 4 * u ^ (3 / 4 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * u from mul_nonneg (by norm_num) hu₀)
    unfold Real.negMulLog
    nlinarith only [hm, hp, hu₀]
  have hterm' : Real.negMulLog (1 - u) ≤ u := by
    have h := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hu₁)
    simpa only [sub_sub_cancel] using h
  have hpow : u ≤ u ^ (3 / 4 : ℝ) := by
    convert Real.rpow_le_rpow_of_exponent_ge hu hu₁ (show (3 / 4 : ℝ) ≤ 1 by norm_num) using 1
    rw [Real.rpow_one]
  unfold binEnt
  rw [entTerm_eq_negMulLog hu₀, entTerm_eq_negMulLog (sub_nonneg.mpr hu₁)]
  linarith only [hterm, hterm', hpow]

private noncomputable def carryNormalTail (x : ℝ) : ℝ :=
  (Set.Ioi (1 : ℝ)).indicator (fun t => 5 * t ^ (-3 / 2 : ℝ)) x

private noncomputable def carryNormalEnvelope (x : ℝ) : ℝ :=
  (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (5 : ℝ)) x + carryNormalTail x + carryNormalTail (-x)

private theorem integrable_carryNormalEnvelope : Integrable carryNormalEnvelope volume := by
  have hmid : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ => (5 : ℝ))) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have htail : Integrable carryNormalTail volume := by
    unfold carryNormalTail
    have hi : IntegrableOn (fun t : ℝ => 5 * t ^ (-3 / 2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul 5
    exact hi.integrable_indicator measurableSet_Ioi
  have hneg : Integrable (fun x : ℝ => carryNormalTail (-x)) volume :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable htail
  exact (hmid.add htail).add hneg

private theorem binEnt_le_powerTail {u x : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 < x) (ht : u ≤ 1 / x ^ 2) :
    binEnt u ≤ 5 * x ^ (-3 / 2 : ℝ) := by
  have hp : (1 / x ^ 2) ^ (3 / 4 : ℝ) = x ^ (-3 / 2 : ℝ) := by
    have hinv : 1 / x ^ 2 = x ^ (-2 : ℝ) := by rw [Real.rpow_neg hx.le, Real.rpow_two, one_div]
    rw [hinv, ← Real.rpow_mul hx.le]
    norm_num
  calc
    binEnt u ≤ 5 * u ^ (3 / 4 : ℝ) := binEnt_le_rpow_three_quarters hu.1 hu.2
    _ ≤ 5 * (1 / x ^ 2) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.1 ht (by norm_num)) (by norm_num)
    _ = _ := by rw [hp]

private theorem binEnt_le_carryNormalEnvelope {u x : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hleft : x < -1 → u ≤ 1 / x ^ 2) (hright : 1 < x → 1 - u ≤ 1 / x ^ 2) :
    binEnt u ≤ carryNormalEnvelope x := by
  have htail₀ (t : ℝ) : 0 ≤ carryNormalTail t := by
    unfold carryNormalTail
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem ht]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _)
    · rw [Set.indicator_of_notMem ht]
  have hmid₀ : 0 ≤ (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (5 : ℝ)) x := by
    unfold Set.indicator
    split_ifs <;> norm_num
  unfold carryNormalEnvelope
  by_cases h₁ : x < -1
  · have hn : (1 : ℝ) < -x := by linarith
    have ht := binEnt_le_powerTail hu (by linarith : 0 < -x) (by simpa using hleft h₁)
    have he : carryNormalTail (-x) = 5 * (-x) ^ (-3 / 2 : ℝ) := by
      unfold carryNormalTail
      rw [Set.indicator_of_mem (show -x ∈ Set.Ioi (1 : ℝ) from hn)]
    rw [he]
    linarith only [ht, htail₀ x, hmid₀]
  · by_cases h₂ : 1 < x
    · have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
      have ht := binEnt_le_powerTail hu' (by linarith : 0 < x) (hright h₂)
      rw [binEnt_symm] at ht
      have he : carryNormalTail x = 5 * x ^ (-3 / 2 : ℝ) := by
        unfold carryNormalTail
        rw [Set.indicator_of_mem (show x ∈ Set.Ioi (1 : ℝ) from h₂)]
      rw [he]
      linarith only [ht, htail₀ (-x), hmid₀]
    · have hm : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩
      have hp : u ^ (3 / 4 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow hu.1 hu.2 (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [Set.indicator_of_mem hm]
      linarith only [binEnt_le_rpow_three_quarters hu.1 hu.2, hp, htail₀ x, htail₀ (-x)]

/-- Pointwise convergence of CDFs with the unit second-moment tail bound
implies convergence of cumulative paired entropy. -/
theorem cpe_tendsto_of_cdf_chebyshev {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hFm : ∀ n, Measurable (F n)) (hF : ∀ n x, F n x ∈ Set.Icc (0 : ℝ) 1)
    (hleft : ∀ n x, x < -1 → F n x ≤ 1 / x ^ 2)
    (hright : ∀ n x, 1 < x → 1 - F n x ≤ 1 / x ^ 2)
    (hG : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n => ∫ x : ℝ, binEnt (F n x)) atTop (𝓝 (∫ x : ℝ, binEnt (G x))) := by
  let b (t : ℝ) := Real.negMulLog t + Real.negMulLog (1 - t)
  have hb : Continuous b :=
    Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hbeq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : b t = binEnt t := by
    unfold b binEnt
    rw [entTerm_eq_negMulLog ht.1, entTerm_eq_negMulLog (sub_nonneg.mpr ht.2)]
  have hG' (x : ℝ) : G x ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (hG x) (Eventually.of_forall fun n => hF n x)
  refine tendsto_integral_of_dominated_convergence carryNormalEnvelope ?_
    integrable_carryNormalEnvelope ?_ ?_
  · intro n
    have he : (fun x : ℝ => binEnt (F n x)) = b ∘ F n :=
      funext fun x => (hbeq (hF n x)).symm
    rw [he]
    exact (hb.measurable.comp (hFm n)).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (binEnt_nonneg (hF n x).1 (hF n x).2)]
      exact binEnt_le_carryNormalEnvelope (hF n x) (hleft n x) (hright n x)
  · exact Eventually.of_forall fun x => by
      have ht := (hb.continuousAt (x := G x)).tendsto.comp (hG x)
      change Tendsto (fun n => b (F n x)) atTop (𝓝 (b (G x))) at ht
      have hf (n : ℕ) : b (F n x) = binEnt (F n x) := hbeq (hF n x)
      simpa only [hbeq (hG' x), hf] using ht

/-- The common tail envelope also gives integrability of the entropy integrand
for a single CDF satisfying the same two tail bounds. -/
theorem integrable_binEnt_of_cdf_chebyshev {G : ℝ → ℝ}
    (hGm : Measurable G) (hG : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1)
    (hleft : ∀ x, x < -1 → G x ≤ 1 / x ^ 2)
    (hright : ∀ x, 1 < x → 1 - G x ≤ 1 / x ^ 2) :
    Integrable (fun x => binEnt (G x)) volume := by
  let b (t : ℝ) := Real.negMulLog t + Real.negMulLog (1 - t)
  have hb : Continuous b :=
    Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hbeq (x : ℝ) : b (G x) = binEnt (G x) := by
    unfold b binEnt
    rw [entTerm_eq_negMulLog (hG x).1, entTerm_eq_negMulLog (sub_nonneg.mpr (hG x).2)]
  have hm : Measurable (fun x => binEnt (G x)) := by
    simp_rw [← hbeq]
    exact hb.measurable.comp hGm
  refine integrable_carryNormalEnvelope.mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (binEnt_nonneg (hG x).1 (hG x).2)]
    exact binEnt_le_carryNormalEnvelope (hG x) (hleft x) (hright x)

run_cmd do
  for result in #[``cpe_tendsto_of_cdf_chebyshev, ``integrable_binEnt_of_cdf_chebyshev] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
