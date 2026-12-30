import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryDriftMoment
import Mathlib.Algebra.Order.Floor.Semifield

/-! Exponential stationary tail bounds from the small-load service drift. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- A nonnegative real Lyapunov drift bound yields the exact stationary
moment bound. The ceiling is used to establish integrability, after which
stationarity gives the original constant. -/
theorem stationary_real_moment_of_drift {S U : Type*}
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [DiscreteMeasurableSpace (S × U)]
    (π : Measure S) (ν : Measure U) [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (step : S × U → S) (V : S → ℝ) (hV : ∀ q, 0 ≤ V q)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hstat : (π.prod ν).map step = π)
    (hint : ∀ q, Integrable (fun u => V (step (q, u))) ν)
    (hdrift : ∀ q, (∫ u, V (step (q, u)) ∂ν) - V q ≤ C - δ * V q) :
    Integrable V π ∧ (∫ q, V q ∂π) ≤ C / δ := by
  let D := fun q => ⌈V q⌉₊
  have hceil_le (q : S) : (D q : ℝ) ≤ V q + 1 := (Nat.ceil_lt_add_one (hV q)).le
  have hceil_ge (q : S) : V q ≤ (D q : ℝ) := Nat.le_ceil _
  have hDin (q : S) : Integrable (fun u => (D (step (q, u)) : ℝ)) ν := by
    refine ((hint q).add (integrable_const (1 : ℝ))).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    simpa [Real.norm_eq_abs] using hceil_le (step (q, u))
  have hdriftD (q : S) : (∫ u, (D (step (q, u)) : ℝ) ∂ν) - (D q : ℝ) ≤
      (C + 1 + δ) - δ * (D q : ℝ) := by
    have h := integral_mono (hDin q) ((hint q).add (integrable_const (1 : ℝ)))
      (fun u => hceil_le (step (q, u)))
    change (∫ u, (D (step (q, u)) : ℝ) ∂ν) ≤ ∫ u, V (step (q, u)) + 1 ∂ν at h
    rw [integral_add (hint q) (integrable_const _), integral_const, probReal_univ, one_smul] at h
    have hδceil := mul_le_mul_of_nonneg_left (hceil_le q) hδ.le
    linarith only [h, hdrift q, hδceil, hceil_ge q]
  have hD := stationary_integrable_of_drift π ν step D D (fun _ => le_rfl)
    (by positivity : 0 ≤ C + 1 + δ) hδ hstat hDin hdriftD
  have hI : Integrable V π := by
    refine hD.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    simpa [Real.norm_eq_abs, abs_of_nonneg (hV q)] using hceil_ge q
  refine ⟨hI, ?_⟩
  let Dstep := fun z : S × U => V (step z)
  have hm : Measurable step := .of_discrete
  have hi : Integrable Dstep (π.prod ν) :=
    (show MeasurePreserving step (π.prod ν) π from ⟨hm, hstat⟩).integrable_comp_of_integrable hI
  have hmean : (∫ z, Dstep z ∂π.prod ν) = ∫ q, V q ∂π := by
    rw [← integral_map hm.aemeasurable Measurable.of_discrete.aestronglyMeasurable, hstat]
  have hh := integral_mono (hi.integral_prod_left.sub hI)
    ((integrable_const C).sub (hI.const_mul δ)) hdrift
  change (∫ x, (∫ y, Dstep (x, y) ∂ν) - V x ∂π) ≤ ∫ x, C - δ * V x ∂π at hh
  rw [integral_sub hi.integral_prod_left hI, ← integral_prod Dstep hi, hmean, sub_self,
    integral_sub (integrable_const _) (hI.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul] at hh
  exact (le_div_iff₀ hδ).mpr (by linarith)

/-- A stationary geometric Lyapunov moment gives the corresponding tail
bound without any initial integrability assumption. -/
theorem stationary_geometric_tail_of_drift {S U : Type*}
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [DiscreteMeasurableSpace (S × U)]
    (π : Measure S) (ν : Measure U) [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (step : S × U → S) (count : S → ℕ) {z C δ : ℝ}
    (hz : 1 ≤ z) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hstat : (π.prod ν).map step = π)
    (hint : ∀ q, Integrable (fun u => z ^ (count (step (q, u)))) ν)
    (hdrift : ∀ q, (∫ u, z ^ (count (step (q, u))) ∂ν) - z ^ (count q) ≤
      C - δ * z ^ (count q)) (k : ℕ) :
    π.real {q | k ≤ count q} ≤ C / δ / z ^ k := by
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  let V := fun q => z ^ (count q)
  obtain ⟨hV, hM⟩ := stationary_real_moment_of_drift π ν step V
    (fun _ => pow_nonneg hz₀.le _) hC hδ hstat hint hdrift
  let E : Set S := {q | k ≤ count q}
  have hE : MeasurableSet E := .of_discrete
  have htest (q : S) : E.indicator (1 : S → ℝ) q ≤ V q / z ^ k := by
    by_cases hq : k ≤ count q
    · have hpow : z ^ k ≤ V q := pow_le_pow_right₀ hz hq
      simpa [E, Set.indicator, hq] using (one_le_div (pow_pos hz₀ _)).mpr hpow
    · simp [E, Set.indicator, hq, V, div_nonneg, pow_nonneg hz₀.le]
  rw [← integral_indicator_one hE]
  calc
    _ ≤ ∫ q, V q / z ^ k ∂π :=
      integral_mono ((integrable_const _).indicator hE) (hV.div_const _) htest
    _ = (∫ q, V q ∂π) / z ^ k := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right hM (pow_nonneg hz₀.le k)

/-- Independent Bernoulli arrival PGFs and a service probability lower
bound give the contraction constants used at small load. -/
theorem aloha_small_load_mgf_contraction {s x y z : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 4 ≤ z)
    (hload : (x + y) * z ≤ s / 4) :
    (1 + x * (z - 1)) * (1 + y * (z - 1)) ≤ 1 + 5 * s / 8 ∧
      ((1 + x * (z - 1)) * (1 + y * (z - 1))) * (1 - s + s / z) ≤ 1 - s / 4 := by
  let a := x * (z - 1)
  let b := y * (z - 1)
  have ha : 0 ≤ a := mul_nonneg hx (by linarith)
  have hb : 0 ≤ b := mul_nonneg hy (by linarith)
  have hab : a + b ≤ s / 4 := by
    dsimp only [a, b]
    linarith only [hload, hx, hy]
  have hm := mul_le_mul (show a ≤ s / 4 by linarith) (show b ≤ s / 4 by linarith)
    hb (by positivity : 0 ≤ s / 4)
  have hsq : s * s ≤ s := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
  have hφ : (1 + a) * (1 + b) ≤ 1 + s / 2 := by nlinarith only [hab, hm, hsq, hs]
  have hz₀ : 0 < z := by linarith
  have hq : s / z ≤ s / 4 := by
    apply (div_le_iff₀ hz₀).mpr
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hz)]
  have hfac : 1 - s + s / z ≤ 1 - 3 * s / 4 := by linarith only [hq]
  have hfac₀ : 0 ≤ 1 - s + s / z := add_nonneg (sub_nonneg.mpr hs₁) (div_nonneg hs.le hz₀.le)
  refine ⟨?_, ?_⟩
  · change (1 + a) * (1 + b) ≤ _
    linarith only [hφ, hs]
  · change (1 + a) * (1 + b) * (1 - s + s / z) ≤ _
    calc
      _ ≤ (1 + s / 2) * (1 - 3 * s / 4) := mul_le_mul hφ hfac hfac₀ (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg s]

open Lean Elab Command in
run_cmd do
  for n in [``stationary_real_moment_of_drift, ``stationary_geometric_tail_of_drift,
      ``aloha_small_load_mgf_contraction] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
