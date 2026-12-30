import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Reparametrizing an even analytic function by the squared radius. -/

namespace InfoTheory.External.AnalyticEstimates

open Filter FormalMultilinearSeries
open scoped ENNReal NNReal Topology

private theorem scalarSeries_eq_ofScalars (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    p = ofScalars ℝ p.coeff := by
  funext k
  apply (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.injective
  change p.coeff k = ofScalars ℝ p.coeff k (fun _ => (1 : ℝ))
  simp

private theorem even_scalarSeries_odd_coeff_zero {f : ℝ → ℝ} (he : Function.Even f)
    {c : ℕ → ℝ} (hf : HasFPowerSeriesAt f (ofScalars ℝ c) 0) (k : ℕ) : c (2 * k + 1) = 0 := by
  let u := -ContinuousLinearMap.id ℝ ℝ
  have huu : HasFPowerSeriesAt f (ofScalars ℝ c) (u 0) := by simpa only [map_zero] using hf
  have hneg := huu.compContinuousLinearMap (u := u)
  have heq : f ∘ u = f := by
    funext t
    change f (-t) = f t
    exact he t
  have hformula : (ofScalars ℝ c).compContinuousLinearMap u =
      ofScalars ℝ (fun j => (-1 : ℝ) ^ j * c j) := ofScalars_comp_neg_id (c := c) ℝ
  rw [heq, hformula] at hneg
  have hseries := hf.eq_formalMultilinearSeries hneg
  have h := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff (2 * k + 1)) hseries
  simp only [coeff_ofScalars, pow_add, pow_mul, show (-1 : ℝ) ^ (2 : ℕ) = 1 by norm_num,
    one_pow, pow_one, one_mul, neg_one_mul] at h
  linarith only [h]

/-- An analytic even function of a radius is locally an analytic function of the squared radius. -/
theorem analyticAt_even_exists_eventually_eq_sq {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (he : Function.Even f) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, f t = g (t ^ 2) := by
  obtain ⟨p, hp⟩ := hf
  let c := p.coeff
  let a := ofScalars ℝ c
  have ha : HasFPowerSeriesAt f a 0 := by
    rw [show a = p from (scalarSeries_eq_ofScalars p).symm]
    exact hp
  let b := ofScalars ℝ (fun j => c (2 * j))
  obtain ⟨r, hr, hrad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha.radius_pos
  have hs := (a.summable_norm_mul_pow hrad).comp_injective
    (show Function.Injective (fun j : ℕ => 2 * j) from fun i j h => by
      change 2 * i = 2 * j at h
      omega)
  have hs' : Summable (fun j => ‖b j‖ * ((r ^ 2 : ℝ≥0) : ℝ) ^ j) := by
    have heq : (fun j => ‖b j‖ * ((r ^ 2 : ℝ≥0) : ℝ) ^ j) =
        (fun j => ‖a j‖ * (r : ℝ) ^ j) ∘ (fun j => 2 * j) := by
      funext j
      simp only [a, b, Function.comp_apply, ofScalars, norm_smul,
        ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one, NNReal.coe_pow]
      rw [← pow_mul]
    rw [heq]
    exact hs
  have hrpos : 0 < ((r ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    exact ENNReal.coe_pos.mpr (pow_pos (ENNReal.coe_pos.mp hr) 2)
  have hb := (b.hasFPowerSeriesOnBall (hrpos.trans_le (b.le_radius_of_summable hs'))).hasFPowerSeriesAt
  refine ⟨b.sum, hb.analyticAt, ?_⟩
  have hsumA : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun j => c j * t ^ j) (f t) := by
    filter_upwards [ha.eventually_hasSum] with t ht
    simpa only [a, zero_add, ofScalars_apply_eq, smul_eq_mul] using ht
  have hsumB : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun j => c (2 * j) * t ^ j) (b.sum t) := by
    filter_upwards [hb.eventually_hasSum] with t ht
    simpa only [b, zero_add, ofScalars_apply_eq, smul_eq_mul] using ht
  have hSq : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using hi.pow 2
  filter_upwards [hsumA, hSq.eventually hsumB] with t hsA hsB
  have hEven : HasSum (fun j => c (2 * j) * t ^ (2 * j)) (b.sum (t ^ 2)) := by
    simpa only [pow_mul] using hsB
  have hOdd : HasSum (fun j => c (2 * j + 1) * t ^ (2 * j + 1)) 0 := by
    have hzero : (fun j => c (2 * j + 1) * t ^ (2 * j + 1)) = 0 :=
      funext fun j => by rw [even_scalarSeries_odd_coeff_zero he ha j, zero_mul, Pi.zero_apply]
    rw [hzero]
    exact hasSum_zero
  have hsplit : HasSum (fun j : ℕ => c j * t ^ j) (b.sum (t ^ 2) + 0) :=
    HasSum.even_add_odd hEven hOdd
  rw [add_zero] at hsplit
  exact hsA.unique hsplit

/-- An analytic odd function is locally its argument times an analytic function of its square. -/
theorem analyticAt_odd_exists_eventually_eq_mul_sq {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (he : Function.Odd f) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, f t = t * g (t ^ 2) := by
  have h0 : f 0 = 0 := by
    have h := he (0 : ℝ)
    rw [neg_zero] at h
    linarith only [h]
  have hslope (t : ℝ) (ht : t ≠ 0) : dslope f 0 t = t⁻¹ * f t := by
    rw [dslope_of_ne f ht]
    simp [slope, h0]
  have hEven : Function.Even (dslope f 0) := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [neg_zero]
    · rw [hslope (-t) (neg_ne_zero.mpr ht), hslope t ht, he t, inv_neg, neg_mul_neg]
  obtain ⟨g, hg, heq⟩ := analyticAt_even_exists_eventually_eq_sq (hf.dslope 0) hEven
  refine ⟨g, hg, ?_⟩
  filter_upwards [heq] with t ht
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [h0]
  · rw [← ht, hslope t ht0, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]

/-- The change in an analytic even function is its squared argument times an analytic factor. -/
theorem analyticAt_even_exists_eventually_eq_add_sq_mul {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (he : Function.Even f) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, f t = f 0 + t ^ 2 * g (t ^ 2) := by
  obtain ⟨p, hp, heq⟩ := analyticAt_even_exists_eventually_eq_sq hf he
  have h0 : p 0 = f 0 := by simpa using (mem_of_mem_nhds heq).symm
  refine ⟨dslope p 0, hp.dslope 0, ?_⟩
  filter_upwards [heq] with t ht
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have htSq := pow_ne_zero 2 ht0
    rw [ht, ← h0, dslope_of_ne p htSq]
    simp only [slope, sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ htSq, one_mul]
    change p (t ^ 2) = p 0 + (p (t ^ 2) - p 0)
    ring

end InfoTheory.External.AnalyticEstimates

open InfoTheory.External.AnalyticEstimates in
run_cmd do
  for result in [``analyticAt_even_exists_eventually_eq_sq, ``analyticAt_odd_exists_eventually_eq_mul_sq,
      ``analyticAt_even_exists_eventually_eq_add_sq_mul] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
