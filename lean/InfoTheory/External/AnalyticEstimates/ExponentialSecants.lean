import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Supporting slopes of a deficit with exponentially decaying fixed-shift ratios. -/

namespace InfoTheory.External.AnalyticEstimates

open Filter Real Set
open scoped Topology

private theorem shifted_deficit_normalization {deficit scale : ℝ → ℝ} {A k : ℝ}
    (hpos : ∀ᶠ x in atTop, 0 < scale x)
    (hdeficit : Tendsto (fun x => deficit x / scale x) atTop (𝓝 A))
    (hscale : ∀ h, Tendsto (fun x => scale (x + h) / scale x) atTop (𝓝 (exp (-k * h))))
    (h : ℝ) : Tendsto (fun x => deficit (x + h) / scale x) atTop (𝓝 (A * exp (-k * h))) := by
  have hx : Tendsto (fun x : ℝ => x + h) atTop atTop :=
    tendsto_atTop_add_const_right atTop h tendsto_id
  refine ((hdeficit.comp hx).mul (hscale h)).congr' ?_
  filter_upwards [hx.eventually hpos] with x hs
  change deficit (x + h) / scale (x + h) * (scale (x + h) / scale x) =
    deficit (x + h) / scale x
  rw [div_mul_div_comm, mul_comm (deficit (x + h)), mul_div_mul_left _ _ hs.ne']

private theorem exponential_secant_limit (A k : ℝ) :
    Tendsto (fun h : ℝ => (A * exp (k * h) - A) / h) (𝓝[>] 0) (𝓝 (A * k)) := by
  have h : HasDerivAt (fun x : ℝ => exp (k * x)) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).exp
  refine (h.tendsto_slope_zero_right.const_mul A).congr' ?_
  exact Eventually.of_forall fun x => by
    simp only [zero_add, mul_zero, exp_zero, smul_eq_mul, div_eq_mul_inv]
    ring

/-- Exponential fixed-shift ratios determine any supporting slope asymptotically, without
assuming that the deficit is differentiable. The slope supports the negative of the deficit. -/
theorem tendsto_supporting_slope_of_exponential_shifts {deficit scale slope : ℝ → ℝ}
    {A k : ℝ} (hpos : ∀ᶠ x in atTop, 0 < scale x)
    (hdeficit : Tendsto (fun x => deficit x / scale x) atTop (𝓝 A))
    (hscale : ∀ h, Tendsto (fun x => scale (x + h) / scale x) atTop (𝓝 (exp (-k * h))))
    (hsupport : ∀ᶠ x in atTop, ∀ z, 0 ≤ z → deficit x - deficit z ≤ slope x * (z - x)) :
    Tendsto (fun x => slope x / scale x) atTop (𝓝 (A * k)) := by
  let L := fun h : ℝ => (A - A * exp (-k * h)) / h
  let U := fun h : ℝ => (A * exp (k * h) - A) / h
  have hL : Tendsto L (𝓝[>] 0) (𝓝 (A * k)) := by
    simpa only [L, neg_mul_neg, neg_sub, ← neg_div, mul_neg, neg_neg] using
      (exponential_secant_limit A (-k)).neg
  have hU : Tendsto U (𝓝[>] 0) (𝓝 (A * k)) := exponential_secant_limit A k
  have hlow (h : ℝ) : Tendsto
      (fun x => (deficit x / scale x - deficit (x + h) / scale x) / h) atTop (𝓝 (L h)) :=
    (hdeficit.sub (shifted_deficit_normalization hpos hdeficit hscale h)).div_const h
  have hupp (h : ℝ) : Tendsto
      (fun x => (deficit (x - h) / scale x - deficit x / scale x) / h) atTop (𝓝 (U h)) := by
    simpa only [U, sub_eq_add_neg, mul_neg, neg_neg, neg_mul] using
      ((shifted_deficit_normalization hpos hdeficit hscale (-h)).sub hdeficit).div_const h
  have hpositive : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨h, hh, hha⟩ := (hpositive.and ((tendsto_order.mp hL).1 a ha)).exists
    filter_upwards [hpos, hsupport, eventually_ge_atTop 0,
      (tendsto_order.mp (hlow h)).1 a hha] with x hx hs hx₀ hax
    apply hax.trans_le
    rw [← sub_div]
    apply (div_le_iff₀ hh).mpr
    rw [mul_comm _ h, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx.le
    have hs' := hs (x + h) (add_nonneg hx₀ hh.le)
    rw [show x + h - x = h by ring] at hs'
    simpa only [mul_comm h] using hs'
  · intro a ha
    obtain ⟨h, hh, hha⟩ := (hpositive.and ((tendsto_order.mp hU).2 a ha)).exists
    filter_upwards [hpos, hsupport, eventually_ge_atTop h,
      (tendsto_order.mp (hupp h)).2 a hha] with x hx hs hxh hxa
    apply lt_of_le_of_lt _ hxa
    rw [← sub_div]
    apply (le_div_iff₀ hh).mpr
    rw [mul_comm _ h, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx.le
    have hhx := hs (x - h) (sub_nonneg.mpr hxh)
    rw [show x - h - x = -h by ring, mul_neg] at hhx
    linarith only [hhx]

end InfoTheory.External.AnalyticEstimates

open InfoTheory.External.AnalyticEstimates in
run_cmd do
  let result := ``tendsto_supporting_slope_of_exponential_shifts
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
