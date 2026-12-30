import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BinaryPosteriorInformation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Quadratic bounds on the binary divergence in the sinusoidal gate.
The second derivative suffices in place of a power series argument. -/

open Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private noncomputable def biasD (z : ℝ) : ℝ :=
  ((1+z)*Real.log (1+z)+(1-z)*Real.log (1-z))/2

private noncomputable def biasSlope (z : ℝ) : ℝ :=
  (Real.log (1+z)-Real.log (1-z))/2

private theorem bias_derivatives {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt biasD (biasSlope x) x ∧
      HasDerivAt biasSlope (1/(1-x^2)) x := by
  have hp : 0 < 1+x := by linarith [hx.1]
  have hm : 0 < 1-x := by linarith [hx.2]
  have hd : 0 < 1-x^2 := by nlinarith [mul_pos hp hm]
  have a := (hasDerivAt_id' x).const_add 1
  have b := (hasDerivAt_id' x).const_sub 1
  have c := a.log hp.ne'
  have d := b.log hm.ne'
  constructor
  · unfold biasD biasSlope
    convert ((a.mul c).add (b.mul d)).div_const 2 using 1
    field_simp
    ring
  · unfold biasSlope
    convert (c.sub d).div_const 2 using 1
    field_simp
    ring

private theorem increase_of_slope {x : ℝ} (hx : 0 < x)
    (f g : ℝ → ℝ) (h : ∀ t ∈ Icc 0 x, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Ioo 0 x, 0 ≤ g t) : f 0 ≤ f x := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  have hb := hg t ht
  rw [he, sub_zero] at hb
  by_contra! hneg
  exact (not_lt.mpr hb) (div_neg_of_neg_of_pos (sub_neg.mpr hneg) hx)

private theorem bias_slope_bounds {x ε : ℝ} (hx : 0 < x) (hle : x ≤ ε) (he : ε < 1) :
    x ≤ biasSlope x ∧ biasSlope x ≤ x/(1-ε^2) := by
  have h (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt biasSlope (1/(1-t^2)) t :=
    (bias_derivatives ⟨by linarith [ht.1],ht.2.trans_lt (hle.trans_lt he)⟩).2
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope biasSlope (fun u => 1/(1-u^2)) hx
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  have h0 : biasSlope 0 = 0 := by simp [biasSlope]
  rw [h0,sub_zero,sub_zero,eq_div_iff hx.ne'] at heq
  have he' : 0 < 1-ε^2 := by nlinarith
  have htx : t^2 ≤ ε^2 := pow_le_pow_left₀ ht.1.le (ht.2.le.trans hle) 2
  have ht' : 0 < 1-t^2 := by linarith
  rw [← heq, one_div, inv_mul_eq_div]
  exact ⟨(le_div_iff₀ ht').mpr (by nlinarith [mul_nonneg hx.le (sq_nonneg t)]),
    div_le_div_of_nonneg_left hx.le he' (by linarith)⟩

private theorem bias_nonnegative {x ε : ℝ} (hx : 0 ≤ x) (hle : x ≤ ε) (he : ε < 1) :
    x^2/2 ≤ biasD x ∧ biasD x ≤ x^2/(2*(1-ε^2)) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [biasD]
  have hd (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt biasD (biasSlope t) t :=
    (bias_derivatives ⟨by linarith [ht.1],ht.2.trans_lt (hle.trans_lt he)⟩).1
  have hq (t : ℝ) : HasDerivAt (fun u : ℝ => u^2/2) t t := by
    convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
    norm_num
    <;> ring
  have hlo := increase_of_slope hx (fun t => biasD t - t^2/2)
    (fun t => biasSlope t - t) (fun t ht => (hd t ht).sub (hq t))
    (fun t ht => sub_nonneg.mpr (bias_slope_bounds ht.1 (ht.2.le.trans hle) he).1)
  have hhi := increase_of_slope hx (fun t => t^2/2/(1-ε^2) - biasD t)
    (fun t => t/(1-ε^2) - biasSlope t)
    (fun t ht => ((hq t).div_const _).sub (hd t ht))
    (fun t ht => sub_nonneg.mpr (bias_slope_bounds ht.1 (ht.2.le.trans hle) he).2)
  have h0 : biasD 0 = 0 := by simp [biasD]
  simp only [h0, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] at hlo hhi
  exact ⟨sub_nonneg.mp hlo, (sub_nonneg.mp hhi).trans_eq (by rw [div_div])⟩

/-- The two sharp quadratic estimates in Step 2 of Theorem 6. -/
theorem sine_binary_information_bounds {z ε : ℝ} (hz : |z| ≤ ε) (he : ε < 1) :
    z^2/2 ≤ binaryPosteriorKL ((1+z)/2) (1/2) ∧
      binaryPosteriorKL ((1+z)/2) (1/2) ≤ z^2/(2*(1-ε^2)) := by
  have heq : binaryPosteriorKL ((1+z)/2) (1/2) = biasD z := by
    unfold binaryPosteriorKL biasD
    rw [show (1+z)/2/(1/2) = 1+z by ring,
      show (1-(1+z)/2)/(1-1/2) = 1-z by ring]
    ring
  rw [heq]
  have hd : biasD |z| = biasD z := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    · unfold biasD
      rw [abs_of_nonpos h,sub_neg_eq_add,← sub_eq_add_neg,add_comm]
  simpa only [sq_abs,hd] using bias_nonnegative (abs_nonneg z) hz he

open Lean in
run_cmd do
  let result := ``sine_binary_information_bounds
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
