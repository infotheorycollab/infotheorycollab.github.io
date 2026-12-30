import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Frontier

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

/-- The slope bound gives a global linear certificate against the
unit-rate cut. No approximation of the inverse curve is needed. -/
theorem curve_secant {p u : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hu : u ∈ Icc (0:ℝ) 1) :
    1 - mglFun p u ≤ (1 - 2*p)^2 * (1-u) := by
  rcases hu.2.eq_or_lt with h | h
  · rw [h, curve_one, sub_self, mul_zero]
  have hd : DifferentiableOn ℝ (mglFun p) (Ioo u 1) := by
    intro t ht
    have hv := (curve_deriv hp hp' (u := t) ⟨hu.1.trans_lt ht.1, ht.2⟩).1
    exact (differentiableAt_of_deriv_ne_zero hv.ne').differentiableWithinAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (mglFun p) h
    ((continuous_curve hp.le hp'.le).mono (Icc_subset_Icc_left hu.1)) hd
  have g := (curve_deriv hp hp' (u := t) ⟨hu.1.trans_lt ht.1, ht.2⟩).2
  rw [he, curve_one] at g
  exact (div_le_iff₀ (sub_pos.mpr h)).mp g

def penalty (r : ℝ) :=
  binaryEntropy (min (1/2) (Real.sqrt (Real.log 2 / 2 * (1-r))))

private lemma small_penalty {r : ℝ} (hr : 1 - 1/4096 ≤ r) :
    penalty r ≤ 9/80 := by
  have hlo : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hhi : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  let t := min (1/2) (Real.sqrt (Real.log 2 / 2 * (1-r)))
  have ht : t ≤ 1/80 := by
    refine le_trans (min_le_right _ _) (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
    nlinarith [mul_le_mul_of_nonneg_left (show 1-r ≤ 1/4096 by linarith)
      (show 0 ≤ Real.log 2 by linarith)]
  have ht' : t ∈ Icc (0:ℝ) (1/2) := ⟨le_min (by norm_num) (Real.sqrt_nonneg _), min_le_left _ _⟩
  refine (binaryEntropy_strictMonoOn.monotoneOn ht' ⟨by norm_num, by norm_num⟩ ht).trans ?_
  have ha : -7 * Real.log 2 ≤ Real.log (1/80) := by
    have h := Real.log_le_log (show (0:ℝ) < 80 by norm_num)
      (show (80:ℝ) ≤ 2^7 by norm_num)
    rw [Real.log_pow] at h
    rw [one_div, Real.log_inv]
    push_cast at h
    linarith
  have hb : -(1-(1:ℝ)/80) * Real.log (1-1/80) ≤ 1/80 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (1-1/80)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hl : 0 < Real.log 2 := by linarith
  rw [binaryEntropy, negPLogP, negPLogP, if_neg (by norm_num), if_neg (by norm_num),
    log2, log2]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ hl]
  linarith

/-- Stronger elementary certificate from the upper bound on the
secant slope. The only logarithm estimates used are ln 2 in [1/2,1]
and 80 < 2^7. -/
theorem rational_separation {r : ℝ}
    (hc : ∃ z ∈ binaryHull (1/16), z.1 ≤ 1/2 + penalty r ∧ z.2 ≤ 1-r+penalty r) :
    r < 1 - 1/4096 := by
  by_contra! hr
  have ht := small_penalty hr
  have hp : (0:ℝ) < 1/16 := by norm_num
  have hp' : (1:ℝ)/16 < 1/2 := by norm_num
  obtain ⟨hx,hy⟩ := (hull_criterion hp hp' _ _).mp hc
  rw [min_eq_right (by linarith)] at hy
  obtain ⟨hu,he⟩ := inverse_curve hp hp' (x := 1/2 + penalty r) ⟨hx, by linarith⟩
  have h := curve_secant hp hp' hu
  rw [he] at h
  unfold overhead at hy
  linarith

open Lean in
run_cmd do
  for n in #[``curve_secant, ``rational_separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
