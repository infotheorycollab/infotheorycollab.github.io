import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonEntropy
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonWeights
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonTilt

/-! Simultaneous upper and lower estimates with the same auxiliary tilt. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Spectrum
variable {n w r t : ℕ} {u z e : ℝ}

def mainTerm (n : ℕ) (z D : ℝ) :=
  (1+z)^n * exp (log z-2-(n:ℝ)*D)/((n:ℝ)+1)^3

theorem affinity_range (hu : 0 < u ∧ u < 1) : 0 < affinity u ∧ affinity u ≤ 1 := by
  have he := Real.sqrt_pos_of_pos (mul_pos hu.1 (sub_pos.mpr hu.2))
  refine ⟨mul_pos (by norm_num) he,?_⟩
  have hh := Real.sq_sqrt (mul_pos hu.1 (sub_pos.mpr hu.2)).le
  unfold affinity
  nlinarith [sq_nonneg (u-1/2)]

theorem weight_hi (hn : 0 < n) (hw : 2*w ≤ n) (hu : 0 < u ∧ u < 1)
    (hz : 0 < z) (ht : log (affinity u/z) ≤ t*scale n) :
    ∀ d ≤ n, shellWeight n w u*(commonCount n w d:ℝ)*(1-scale n*d/2)^(t+t) ≤ z^d := by
  intro d hd
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : scale n*d/2 ≤ 1/2 := by
    unfold scale
    field_simp
    nlinarith [show (d:ℝ) ≤ n by exact_mod_cast hd]
  rw [mul_comm (shellWeight n w u)]
  exact (mul_le_mul_of_nonneg_right (upper_weight hu hw d)
    (pow_nonneg (show 0 ≤ 1-scale n*d/2 by linarith) _)).trans
    (tilt_upper hz (affinity_range hu).1 hx ht)

theorem weight_lo (hn : 0 < n) (hw : 2*w ≤ n) (hr : r ≤ w) (hu : 0 < u ∧ u < 1)
    (hm : ((n-2*r:ℕ):ℝ)*u = ((w-r:ℕ):ℝ)) (hz : 0 < z)
    (ht : t*scale n ≤ log (affinity u/z)+scale n) :
    exp (log z-2)*z^(2*r) ≤ ((n:ℝ)+1)^2 *
      (shellWeight n w u*(commonCount n w (2*r):ℝ)*(1-scale n*r)^(t+t)) := by
  obtain ⟨hx,hq⟩ := scale_small hn (show 2*r ≤ n by omega)
  have ha := scale_pos hn
  have h := tilt_lower hz (affinity_range hu) ⟨ha.1.le,ha.2⟩ hx hq ht
  rw [mul_comm (shellWeight n w u),← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (lower_weight hu hw hr hm)
    (pow_nonneg (show 0 ≤ 1-scale n*r by linarith) _))

theorem main_lower (hn : 0 < n) (hw : 2*w ≤ n) (hr : r ≤ w) (hu : 0 < u ∧ u < 1)
    (hm : ((n-2*r:ℕ):ℝ)*u = ((w-r:ℕ):ℝ)) (hz : 0 < z)
    (ht : t*scale n ≤ log (affinity u/z)+scale n)
    (he : 0 < e ∧ e < 1) (hE : n*e = ((2*r:ℕ):ℝ)) :
    mainTerm n z (bernCost e (z/(1+z))) ≤ n.choose (2*r)*
      (shellWeight n w u*(commonCount n w (2*r):ℝ)*(1-scale n*r)^(t+t)) := by
  have h₁ := mul_le_mul_of_nonneg_left (tilted_choose he (show 2*r ≤ n by omega) hE hz)
    (exp_pos (log z-2)).le
  have h₂ := mul_le_mul_of_nonneg_left (weight_lo hn hw hr hu hm hz ht)
    (show 0 ≤ ((n:ℝ)+1)*n.choose (2*r) by positivity)
  rw [mainTerm,div_le_iff₀ (by positivity),sub_eq_add_neg (log z-2),exp_add,← neg_mul]
  linarith only [h₁,h₂]

end
open Lean Elab Command in
run_cmd do
  for result in #[``affinity_range,``weight_hi,``weight_lo,``main_lower] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
