import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonBinomial
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellIntersection

/-! A common sphere count factors into two binomial probabilities under an
arbitrary Bernoulli weight.  At the chosen witness distance both are modes. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset Real Spectrum
variable {n w d r : ℕ} {u : ℝ}

def shellWeight (n w : ℕ) (u : ℝ) := u^w*(1-u)^(n-w)
def affinity (u : ℝ) := 2*Real.sqrt (u*(1-u))

theorem split_weight (hu : 0 < u ∧ u < 1) (hn : 2*w ≤ n) (hr : r ≤ w) :
    (commonCount n w (2*r):ℝ) * shellWeight n w u =
      affinity u^(2*r) * trial (2*r) r (1/2) * trial (n-2*r) (w-r) u := by
  have h₀ : 0 ≤ u*(1-u) := mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)
  have h₁ : affinity u^2 = 4*(u*(1-u)) := by
    rw [affinity,mul_pow,Real.sq_sqrt h₀]
    ring
  rw [commonCount,ite_eq_left (by omega : 2*r%2=0 ∧ 2*r/2 ≤ w),show 2*r/2=r by omega,
    Nat.cast_mul,shellWeight,pow_mul,h₁,trial,trial,show 2*r-r=r by omega,
    show n-2*r-(w-r)=n-w-r by omega,show (1:ℝ)-1/2=1/2 by norm_num]
  have hs : (4:ℝ)^r*(1/2)^r*(1/2)^r = 1 := by
    rw [← mul_pow,← mul_pow,show (4:ℝ)*(1/2)*(1/2)=1 by norm_num,one_pow]
  have h₂ : u^w = u^(w-r)*u^r := by rw [← pow_add,Nat.sub_add_cancel hr]
  have h₃ : (1-u)^(n-w) = (1-u)^(n-w-r)*(1-u)^r := by
    rw [← pow_add,Nat.sub_add_cancel (show r≤n-w by omega)]
  rw [h₂,h₃,mul_pow,mul_pow]
  linear_combination - ((2*r).choose r:ℝ) * ((n-2*r).choose (w-r):ℝ) *
    u^r * (1-u)^r * u^(w-r) * (1-u)^(n-w-r) * hs

theorem upper_weight (hu : 0 < u ∧ u < 1) (hn : 2*w ≤ n) (d : ℕ) :
    (commonCount n w d:ℝ) * shellWeight n w u ≤ affinity u^d := by
  have ha : 0 ≤ affinity u := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  by_cases h : d % 2 = 0 ∧ d/2 ≤ w
  · obtain ⟨r,hr,hd⟩ : ∃ r ≤ w, d = 2*r := ⟨d/2,h.2,by omega⟩
    rw [hd,split_weight hu hn hr,mul_assoc]
    apply mul_le_of_le_one_right (pow_nonneg ha _)
    exact mul_le_one₀ (trial_bound (by norm_num) (by omega)) (trial_nonneg hu _ _)
      (trial_bound hu (by omega))
  rw [commonCount,ite_eq_right h,Nat.cast_zero,zero_mul]
  exact pow_nonneg ha _

theorem lower_weight (hu : 0 < u ∧ u < 1) (hn : 2*w ≤ n) (hr : r ≤ w)
    (hm : ((n-2*r : ℕ):ℝ)*u = ((w-r : ℕ):ℝ)) :
    affinity u^(2*r) ≤ ((n:ℝ)+1)^2 * ((commonCount n w (2*r):ℝ) * shellWeight n w u) := by
  have h (j k : ℕ) (p : ℝ) (hp : 0 < p ∧ p < 1) (hk : k ≤ j) (hj : j ≤ n)
      (hjp : j*p = (k:ℝ)) : 1 ≤ ((n:ℝ)+1)*trial j k p :=
    (trial_lower hp hk hjp).trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (by exact_mod_cast hj : (j:ℝ) ≤ n) _) (trial_nonneg hp j k))
  have ha := h (2*r) r (1/2) (by norm_num) (by omega) (by omega) (by push_cast; ring)
  have hb := h (n-2*r) (w-r) u hu (by omega) (by omega) hm
  have hc := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ha hb)
    (pow_nonneg (show 0 ≤ affinity u by unfold affinity; positivity) (2*r))
  rw [split_weight hu hn hr]
  linarith only [hc]

end
open Lean Elab Command in
run_cmd do
  for result in #[``split_weight,``upper_weight,``lower_weight] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
