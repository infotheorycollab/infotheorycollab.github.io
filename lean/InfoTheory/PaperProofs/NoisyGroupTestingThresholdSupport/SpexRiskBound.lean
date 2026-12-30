import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexRateTail

/-! A separable majorant for the four tail terms. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig

variable {θ p x β : ℝ} (K : ChainConfig θ p x β)

noncomputable def envelope (A : ℝ) (D n : ℕ) :=
  2/(n+1:ℝ) + 3*A*(Real.exp (-(D:ℝ)*K.first True) +
      2*((n:ℝ)^(1-θ)*Real.exp (-(D:ℝ)*K.first False))) +
    ((n:ℝ)^θ*Real.exp (-(D:ℝ)*K.last True) + (n:ℝ)*Real.exp (-(D:ℝ)*K.last False))

theorem risk_le {A : ℝ} {D n k b : ℕ}
    (hk : (k:ℝ) ≤ (n:ℝ)^θ) (hs : (n:ℝ) ≤ 2*(k:ℝ)*(n:ℝ)^(1-θ))
    (hb : (k:ℝ) ≤ A*(b+1:ℝ)) : K.risk D n k b ≤ K.envelope A D n := by
  have hn : ((n-k:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  unfold risk envelope
  refine add_le_add (add_le_add le_rfl ?_) (add_le_add
    (mul_le_mul_of_nonneg_right hk (Real.exp_nonneg _))
    (mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)))
  let u := Real.exp (-(D:ℝ)*K.first True)
  let v := Real.exp (-(D:ℝ)*K.first False)
  have hu := mul_le_mul_of_nonneg_right hb (show 0 ≤ u from Real.exp_nonneg _)
  have hw := mul_le_mul_of_nonneg_right hb (show 0 ≤ (n:ℝ)^(1-θ)*v by unfold v; positivity)
  have hv := mul_le_mul_of_nonneg_right (hn.trans hs) (show 0 ≤ v from Real.exp_nonneg _)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold u at hu
  unfold v at hw hv
  linarith only [hu,hw,hv]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig in
run_cmd do
  let axs ← collectAxioms ``risk_le
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
