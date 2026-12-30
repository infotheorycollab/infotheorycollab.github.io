import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateLP

/-! Square-only brackets for the irrational parameters of Table IV. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real Set
variable {p d x y a b c l u : ℝ}

theorem shell_bounds (hp : 0 < p ∧ p < 1/2) (h : 0 < l ∧ l ≤ u ∧ u < 1/2)
    (hl : l^2 ≤ 4*p*(1-p)*(1-l)^2) (hu : 4*p*(1-p)*(1-u)^2 ≤ u^2) :
    l ≤ shellDistance p ∧ shellDistance p ≤ u := by
  let z := 2*sqrt (p*(1-p))
  have hz : 0 < z := (bsc_factor_range hp).1
  have hs : z^2 = 4*p*(1-p) := by
    unfold z
    rw [mul_pow,sq_sqrt (by nlinarith [hp.1,hp.2])]
    ring
  have h₁ : l ≤ z*(1-l) := by
    apply (pow_le_pow_iff_left₀ h.1.le (mul_nonneg hz.le (by linarith [h.2.1,h.2.2]))
      (by decide : (2:ℕ) ≠ 0)).mp
    rwa [mul_pow,hs]
  have h₂ : z*(1-u) ≤ u := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg hz.le (by linarith [h.2.2]))
      (h.1.le.trans h.2.1) (by decide : (2:ℕ) ≠ 0)).mp
    rwa [mul_pow,hs]
  change l ≤ z/(1+z) ∧ z/(1+z) ≤ u
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith

theorem shell_prod_mono (hxy : x ≤ y) (hy : y ≤ 1/2) : x*(1-x) ≤ y*(1-y) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1-y-x by linarith)]

theorem argument_bounds (hd : l ≤ d ∧ d ≤ u) (h : 0 < l ∧ l ≤ u ∧ u < 1/2)
    (ha : 0 < a ∧ a < 1/2 ∧ u*(1-u) ≤ (1/2-a)^2)
    (hb : 0 < b ∧ b < 1/2 ∧ (1/2-b)^2 ≤ l*(1-l)) :
    a ≤ lpArgument d ∧ lpArgument d ≤ b := by
  have h₁ := (shell_prod_mono hd.2 h.2.2.le).trans ha.2.2
  have h₂ := hb.2.2.trans (shell_prod_mono hd.1 (hd.2.trans h.2.2.le))
  have h₃ := Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr ha.2.1.le,h₁⟩
  have h₄ := Real.le_sqrt_of_sq_le h₂
  unfold lpArgument
  constructor <;> linarith only [h₃,h₄]

theorem critical_upper (hp : 0 < p ∧ p < 1/2) (hd : shellDistance p ≤ u)
    (hc : c < 1/2) (hu : u ≤ 2*c*(1-c)) : criticalBias p ≤ c := by
  have h₁ := (critical_parameters hp).2.2.1
  have h₂ := (critical_bias_slope hp).1.2
  by_contra! h
  have h₃ := mul_pos (sub_pos.mpr h) (show 0 < 1-criticalBias p-c by linarith)
  linarith only [h₁,h₃,hd,hu]

theorem h_mono (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1/2) :
    binEntropy x ≤ binEntropy y :=
  binEntropy_strictMonoOn.monotoneOn ⟨hx,by simpa [one_div] using h.trans hy⟩
    ⟨hx.trans h,by simpa [one_div] using hy⟩ h

open Lean Elab Command in
run_cmd do
  for result in #[``shell_bounds,``shell_prod_mono,``argument_bounds,``critical_upper,``h_mono] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
