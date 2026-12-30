import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Oscillator

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv Real Set
variable {n : ℕ}

theorem phase_bound {a x : Fin n → ℝ} (hn : 1 < n) (ha : ∑ i, a i = 0)
    (hx : ∀ i, x i^2 = x i) {k : ℝ} (hk : ∑ i, x i = k) (hk₀ : 0 ≤ k) (hk₁ : k ≤ n)
    {b : ℝ} (hb : 0 ≤ b) (hb' : ∀ i, |a i| ≤ b)
    {C D : ℝ → ℝ} (hC : ∀ z, HasDerivAt C (D z) z) (hD : ∀ z, HasDerivAt D (-C z) z)
    (hL : ∀ s t, |C s-C t| ≤ |s-t|) (hB : ∀ s, |C s| ≤ 1) :
    |mean (fun σ => C (score a (x ∘ σ))) - exp (-variance k a / 2) * C 0| ≤
      error n b (variance k a) := by
  let S := fun σ : Shuffle n => score a (x ∘ σ)
  let v := variance k a
  have hv : 0 ≤ v := variance_pos hn hk₀ hk₁ a
  have hderiv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |exp (v*(t^2-1)/2)*(mean (fun σ => S σ * D (t*S σ)) +
        v*t*mean (fun σ => C (t*S σ)))| ≤ error n b v := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (show v*(t^2-1)/2 ≤ 0 by
        have : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr this)) (by norm_num))))
    have hg (s : ℝ) : |-t*C (t*s)| ≤ 1 := by
      rw [abs_mul,abs_neg,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hB _)
    have H := stein_estimate hn ha hx hk hk₀ hk₁ hb hb' (f := fun s => D (t*s))
      (g := fun s => -t*C (t*s)) (fun s z _ => phase_taylor hD hL ht s z) hg
    rw [mean_mul] at H
    simpa only [S,v,neg_mul,mul_neg,sub_neg_eq_add,mul_assoc] using H
  have h := unit_mvt (interp_deriv C D hC S v) hderiv
  simpa [S,v,mean_const] using h

theorem characteristic_bound {a x : Fin n → ℝ} (hn : 1 < n) (ha : ∑ i, a i = 0)
    (hx : ∀ i, x i^2 = x i) {k : ℝ} (hk : ∑ i, x i = k) (hk₀ : 0 ≤ k) (hk₁ : k ≤ n)
    {b : ℝ} (hb : 0 ≤ b) (hb' : ∀ i, |a i| ≤ b) :
    |mean (fun σ => cos (score a (x ∘ σ))) - exp (-variance k a / 2)| ≤
      error n b (variance k a) ∧
    |mean (fun σ => sin (score a (x ∘ σ)))| ≤ error n b (variance k a) := by
  constructor
  · simpa using phase_bound hn ha hx hk hk₀ hk₁ hb hb'
      hasDerivAt_cos (fun z => (hasDerivAt_sin z).neg) abs_cos_sub_cos_le abs_cos_le_one
  · simpa using phase_bound hn ha hx hk hk₀ hk₁ hb hb'
      hasDerivAt_sin hasDerivAt_cos abs_sin_sub_sin_le abs_sin_le_one

run_cmd do
  for result in #[``phase_bound, ``characteristic_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
