import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Exchange

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv
variable {n : ℕ}

theorem mean_mono {f g : Shuffle n → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem mean_nonneg {f : Shuffle n → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ mean f :=
  (mean_const 0).symm.le.trans (mean_mono h)

theorem mean_abs_sq (f : Shuffle n → ℝ) :
    mean (fun σ => |f σ|)^2 ≤ mean (fun σ => (f σ)^2) := by
  let a := mean (fun σ => |f σ|)
  have h : 0 ≤ mean (fun σ => (f σ)^2 + (-2*a)*|f σ| + a^2) := by
    apply mean_nonneg
    intro σ
    nlinarith [sq_nonneg (|f σ|-a), sq_abs (f σ)]
  rw [mean_add, mean_add, mean_const, mean_mul] at h
  unfold a at h
  nlinarith

theorem mask_variance {a x : Fin n → ℝ} (hn : 1 < n) (ha : ∑ i, a i = 0)
    (hx : ∀ i, x i^2 = x i) {k : ℝ} (hk : ∑ i, x i = k) :
    mean (fun σ => score a (x ∘ σ)^2) = k*(n-k)/(n*(n-1:ℝ))*energy a := by
  have h0 : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hs := stein ha x (fun s => s)
  simp only [add_sub_cancel_left, ← sq] at hs
  have hσ (σ : Shuffle n) : ∑ i, x (σ i) = k := (Equiv.sum_comp σ x).trans hk
  have hsp (σ : Shuffle n) := spread (x := x ∘ σ) ha (fun i => hx (σ i)) (hσ σ)
  simp_rw [hsp] at hs
  rw [mean_add, mean_add, mean_const, mean_mul, mean_mul, mean_score _ _ hk] at hs
  unfold energy at hs ⊢
  have hs' : (n:ℝ)-1 ≠ 0 := by linarith
  field_simp at hs ⊢
  linarith

theorem variance_le {a x : Fin n → ℝ} (hn : 1 < n)
    (hx : ∀ i, x i^2 = x i) {k : ℝ} (hk : ∑ i, x i = k) (hk₀ : 0 ≤ k) (hk₁ : k ≤ n) :
    mean (fun σ => |score a (x ∘ σ) - (∑ i, a i)*(k/n)|)^2 ≤
      k*(n-k)/(n*(n-1:ℝ))*energy a := by
  have h0 : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  let b := (∑ i, a i)/(n:ℝ)
  let c := fun i => a i - b
  have hb : n*b = ∑ i, a i := by unfold b; field_simp
  have hc : ∑ i, c i = 0 := by
    simp [c,Finset.sum_sub_distrib,nsmul_eq_mul,hb]
  have he (σ : Shuffle n) : score a (x ∘ σ) - (∑ i, a i)*(k/n) = score c (x ∘ σ) := by
    simp only [score,c,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,Function.comp_apply,
      Equiv.sum_comp,hk]
    unfold b
    ring
  simp_rw [he]
  apply le_trans (mean_abs_sq _)
  rw [mask_variance hn hc hx hk]
  have hk' : 0 ≤ k*(n-k)/(n*(n-1:ℝ)) := by
    exact div_nonneg (mul_nonneg hk₀ (sub_nonneg.mpr hk₁)) (by positivity)
  apply mul_le_mul_of_nonneg_left _ hk'
  simp only [energy,c,sub_sq,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith [congrArg (· * b) hb,mul_nonneg hp.le (sq_nonneg b)]

run_cmd do
  for result in #[``mean_mono, ``mean_nonneg, ``mean_abs_sq, ``mask_variance, ``variance_le] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
