import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Stein

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv Real
variable {n : ℕ}

noncomputable def error (n : ℕ) (b v : ℝ) := 2*b*v + b*√v/2 + 2*v/n

theorem stein_estimate {a x : Fin n → ℝ} (hn : 1 < n) (ha : ∑ i, a i = 0)
    (hx : ∀ i, x i^2 = x i) {k : ℝ} (hk : ∑ i, x i = k) (hk₀ : 0 ≤ k) (hk₁ : k ≤ n)
    {b : ℝ} (hb : 0 ≤ b) (hb' : ∀ i, |a i| ≤ b) {f g : ℝ → ℝ}
    (hf : ∀ s z, |z| ≤ 2*b → |f (s+z) - f s - z*g s| ≤ z^2)
    (hg : ∀ s, |g s| ≤ 1) :
    |mean (fun σ => score a (x ∘ σ) * f (score a (x ∘ σ))) -
      variance k a * mean (fun σ => g (score a (x ∘ σ)))| ≤ error n b (variance k a) := by
  let J := fun σ : Shuffle n => jumpEnergy a (x ∘ σ)
  let S := fun σ : Shuffle n => score a (x ∘ σ)
  let R := fun σ : Shuffle n => ∑ i, ∑ j, step a (x ∘ σ) i j *
    (f (S σ + step a (x ∘ σ) i j) - f (S σ))
  let v := variance k a
  have he (σ : Shuffle n) :
      |R σ + (-(4*n*v))*g (S σ)| ≤ 2*b*J σ + |J σ - 4*n*v| := by
    have hr : |R σ - J σ * g (S σ)| ≤ 2*b*J σ :=
      jump_remainder (x := x ∘ σ) (fun i => hx (σ i)) hb' hf
    rw [show R σ + (-(4*n*v))*g (S σ) =
      (R σ-J σ*g (S σ)) + (J σ-4*n*v)*g (S σ) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul (J σ-4*n*v)]
    exact add_le_add hr (mul_le_of_le_one_right (abs_nonneg _) (hg _))
  have h := mean_abs_le.trans (mean_mono he)
  have hR : mean R = 4*n*mean (fun σ => S σ * f (S σ)) := stein ha x f
  have hJ : mean J = 4*n*v := by
    unfold J
    rw [mean_jumps ha,mask_variance hn ha hx hk]
    rfl
  rw [mean_add,mean_add,mean_mul,mean_mul,hR,hJ,
    show 4*n*mean (fun σ => S σ * f (S σ)) + -(4*n*v)*mean (fun σ => g (S σ)) =
      4*n*(mean (fun σ => S σ * f (S σ)) - v*mean (fun σ => g (S σ))) by ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*(n:ℝ))] at h
  have h0 : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(n:ℝ))
  apply h.trans
  have hv : mean (fun σ => |J σ - 4*n*v|) ≤ 2*n*(b*√v)+8*v :=
    spread_bound hn ha hx hk hk₀ hk₁ hb hb'
  exact (add_le_add_right hv _).trans (by
    change _ ≤ 4*n*error n b v
    unfold error
    field_simp
    <;> linarith)

run_cmd do
  let axs ← Lean.collectAxioms ``stein_estimate
  let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "stein_estimate depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
