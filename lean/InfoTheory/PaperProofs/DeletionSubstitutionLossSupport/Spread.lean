import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Variance

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv Real
variable {n : ℕ}

noncomputable def variance (k : ℝ) (a : Fin n → ℝ) :=
  k*(n-k)/(n*(n-1:ℝ))*energy a

noncomputable def jumpEnergy (a x : Fin n → ℝ) :=
  ∑ i, ∑ j, (step a x i j)^2

theorem mean_jumps {a : Fin n → ℝ} (ha : ∑ i, a i = 0) (x : Fin n → ℝ) :
    mean (fun σ => jumpEnergy a (x ∘ σ)) =
      4*n*mean (fun σ => score a (x ∘ σ)^2) := by
  simpa only [jumpEnergy,add_sub_cancel_left,← sq] using stein ha x (fun s => s)

theorem mean_abs_le {f : Shuffle n → ℝ} :
    |mean f| ≤ mean (fun σ => |f σ|) := by
  simp only [mean,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card (Shuffle n))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs f Finset.univ) (by positivity)

theorem variance_pos {k : ℝ} (hn : 1 < n) (hk₀ : 0 ≤ k) (hk₁ : k ≤ n)
    (a : Fin n → ℝ) : 0 ≤ variance k a := by
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  have hd := sub_nonneg.mpr hk₁
  unfold variance energy
  positivity

theorem energy_variation {a x : Fin n → ℝ} (hn : 1 < n)
    (hx : ∀ i, x i^2 = x i) {k : ℝ} (hk : ∑ i, x i = k) (hk₀ : 0 ≤ k) (hk₁ : k ≤ n)
    {b : ℝ} (hb : 0 ≤ b) (hb' : ∀ i, |a i| ≤ b) :
    mean (fun σ => |score (fun i => a i^2) (x ∘ σ) - energy a * (k/n)|) ≤
      b*√(variance k a) := by
  have h := variance_le (a := fun i => a i^2) hn hx hk hk₀ hk₁
  have h0 : 1 < (n:ℝ) := by exact_mod_cast hn
  have he : energy (fun i => a i^2) ≤ b^2 * energy a := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : a i^2 ≤ b^2 := by nlinarith [hb' i, abs_nonneg (a i), sq_abs (a i)]
    exact (sq (a i^2)).le.trans (mul_le_mul_of_nonneg_right hi (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (variance_pos hn hk₀ hk₁ a)]
  refine h.trans ?_
  unfold variance
  rw [mul_left_comm (b^2)]
  have := sub_nonneg.mpr hk₁
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem spread_bound {a x : Fin n → ℝ} (hn : 1 < n) (ha : ∑ i, a i = 0)
    (hx : ∀ i, x i^2 = x i) {k : ℝ} (hk : ∑ i, x i = k) (hk₀ : 0 ≤ k) (hk₁ : k ≤ n)
    {b : ℝ} (hb : 0 ≤ b) (hb' : ∀ i, |a i| ≤ b) :
    mean (fun σ => |jumpEnergy a (x ∘ σ) - 4*n*variance k a|) ≤
      2*n*(b*√(variance k a)) + 8*variance k a := by
  have hv := variance_pos hn hk₀ hk₁ a
  have h0 : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hc : 2*k*energy a + 2*(n-2*k)*(energy a*(k/n)) + 4*variance k a =
      4*n*variance k a := by
    unfold variance
    have : (n:ℝ)-1 ≠ 0 := by linarith
    field_simp
    ring
  have hσ (σ : Shuffle n) :
      |jumpEnergy a (x ∘ σ) - 4*n*variance k a| ≤
        2*n*|score (fun i => a i^2) (x ∘ σ) - energy a*(k/n)| +
        4*(score a (x ∘ σ)^2 + variance k a) := by
    unfold jumpEnergy
    rw [spread (x := x ∘ σ) ha (fun i => hx (σ i)) ((Equiv.sum_comp σ x).trans hk), ← hc]
    have hh : ∀ R S : ℝ, |2*k*energy a + 2*(n-2*k)*R + 4*S^2 -
        (2*k*energy a + 2*(n-2*k)*(energy a*(k/n)) + 4*variance k a)| ≤
        2*n*|R-energy a*(k/n)|+4*(S^2+variance k a) := by
      intro R S
      rw [show 2*k*energy a + 2*(n-2*k)*R + 4*S^2 -
          (2*k*energy a + 2*(n-2*k)*(energy a*(k/n)) + 4*variance k a) =
          2*(n-2*k)*(R-energy a*(k/n)) + 4*(S^2-variance k a) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul (4:ℝ),abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (abs_le.mpr
          ⟨by nlinarith [sq_nonneg S], by linarith⟩) (by norm_num))
    exact hh _ _
  apply (mean_mono hσ).trans
  rw [mean_add,mean_mul,mean_mul,mean_add,mean_const,mask_variance hn ha hx hk]
  have hh := mul_le_mul_of_nonneg_left (energy_variation hn hx hk hk₀ hk₁ hb hb')
    (by positivity : 0 ≤ 2*(n:ℝ))
  unfold variance at hh ⊢
  linarith

run_cmd do
  for result in #[``mean_jumps, ``mean_abs_le, ``variance_pos, ``energy_variation,
      ``spread_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
