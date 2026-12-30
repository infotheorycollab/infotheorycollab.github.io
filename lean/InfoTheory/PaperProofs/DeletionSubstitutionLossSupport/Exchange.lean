import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Swap

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv
variable {n : ℕ}

abbrev Shuffle (n : ℕ) := Perm (Fin n)

noncomputable def mean (f : Shuffle n → ℝ) : ℝ :=
  (∑ σ, f σ) / (Fintype.card (Shuffle n) : ℝ)

theorem mean_const (c : ℝ) : mean (n := n) (fun _ => c) = c := by
  have hp : (0:ℝ) < Fintype.card (Shuffle n) := by positivity
  simp [mean, nsmul_eq_mul, hp.ne']

theorem mean_add (f g : Shuffle n → ℝ) :
    mean (fun σ => f σ + g σ) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_mul (c : ℝ) (f : Shuffle n → ℝ) :
    mean (fun σ => c * f σ) = c * mean f := by
  simp [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_sum {ι : Type} [Fintype ι] (f : Shuffle n → ι → ℝ) :
    mean (fun σ => ∑ i, f σ i) = ∑ i, mean (fun σ => f σ i) := by
  unfold mean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem mean_swap (i j : Fin n) (f : Shuffle n → ℝ) :
    mean (fun σ => f ((swap i j).trans σ)) = mean f := by
  unfold mean
  exact congrArg (· / (Fintype.card (Shuffle n) : ℝ)) (Equiv.sum_comp (Equiv.mulRight (swap i j)) f)

theorem mean_coord (x : Fin n → ℝ) {k : ℝ} (hk : ∑ i, x i = k) (i : Fin n) :
    mean (fun σ => x (σ i)) = k/n := by
  have h (j : Fin n) : mean (fun σ => x (σ j)) = mean (fun σ => x (σ i)) := by
    simpa using mean_swap i j (fun σ => x (σ i))
  have he : mean (fun σ : Shuffle n => ∑ j, x (σ j)) = k := by
    simp only [Equiv.sum_comp, hk, mean_const]
  rw [mean_sum] at he
  simp_rw [h] at he
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
  rw [eq_div_iff hn]
  simpa [nsmul_eq_mul,mul_comm] using he

theorem mean_score (a x : Fin n → ℝ) {k : ℝ} (hk : ∑ i, x i = k) :
    mean (fun σ => score a (x ∘ σ)) = (∑ i, a i) * (k/n) := by
  unfold score
  rw [mean_sum]
  simp only [Function.comp_apply, mean_mul, mean_coord x hk, Finset.sum_mul]

theorem switch (a x : Fin n → ℝ) (f : ℝ → ℝ) (i j : Fin n) :
    mean (fun σ => step a (x ∘ σ) i j *
      (f (score a (x ∘ σ) + step a (x ∘ σ) i j) - f (score a (x ∘ σ)))) =
    mean (fun σ => -2 * (step a (x ∘ σ) i j * f (score a (x ∘ σ)))) := by
  let g := fun σ : Shuffle n => step a (x ∘ σ) i j * f (score a (x ∘ σ))
  have he (σ : Shuffle n) :
      g ((swap i j).trans σ) =
      -(step a (x ∘ σ) i j * f (score a (x ∘ σ) + step a (x ∘ σ) i j)) := by
    unfold g
    change step a ((x ∘ σ) ∘ swap i j) i j *
      f (score a ((x ∘ σ) ∘ swap i j)) = _
    rw [score_swap]
    simp only [step,Function.comp_apply,swap_apply_left,swap_apply_right]
    ring
  have hm := mean_swap i j g
  simp_rw [he] at hm
  unfold g mean at hm
  unfold mean
  rw [Finset.sum_neg_distrib,neg_div] at hm
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
  linarith

theorem stein {a : Fin n → ℝ} (ha : ∑ i, a i = 0) (x : Fin n → ℝ) (f : ℝ → ℝ) :
    mean (fun σ => ∑ i, ∑ j, step a (x ∘ σ) i j *
      (f (score a (x ∘ σ) + step a (x ∘ σ) i j) - f (score a (x ∘ σ)))) =
    4*n*mean (fun σ => score a (x ∘ σ)*f (score a (x ∘ σ))) := by
  rw [mean_sum]
  simp_rw [mean_sum,switch]
  simp_rw [← mean_sum]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, drift ha]
  rw [← mean_mul]
  congr 1
  funext σ
  ring

run_cmd do
  for result in #[``mean_const, ``mean_add, ``mean_mul, ``mean_sum, ``mean_swap,
      ``mean_coord, ``mean_score, ``switch, ``stein] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
