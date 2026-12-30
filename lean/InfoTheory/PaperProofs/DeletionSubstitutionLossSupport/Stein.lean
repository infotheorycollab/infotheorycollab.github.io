import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Spread

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv Real
variable {n : ℕ}

theorem step_le {a x : Fin n → ℝ} (hx : ∀ i, x i^2 = x i)
    {b : ℝ} (hb' : ∀ i, |a i| ≤ b) (i j : Fin n) : |step a x i j| ≤ 2*b := by
  have hh (u : Fin n) : x u = 0 ∨ x u = 1 := by
    exact mul_eq_zero.mp (show x u*(x u - 1) = 0 by nlinarith [hx u]) |>.imp_right sub_eq_zero.mp
  unfold step
  rw [abs_mul]
  have h1 : |x j-x i| ≤ 1 := by
    rcases hh i with hi|hi <;> rcases hh j with hj|hj <;> norm_num [hi,hj]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) h1)
  linarith [abs_sub (a i) (a j),hb' i,hb' j]

theorem jump_remainder {a x : Fin n → ℝ} (hx : ∀ i, x i^2 = x i)
    {b : ℝ} (hb' : ∀ i, |a i| ≤ b) {f g : ℝ → ℝ}
    (hf : ∀ s z, |z| ≤ 2*b → |f (s+z) - f s - z*g s| ≤ z^2) :
    |(∑ i, ∑ j, step a x i j * (f (score a x + step a x i j) - f (score a x))) -
      jumpEnergy a x * g (score a x)| ≤ 2*b * jumpEnergy a x := by
  unfold jumpEnergy
  simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have h := step_le hx hb' i j
  rw [sq (step a x i j), mul_assoc (step a x i j) (step a x i j),
    ← mul_sub,abs_mul]
  simpa only [sq] using mul_le_mul h (hf (score a x) _ h) (abs_nonneg _) ((abs_nonneg _).trans h)

run_cmd do
  for result in #[``step_le, ``jump_remainder] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
