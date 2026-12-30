import Mathlib.Analysis.MeanInequalities
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.EmbeddingMoment

/-! Minkowski and homogeneity for the uniform probability norm on a binary cube. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

def normP (p : ℝ) (f : Word n → ℂ) :=
  ((∑ x, ‖f x‖^p) / (2:ℝ)^n) ^ (1/p)

variable {p : ℝ}

theorem normP_add (hp : 1 ≤ p) (f g : Word n → ℂ) :
    normP p (fun x => f x + g x) ≤ normP p f + normP p g := by
  unfold normP
  simp only [div_rpow (by positivity : 0 ≤ ∑ x, ‖f x + g x‖^p) (by positivity : (0:ℝ) ≤ 2^n),
    div_rpow (by positivity : 0 ≤ ∑ x, ‖f x‖^p) (by positivity : (0:ℝ) ≤ 2^n),
    div_rpow (by positivity : 0 ≤ ∑ x, ‖g x‖^p) (by positivity : (0:ℝ) ≤ 2^n)]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg univ (f := fun x => ‖f x‖) (g := fun x => ‖g x‖)
    hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
  exact rpow_le_rpow (by positivity)
    (sum_le_sum (fun _ _ => rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (by linarith)))
    (by positivity)

theorem normP_mul (hp : 1 ≤ p) (c : ℂ) (f : Word n → ℂ) :
    normP p (fun x => c * f x) = ‖c‖ * normP p f := by
  unfold normP
  simp only [norm_mul,mul_rpow (norm_nonneg _) (norm_nonneg _),← mul_sum]
  rw [mul_div_assoc, mul_rpow (by positivity) (by positivity),one_div,
    rpow_rpow_inv (norm_nonneg _) (by linarith)]

theorem normP_sum {ι : Type*} (hp : 1 ≤ p) (s : Finset ι) (f : ι → Word n → ℂ) :
    normP p (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, normP p (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hh : 0 < p := by linarith
    simp [normP,zero_rpow hh.ne',zero_rpow (by positivity : p⁻¹ ≠ 0)]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (normP_add hp (f i) (fun x => ∑ j ∈ s, f j x)).trans (add_le_add le_rfl ih)

open Lean in
run_cmd do
  for nm in #[``normP_add,``normP_mul,``normP_sum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
