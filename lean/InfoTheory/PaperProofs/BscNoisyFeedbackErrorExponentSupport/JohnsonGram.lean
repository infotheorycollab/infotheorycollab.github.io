import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonProjection

/-! Positivity of the individual radial projectors and their products on
arbitrary lists of words, including lists with repetitions. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset
variable {n w i j : ℕ} {I : Type*} [Fintype I]

namespace Family
variable (f : Family n w)

theorem gram_entry (hi : i ≤ w) (x y : Slice n w) :
    f.P i x y = ∑ z, f.P i x z*f.P i y z := by
  have h : f.P i * (f.P i)ᵀ = f.P i := by rw [f.symm i hi,f.orth i hi i hi,ite_eq_left rfl]
  exact (congrArg (fun A : Mat n w => A x y) h).symm

theorem sum_nonneg (hi : i ≤ w) (C : I → Slice n w) :
    0 ≤ ∑ x, ∑ y, f.P i (C x) (C y) := by
  have he (x y : I) := f.gram_entry hi (C x) (C y)
  simp_rw [he]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=I)) (t:=Finset.univ (α:=Slice n w))]
  refine Finset.sum_nonneg fun z _ => ?_
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  exact mul_self_nonneg _

theorem product_nonneg (hi : i ≤ w) (hj : j ≤ w) (C : I → Slice n w) :
    0 ≤ ∑ x, ∑ y, f.P i (C x) (C y)*f.P j (C x) (C y) := by
  let F := fun (x : I) (z : Slice n w × Slice n w) => f.P i (C x) z.1*f.P j (C x) z.2
  have he (x y : I) : f.P i (C x) (C y)*f.P j (C x) (C y) =
      ∑ z, F x z*F y z := by
    rw [f.gram_entry hi,f.gram_entry hj,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by dsimp [F]; ring
  simp_rw [he]
  rw [show (∑ x, ∑ y, ∑ z, F x z * F y z) = ∑ z, (∑ x, F x z)^2 by
    simp_rw [Finset.sum_comm (s:=Finset.univ (α:=I))
      (t:=Finset.univ (α:=Slice n w × Slice n w))]
    simp only [sq,← Finset.mul_sum,← Finset.sum_mul]]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Family
end
open Lean Elab Command Family in
run_cmd do
  for result in #[``gram_entry,``Family.sum_nonneg,``product_nonneg] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
