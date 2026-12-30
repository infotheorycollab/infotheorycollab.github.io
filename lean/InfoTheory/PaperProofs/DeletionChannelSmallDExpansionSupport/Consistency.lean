import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Inverse

/-! Shift consistency of the signed cylinder functional. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
variable {A : Type*} [Ring A] [Algebra ℝ A]
variable {t : ℝ} {Q R : A}

theorem stationary_last (hr : R * (1 - t • Q) = 1)
    (p : A →ₗ[ℝ] ℝ) (hp : ∀ M, p (M * Q) = p M) (N : A) :
    p (N * signedStep t R Q) = p N := by
  have h := congrArg (fun T => p (N * T)) hr
  rw [mul_one, ← mul_assoc, mul_sub, mul_one, mul_smul_comm, map_sub, map_smul, hp] at h
  rw [signedStep, mul_smul_comm, ← mul_assoc, map_smul, hp, sub_smul, one_smul]
  exact h

def Consistent (μ : List Bool → ℝ) : Prop :=
  μ [] = 1 ∧ ∀ w, μ (false :: w) + μ (true :: w) = μ w ∧
    μ (w ++ [false]) + μ (w ++ [true]) = μ w

theorem signed_consistent (F : Bool → A) (he : F false + F true = Q)
    (hl : (1 - t • Q) * R = 1) (hr : R * (1 - t • Q) = 1)
    (p : A →ₗ[ℝ] ℝ) (hp : p 1 = 1)
    (left : ∀ M, p (Q * M) = p M) (right : ∀ M, p (M * Q) = p M) :
    Consistent (fun w => p (w.map (fun a => signedStep t R (F a))).prod) := by
  refine ⟨by simpa using hp, fun w => ?_⟩
  simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
    List.map_nil, List.prod_nil, mul_one, ← map_add, ← add_mul, ← mul_add]
  rw [signedStep_add, he, stationary_first hl p left, left, stationary_last hr p right]
  exact ⟨rfl,rfl⟩

open Lean in
run_cmd do
  for nm in #[``stationary_last, ``signed_consistent] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
