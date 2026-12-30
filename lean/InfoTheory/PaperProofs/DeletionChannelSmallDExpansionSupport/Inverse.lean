import Mathlib.Tactic.Ring
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Inverse thinning in a unital real algebra, in particular the
context matrices of Lemma 2. R is a two-sided inverse of 1 - t Q.
The functional p evaluates M ↦ π M 1, so that stationarity tests
arbitrary continuations. The proof is algebraic and does not infer
positivity from these identities. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {A : Type*} [Ring A] [Algebra ℝ A]
variable {d t : ℝ} {Q R : A}

def signedStep (t : ℝ) (R M : A) := (1 - t) • (R * M)

theorem signedStep_add (t : ℝ) (R Q₀ Q₁ : A) :
    signedStep t R Q₀ + signedStep t R Q₁ = signedStep t R (Q₀ + Q₁) := by
  simp [signedStep, mul_add, smul_add]

theorem resolvent_identity (hd : d ≠ 1) (ht : t = -d / (1-d))
    (hr : R * (1 - t • Q) = 1) :
    1 - d • signedStep t R Q = R := by
  have h : d * (1-t) = -t := by
    rw [ht]
    have : 1 - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
    field_simp
    ring
  rw [signedStep, smul_smul, h, neg_smul, sub_neg_eq_add]
  rw [mul_sub, mul_one, mul_smul_comm] at hr
  exact (eq_sub_iff_add_eq.mp hr.symm)

theorem inverse_thinning (hd : d ≠ 1) (ht : t = -d / (1-d))
    (hr : R * (1 - t • Q) = 1) (hl : (1 - t • Q) * R = 1) (M : A) :
    let B := signedStep t R Q
    let S := 1 - t • Q
    (1 - d • B) * S = 1 ∧ S * (1 - d • B) = 1 ∧
    (1-d) • (S * signedStep t R M) = M := by
  dsimp only
  rw [resolvent_identity hd ht hr]
  refine ⟨hr, hl, ?_⟩
  have h : (1-d) * (1-t) = 1 := by
    rw [ht]
    have : 1 - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
    field_simp
    ring
  rw [signedStep, mul_smul_comm, ← mul_assoc, hl, one_mul, smul_smul, h, one_smul]

theorem stationary_first (hl : (1 - t • Q) * R = 1)
    (p : A →ₗ[ℝ] ℝ) (hp : ∀ M, p (Q * M) = p M) (M N : A) :
    p (signedStep t R M * N) = p (M * N) := by
  have h := congrArg (fun T => p (T * (M * N))) hl
  rw [one_mul, mul_assoc, sub_mul, one_mul, smul_mul_assoc, map_sub, map_smul, hp] at h
  rw [signedStep, smul_mul_assoc, mul_assoc, map_smul, sub_smul, one_smul]
  exact h

/-- The thinned cylinder formula with a first retained symbol and
arbitrarily many subsequent gap resolvents. -/
theorem thinning_word (hd : d ≠ 1) (ht : t = -d / (1-d))
    (hr : R * (1 - t • Q) = 1) (hl : (1 - t • Q) * R = 1)
    (p : A →ₗ[ℝ] ℝ) (hp : ∀ M, p (Q * M) = p M) (M : A) (w : List A) :
    p (signedStep t R M * (w.map (fun N =>
      (1-d) • ((1 - t • Q) * signedStep t R N))).prod) = p (M * w.prod) := by
  have h : (fun N => (1-d) • ((1 - t • Q) * signedStep t R N)) = id :=
    funext fun N => (inverse_thinning hd ht hr hl N).2.2
  rw [h, List.map_id, stationary_first hl p hp]

open Lean in
run_cmd do
  for nm in #[``signedStep_add, ``resolvent_identity, ``inverse_thinning, ``stationary_first, ``thinning_word] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
