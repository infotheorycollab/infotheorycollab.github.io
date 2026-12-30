import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagChanges
import Mathlib.Algebra.BigOperators.Intervals
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (sign)
variable {m b : ℕ}

noncomputable def letter (x : Word (m+1)) (i : ℕ) := sign (x ⟨min i m,by omega⟩)
noncomputable def power (P : Cell m) (k : ℕ) :=
  ∑ x, P.val x * (∑ i ∈ Finset.range k, letter x i)^2

theorem power_nonneg (P : Cell m) (k : ℕ) : 0 ≤ power P k :=
  Finset.sum_nonneg fun x _ => mul_nonneg ((prob P).nonneg x) (sq_nonneg _)

theorem mixed_pair (P : Cell m) {i k : ℕ} (hi : i ≤ k) (hk : k ≤ m) :
    (∑ x, P.val x * (letter x i * letter x k)) = corr P (k-i) := by
  unfold letter
  rw [← corr_lag P i k hi hk]
  have he (j : ℕ) (hj : j ≤ m) : (⟨min j m,by omega⟩ : Fin (m+1)) = ⟨j,by omega⟩ :=
    Fin.ext (min_eq_left hj)
  rw [he i (hi.trans hk),he k hk]
  rfl

theorem power_step (P : Cell m) {k : ℕ} (hk : k ≤ m) :
    power P (k+1) = power P k + 2*(∑ j ∈ Finset.range (k+1), corr P j) - 1 := by
  have he : (∑ j ∈ Finset.range (k+1), corr P j) =
      ∑ x, P.val x * ((∑ i ∈ Finset.range (k+1), letter x i) * letter x k) := by
    rw [← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x i => P.val x * (letter x i * letter x k))]
    exact Finset.sum_congr rfl fun i hi =>
      (mixed_pair P (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hk).symm
  rw [he]
  have h : (∑ x, P.val x) = 1 := (prob P).sum_one
  unfold power
  rw [← h,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_range_succ]
  have hz : letter x k = 1 ∨ letter x k = -1 := by unfold letter sign; split <;> simp
  rcases hz with h'|h' <;> rw [h'] <;> ring

noncomputable def triangular (k : ℕ) (r : ℕ → ℝ) :=
  ∑ j ∈ Finset.range k, (2*((k:ℝ)-j)-1)*(r j+r (j+1))

theorem triangular_step (k : ℕ) (r : ℕ → ℝ) :
    triangular (k+1) r = triangular k r + 4*(∑ j ∈ Finset.range (k+1), r j) -
      2*r 0-r k+r (k+1) := by
  unfold triangular
  rw [Finset.sum_range_succ,Nat.cast_succ]
  have he (j : ℕ) :
      (2*((k:ℝ)+1-j)-1)*(r j+r (j+1)) =
      (2*((k:ℝ)-j)-1)*(r j+r (j+1))+2*(r j+r (j+1)) := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  linarith [Finset.sum_range_succ r k,Finset.sum_range_succ' r k]

theorem triangular_identity (P : Cell m) {k : ℕ} (hk : k ≤ m+1) :
    triangular k (corr P) = 2*power P k - 1 + corr P k := by
  induction k with
  | zero => simp [triangular,power,corr_zero]
  | succ k ih =>
    rw [triangular_step,ih (by omega),power_step P (by omega),corr_zero]
    ring

theorem triangular_floor (P : Cell m) {k : ℕ} (hk : k ≤ m+1) :
    -2 ≤ triangular k (corr P) := by
  rw [triangular_identity P hk]
  linarith [power_nonneg P k,(abs_le.mp (corr_bound P k)).1]

run_cmd do
  for result in #[``power_nonneg, ``mixed_pair, ``power_step, ``triangular_step, ``triangular_identity, ``triangular_floor] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
