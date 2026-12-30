import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawComplex

/-! After normalization and removing the initial zero terms, the binomial mixture has a perturbative series in the number of erased symbols. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

def rawShift (a : ℝ) (t z : ℂ) (i j : ℕ) :=
  ((i+1+j).choose j:ℂ) * (z/2)^j * (1+t*centered a (i+j))

theorem rawShift_row (a : ℝ) (t z : ℂ) (i j : ℕ) :
    rawCTerm a t z (j+i) (i+1) * (2:ℂ)^(i+1) = (1-z)^(i+1) * rawShift a t z i j := by
  rw [rawCTerm,affine,rawShift]
  change ((((1/2:ℝ)^(j+i+1):ℝ):ℂ) * _) * _ * _ = _
  rw [Nat.add_comm j i,show i+j+1 = i+1+j by omega,Nat.add_sub_cancel_left,
    ← Nat.choose_symm (show i+1 ≤ i+1+j by omega),Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add,div_pow,div_pow,div_pow]
  field_simp; simp

theorem rawShift_sum (a : ℝ) (t z : ℂ) (i : ℕ) (hs : Summable (rawShift a t z i)) :
    rawC a t z (i+1) * (2:ℂ)^(i+1) =
      (1-z)^(i+1) * ∑' j, rawShift a t z i j := by
  let f := fun k => rawCTerm a t z k (i+1) * (2:ℂ)^(i+1)
  have hh : HasSum (fun j => f (j+i)) ((1-z)^(i+1) * ∑' j, rawShift a t z i j) := by
    simp only [f,rawShift_row]
    exact hs.hasSum.mul_left _
  have ht := (hasSum_nat_add_iff i).mp hh
  have he : (∑ j ∈ range i, f j) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [f,raw_zeroC j (i+1) (Nat.succ_lt_succ (mem_range.mp hj))]
  rw [he,add_zero] at ht
  rw [rawC,← tsum_mul_right]
  exact ht.tsum_eq

theorem stay_bound {z : ℂ} {i : ℕ} (h : (i:ℝ)*‖z‖ ≤ 1/2) :
    ‖(1-z)^i-1‖ ≤ 2*i*‖z‖ ∧ ‖(1-z)^i‖ ≤ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast at h
    obtain ⟨ha,hb⟩ := ih (by linarith [norm_nonneg z])
    have ht : ‖(1-z)^(i+1)-1‖ ≤ 2*(i+1:ℝ)*‖z‖ := by
      rw [pow_succ,show (1-z)^i*(1-z)-1 = ((1-z)^i-1)-(1-z)^i*z by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg z)]
    push_cast
    refine ⟨ht,?_⟩
    have hh := norm_sub_norm_le ((1-z)^(i+1)) (1:ℂ)
    rw [norm_one] at hh
    linarith

open Lean in
run_cmd do
  for nm in #[``rawShift_row,``rawShift_sum,``stay_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
