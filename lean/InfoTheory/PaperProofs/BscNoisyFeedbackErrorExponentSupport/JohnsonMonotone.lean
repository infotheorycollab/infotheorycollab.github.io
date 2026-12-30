import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonStop

/-! A lazy birth-and-death transition preserves the order cone. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset
variable {P : ℕ → ℕ → ℝ} {d g : ℕ → ℝ} {m i : ℕ}

structure Chain (P : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (m : ℕ) : Prop where
  pos : 0 < m
  unit : d 0 = 1
  mult : ∀ i < m, 0 < d i
  prob : ∀ i < m, ∀ j < m, 0 ≤ P i j
  lazy : ∀ i < m, 1/2 ≤ P i i
  rows : ∀ i < m, ∑ j ∈ range m, P i j = 1
  rev : ∀ i < m, ∀ j < m, P i j/d j = P j i/d i
  near : ∀ i < m, ∀ j < m, i+1 < j ∨ j+1 < i → P i j = 0

namespace Chain
variable (C : Chain P d m)
include C

theorem avg_bound (hi : i < m) {a : ℝ}
    (h : ∀ j < m, j ≤ i+1 → i ≤ j+1 → a ≤ g j) :
    (g i+a)/2 ≤ ∑ j ∈ range m, P i j*g j := by
  have he : (1/2:ℝ)*(g i-a) ≤ ∑ j ∈ range m, P i j*(g j-a) := by
    refine le_trans (mul_le_mul_of_nonneg_right (C.lazy i hi)
      (sub_nonneg.mpr (h i hi (by omega) (by omega)))) ?_
    refine Finset.single_le_sum (f:=fun j => P i j*(g j-a)) ?_ (mem_range.mpr hi)
    intro j hj
    have hj' := mem_range.mp hj
    by_cases hh : i+1 < j ∨ j+1 < i
    · rw [C.near i hi j hj' hh,zero_mul]
    exact mul_nonneg (C.prob i hi j hj') (sub_nonneg.mpr (h j hj' (by omega) (by omega)))
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,C.rows i hi] at he
  linarith only [he]

theorem avg_mono (hi : i+1 < m)
    (h : ∀ j < m, ∀ l < m, j ≤ l → g l ≤ g j) :
    ∑ j ∈ range m, P (i+1) j*g j ≤ ∑ j ∈ range m, P i j*g j := by
  have h₁ := C.avg_bound (g:=g) (show i < m by omega) (a:=g (i+1))
    (fun j hj hl _ => h j hj (i+1) hi hl)
  have h₂ := C.avg_bound (g:=fun j => -g j) hi (a:=-g i)
    (fun j hj _ hl => neg_le_neg (h i (by omega) j hj (by omega)))
  simp only [mul_neg,Finset.sum_neg_distrib] at h₂
  linarith only [h₁,h₂]

theorem density_step (hi : i < m) (s : ℕ) :
    killed P m (s+1) i/d i = ∑ j ∈ range m, P i j*(killed P m s j/d j) := by
  rw [killed,Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_div_assoc,C.rev j (mem_range.mp hj) i hi]
  ring

theorem density_decreasing (s : ℕ) :
    ∀ i < m, ∀ j < m, i ≤ j → killed P m s j/d j ≤ killed P m s i/d i := by
  induction s with
  | zero =>
    intro i hi j hj hij
    by_cases h : j = 0
    · rw [show i = j by omega]
    rw [killed,ite_eq_right h,zero_div]
    exact div_nonneg (by rw [killed]; split <;> norm_num) (C.mult i hi).le
  | succ s ih =>
    intro i hi j hj hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hle hj' =>
      apply le_trans _ (hj' (by omega))
      rw [C.density_step hj,C.density_step (show j<m by omega)]
      exact C.avg_mono hj ih

end Chain
end
open Lean Elab Command Chain in
run_cmd do
  for result in #[``avg_bound,``avg_mono,``density_step,``density_decreasing] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
