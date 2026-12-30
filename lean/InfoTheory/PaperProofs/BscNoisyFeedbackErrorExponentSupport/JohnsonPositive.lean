import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonGram
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonRow
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonStop

/-! Positive definiteness of the stopped minorant on indexed lists of words. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset
variable {n w i j k : ℕ} {I : Type*} [Fintype I] {P : ℕ → ℕ → ℝ}
    (hn : 2*w ≤ n) (C : I → Slice n w)

theorem kernel_pos (hi : i ≤ w) :
    0 ≤ ∑ x, ∑ y, kernel hn (C x) (C y) i := by
  simp only [kernel,← Finset.sum_div,← Finset.mul_sum]
  exact div_nonneg (mul_nonneg (by positivity) ((Family.tower n w hn).sum_nonneg hi C))
    (mult_pos (by omega)).le

theorem kernel_prod (hi : i ≤ w) (hj : j ≤ w) :
    0 ≤ ∑ x, ∑ y, kernel hn (C x) (C y) i*kernel hn (C x) (C y) j := by
  let f := Family.tower n w hn
  have he (x y : I) :
      kernel hn (C x) (C y) i*kernel hn (C x) (C y) j =
      ((n.choose w:ℝ)^2/(multiplicity n i*multiplicity n j)) *
        (f.P i (C x) (C y)*f.P j (C x) (C y)) := by
    unfold kernel f
    ring
  simp only [he,← Finset.mul_sum]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (mult_pos (by omega)).le
    (mult_pos (by omega)).le)) (f.product_nonneg hi hj C)

theorem stay_pos (hk : k ≤ w) (hk' : 0 < k)
    (hp : ∀ i < k, ∀ j ≤ k, 0 ≤ P i j) (t : ℕ) :
    killed P k t 0*(Fintype.card I:ℝ)^2 ≤
      ∑ x, ∑ y, stay P k t (kernel hn (C x) (C y)) := by
  simp only [stay]
  simp_rw [Finset.sum_comm (s:=univ (α:=I)) (t:=range k)]
  simp only [← Finset.mul_sum]
  refine le_trans ?_ (Finset.single_le_sum (f:=fun i =>
    killed P k t i * ∑ x, ∑ y, kernel hn (C x) (C y) i)
    (fun i hi => mul_nonneg (killed_nonneg hp t (mem_range.mp hi).le)
      (kernel_pos hn C ((mem_range.mp hi).le.trans hk))) (mem_range.mpr hk'))
  simp [kernel_zero,sq]

theorem tagged_pos (hk : k ≤ w)
    (hp : ∀ i < k, ∀ j ≤ k, 0 ≤ P i j) (t : ℕ) :
    0 ≤ ∑ x, ∑ y, kernel hn (C x) (C y) k * stay P k t (kernel hn (C x) (C y)) := by
  simp only [stay,Finset.mul_sum,mul_left_comm (kernel hn _ _ k) (killed P k t _)]
  simp_rw [Finset.sum_comm (s:=univ (α:=I)) (t:=range k)]
  simp only [← Finset.mul_sum]
  exact Finset.sum_nonneg fun i hi => mul_nonneg (killed_nonneg hp t (mem_range.mp hi).le)
    (kernel_prod hn C hk ((mem_range.mp hi).le.trans hk))

theorem minorant_pos (hk : k ≤ w) (hk' : 0 < k)
    (hp : ∀ i < k, ∀ j ≤ k, 0 ≤ P i j) (t : ℕ) :
    killed P k t 0*(Fintype.card I:ℝ)^2 ≤
      ∑ x, ∑ y, minorant P k t (kernel hn (C x) (C y)) := by
  simp only [minorant,Finset.sum_add_distrib]
  refine le_add_of_le_of_nonneg (stay_pos hn C hk hk' hp t) ?_
  simp only [Finset.mul_sum,mul_left_comm (kernel hn _ _ k) (exitMass P k _)]
  simp_rw [Finset.sum_comm (s:=univ (α:=I)) (t:=range t)]
  simp only [← Finset.mul_sum]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (killed_nonneg hp (s+1) le_rfl)
    (tagged_pos hn C hk hp (t-1-s))

end
open Lean Elab Command in
run_cmd do
  for result in #[``kernel_pos,``kernel_prod,``stay_pos,``tagged_pos,``minorant_pos] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
