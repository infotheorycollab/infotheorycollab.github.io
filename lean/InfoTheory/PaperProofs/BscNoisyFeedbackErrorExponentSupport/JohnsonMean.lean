import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonRow
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonStop

/-! The untruncated return probability is the uniform slice mean. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset Family
variable {n w i : ℕ} (hn : 2*w ≤ n)

theorem kernel_mean (hi : i ≤ w) (x : Slice n w) :
    ∑ y, kernel hn x y i = if i=0 then (n.choose w:ℝ) else 0 := by
  by_cases h : i=0
  · simp [h,kernel_zero,card_level]
  let f := tower n w hn
  have he := congrArg (fun A : Mat n w => A x x) (f.orth i hi 0 (Nat.zero_le w))
  rw [ite_eq_right h,Matrix.mul_apply,Matrix.zero_apply] at he
  have he' (y) : f.P i x y*(f.P 0 y x) * (n.choose w:ℝ) = f.P i x y := by
    rw [mul_assoc,mul_comm (f.P 0 y x),degree_zero hn y x,mul_one]
  have hz : ∑ y, f.P i x y = 0 := by
    have hh := congrArg (fun a : ℝ => a*(n.choose w:ℝ)) he
    simpa only [Finset.sum_mul,he',zero_mul] using hh
  rw [ite_eq_right h]
  simp only [kernel,← Finset.sum_div,← Finset.mul_sum]
  change (n.choose w:ℝ)*(∑ y, f.P i x y)/_ = _
  rw [hz,mul_zero,zero_div]

theorem evolve (a : ℝ) (x y : Slice n w) (t : ℕ) :
    test a x y^t = stay (step hn a) (w+1) t (kernel hn x y) := by
  induction t with
  | zero => simp [stay,killed,ite_mul,kernel_zero]
  | succ t ih =>
    rw [pow_succ',ih,stay,Finset.mul_sum]
    simp_rw [mul_left_comm (test a x y) (killed (step hn a) (w+1) t _)]
    have he (i) (hi : i ∈ range (w+1)) :
        killed (step hn a) (w+1) t i*(test a x y*kernel hn x y i) =
          ∑ j ∈ range (w+1), killed (step hn a) (w+1) t i*step hn a i j*kernel hn x y j := by
      rw [kernel_step hn a (Nat.le_of_lt_succ (mem_range.mp hi)),Finset.mul_sum]
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl he,Finset.sum_comm]
    simp only [stay,killed,Finset.sum_mul]

theorem return_mean (a : ℝ) (x : Slice n w) (t : ℕ) :
    ∑ y, test a x y^t = killed (step hn a) (w+1) t 0*(n.choose w:ℝ) := by
  simp_rw [evolve hn a x,stay]
  rw [Finset.sum_comm]
  have he (i) (hi : i ∈ range (w+1)) :
      ∑ y, killed (step hn a) (w+1) t i*kernel hn x y i =
        if i=0 then killed (step hn a) (w+1) t i*(n.choose w:ℝ) else 0 := by
    rw [← Finset.mul_sum,kernel_mean hn (Nat.le_of_lt_succ (mem_range.mp hi))]
    split <;> simp
  rw [Finset.sum_congr rfl he,Finset.sum_ite_eq']
  simp

end
open Lean Elab Command in
run_cmd do
  for result in #[``kernel_mean,``evolve,``return_mean] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
