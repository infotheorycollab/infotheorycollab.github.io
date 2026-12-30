import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonGram
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonRow

/-! Bound the partial sum of squared normalized kernels using only the
integer shell of a word on the slice. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset Family
variable {n w i k : ℕ} {I : Type*} [Fintype I]

theorem shell_square (f : Family n w) (hi : i ≤ w) (x : Slice n w) (C : I → Slice n w) :
    (∑ j, f.P i x (C j))^2 ≤ f.P i x x*(∑ j, ∑ l, f.P i (C j) (C l)) := by
  have h₁ : ∑ j, f.P i x (C j) =
      ∑ z, f.P i x z * ∑ j, f.P i (C j) z := by
    have h (j) := f.gram_entry hi x (C j)
    simp_rw [h,Finset.mul_sum]
    rw [Finset.sum_comm]
  have h₂ : ∑ j, ∑ l, f.P i (C j) (C l) =
      ∑ z, (∑ j, f.P i (C j) z)^2 := by
    have h (j l) := f.gram_entry hi (C j) (C l)
    simp_rw [h,Finset.sum_comm (s:=univ (α:=I)) (t:=univ (α:=Slice n w))]
    simp only [sq,← Finset.mul_sum,← Finset.sum_mul]
  rw [h₁,h₂,f.gram_entry hi x x]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun z => f.P i x z) (fun z => ∑ j, f.P i (C j) z)

theorem complete (f : Family n w) (C : I → Slice n w) (hC : Function.Injective C) :
    (∑ i ∈ range (w+1), ∑ j, ∑ l, f.P i (C j) (C l)) = (Fintype.card I:ℝ) := by
  classical
  have h (j l) : ∑ i ∈ range (w+1), f.P i (C j) (C l) = if j=l then (1:ℝ) else 0 := by
    rw [← Matrix.sum_apply,f.total,Matrix.one_apply]; simp only [hC.eq_iff]
  simp_rw [Finset.sum_comm (s:=range (w+1)) (t:=univ (α:=I)),h]
  simp

theorem shell_bound (hn : 2*w ≤ n) (hi : i ≤ w) (x y : Slice n w) (C : I → Slice n w)
    (hC : ∀ j, (x.val ∩ (C j).val).card = (x.val ∩ y.val).card) :
    (Fintype.card I:ℝ)^2*(multiplicity n i*(kernel hn x y i)^2) ≤
      (n.choose w:ℝ)*(∑ j, ∑ l, (tower n w hn).P i (C j) (C l)) := by
  have hh := shell_square (tower n w hn) hi x C
  have he (j) := radial hn hi (x:=x) (y:=C j) (x':=x) (y':=y) (hC j)
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hh
  have hm := mult_pos (show 2*i ≤ n by omega)
  have h₁ := mul_le_mul_of_nonneg_left hh (sq_nonneg (n.choose w:ℝ))
  rw [kernel]
  field_simp
  rw [← diagonal hn hi x]
  linarith only [h₁]

theorem bessel [Nonempty I] (hn : 2*w ≤ n) (hk : k ≤ w+1) (x y : Slice n w)
    (C : I → Slice n w) (hinj : Function.Injective C)
    (hC : ∀ j, (x.val ∩ (C j).val).card = (x.val ∩ y.val).card) :
    (Fintype.card I:ℝ)/(n.choose w:ℝ)*
      (∑ i ∈ range k, multiplicity n i*(kernel hn x y i)^2) ≤ 1 := by
  let f := tower n w hn
  have h (i) (hi : i ∈ range k) :=
    shell_bound hn (show i ≤ w by have := mem_range.mp hi; omega) x y C hC
  have h₁ := Finset.sum_le_sum h
  rw [← Finset.mul_sum,← Finset.mul_sum] at h₁
  have h₂ : (∑ i ∈ range k, ∑ j, ∑ l, f.P i (C j) (C l)) ≤ (Fintype.card I:ℝ) := by
    rw [← complete f C hinj]
    refine sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i hi _ =>
      f.sum_nonneg (Nat.le_of_lt_succ (mem_range.mp hi)) C
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ : (0:ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos (show w ≤ n by omega)
  rw [div_mul_eq_mul_div,div_le_iff₀ h₄,one_mul]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<Fintype.card I by positivity)
  linarith only [h₃]

end
open Lean Elab Command in
run_cmd do
  for result in #[``shell_square,``complete,``shell_bound,``bessel] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
