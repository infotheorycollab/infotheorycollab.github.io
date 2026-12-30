import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonRatio
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonLimits
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonTilt

/-! Exact scaling formulas for the dual walk. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Finset
variable {n w i : ℕ} (hn : 2*w ≤ n)

theorem up_normal (hi : i+1 ≤ w) :
    (n:ℝ)*step hn (scale n) i (i+1) = upRate ((w:ℝ)/n) ((i:ℝ)/n) (1/n) := by
  have h : (2:ℝ)*(i+1) ≤ n := by exact_mod_cast (show 2*(i+1) ≤ n by omega)
  have h₁ : 0 < (n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have h₂ : 0 < (n:ℝ)-2*i := by linarith
  have h₃ : 0 < (n:ℝ)-2*i+1 := by linarith
  rw [upRate,show (1:ℝ)-2*((i:ℝ)/n)=((n:ℝ)-2*i)/n by field_simp <;> ring,
    show ((n:ℝ)-2*i)/n+(1:ℝ)/n=((n:ℝ)-2*i+1)/n by ring]
  have hh := up_eq hn hi (scale n)
  rw [show (w:ℝ)/n-(i:ℝ)/n=((w:ℝ)-i)/n by ring,
    show (1:ℝ)-(w:ℝ)/n-(i:ℝ)/n=((n:ℝ)-w-i)/n by field_simp <;> ring,
    show (1:ℝ)-(i:ℝ)/n+(1:ℝ)/n=((n:ℝ)-i+1)/n by field_simp <;> ring]
  unfold scale at hh ⊢
  field_simp at hh ⊢
  linarith only [hh]

theorem down_normal (hi : i+1 ≤ w) :
    (n:ℝ)*step hn (scale n) (i+1) i = downRate ((w:ℝ)/n) ((i:ℝ)/n) (1/n) := by
  have h : (2:ℝ)*(i+1) ≤ n := by exact_mod_cast (show 2*(i+1) ≤ n by omega)
  have h₁ : 0 < (n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have h₂ : 0 < (n:ℝ)-2*i := by linarith
  have h₃ : 0 < (n:ℝ)-2*i-1 := by linarith
  rw [downRate,show (1:ℝ)-2*((i:ℝ)/n)=((n:ℝ)-2*i)/n by field_simp <;> ring,
    show ((n:ℝ)-2*i)/n-(1:ℝ)/n=((n:ℝ)-2*i-1)/n by ring]
  have hh := down_eq hn hi (scale n)
  rw [show (w:ℝ)/n-(i:ℝ)/n=((w:ℝ)-i)/n by ring,
    show (1:ℝ)-(w:ℝ)/n-(i:ℝ)/n=((n:ℝ)-w-i)/n by field_simp <;> ring,
    show (i:ℝ)/n+(1:ℝ)/n=((i:ℝ)+1)/n by ring]
  unfold scale at hh ⊢
  field_simp at hh ⊢
  linarith only [hh]

theorem three_step (x : Slice n w) (a : ℝ) (hi : 0 < i) (hw : i+1 ≤ w) :
    step hn a i (i-1)+step hn a i i+step hn a i (i+1) = 1 := by
  have hs : {i-1,i,i+1} ⊆ range (w+1) := by
    intro j hj
    simp at hj
    rw [mem_range]
    omega
  have hh : (∑ j ∈ ({i-1,i,i+1} : Finset ℕ), step hn a i j) = ∑ j ∈ range (w+1), step hn a i j := by
    refine sum_subset hs ?_
    intro j hj hj'
    rw [mem_range] at hj
    simp at hj'
    exact step_far hn a (by omega) (by omega) (by omega)
  rw [sum_insert (by simp; omega),sum_insert (by simp),sum_singleton,
    step_sum hn a (by omega) x] at hh
  rwa [add_assoc]

end
open Lean Elab Command in
run_cmd do
  for result in #[``up_normal,``down_normal,``three_step] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
