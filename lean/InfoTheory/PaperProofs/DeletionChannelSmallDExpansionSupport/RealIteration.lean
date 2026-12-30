import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LimitRoot

/-! For a strictly positive real kernel, normalization preserves positivity and the constant mean. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
theorem uniform_scale (c : ℂ) (f : α → ℂ) :
    uniform (fun i => c * f i) = c * uniform f := by
  rw [uniform,uniform,← mul_sum,mul_div_assoc]

theorem uniform_plus (f : α → ℂ) : uniform (fun i => 1 + f i) = 1 + uniform f := by
  rw [uniform,uniform,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,add_div,
    div_self (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := α)))]

variable {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2)
include h

theorem iter_normalized (n : ℕ) : uniform (iter K n) = 1 := by
  cases n with
  | zero =>
    simp only [iter,uniform,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := α)))
  | succ n =>
    have hn := iter_bound h n
    apply mul_left_cancel₀ (multiplier_ne h hn)
    rw [← uniform_scale,iter,mul_one]
    simp only [advance_eq h hn]
    exact uniform_plus _

omit h [Nonempty α] in
theorem unit_action {f : α → ℂ} (hf : uniform f = 1) (i : α) :
    1 + action K f i = uniform (fun j => (1 + K i j) * f j) := by
  simp only [action,add_mul,one_mul,uniform,sum_add_distrib,add_div]
  unfold uniform at hf
  rw [hf]

omit h [Nonempty α] in
theorem real_average (f : α → ℝ) :
    uniform (fun i => (f i:ℂ)) = ((∑ i, f i) / Fintype.card α : ℝ) := by
  simp [uniform]

theorem iter_positive {A : α → α → ℝ} (ha : ∀ i j, 0 < A i j)
    (he : ∀ i j, 1 + K i j = A i j) (n : ℕ) :
    ∃ f : α → ℝ, (∀ i, 0 < f i) ∧ ∀ i, iter K n i = f i := by
  induction n with
  | zero => exact ⟨fun _ => 1,fun _ => one_pos,fun i => by simp [iter]⟩
  | succ n ih =>
    obtain ⟨f,hf,hi⟩ := ih
    let g (i : α) := (∑ j, A i j * f j) / Fintype.card α
    have hg (i) : 0 < g i := div_pos
      (sum_pos (fun j _ => mul_pos (ha i j) (hf j)) univ_nonempty) (by positivity)
    have hh (i) : 1 + action K (iter K n) i = (g i:ℂ) := by
      rw [unit_action (iter_normalized h n)]
      simp only [he,hi,← Complex.ofReal_mul]
      exact real_average _
    have hm : multiplier K (iter K n) = ((∑ i, g i) / Fintype.card α : ℝ) := by
      rw [multiplier,← uniform_plus]
      simp only [hh]
      exact real_average _
    refine ⟨fun i => g i / ((∑ j, g j) / Fintype.card α),
      fun i => div_pos (hg i) (div_pos (sum_pos (fun j _ => hg j) univ_nonempty) (by positivity)),?_⟩
    intro i
    rw [iter,advance,hh,hm]
    simp only [Complex.ofReal_div]

open Lean in
run_cmd do
  for nm in #[``uniform_scale,``uniform_plus,``iter_normalized,``unit_action,``real_average,``iter_positive] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
