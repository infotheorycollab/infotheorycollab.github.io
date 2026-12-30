import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MomentStep

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
open Real InfoTheory Quadratic
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Fourth (f : Fn ι) (a : ℝ) := 0 ≤ a ∧ moment f 4 ≤ a^2

variable {a b ρ : ℝ} {i : ι} {f g h : Fn ι}

theorem Fourth.mono (hf : Fourth f a) (hab : a ≤ b) : Fourth f b :=
  ⟨hf.1.trans hab,hf.2.trans (pow_le_pow_left₀ hf.1 hab 2)⟩

theorem Fourth.squares (hf : Fourth f a) :
    moment (fun y => f y ^ 2) 2 ≤ a^2 := by
  simpa only [moment,← pow_mul,show 2*2=4 by decide] using hf.2

theorem Fourth.second (hf : Fourth f a) : moment f 2 ≤ a := by
  have h := cross_bound (fun y => f y^2) (fun _ => 1)
    hf.1 (by norm_num : (0:ℝ) ≤ 1) hf.squares
    (by simp [moment,mean,avg_const])
  simpa only [moment,mul_one] using h

theorem Fourth.step (hf : Fourth f a) (hg : Fourth g b) (hs : Step ρ i f g h) :
    Fourth h (a + 3*ρ^2*b) := by
  refine ⟨add_nonneg hf.1 (mul_nonneg (by positivity) hg.1),?_⟩
  rw [step_four hs]
  have hh := cross_bound _ _ hf.1 hg.1 hf.squares hg.squares
  linarith [hf.2,mul_le_mul_of_nonneg_left hh (sq_nonneg ρ),
    mul_le_mul_of_nonneg_left hg.2 (by positivity : 0 ≤ ρ^4),
    show 0 ≤ ρ^4*b^2 by positivity]

variable (P : ProbDist (Outcome ι)) (ρ : ℝ)

theorem fourth_mix (S : Finset ι) (hf : ∀ w, |f w| ≤ 1) :
    Fourth (mix P ρ S f) (exp (3*(S.card:ℝ)*ρ^2)) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨(exp_pos _).le,?_⟩
    have he : mix P ρ ∅ f = fun _ => base P f := by funext y; simp [mix,base]
    rw [he]
    simpa [moment,mean,avg_const,←abs_pow,abs_of_nonneg (by positivity : 0 ≤ base P f ^ 4)] using pow_le_one₀ (abs_nonneg (base P f)) (base_bound P hf) (n := 4)
  | @insert i S hi ih =>
    apply ((ih hf).step (ih (tilt_bound hf i)) (mix_step P ρ f hi)).mono
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      show 3*((S.card:ℝ)+1)*ρ^2 = 3*ρ^2 + 3*S.card*ρ^2 by ring,exp_add]
    linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (3*ρ^2))
      (exp_pos (3*S.card*ρ^2)).le]

theorem fourth_center (S : Finset ι) (hf : ∀ w, |f w| ≤ 1)
    (hs : (S.card:ℝ)*ρ^2 ≤ 1) :
    Fourth (centered P ρ S f) (3*exp 3*(S.card*ρ^2)) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : centered P ρ ∅ f = fun _ => 0 := by funext y; simp [centered,mix,base]
    simp [he,Fourth,moment,mean,avg_const]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hs ⊢
    have ht : (S.card:ℝ)*ρ^2 ≤ 1 := by nlinarith
    have hh := (fourth_mix P ρ S (tilt_bound hf i)).mono
      (exp_le_exp.mpr (show 3*(S.card:ℝ)*ρ^2 ≤ 3 by linarith))
    exact ((ih ht).step hh (center_step P ρ f hi)).mono (by exact le_of_eq (by ring))

run_cmd do
  for result in #[``Fourth.mono, ``Fourth.squares, ``Fourth.second, ``Fourth.step, ``fourth_mix, ``fourth_center] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
