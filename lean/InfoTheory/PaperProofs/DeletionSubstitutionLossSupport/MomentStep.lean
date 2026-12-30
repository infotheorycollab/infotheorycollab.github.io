import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Walsh

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
open Real InfoTheory Quadratic
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {ρ : ℝ} {i : ι} {S : Finset ι} {f g h : Fn ι}

structure Step (ρ : ℝ) (i : ι) (f g h : Fn ι) : Prop where
  pos (y : Outcome ι) : h y = f y + ρ*sign (y i)*g y
  neg (y : Outcome ι) : h (Quadratic.flip i y) = f y - ρ*sign (y i)*g y

theorem mix_step (P : ProbDist (Outcome ι)) (ρ : ℝ) (f : Fn ι) (hi : i ∉ S) :
    Step ρ i (mix P ρ S f) (mix P ρ S (tilted f i)) (mix P ρ (insert i S) f) := by
  refine ⟨mix_insert P ρ f hi,?_⟩
  intro y
  simp only [mix_insert P ρ f hi,mix_flip P ρ _ hi]
  have he : sign (Quadratic.flip i y i) = -sign (y i) := by
    cases h : y i <;> simp [Quadratic.flip,sign,h]
  rw [he]
  ring

theorem center_step (P : ProbDist (Outcome ι)) (ρ : ℝ) (f : Fn ι) (hi : i ∉ S) :
    Step ρ i (centered P ρ S f) (mix P ρ S (tilted f i)) (centered P ρ (insert i S) f) := by
  have hm := mix_step P ρ f hi
  constructor <;> intro y <;> unfold centered
  · rw [hm.pos]; ring
  rw [hm.neg]; ring

noncomputable def moment (f : Fn ι) (k : ℕ) := mean fun y => f y ^ k

theorem moment_sq (f : Fn ι) : 0 ≤ moment f 2 := by
  unfold moment mean avg
  exact Finset.sum_nonneg fun y _ => mul_nonneg (weight_nonneg _ y) (sq_nonneg _)

theorem step_sq (hs : Step ρ i f g h) :
    moment h 2 = moment f 2 + ρ^2 * moment g 2 := by
  have he (y : Outcome ι) : (h y ^ 2 + h (Quadratic.flip i y) ^ 2)/2 =
      f y^2 + ρ^2 * g y^2 := by
    rw [hs.neg,hs.pos]
    cases hy : y i <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> ring
  unfold moment
  rw [average_flip _ i]
  simp only [he,mean,avg_add,avg_mul]

theorem step_four (hs : Step ρ i f g h) :
    moment h 4 = moment f 4 + 6*ρ^2 * mean (fun y => f y^2 * g y^2) + ρ^4 * moment g 4 := by
  have he (y : Outcome ι) : (h y ^ 4 + h (Quadratic.flip i y) ^ 4)/2 =
      f y^4 + 6*ρ^2 * (f y^2 * g y^2) + ρ^4 * g y^4 := by
    rw [hs.neg,hs.pos]
    cases hy : y i <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> ring
  unfold moment
  rw [average_flip _ i]
  simp only [he,mean,avg_add,avg_mul]

theorem cross_bound (f g : Fn ι) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : moment f 2 ≤ a^2) (hg : moment g 2 ≤ b^2) :
    mean (fun y => f y*g y) ≤ a*b := by
  let p := zeroBias ι
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y => √(weight p y)*f y) (fun y => √(weight p y)*g y)
  have he (y : Outcome ι) : √(weight p y)*f y * (√(weight p y)*g y) = weight p y * (f y*g y) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (weight_nonneg _ _)]
  simp only [he,mul_pow,sq_sqrt (weight_nonneg _ _)] at h
  change mean (fun y => f y*g y)^2 ≤ moment f 2 * moment g 2 at h
  have hh := h.trans (mul_le_mul hf hg (moment_sq g) (sq_nonneg _))
  rw [← mul_pow] at hh
  nlinarith [mul_nonneg ha hb]

run_cmd do
  for result in #[``mix_step, ``center_step, ``moment_sq, ``step_sq, ``step_four, ``cross_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
