import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Fourth

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
open Real InfoTheory Quadratic
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (P : ProbDist (Outcome ι)) (ρ : ℝ) {f : Fn ι}

theorem square_decomposition (f : Fn ι) (S : Finset ι) :
    moment (mix P ρ S f) 2 = moment (centered P ρ S f) 2 + base P f ^ 2 := by
  have h (y : Outcome ι) : centered P ρ S f y ^ 2 = mix P ρ S f y ^ 2 -
      (2*base P f) * mix P ρ S f y + base P f ^ 2 := by unfold centered; ring
  have he := mix_mean P ρ f S
  unfold mean at he
  simp only [moment,mean,h,avg_add,avg_sub,avg_mul,avg_const,he]
  ring

theorem centered_empty (f : Fn ι) : centered P ρ ∅ f = fun _ => 0 := by
  funext y
  simp [centered,mix,base]

theorem centered_null (f : Fn ι) (hf : base P f = 0) (S : Finset ι) :
    centered P ρ S f = mix P ρ S f := by
  funext y
  simp [centered,hf]

theorem fourth_null (S : Finset ι) (hf : ∀ w, |f w| ≤ 1)
    (hz : ∀ i, base P (tilted f i) = 0) (hs : (S.card:ℝ)*ρ^2 ≤ 1) :
    Fourth (centered P ρ S f) (9*exp 3*(S.card*ρ^2)^2) := by
  induction S using Finset.induction_on with
  | empty => simp [centered_empty,Fourth,moment,mean,avg_const]

  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hs ⊢
    have ht : (S.card:ℝ)*ρ^2 ≤ 1 := by nlinarith
    have hh := fourth_center P ρ S (tilt_bound hf i) ht
    rw [centered_null P ρ _ (hz i)] at hh
    apply ((ih ht).step hh (center_step P ρ f hi)).mono
    linarith [show 0 ≤ exp 3 * (S.card:ℝ) * ρ^4 by positivity,
      show 0 ≤ exp 3 * ρ^4 by positivity]

theorem first_error (S : Finset ι) (hf : ∀ w, |f w| ≤ 1)
    (hs : (S.card:ℝ)*ρ^2 ≤ 1) :
    |moment (centered P ρ S f) 2 - ρ^2 * ∑ j ∈ S, base P (tilted f j)^2| ≤
      3*exp 3*(S.card*ρ^2)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [centered_empty,moment,mean,avg_const]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hs ⊢
    have ht : (S.card:ℝ)*ρ^2 ≤ 1 := by nlinarith
    have hh := (fourth_center P ρ S (tilt_bound hf i) ht).second
    rw [step_sq (center_step P ρ f hi),square_decomposition,Finset.sum_insert hi]
    have ha := abs_le.mp (ih ht)
    have hv := mul_le_mul_of_nonneg_left hh (sq_nonneg ρ)
    have h0 := mul_nonneg (sq_nonneg ρ) (moment_sq (centered P ρ S (tilted f i)))
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2,show 0 ≤ exp 3 * (S.card:ℝ) * ρ^4 by positivity,
      show 0 ≤ exp 3 * ρ^4 by positivity]

run_cmd do
  for result in #[``square_decomposition, ``centered_empty, ``centered_null, ``fourth_null, ``first_error] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
