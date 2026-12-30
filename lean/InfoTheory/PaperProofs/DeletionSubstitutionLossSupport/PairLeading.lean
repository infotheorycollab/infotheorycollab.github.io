import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Leading

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
open Real InfoTheory Quadratic
variable {ι : Type} [Fintype ι]
variable [LinearOrder ι] (P : ProbDist (Outcome ι))

noncomputable def correlation (i j : ι) := base P (fun w => sign (w i)*sign (w j))
noncomputable def ordered (i j : ι) := if i < j then correlation P i j ^ 2 else 0
noncomputable def pairSum (S : Finset ι) := ∑ i ∈ S, ∑ j ∈ S, ordered P i j

theorem ordered_pair {i j : ι} (h : i ≠ j) :
    ordered P i j + ordered P j i = correlation P i j ^ 2 := by
  have hc : correlation P j i = correlation P i j := by
    unfold correlation
    congr 1
    funext w
    exact mul_comm _ _
  rcases lt_or_gt_of_ne h with ht|ht
  · simp [ordered,ht,ht.not_gt]
  simp [ordered,ht,ht.not_gt,hc]

theorem pair_insert {S : Finset ι} {i : ι} (hi : i ∉ S) :
    pairSum P (insert i S) = pairSum P S + ∑ j ∈ S, correlation P i j ^ 2 := by
  simp only [pairSum,Finset.sum_insert hi,Finset.sum_add_distrib]
  have h : ∑ j ∈ S, correlation P i j ^ 2 =
      ∑ j ∈ S, (ordered P i j + ordered P j i) :=
    Finset.sum_congr rfl fun j hj => (ordered_pair P (by rintro rfl; contradiction)).symm
  rw [h,Finset.sum_add_distrib,show ordered P i i = 0 by simp [ordered]]
  ring

def Unbiased := ∀ i, base P (tilted (fun _ => 1) i) = 0

theorem second_error (ρ : ℝ) (hz : Unbiased P) (S : Finset ι)
    (hs : (S.card:ℝ)*ρ^2 ≤ 1) :
    |moment (centered P ρ S (fun _ => 1)) 2 - ρ^4*pairSum P S| ≤
      3*exp 3*(S.card*ρ^2)^3 := by
  induction S using Finset.induction_on with
  | empty => simp [centered_empty,moment,mean,avg_const,pairSum]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hs ⊢
    have ht : (S.card:ℝ)*ρ^2 ≤ 1 := by nlinarith
    let g := tilted (fun _ : Outcome ι => (1:ℝ)) i
    have he (j : ι) : base P (tilted g j) = correlation P i j := by
      unfold correlation
      congr 1
      funext w
      simp [g,tilted]
    have hh := first_error P ρ S (f := g) (tilt_bound (by simp) i) ht
    simp_rw [he,centered_null P ρ g (hz i)] at hh
    rw [step_sq (center_step P ρ _ hi),pair_insert P hi]
    have ha := abs_le.mp (ih ht)
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 (sq_nonneg ρ)
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hh).2 (sq_nonneg ρ)
    unfold g at h1 h2
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2,show 0 ≤ exp 3 * (S.card:ℝ)^2 * ρ^6 by positivity,
      show 0 ≤ exp 3 * (S.card:ℝ) * ρ^6 by positivity,show 0 ≤ exp 3 * ρ^6 by positivity]

run_cmd do
  for result in #[``ordered_pair, ``pair_insert, ``second_error] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
