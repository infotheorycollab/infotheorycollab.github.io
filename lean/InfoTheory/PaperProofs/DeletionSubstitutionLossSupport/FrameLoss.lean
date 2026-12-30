import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameBound
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
variable {α : Type} [Fintype α] {n h : ℕ} [NeZero h] {ρ q μ R : ℝ}
variable (hr : ρ ∈ Interior) (hq : q ∈ Interior)
noncomputable section

def retained (u : Word n) (f : α → Word n) := fun i => extract u (f i)

def avgEnergy (P : ProbDist α) (f : α → Word n) :=
  ∑ u, (masks hq n).pmf u * energyAt hr P (retained u f)

def avgPenalty (P : ProbDist α) (Q : ∀ j, Guess α (h*j-h)) (f : α → Word n) :=
  (∑ r : Fin h, ∑ u, (masks hq n).pmf u * penaltyAt hr P Q r (retained u f))/h

theorem frame_reindex (P : ProbDist α) (f : α → Word n) (A : BlockTest P n h) :
    gain hr hq P f (localGain A) =
      ∑ r : Fin h, ∑ u, (masks hq n).pmf u * ∑ i, P.pmf i *
        ∑ y, (row hr (extract u (f i))).pmf y * frameRate A r i y := by
  have he (i : α) : observe hr hq (f i) (localGain A i) =
      ∑ r : Fin h, ∑ u, (masks hq n).pmf u *
        ∑ y, (row hr (extract u (f i))).pmf y * frameRate A r i y := by
    rw [observe,masks_first hr hq (f i) (fun z => localGain A i (unpack z)),Finset.sum_comm
      (s := (Finset.univ : Finset (Fin h)))]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.mul_sum,Finset.sum_comm]
    apply congrArg
    apply Finset.sum_congr rfl
    intro y _
    dsimp only
    rw [unpack_padded (List.ofFn y) (by simpa using count_le u)]
    simp [localGain,frameRate,Finset.mul_sum]
  rw [gain]
  simp_rw [he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem frame_one (P : ProbDist α) (Q : ∀ j, Guess α (h*j-h)) (f : α → Word n)
    (hR : 0 < R) (hv : n*q*(1-q) ≤ R^2) (hμ : 2+R/h ≤ μ) (r : Fin h) :
    let A := matched (n := n) P Q (show 0 < μ by exact lt_of_lt_of_le (by positivity) hμ) ⌊n*q/h⌋₊
    (n*q-2*h)*revealed ρ - log (2*exp 1*(1+μ)) -
      (∑ u, (masks hq n).pmf u * penaltyAt hr P Q r (retained u f)) - avgEnergy hr hq P f ≤
      ∑ u, (masks hq n).pmf u * ∑ i, P.pmf i *
        ∑ y, (row hr (extract u (f i))).pmf y * frameRate A r i y := by
  have ht : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hi := prefix_log_bound hq hR hv hμ r
  refine le_trans ?_ (Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (frame_bound hr P Q r (retained u f) ht ⌊n*q/h⌋₊)
      ((masks hq n).nonneg u))
  simp only [avgEnergy,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← mul_assoc ((masks hq n).pmf _) _ (revealed ρ),← Finset.sum_mul,
    ProbDist.sum_one,one_mul,count_mean]
  simp only [mul_add] at hi
  linarith

theorem frame_loss (hn : 0 < n) (P : ProbDist α) (Q : ∀ j, Guess α (h*j-h)) (f : α → Word n)
    (hR : 0 < R) (hv : n*q*(1-q) ≤ R^2) (hμ : 2+R/h ≤ μ) :
    n*q*(revealed ρ - capacity ρ q) ≤ avgEnergy hr hq P f + avgPenalty hr hq P Q f +
      log (2*exp 1*(1+μ)) + 2*h*revealed ρ := by
  have ht : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  let A := matched (n := n) P Q ht ⌊n*q/h⌋₊
  have hh := block_test_capacity hr hq hn f A
  rw [frame_reindex] at hh
  have he := (Finset.sum_le_sum (s := Finset.univ) fun r _ =>
    frame_one hr hq P Q f hR hv hμ r).trans hh
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at he
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold avgPenalty
  simp only [mul_add,mul_div_cancel₀ _ hp.ne']
  simp only [mul_add] at he
  linarith

end

run_cmd do
  for result in #[``frame_reindex, ``frame_one, ``frame_loss] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
