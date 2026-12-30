import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SpectrumCharge

/-! Additive pair bounds allowing the removal of arbitrary crowded outputs.
The truncation loss counts pairs, rather than just the number of removed outputs. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
noncomputable section
namespace Spectrum
variable {M n : ℕ} {p : ℝ}

def pairMass (C : Fin M → Word n) (r : ℕ) (y : Word n) : ℝ :=
  (sphere C y r).card * ((sphere C y r).card - 1 : ℝ)

theorem ordered_distinct (S : Finset (Fin M)) :
    (∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else 1 : ℝ)) = S.card * (S.card - 1 : ℝ) := by
  have he (i) (hi : i ∈ S) :
      (∑ j ∈ S, (if i = j then 0 else 1 : ℝ)) = (S.card:ℝ)-1 := by
    have hh (j : Fin M) : (if i=j then 0 else 1 : ℝ) = 1-(if i=j then 1 else 0) := by
      split <;> simp
    simp [hh,Finset.sum_sub_distrib,hi]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]

theorem total_mass (C : Fin M → Word n) (r : ℕ) :
    (∑ y, pairMass C r y) = pairSum C (fun d => (commonCount n r d : ℝ)) := by
  let f := fun (y : Word n) i j => if i=j then (0:ℝ) else
    if y ∈ commonOutputs (C i) (C j) r then 1 else 0
  have hz (y) : pairMass C r y = ∑ i, ∑ j, f y i j := by
    rw [pairMass,← ordered_distinct]
    unfold sphere
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : wordDistance (C i) y = r
    · simp only [hi,↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i=j <;> by_cases hj : wordDistance (C j) y = r <;>
        simp [f,h,commonOutputs,hi,hj]
    · simp [hi,f,commonOutputs]
  have he (i j) : (∑ y, f y i j) =
      if i=j then 0 else (commonCount n r (wordDistance (C i) (C j)) : ℝ) := by
    by_cases h : i=j
    · simp [f,h]
    simp only [f,ite_eq_right h,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,common_count,mul_one]
  simp_rw [hz]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => he i j

theorem sparse_charge (hp : 0 ≤ p ∧ p ≤ 1) (C : Fin M → Word n)
    (dec : Word n → Fin M) (r : ℕ) (L : ℝ) (hL : 0 ≤ L) (A : Finset (Word n))
    (hl : ∀ y ∈ A, ((sphere C y r).card:ℝ) ≤ L) :
    (pairSum C (fun d => (commonCount n r d : ℝ)) - ∑ y ∈ Aᶜ, pairMass C r y) *
      weight p n r ≤ L * ∑ y, errorAt p C y (dec y) := by
  rw [← total_mass,← Finset.sum_add_sum_compl A,add_sub_cancel_right,Finset.sum_mul,Finset.mul_sum]
  have hw : 0 ≤ weight p n r := mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)
  have he (y : Word n) : 0 ≤ errorAt p C y (dec y) :=
    le_trans (mul_nonneg (Nat.cast_nonneg _) hw) (errors_of_list hp C y r (dec y))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    (fun y _ _ => mul_nonneg hL (he y)))
  refine Finset.sum_le_sum fun y hy => ?_
  let S := sphere C y r
  have hcard : (S.card:ℝ)-1 ≤ ((S.erase (dec y)).card:ℝ) := by
    rw [sub_le_iff_le_add]
    have h : S.card ≤ (S.erase (dec y)).card + 1 := by
      by_cases hu : dec y ∈ S
      · rw [Finset.card_erase_of_mem hu]; omega
      rw [Finset.erase_eq_of_notMem hu]; omega
    exact_mod_cast h
  rw [pairMass,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcard hw).trans
    (errors_of_list hp C y r (dec y))) (Nat.cast_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right (hl y hy) (he y))

end Spectrum
end
open Lean Elab Command Spectrum in
run_cmd do
  for result in #[``ordered_distinct,``total_mass,``sparse_charge] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
