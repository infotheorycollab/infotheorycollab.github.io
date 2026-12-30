import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessMaximum
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingBounds

/-! Theorem 3(2). At zero warden variance the likelihood-union test
detects every codeword above its weight cutoff with certainty. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def fixedKeyMeasure (B : DMC Bool Y) (W : DMC Bool Z) (ε : ℝ) (n : ℕ)
    (cover : ProbDist (Fin n → Z) → Prop) (M K : ℕ) : Prop :=
  ∃ (hM : 0 < M) (hK : 0 < K)
    (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M),
    letI : Nonempty (Fin K × Fin M) := ⟨⟨⟨0, hK⟩, ⟨0, hM⟩⟩⟩
    (∀ s m, (∑ y, if dec s y ≠ m then (B.power n).trans (enc s m) y else 0) ≤ ε) ∧
    cover (codebookWardenLaw W ProbDist.uniform (fun a : Fin K × Fin M => enc a.1 a.2))

theorem equalZero_log (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hv : binaryVariance W = 0) (x : Fin n → Bool) (z : Fin n → Z)
    (hz : (W.power n).trans x z ≠ 0) :
    log ((W.power n).trans x z / (iidDist (dmcRow W false) n).pmf z) =
      klNats (dmcRow W true) (dmcRow W false) * (binaryWeight x : ℝ) := by
  let Q := dmcRow W false
  let P := dmcRow W true
  let R := fun i => dmcRow W (x i)
  have hl := trueWord_log Q R hw z hz
  have he (i : Fin n) : trueRowLog Q (R i) (z i) =
      klNats P Q * (if x i then (1:ℝ) else 0) := by
    have hp : W.trans (x i) (z i) ≠ 0 := fun h => hz (prod_eq_zero (mem_univ i) h)
    unfold R
    cases hi : x i with
    | false =>
      rw [trueRowLog,show dmcRow W false = Q from rfl,div_self
        (show Q.pmf (z i) ≠ 0 from (hw _).ne'),log_one]
      simp
    | true =>
      rw [hi] at hp
      have h : trueRowVar Q P = 0 := hv
      have hh := (sum_eq_zero_iff_of_nonneg (s := univ)
        (f := fun y => P.pmf y * (trueRowLog Q P y - trueRowMean Q P)^2)
        (fun y _ => mul_nonneg (P.nonneg y) (sq_nonneg _))).mp h (z i) (mem_univ _)
      have he' := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hp))
      simp only [ite_true,mul_one]
      exact he'.trans (trueRowMean_kl Q P)
  simp_rw [he,← mul_sum] at hl
  simp only [sum_boole] at hl
  simp only [binaryWeight,Fintype.card_subtype]
  exact hl

theorem equalZero_union (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hv : binaryVariance W = 0) {I : Type*} [Fintype I] [Nonempty I]
    (enc : I → Fin n → Bool) (d : ℝ) (i : I)
    (hi : log (Fintype.card I) + d <
      klNats (dmcRow W true) (dmcRow W false) * (binaryWeight (enc i) : ℝ)) :
    let Q := fun j => dmcRow (W.power n) (enc j)
    let N := iidDist (dmcRow W false) n
    eventMass (Q i) (likelihoodUnion Q N d) = 1 := by
  intro Q N
  have hp (z) : 0 < N.pmf z := by
    change 0 < ∏ i, W.trans false (z i)
    exact prod_pos fun _ _ => hw _
  rw [eventMass, likelihoodUnion,sum_filter,← (Q i).sum_one]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : (Q i).pmf z = 0
  · simp [hz]
  refine ite_eq_left ⟨i,?_⟩
  have hl : log (Fintype.card I) + d < log ((Q i).pmf z / N.pmf z) :=
    hi.trans_eq (equalZero_log W hw hv (enc i) z hz).symm
  have ht := Real.exp_lt_exp.mpr hl
  rw [Real.exp_add,Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos),Real.exp_log
    (div_pos (lt_of_le_of_ne ((Q i).nonneg z) (Ne.symm hz)) (hp z))] at ht
  exact (lt_div_iff₀ (hp z)).mp ht

end
open Lean in
run_cmd do
  for decl in [``fixedKeyMeasure,``equalZero_log,``equalZero_union] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
