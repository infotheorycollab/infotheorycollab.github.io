import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTiltHarrisApplication
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaBoundary
import Lean.Util.CollectAxioms

/-! Boundary cases on the communicating class of the physical CT queue
generator. -/

open MeasureTheory Finset unitInterval
open scoped BigOperators NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- A positive-rate edge of the physical birth and death generator. -/
def alohaCTPhysicalEdge {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (q r : AlohaCTState m) : Prop :=
  0 < alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p) q r

private theorem aloha_ct_death_nonneg {m : ℕ} (p₁ : I) (p : Fin m → I)
    (i : Fin m) (q : AlohaCTState m) : 0 ≤ alohaCTOrdinaryDeath p₁ p i q := by
  have hs (k : Fin m) : 0 ≤ ordinaryAlohaSilence p q k ∧ ordinaryAlohaSilence p q k ≤ 1 := by
    unfold ordinaryAlohaSilence
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨sub_nonneg.mpr (p k).2.2, sub_le_self _ (p k).2.1⟩
  exact mul_nonneg (sub_nonneg.mpr p₁.2.2) (mul_nonneg (sub_nonneg.mpr (hs i).2)
    (Finset.prod_nonneg fun k _ => (hs k).1))

private theorem aloha_ct_positive_birth_edge {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (i : Fin m) (q : AlohaCTState m) (hi : 0 < rates i) :
    alohaCTPhysicalEdge rates p₁ p q (alohaCTBirthPoint i q) := by
  let r := alohaCTBirthPoint i q
  let F := fun l => (if alohaCTBirthPoint l q = r then (rates l : ℝ) else 0) +
    (if alohaCTDeathPoint l q = r then alohaCTOrdinaryDeath p₁ p l q else 0)
  have hF (l : Fin m) : 0 ≤ F l := by
    unfold F
    exact add_nonneg (ite_nonneg (rates l).2 le_rfl)
      (ite_nonneg (aloha_ct_death_nonneg p₁ p l q) le_rfl)
  have hiF : (rates i : ℝ) ≤ F i := by
    unfold F
    rw [ite_eq_left rfl]
    exact le_add_of_nonneg_right (ite_nonneg (aloha_ct_death_nonneg p₁ p i q) le_rfl)
  change 0 < ∑ l, F l
  exact (show 0 < (rates i : ℝ) from hi).trans_le
    (hiF.trans (Finset.single_le_sum (fun l _ => hF l) (Finset.mem_univ i)))

private theorem aloha_ct_zero_birth_edge {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (i : Fin m) (hi : rates i = 0) {q r : AlohaCTState m}
    (hq : q i = 0) (h : alohaCTPhysicalEdge rates p₁ p q r) : r i = 0 := by
  by_contra hr
  unfold alohaCTPhysicalEdge alohaCTJumpRate at h
  have hz : (∑ l, ((if alohaCTBirthPoint l q = r then (rates l : ℝ) else 0) +
      (if alohaCTDeathPoint l q = r then alohaCTOrdinaryDeath p₁ p l q else 0))) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    have hd : alohaCTDeathPoint l q ≠ r := by
      intro he
      apply hr
      rw [← he]
      simp [alohaCTDeathPoint, hq]
    rw [ite_eq_right hd, add_zero]
    split_ifs with he
    · have hl : l = i := by
        by_contra hneq
        apply hr
        rw [← he]
        simp [alohaCTBirthPoint, hq, Ne.symm hneq]
      simp only [hl, hi, NNReal.coe_zero]
    · rfl
  exact (ne_of_gt h) hz

/-- A coordinate with no births is empty almost surely in the stationary
law on the class reached from empty. -/
theorem aloha_ct_zero_rate_empty_on_stationary_class {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (i : Fin m) (hi : rates i = 0)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hclass : AlohaCTReachableStationaryClass π (fun j _ => (rates j : ℝ))
      (alohaCTOrdinaryDeath p₁ p)) :
    ∀ᵐ q ∂(π : Measure (AlohaCTState m)), q i = 0 := by
  have hpath (q : AlohaCTState m) (hr : Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) 0 q) :
      q i = 0 := by
    induction hr with
    | refl => rfl
    | tail hpath hstep ih => exact aloha_ct_zero_birth_edge rates p₁ p i hi ih hstep
  refine ae_iff_of_countable.mpr fun q hq => hpath q ((hclass.1 q).mp ?_)
  rw [measureReal_def]
  exact ENNReal.toReal_pos hq (measure_ne_top _ _)

private theorem aloha_ct_unit_pair_closed_edge {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) {i j : Fin m} (hij : i ≠ j)
    (hpi : (p i : ℝ) = 1) (hpj : (p j : ℝ) = 1) {q r : AlohaCTState m}
    (hqi : 0 < q i) (hqj : 0 < q j) (h : alohaCTPhysicalEdge rates p₁ p q r) :
    0 < r i ∧ 0 < r j := by
  have hd (l : Fin m) : alohaCTOrdinaryDeath p₁ p l q = 0 := by
    unfold alohaCTOrdinaryDeath
    rw [← aloha_ct_departure_rate]
    exact aloha_ct_two_unit_busy_no_departure p₁ p q hij hpi hpj hqi hqj l
  by_contra hr
  have hb (l : Fin m) : alohaCTBirthPoint l q ≠ r := by
    intro he
    apply hr
    rw [← he]
    exact ⟨hqi.trans_le (Nat.le_add_right _ _), hqj.trans_le (Nat.le_add_right _ _)⟩
  unfold alohaCTPhysicalEdge alohaCTJumpRate at h
  simp [hb, hd] at h

/-- Two positive-rate unit-access users cannot belong to a stationary
communicating class reached from empty. Two successive birth edges
reach a joint-busy state, and every later edge stays in that set. -/
theorem aloha_ct_two_unit_positive_rates_incompatible {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) {i j : Fin m} (hij : i ≠ j)
    (hpi : (p i : ℝ) = 1) (hpj : (p j : ℝ) = 1) (hi : 0 < rates i) (hj : 0 < rates j)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hclass : AlohaCTReachableStationaryClass π (fun l _ => (rates l : ℝ))
      (alohaCTOrdinaryDeath p₁ p)) :
    False := by
  let q₁ := alohaCTBirthPoint i (0 : AlohaCTState m)
  let q₂ := alohaCTBirthPoint j q₁
  have hr : Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) 0 q₂ :=
    (Relation.ReflTransGen.single (aloha_ct_positive_birth_edge rates p₁ p i 0 hi)).tail
      (aloha_ct_positive_birth_edge rates p₁ p j q₁ hj)
  have hq₁ : 0 < q₁ i := by simp [q₁, alohaCTBirthPoint]
  have hq₂i : 0 < q₂ i := hq₁.trans_le (Nat.le_add_right _ _)
  have hq₂j : 0 < q₂ j := by simp [q₂, alohaCTBirthPoint]
  have hp (r : AlohaCTState m)
      (hpath : Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) q₂ r) :
      0 < r i ∧ 0 < r j := by
    induction hpath with
    | refl => exact ⟨hq₂i, hq₂j⟩
    | tail hpath hstep ih =>
      exact aloha_ct_unit_pair_closed_edge rates p₁ p hij hpi hpj ih.1 ih.2 hstep
  exact (Nat.lt_irrefl 0) ((hp 0 (hclass.2 q₂ hr)).1)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_zero_rate_empty_on_stationary_class, ``aloha_ct_two_unit_positive_rates_incompatible] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
