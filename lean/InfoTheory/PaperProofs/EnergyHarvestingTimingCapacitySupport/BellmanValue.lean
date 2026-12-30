import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanMargin
import Mathlib.Analysis.SpecificLimits.Normed

/-! The continuation supremum in Lemma 1(1), including its two-sided geometric
bound and the Bellman recursion on the actual finite-mean continuations. -/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The contribution of a single edge to the continuation reward. -/
def edgeReward (q : ℝ) (z : ℕ → ℝ) (i j : ℕ) : ℝ :=
  edgeWeight q i j * (Real.log (edgeWeight q i j) + z j)

namespace Continuation

lemma unitStep_edgeWeight (q : ℝ) (i k : ℕ) :
    edgeWeight q ((unitStep i).s k) ((unitStep i).s (k + 1)) =
      (q * xGrid q i) * (1 - q) ^ k := by
  simp only [unitStep, edgeWeight, xGrid, ← Nat.add_assoc, pow_succ, pow_add]
  ring

lemma unitStep_weight_hasSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i : ℕ) :
    HasSum (fun k => edgeWeight q ((unitStep i).s k) ((unitStep i).s (k + 1)))
      (xGrid q i) := by
  simp_rw [unitStep_edgeWeight]
  convert (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - q)
    (by linarith : 1 - q < 1)).mul_left (q * xGrid q i) using 1
  field_simp [hq0.ne']; ring

lemma unitStep_mean_hasSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i : ℕ) :
    HasSum (fun k => ((unitStep i).s (k + 1) : ℝ) *
      edgeWeight q ((unitStep i).s k) ((unitStep i).s (k + 1)))
      (xGrid q i * ((i : ℝ) + 1 / q)) := by
  have hgeom := hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - q)
    (by linarith : 1 - q < 1)
  have hweighted := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖1 - q‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  have hsum := ((hgeom.mul_left ((i : ℝ) + 1)).add hweighted).mul_left (q * xGrid q i)
  convert hsum using 1
  · ext k
    rw [unitStep_edgeWeight]
    simp only [unitStep, Nat.cast_add, Nat.cast_one]
    ring
  · field_simp [hq0.ne']; ring

lemma finiteMean_tail {q : ℝ} {i : ℕ} (C : Continuation i) :
    C.tail.FiniteMean q ↔ C.FiniteMean q := by
  unfold FiniteMean tail
  exact summable_nat_add_iff (f := fun k : ℕ =>
    (C.s (k + 1) : ℝ) * edgeWeight q (C.s k) (C.s (k + 1))) 1

lemma finiteMean_cons {q : ℝ} {i j : ℕ} (hij : i < j) (C : Continuation j) :
    (C.cons hij).FiniteMean q ↔ C.FiniteMean q := by
  exact ((C.cons hij).finiteMean_tail (q := q)).symm

lemma reward_eq_first_add_tail {q : ℝ} (z : ℕ → ℝ) {i : ℕ} (C : Continuation i)
    (hs : Summable (fun k => edgeReward q z (C.s k) (C.s (k + 1)))) :
    C.reward q z = edgeReward q z i (C.s 1) + C.tail.reward q z := by
  simpa only [reward, edgeReward, tail, C.start_eq, Nat.zero_add] using hs.tsum_eq_zero_add

lemma reward_cons {q : ℝ} (z : ℕ → ℝ) {i j : ℕ} (hij : i < j) (C : Continuation j)
    (hs : Summable (fun k => edgeReward q z (C.s k) (C.s (k + 1)))) :
    (C.cons hij).reward q z = edgeReward q z i j + C.reward q z := by
  have hs' : Summable (fun k => edgeReward q z ((C.cons hij).s k) ((C.cons hij).s (k + 1))) :=
    (summable_nat_add_iff 1).mp hs
  simpa only [reward, edgeReward, cons, tail, C.start_eq] using
    (C.cons hij).reward_eq_first_add_tail z hs'

end Continuation

section Value

variable {q c C₀ : ℝ} {z : ℕ → ℝ}
variable (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
variable (hzlo : ∀ k : ℕ, 1 ≤ k → -c * (k : ℝ) ≤ z k)
variable (hzhi : ∀ k : ℕ, 1 ≤ k → z k ≤ C₀)

include hq0 hq1 in
private lemma rewardSet_nonempty (i : ℕ) :
    Set.Nonempty {v : ℝ | ∃ C : Continuation i, C.FiniteMean q ∧ v = C.reward q z} :=
  ⟨_, Continuation.unitStep i, (Continuation.unitStep_mean_hasSum hq0 hq1 i).summable, rfl⟩

include hq0 hq1 hc hzlo hzhi in
private lemma rewardSet_bddAbove (i : ℕ) :
    BddAbove {v : ℝ | ∃ C : Continuation i, C.FiniteMean q ∧ v = C.reward q z} := by
  refine ⟨(C₀ - aParam q * (i : ℝ)) * xGrid q i, ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  exact continuation_reward_le hq0 hq1 hzhi C
    (continuation_reward_summable hq0 hq1 hc hzlo hzhi C hC)

include hq0 hq1 hc hzlo hzhi in
theorem bellmanV_bounds (i : ℕ) :
    (Real.log q - (aParam q + c) * ((i : ℝ) + 1 / q)) * xGrid q i ≤ bellmanV q z i ∧
      bellmanV q z i ≤ (C₀ - aParam q * (i : ℝ)) * xGrid q i := by
  constructor
  · let C := Continuation.unitStep i
    have hw := Continuation.unitStep_weight_hasSum hq0 hq1 i
    have hm := Continuation.unitStep_mean_hasSum hq0 hq1 i
    have hs := continuation_reward_summable hq0 hq1 hc hzlo hzhi C hm.summable
    have hsLower := (hw.mul_left (Real.log q)).sub (hm.mul_left (aParam q + c))
    have hlower (k : ℕ) :
        Real.log q * edgeWeight q (C.s k) (C.s (k + 1)) -
          (aParam q + c) * ((C.s (k + 1) : ℝ) * edgeWeight q (C.s k) (C.s (k + 1))) ≤
        edgeReward q z (C.s k) (C.s (k + 1)) := by
      have hlog : Real.log (edgeWeight q (C.s k) (C.s (k + 1))) =
          Real.log q - aParam q * ((i : ℝ) + (k : ℝ)) := by
        change Real.log (edgeWeight q ((Continuation.unitStep i).s k)
          ((Continuation.unitStep i).s (k + 1))) = _
        rw [Continuation.unitStep_edgeWeight, Real.log_mul
          (mul_pos hq0 (xGrid_pos hq1 i)).ne' (pow_pos (by linarith) _).ne',
          Real.log_mul hq0.ne' (xGrid_pos hq1 i).ne', Real.log_pow]
        unfold xGrid aParam
        rw [Real.log_pow]
        ring
      have hstep : (C.s (k + 1) : ℝ) = (i : ℝ) + (k : ℝ) + 1 := by
        simp [C, Continuation.unitStep, Nat.cast_add, add_assoc]
      have hpos : 1 ≤ C.s (k + 1) := Nat.succ_le_of_lt
        ((Nat.zero_le (C.s 0)).trans_lt (C.strictMono (Nat.zero_lt_succ k)))
      have hz := hzlo (C.s (k + 1)) hpos
      have ha : 0 < aParam q := by
        unfold aParam
        exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
      have hwpos := edgeWeight_pos hq0 hq1 (C.strictMono (Nat.lt_succ_self k))
      unfold edgeReward
      rw [hlog]
      -- Factor the common positive edge probability.
      calc _ = (Real.log q - (aParam q + c) * (C.s (k + 1) : ℝ)) *
                edgeWeight q (C.s k) (C.s (k + 1)) := by ring
           _ ≤ _ := by
             rw [mul_comm (edgeWeight q (C.s k) (C.s (k + 1)))]
             apply mul_le_mul_of_nonneg_right _ hwpos.le
             rw [hstep] at hz ⊢
             linarith
    have hcompare := hsLower.summable.tsum_le_tsum hlower hs
    rw [hsLower.tsum_eq] at hcompare
    have hbase : C.reward q z ≤ bellmanV q z i :=
      le_csSup (rewardSet_bddAbove hq0 hq1 hc hzlo hzhi i) ⟨C, hm.summable, rfl⟩
    change _ ≤ C.reward q z at hcompare
    linarith
  · exact csSup_le (rewardSet_nonempty hq0 hq1 i) (by
      rintro _ ⟨C, hC, rfl⟩
      exact continuation_reward_le hq0 hq1 hzhi C
        (continuation_reward_summable hq0 hq1 hc hzlo hzhi C hC))

include hq0 hq1 hc hzlo hzhi in
theorem bellmanV_abs_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, |bellmanV q z i| ≤ K * ((1 : ℝ) + i) * xGrid q i := by
  have ha : 0 < aParam q := by
    unfold aParam
    exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  let K := |C₀| + |Real.log q| + (aParam q + c) * (1 + 1 / q)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, fun i => abs_le.mpr ?_⟩
  obtain ⟨hlo, hhi⟩ := bellmanV_bounds hq0 hq1 hc hzlo hzhi i
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hKa : aParam q + c ≤ K := by
    have hprod : 0 ≤ (aParam q + c) * (1 / q) := by positivity
    dsimp [K]
    linarith [abs_nonneg C₀, abs_nonneg (Real.log q)]
  have hKi := mul_le_mul_of_nonneg_right hKa hi
  have hKlog : -Real.log q + (aParam q + c) * (1 / q) ≤ K := by
    dsimp [K]
    linarith [neg_le_abs (Real.log q), abs_nonneg C₀]
  have hKupper : C₀ ≤ K := by
    have hprod : 0 ≤ (aParam q + c) * (1 + 1 / q) := by positivity
    dsimp [K]
    linarith [le_abs_self C₀, abs_nonneg (Real.log q)]
  have hx := (xGrid_pos hq1 i).le
  constructor
  · rw [← neg_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith) hx).trans hlo
  · exact hhi.trans (mul_le_mul_of_nonneg_right
      (by linarith [mul_nonneg ha.le hi, mul_nonneg hK hi]) hx)

include hq0 hq1 hc hzlo hzhi in
private theorem bellmanV_branch_le {i j : ℕ} (hij : i < j) :
    branchF q (bellmanV q z) z j (xGrid q i) ≤ bellmanV q z i := by
  change bellmanV q z j + edgeReward q z i j ≤ _
  apply le_sub_iff_add_le.mp
  apply csSup_le (rewardSet_nonempty hq0 hq1 j)
  rintro _ ⟨C, hC, rfl⟩
  apply le_sub_iff_add_le.mpr
  rw [add_comm, ← C.reward_cons z hij (continuation_reward_summable hq0 hq1 hc hzlo hzhi C hC)]
  exact le_csSup (rewardSet_bddAbove hq0 hq1 hc hzlo hzhi i)
    ⟨C.cons hij, (C.finiteMean_cons hij).mpr hC, rfl⟩

include hq0 hq1 hc hzlo hzhi in
theorem bellmanV_recursion (i : ℕ) :
    bellmanV q z i = sSup {v : ℝ | ∃ j : ℕ, i < j ∧ v = branchF q (bellmanV q z) z j (xGrid q i)} := by
  have hbranch : ∀ j : ℕ, i < j →
      branchF q (bellmanV q z) z j (xGrid q i) ≤ bellmanV q z i :=
    fun _ hij => bellmanV_branch_le hq0 hq1 hc hzlo hzhi hij
  let B := {v : ℝ | ∃ j : ℕ, i < j ∧ v = branchF q (bellmanV q z) z j (xGrid q i)}
  have hB : BddAbove B := ⟨_, by rintro _ ⟨j, hij, rfl⟩; exact hbranch j hij⟩
  refine le_antisymm ?_ (csSup_le ⟨_, i + 1, Nat.lt_succ_self _, rfl⟩ ?_)
  swap
  · rintro _ ⟨j, hij, rfl⟩
    exact hbranch j hij
  apply csSup_le (rewardSet_nonempty hq0 hq1 i)
  rintro _ ⟨C, hC, rfl⟩
  have hij : i < C.s 1 := by simpa [C.start_eq] using C.strictMono Nat.zero_lt_one
  rw [C.reward_eq_first_add_tail z (continuation_reward_summable hq0 hq1 hc hzlo hzhi C hC)]
  have htail : C.tail.reward q z ≤ bellmanV q z (C.s 1) :=
    le_csSup (rewardSet_bddAbove hq0 hq1 hc hzlo hzhi (C.s 1))
      ⟨C.tail, C.finiteMean_tail.mpr hC, rfl⟩
  calc
    _ ≤ branchF q (bellmanV q z) z (C.s 1) (xGrid q i) := by
      change _ ≤ bellmanV q z (C.s 1) + edgeReward q z i (C.s 1)
      linarith
    _ ≤ sSup B := le_csSup hB ⟨C.s 1, hij, rfl⟩

include hq0 hq1 hc hzlo hzhi in
theorem bellmanV_slack_nonneg {i j : ℕ} (hij : i < j) :
    0 ≤ edgeSlack q (bellmanV q z) z i j := by
  exact sub_nonneg.mpr (bellmanV_branch_le hq0 hq1 hc hzlo hzhi hij)

end Value

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for result in [``bellmanV_bounds, ``bellmanV_abs_le, ``bellmanV_recursion, ``bellmanV_slack_nonneg] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
