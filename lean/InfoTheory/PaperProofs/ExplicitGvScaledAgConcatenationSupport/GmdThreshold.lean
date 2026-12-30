import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push
import Lean.Util.CollectAxioms

/-! Forney's threshold sweep for known inner and outer distance bounds. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Thresholds below the reliability keep the hard decision. Its outer
decoding cost is two for a wrong symbol, zero for a correct symbol, and one
for an erasure. -/
def gmdCoordinateCost (distance hardDistance threshold : ℕ) (wrong : Bool) : ℕ :=
  if threshold < distance - 2 * hardDistance then (if wrong then 2 else 0) else 1

/-- The sum of the error-and-erasure costs over the `distance` integer
thresholds is bounded by twice the actual number of binary errors. -/
theorem gmdCoordinateCost_sum_le (distance hardDistance errors : ℕ) (wrong : Bool)
    (hNearest : hardDistance ≤ errors)
    (hWrong : wrong = true → distance ≤ hardDistance + errors) :
    ∑ threshold ∈ range distance, gmdCoordinateCost distance hardDistance threshold wrong ≤
      2 * errors := by
  let r := distance - 2 * hardDistance
  have hr : r ≤ distance := Nat.sub_le _ _
  have hKeep : (range distance).filter (· < r) = range r := by
    ext j
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun hj => ⟨hj.trans_le hr, hj⟩⟩
  have hDrop : ((range distance).filter fun j => ¬j < r).card = distance - r := by
    have hCount := card_filter_add_card_filter_not (s := range distance) (· < r)
    rw [hKeep, card_range, card_range] at hCount
    omega
  change ∑ j ∈ range distance, (if j < r then (if wrong then 2 else 0) else 1) ≤ _
  rw [sum_ite, hKeep, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_range, hDrop, mul_one]
  cases wrong
  · simp only [Bool.false_eq_true, ite_false, mul_zero, zero_add]
    change distance - (distance - 2 * hardDistance) ≤ 2 * errors
    rw [Nat.sub_sub_eq_min]
    exact (min_le_right _ _).trans (Nat.mul_le_mul_left 2 hNearest)
  · simp only [ite_true]
    have hTriangle := hWrong rfl
    change (distance - 2 * hardDistance) * 2 + (distance - (distance - 2 * hardDistance)) ≤ _
    by_cases h : 2 * hardDistance ≤ distance
    · rw [Nat.sub_sub_self h]
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : distance ≤ 2 * hardDistance)]
      simp only [zero_mul, Nat.sub_zero, zero_add]
      omega

/-- When the received word lies inside half the concatenated distance, one of
the swept thresholds has outer errors plus erasures within the decoder radius.
The index set consists of the blocks that were not already erased. -/
theorem gmd_exists_threshold {ι : Type*} (blocks : Finset ι)
    {distance outerDistance : ℕ}
    (hardDistance errors : ι → ℕ) (wrong : ι → Bool)
    (hNearest : ∀ i ∈ blocks, hardDistance i ≤ errors i)
    (hWrong : ∀ i ∈ blocks, wrong i = true → distance ≤ hardDistance i + errors i)
    (hRadius : 2 * (∑ i ∈ blocks, errors i) < distance * outerDistance) :
    ∃ threshold < distance,
      (∑ i ∈ blocks, gmdCoordinateCost distance (hardDistance i) threshold (wrong i)) < outerDistance := by
  have hSum : (∑ j ∈ range distance,
      ∑ i ∈ blocks, gmdCoordinateCost distance (hardDistance i) j (wrong i)) ≤
        2 * (∑ i ∈ blocks, errors i) := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun i hi => gmdCoordinateCost_sum_le distance (hardDistance i) (errors i)
      (wrong i) (hNearest i hi) (hWrong i hi)
  by_contra! hAll
  have hLower : distance * outerDistance ≤ (∑ j ∈ range distance,
      ∑ i ∈ blocks, gmdCoordinateCost distance (hardDistance i) j (wrong i)) := by
    calc
      _ = ∑ _j ∈ range distance, outerDistance := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun j hj => hAll j (mem_range.mp hj)
  exact (not_le_of_gt hRadius) (hLower.trans hSum)

/-- Scan the integer thresholds in order and accept the first outer-decoder
reply whose re-encoding meets the received-word distance test. -/
def gmdSweep {Message : Type*} (distance : ℕ) (decode : ℕ → Option Message)
    (accept : Message → Bool) : Option Message :=
  (List.range distance).findSome? fun j => (decode j).filter accept

/-- The sweep recovers the transmitted message under the outer decoder's
errors-and-erasures guarantee and uniqueness of the distance test. -/
theorem gmdSweep_recovers {ι Message : Type*} (blocks : Finset ι)
    {distance outerDistance : ℕ} (hardDistance errors : ι → ℕ) (wrong : ι → Bool)
    (hNearest : ∀ i ∈ blocks, hardDistance i ≤ errors i)
    (hWrong : ∀ i ∈ blocks, wrong i = true → distance ≤ hardDistance i + errors i)
    (hRadius : 2 * (∑ i ∈ blocks, errors i) < distance * outerDistance)
    (decode : ℕ → Option Message) (accept : Message → Bool) (sent : Message)
    (hDecode : ∀ j < distance,
      (∑ i ∈ blocks, gmdCoordinateCost distance (hardDistance i) j (wrong i)) < outerDistance →
      decode j = some sent)
    (hAccept : accept sent = true) (hUnique : ∀ msg, accept msg = true → msg = sent) :
    gmdSweep distance decode accept = some sent := by
  obtain ⟨j, hj, hjGood⟩ := gmd_exists_threshold blocks hardDistance errors wrong hNearest hWrong hRadius
  have hjReply : (decode j).filter accept = some sent := by simp [hDecode j hj hjGood, hAccept]
  unfold gmdSweep
  generalize hResult : (List.range distance).findSome? (fun i => (decode i).filter accept) = result
  cases result with
  | none =>
      have hNone := List.findSome?_eq_none_iff.mp hResult j (List.mem_range.mpr hj)
      simp [hjReply] at hNone
  | some msg =>
      obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hResult
      have hAccepted : accept msg = true := by
        cases h : decode i with
        | none => simp [h] at hi
        | some reply =>
            by_cases hr : accept reply = true <;> simp_all [Option.filter]
      rw [hUnique msg hAccepted]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``gmdCoordinateCost, ``gmdCoordinateCost_sum_le, ``gmd_exists_threshold,
      ``gmdSweep, ``gmdSweep_recovers] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
