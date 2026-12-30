import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaKernel
import Lean.Util.CollectAxioms

/-! The joint-busy state space of two unit-access queues has no departure
transitions. This is the exceptional boundary of the CT silence-tilt argument. -/

open MeasureTheory Finset unitInterval
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- When two distinct unit-access queues are occupied, all departure
intensities vanish. Arrivals preserve the joint-busy condition. -/
theorem aloha_ct_two_unit_busy_no_departure {m : ℕ} (p₁ : I) (p : Fin m → I)
    (q : AlohaCTState m) {i j : Fin m} (hij : i ≠ j)
    (hpi : (p i : ℝ) = 1) (hpj : (p j : ℝ) = 1) (hqi : 0 < q i) (hqj : 0 < q j)
    (k : Fin m) :
    (generalAlohaBitLaw p₁ p).real {b | generalAlohaDeparture id k (q, b) = 1} = 0 := by
  rw [aloha_ct_departure_rate]
  have hi : ordinaryAlohaSilence p q i = 0 := by
    simp [ordinaryAlohaSilence, Nat.ne_of_gt hqi, hpi]
  have hj : ordinaryAlohaSilence p q j = 0 := by
    simp [ordinaryAlohaSilence, Nat.ne_of_gt hqj, hpj]
  have hp : (∏ l ∈ univ.erase k, ordinaryAlohaSilence p q l) = 0 := by
    by_cases hik : i = k
    · exact Finset.prod_eq_zero (mem_erase.mpr ⟨fun hjk => hij (hik.trans hjk.symm), mem_univ _⟩) hj
    · exact Finset.prod_eq_zero (mem_erase.mpr ⟨hik, mem_univ _⟩) hi
  rw [hp, mul_zero, mul_zero]

/-- On arrival marks, shared-clock updates preserve both occupied queues. -/
theorem aloha_ct_two_busy_after_arrival {m : ℕ} (q : AlohaCTState m) {i j l : Fin m}
    (hqi : 0 < q i) (hqj : 0 < q j) (b : Bool × (Fin m → Bool)) :
    0 < alohaCTUpdate q (some l, b) i ∧ 0 < alohaCTUpdate q (some l, b) j := by
  constructor
  · exact hqi.trans_le (Nat.le_add_right _ _)
  · exact hqj.trans_le (Nat.le_add_right _ _)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_two_unit_busy_no_departure, ``aloha_ct_two_busy_after_arrival] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
