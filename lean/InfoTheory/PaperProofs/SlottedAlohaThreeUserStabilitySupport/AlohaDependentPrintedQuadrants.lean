import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDependentStationaryQuadrants
import Lean.Util.CollectAxioms

/-! Operational stationary inputs for Proposition 1 under temporally
dependent exogenous arrivals. Neither a queue-length moment nor a
strict stability branch is needed for the stationary rate identities. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open MeasureTheory

local instance : MeasurableSpace (List AlohaQueuePair) := ⊤

/-- The finite-block and one-slot stationary laws of the ordinary pair.
Access words are fresh and independent of the initial queues and the
exogenous arrival block. The joint laws allow arrival dependence on
past arrivals and therefore also on the incumbent queues. -/
structure AlohaDependentPrintedLaw (P : Params3) where
  queueLaw : PMF AlohaQueuePair
  blockLaw : ℕ → PMF (AlohaQueuePair × List AlohaQueuePair)
  block_length : ∀ n z, z ∈ (blockLaw n).support → z.2.length = n
  block_stationary : ∀ n k, k ≤ n →
    (blockLaw n).bind (fun z => (alohaAccessWord P n).map
      (fun B => alohaBlockState z.1 z.2 B k)) = queueLaw
  block_initial : ∀ n, (blockLaw n).map Prod.fst = queueLaw
  block_arrivals_integrable : ∀ n,
    Integrable (fun z => ((z.2.map alohaQueueTotal).sum : ℝ)) (blockLaw n).toMeasure
  block_arrivals_mean_le : ∀ n, (∫ z, ((z.2.map alohaQueueTotal).sum : ℝ) ∂(blockLaw n).toMeasure) ≤
    n * (P.lam2 + P.lam3)
  slotLaw : Measure AlohaMomentSample
  slot_probability : IsProbabilityMeasure slotLaw
  slot_access : slotLaw.map Prod.fst = alohaServiceMeasure P queueLaw
  slot_stationary : slotLaw.map alohaNextQueues = queueLaw.toMeasure
  slot_arrivals2_integrable : Integrable (fun z => (z.2.1 : ℝ)) slotLaw
  slot_arrivals3_integrable : Integrable (fun z => (z.2.2 : ℝ)) slotLaw
  slot_arrivals2_mean : (∫ z, (z.2.1 : ℝ) ∂slotLaw) = P.lam2
  slot_arrivals3_mean : (∫ z, (z.2.2 : ℝ) ∂slotLaw) = P.lam3

namespace AlohaDependentPrintedLaw

variable {P : Params3} (L : AlohaDependentPrintedLaw P)

private theorem raw_quadrant_balance :
    P.a2 = P.p2 * (L.queueLaw.toMeasure.real alohaQuadrant10 +
      L.queueLaw.toMeasure.real alohaQuadrant11) -
        P.p2 * P.p3 * L.queueLaw.toMeasure.real alohaQuadrant11 ∧
    P.a3 = P.p3 * (L.queueLaw.toMeasure.real alohaQuadrant01 +
      L.queueLaw.toMeasure.real alohaQuadrant11) -
        P.p2 * P.p3 * L.queueLaw.toMeasure.real alohaQuadrant11 := by
  let := L.slot_probability
  exact aloha_stationary_joint_quadrant_rate_balance P L.queueLaw L.slotLaw L.slot_access
    L.slot_stationary L.slot_arrivals2_integrable L.slot_arrivals3_integrable
    L.slot_arrivals2_mean L.slot_arrivals3_mean

/-- The stationary offered load is below one packet per slot, because
both queues' transmission coins may be silent together. -/
theorem total_arrival_rate_lt_one (L : AlohaDependentPrintedLaw P) : P.lam2 + P.lam3 < 1 := by
  let m00 := L.queueLaw.toMeasure.real {(0, 0)}
  let m10 := L.queueLaw.toMeasure.real alohaQuadrant10
  let m01 := L.queueLaw.toMeasure.real alohaQuadrant01
  let m11 := L.queueLaw.toMeasure.real alohaQuadrant11
  let C := P.p2 + P.p3 - P.p2 * P.p3
  have h00 : 0 ≤ m00 := measureReal_nonneg
  have h10 : 0 ≤ m10 := measureReal_nonneg
  have h01 : 0 ≤ m01 := measureReal_nonneg
  have h11 : 0 ≤ m11 := measureReal_nonneg
  have hsum : m00 + m10 + m01 + m11 = 1 := aloha_quadrants_total L.queueLaw
  have h2 : P.p2 ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg P.hp3_pos.le (sub_nonneg.mpr P.hp2_lt.le)]
  have h3 : P.p3 ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg P.hp2_pos.le (sub_nonneg.mpr P.hp3_lt.le)]
  have h23 : P.p2 + P.p3 - 2*P.p2*P.p3 ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg P.hp2_pos.le P.hp3_pos.le]
  have hC₀ : 0 ≤ C := P.hp2_pos.le.trans h2
  have hC₁ : C < 1 := by
    dsimp only [C]
    nlinarith only [mul_pos (sub_pos.mpr P.hp2_lt) (sub_pos.mpr P.hp3_lt)]
  obtain ⟨ha2,ha3⟩ := L.raw_quadrant_balance
  change P.a2 = P.p2*(m10+m11)-P.p2*P.p3*m11 at ha2
  change P.a3 = P.p3*(m01+m11)-P.p2*P.p3*m11 at ha3
  have hLoad : P.a2 + P.a3 ≤ C := calc
    _ = P.p2*m10+P.p3*m01+(P.p2+P.p3-2*P.p2*P.p3)*m11 := by rw [ha2,ha3]; ring
    _ ≤ C*m10+C*m01+C*m11 := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right h2 h10) (mul_le_mul_of_nonneg_right h3 h01))
      (mul_le_mul_of_nonneg_right h23 h11)
    _ = C*(m10+m01+m11) := by ring
    _ ≤ C := mul_le_of_le_one_right hC₀ (by linarith)
  have hScale : P.lam2 + P.lam3 ≤ P.a2 + P.a3 := calc
    _ = P.q1 * (P.a2 + P.a3) := by rw [P.lam2_eq,P.lam3_eq]; ring
    _ ≤ _ := mul_le_of_le_one_left (add_nonneg P.a2_pos.le P.a3_pos.le) P.q1_le_one
  exact hScale.trans_lt (hLoad.trans_lt hC₁)

/-- The actual empty-state atom is positive for dependent stationary
arrivals with the stated access law. -/
theorem empty_mem_support : (0, 0) ∈ L.queueLaw.support :=
  aloha_dependent_stationary_empty_mem_support P L.queueLaw (P.lam2 + P.lam3)
    (add_nonneg P.hlam2_pos.le P.hlam3_pos.le) L.total_arrival_rate_lt_one L.blockLaw
    L.block_length L.block_stationary L.block_initial L.block_arrivals_integrable L.block_arrivals_mean_le

/-- The stationary quadrants are the actual four masses of the queue law. -/
def quadrants : StationaryQuadrants P where
  pi00 := L.queueLaw.toMeasure.real {(0, 0)}
  pi10 := L.queueLaw.toMeasure.real alohaQuadrant10
  pi01 := L.queueLaw.toMeasure.real alohaQuadrant01
  pi11 := L.queueLaw.toMeasure.real alohaQuadrant11
  hpi00_pos := by
    rw [measureReal_def, L.queueLaw.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    exact ENNReal.toReal_pos ((L.queueLaw.mem_support_iff _).mp L.empty_mem_support)
      (L.queueLaw.apply_ne_top _)
  hpi10_nonneg := measureReal_nonneg
  hpi01_nonneg := measureReal_nonneg
  hpi11_nonneg := measureReal_nonneg
  hsum := aloha_quadrants_total L.queueLaw
  hbal2 := L.raw_quadrant_balance.1
  hbal3 := L.raw_quadrant_balance.2

end AlohaDependentPrintedLaw

/-- Proposition 1(1), for the actual stationary queue law. The generalized
one-slot rate balance needs only the arrival means. -/
theorem aloha_dependent_printed_part1 {P : Params3} (L : AlohaDependentPrintedLaw P) :
    let S := L.quadrants
    P.a2 = P.p2*S.rho2-S.xColl ∧
    P.a3 = P.p3*S.rho3-S.xColl ∧
    S.mu1 = P.p1*(1-P.a2-P.a3-S.xColl) ∧
    P.quadF S.xColl = -(P.p2*P.p3*S.covI2I3) := by
  obtain ⟨h2,h3,_,hμ,hx⟩ := prop1_part1 L.quadrants
  exact ⟨h2,h3,hμ,hx⟩

open Lean Elab Command in
run_cmd do
  for n in [``AlohaDependentPrintedLaw, ``AlohaDependentPrintedLaw.total_arrival_rate_lt_one,
      ``AlohaDependentPrintedLaw.empty_mem_support, ``AlohaDependentPrintedLaw.quadrants,
      ``aloha_dependent_printed_part1] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
