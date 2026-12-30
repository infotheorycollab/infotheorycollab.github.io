import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ExactIdentityClosure
import Lean.Util.CollectAxioms

/-! The actual discrete-time one-step covariance obstruction. -/

open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Busy indicators of the two ordinary queues. -/
def alohaBusyPair (q : ℕ × ℕ) : Bool × Bool :=
  (decide (0 < q.1), decide (0 < q.2))

/-- Busy-indicator law one slot after the deterministic state \((1,1)\). -/
def alohaDiscreteBusyOneStep (P : Params3) (h2 : P.lam2 ≤ 1) (h3 : P.lam3 ≤ 1) :
    PMF (Bool × Bool) :=
  (alohaSlotLaw P (alohaBernoulliArrivals P.lam2 P.hlam2_pos.le h2)
    (alohaBernoulliArrivals P.lam3 P.hlam3_pos.le h3) (1, 1)).map alohaBusyPair

/-- Covariance of the two real busy indicators under a binary pair law. -/
def alohaBusyPairCovariance (L : PMF (Bool × Bool)) : ℝ :=
  (L (true, true)).toReal -
    ((L (true, false)).toReal + (L (true, true)).toReal) *
      ((L (false, true)).toReal + (L (true, true)).toReal)

private theorem pmf_bind_real_finite {α β : Type*} [Fintype α] (D : PMF α) (K : α → PMF β) (b : β) :
    ((D.bind K) b).toReal = ∑ a, (D a).toReal * (K a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (D.apply_ne_top a) ((K a).apply_ne_top b))]
  simp only [ENNReal.toReal_mul]

private theorem departure_one_pair (P : Params3) (d : Fin 3) :
    (alohaDepartureLaw P (1, 1) d).toReal =
      if d = 0 then 1 - (P.s2 + P.s3) else if d = 1 then P.s2 else P.s3 := by
  unfold alohaDepartureLaw
  rw [PMF.ofFintype_apply]
  change (ENNReal.ofReal (if d = 0 then 1 - (alohaDepartureProb2 P (1, 1) + alohaDepartureProb3 P (1, 1))
    else if d = 1 then alohaDepartureProb2 P (1, 1) else alohaDepartureProb3 P (1, 1))).toReal = _
  simp only [alohaDepartureProb2, alohaDepartureProb3, Nat.one_ne_zero, ite_false]
  split_ifs <;> rw [ENNReal.toReal_ofReal]
  · exact sub_nonneg.mpr P.s2_add_s3_lt_one.le
  · exact P.s2_pos.le
  · exact P.s3_pos.le

private def contrastArrivalBit (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then l else 1 - l)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by cases b <;> simp [hl, hu]), Fintype.sum_bool]
    simp)

private theorem contrast_arrival_eq (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1) :
    alohaBernoulliArrivals l hl hu = (contrastArrivalBit l hl hu).map Bool.toNat := rfl

private theorem contrast_arrival_bit_real (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1) (b : Bool) :
    (contrastArrivalBit l hl hu b).toReal = if b then l else 1 - l := by
  unfold contrastArrivalBit
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  cases b <;> simp [hl, hu]

private def contrastBusyOutcome (d : Fin 3) (b₂ b₃ : Bool) : Bool × Bool :=
  (decide (d ≠ 1) || b₂, decide (d ≠ 2) || b₃)

private theorem aloha_discrete_busy_finite (P : Params3) (h2 : P.lam2 ≤ 1) (h3 : P.lam3 ≤ 1) :
    alohaDiscreteBusyOneStep P h2 h3 = (alohaDepartureLaw P (1, 1)).bind fun d =>
      (contrastArrivalBit P.lam2 P.hlam2_pos.le h2).bind fun b₂ =>
      (contrastArrivalBit P.lam3 P.hlam3_pos.le h3).bind fun b₃ => PMF.pure (contrastBusyOutcome d b₂ b₃) := by
  unfold alohaDiscreteBusyOneStep alohaSlotLaw
  simp only [contrast_arrival_eq, PMF.map_bind, PMF.bind_map, Function.comp_apply, PMF.pure_map]
  apply congrArg (alohaDepartureLaw P (1, 1)).bind
  funext d
  apply congrArg (contrastArrivalBit P.lam2 P.hlam2_pos.le h2).bind
  funext b₂
  apply congrArg (contrastArrivalBit P.lam3 P.hlam3_pos.le h3).bind
  funext b₃
  apply congrArg PMF.pure
  change alohaBusyPair (1 - (if d = 1 then 1 else 0) + b₂.toNat, 1 - (if d = 2 then 1 else 0) + b₃.toNat) =
    contrastBusyOutcome d b₂ b₃
  fin_cases d <;> cases b₂ <;> cases b₃ <;> decide

/-- Exact distribution of both busy indicators under the physical one-slot
law, obtained by disjointly enumerating the three departure outcomes. -/
theorem aloha_discrete_busy_one_step_masses (P : Params3) (h2 : P.lam2 ≤ 1) (h3 : P.lam3 ≤ 1) (b : Bool × Bool) :
    ((alohaDiscreteBusyOneStep P h2 h3) b).toReal =
      match b with
      | (false, false) => 0
      | (false, true) => (1 - P.lam2) * P.s2
      | (true, false) => (1 - P.lam3) * P.s3
      | (true, true) => 1 - (1 - P.lam2) * P.s2 - (1 - P.lam3) * P.s3 := by
  classical
  rw [aloha_discrete_busy_finite, pmf_bind_real_finite]
  simp_rw [pmf_bind_real_finite, contrast_arrival_bit_real, departure_one_pair]
  rcases b with ⟨b₂, b₃⟩
  cases b₂ <;> cases b₃ <;>
    norm_num [Fin.sum_univ_three, Fintype.sum_bool, contrastBusyOutcome, PMF.pure_apply] <;> ring

/-- The negative one-step covariance gives failures of positive association,
positive quadrant dependence, binary conditional monotonicity, and TP₂. -/
theorem aloha_discrete_one_step_covariance (P : Params3) (h2 : P.lam2 < 1) (h3 : P.lam3 < 1) :
    let L := alohaDiscreteBusyOneStep P h2.le h3.le
    alohaBusyPairCovariance L = -(1 - P.lam2) * (1 - P.lam3) * P.s2 * P.s3 ∧
    alohaBusyPairCovariance L < 0 ∧
    (L (false, false)).toReal * (L (true, true)).toReal < (L (false, true)).toReal * (L (true, false)).toReal ∧
    (L (true, true)).toReal / ((L (true, false)).toReal + (L (true, true)).toReal) <
      (L (false, true)).toReal / ((L (false, false)).toReal + (L (false, true)).toReal) := by
  intro L
  let x := (1 - P.lam2) * P.s2
  let y := (1 - P.lam3) * P.s3
  have hx : 0 < x := mul_pos (sub_pos.mpr h2) P.s2_pos
  have hy : 0 < y := mul_pos (sub_pos.mpr h3) P.s3_pos
  have hxs : x ≤ P.s2 := mul_le_of_le_one_left P.s2_pos.le (by linarith only [P.hlam2_pos])
  have hys : y ≤ P.s3 := mul_le_of_le_one_left P.s3_pos.le (by linarith only [P.hlam3_pos])
  have hx1 : x < 1 := by linarith only [hxs, P.s2_add_s3_lt_one, P.s3_pos]
  have h00 : (L (false, false)).toReal = 0 := aloha_discrete_busy_one_step_masses P h2.le h3.le _
  have h01 : (L (false, true)).toReal = x := aloha_discrete_busy_one_step_masses P h2.le h3.le _
  have h10 : (L (true, false)).toReal = y := aloha_discrete_busy_one_step_masses P h2.le h3.le _
  have h11 : (L (true, true)).toReal = 1 - x - y := aloha_discrete_busy_one_step_masses P h2.le h3.le _
  have hcov : alohaBusyPairCovariance L = -(x * y) := by
    rw [alohaBusyPairCovariance, h01, h10, h11]
    ring
  refine ⟨?_, hcov.symm ▸ neg_lt_zero.mpr (mul_pos hx hy), ?_, ?_⟩
  · rw [hcov]
    dsimp only [x, y]
    ring
  · rw [h00, h01, h10, zero_mul]
    exact mul_pos hx hy
  · rw [h00, h01, h10, h11, zero_add, div_self hx.ne']
    apply (div_lt_one (show 0 < y + (1 - x - y) by linarith only [hx1])).2
    linarith only [hy]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_discrete_busy_one_step_masses, ``aloha_discrete_one_step_covariance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
