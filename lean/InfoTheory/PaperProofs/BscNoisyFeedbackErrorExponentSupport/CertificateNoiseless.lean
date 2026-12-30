import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Achievability
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.ThreeMessage
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ZeroRemainder
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.StrictStraight

/-! The two noiseless comparisons in Proposition 2. The small-positive-rate
achievability theorem uses bits. The exponents in this paper use nats. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Real Filter Topology

variable {p : ℝ}

theorem noiseless_units (p : ℝ) :
    zeroRateExp p * log 2 = noiselessThree p := by
  unfold zeroRateExp BscFeedbackExactReliabilitySupport.log2 noiselessThree
  rw [neg_mul,div_mul_cancel₀ _ log2_pos_denom.ne']

theorem noiseless_rate {s : ℝ} (hp : 0 < p ∧ p < 1/2) (hs : 0 < s)
    (hc : s < bscCapacity p) :
    (tangentBound p s-s)*log 2 ≤
      asymptoticExponent false p 0 (rateMessages (s*log 2)) := by
  have h₀ : 0 < s*log 2 := mul_pos hs log2_pos_denom
  have ht := (closed_bounded hp (by norm_num : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1/2)
    (eventually_rate_two h₀)).2
  apply le_liminf_of_le ht.isCoboundedUnder_ge
  filter_upwards [bsc_feedback_achievability hp.1 hp.2 hs hc hs] with n hn
  have he : rateMessages (s*log 2) n = msgCount n s := by
    rw [rateMessages,msgCount,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 2
    ring
  rw [blockExponent,he,noisyMinError_zero]
  apply (mul_le_mul_of_nonneg_right hn log2_pos_denom.le).trans_eq
  unfold BscFeedbackExactReliabilitySupport.log2
  rw [div_mul_eq_mul_div,neg_mul,div_mul_cancel₀ _ log2_pos_denom.ne']

theorem noiseless_lower (hp : 0 < p ∧ p < 1/2) :
    noiselessThree p ≤ zeroExponent false p 0 := by
  obtain ⟨a,ha,he⟩ := exists_unique_aStar hp.1 hp.2
  have ha' : 1 < a := by linarith
  have h₁ := RParam_pos hp.1 hp.2 ha'.le
  have h₂ := bscCapacity_pos hp.1 hp.2
  have ht : Tendsto (fun s : ℝ => (zeroRateExp p-(a-1)*s-s)*log 2)
      (𝓝[>] 0) (𝓝 (noiselessThree p)) := by
    have h : Continuous (fun s : ℝ => (zeroRateExp p-(a-1)*s-s)*log 2) := by fun_prop
    simpa [noiseless_units] using (h.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds h₁),
    nhdsWithin_le_nhds (gt_mem_nhds h₂)] with s hs hR hC
  have hs' : 0 < s := hs
  have h := noiseless_rate hp hs' hC
  rw [tangentBound_eq_piecewise hp.1 hp.2 hs' hC ha' he,if_pos (le_of_lt hR)] at h
  exact h.trans ((closed_rate_limit false hp (by norm_num : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1/2)).2
    _ (mul_pos hs' log2_pos_denom))

theorem three_at_least_zero (upper : Bool) (hp : 0 < p ∧ p < 1/2) :
    zeroExponent upper p 0 ≤ asymptoticExponent upper p 0 (fun _ => 3) := by
  have hq : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1/2 := by norm_num
  apply le_of_tendsto (closed_rate_limit upper hp hq).1
  filter_upwards [self_mem_nhdsWithin] with R hR
  have ht : Tendsto (rateMessages R) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (show 0 < R from hR)))
  exact closed_antitone upper hp hq (Eventually.of_forall fun _ => by norm_num)
    (ht.eventually (eventually_ge_atTop 3))

theorem noiseless_three_upper (hp : 0 < p ∧ p < 1/2) :
    asymptoticExponent true p 0 (fun _ => 3) ≤ noiselessThree p := by
  have hq : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1/2 := by norm_num
  have hb := (closed_bounded hp hq (M:=fun _ => 3) (Eventually.of_forall fun _ => by norm_num)).1
  have hc := threeMsgConst_pos hp.1 hp.2
  have ht : Tendsto (fun n : ℕ => noiselessThree p-log (threeMsgConst p)/n)
      atTop (𝓝 (noiselessThree p)) := by
    simpa using (tendsto_const_nhds (x:=noiselessThree p)).sub
      ((tendsto_const_nhds (x:=log (threeMsgConst p))).div_atTop
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine (limsup_le_limsup ?_ hb.isCoboundedUnder_le ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := log_le_log (mul_pos hc (by positivity)) (three_msg_lower_bound hp.1 hp.2 n)
  rw [log_mul hc.ne' (by positivity),log_rpow (by norm_num : (0:ℝ)<2)] at h
  rw [blockExponent,noisyMinError_zero,← noiseless_units]
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [h]

theorem noiseless_equalities (hp : 0 < p ∧ p < 1/2) (upper : Bool) :
    zeroExponent upper p 0 = noiselessThree p ∧
    asymptoticExponent upper p 0 (fun _ => 3) = noiselessThree p := by
  have hq : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1/2 := by norm_num
  have h₀ := noiseless_lower hp
  have h₁ := zero_order hp hq
  have h₂ := three_at_least_zero false hp
  have h₃ := three_at_least_zero true hp
  have h₄ := (closed_order hp hq (M:=fun _ => 3) (Eventually.of_forall fun _ => by norm_num)).1
  have h₅ := noiseless_three_upper hp
  cases upper <;> constructor <;> exact le_antisymm (by linarith) (by linarith)

open Lean Elab Command in
run_cmd do
  for result in #[``noiseless_units,``noiseless_rate,``noiseless_lower,
      ``three_at_least_zero,``noiseless_three_upper,``noiseless_equalities] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
