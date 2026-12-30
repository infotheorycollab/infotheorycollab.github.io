import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Hellinger
import InfoTheory.Bridge.Coding

open Filter Set InfoTheory.Bridge
open scoped Topology
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

private theorem log2_nat_two : log2 2 = 1 :=
  div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- Every target TV in the unit interval is attained at the fair prior. -/
theorem bec_tv_sharp {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    let W := bec (1-δ) (by linarith) (by linarith)
    W.mutualInfo ProbDist.uniform = W.capacity ∧ W.capacity = δ ∧
    tvDistance (dmcRow W false) (dmcRow W true) = δ := by
  dsimp only
  rw [Known.bec_mutualInfo, Known.bec_capacity, Known.shannonEntropy_uniform,
    Fintype.card_bool, Nat.cast_ofNat, log2_nat_two, mul_one]
  refine ⟨rfl, sub_sub_cancel 1 δ, ?_⟩
  simp [tvDistance, Fintype.sum_option, dmcRow, bec, abs_of_nonneg hδ]
  ring

theorem bsc_fair_optimal {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (bsc p hp hp').mutualInfo ProbDist.uniform = (bsc p hp hp').capacity := by
  rw [Known.bsc_mutualInfo, Known.bsc_capacity]
  congr 1
  unfold shannonEntropy
  simp_rw [Known.bsc_joint_uniform_snd_pmf]
  rw [Fintype.sum_bool]
  have h := Known.binaryEntropy_half
  unfold binaryEntropy at h
  norm_num at h
  exact h

theorem bsc_hellinger {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let W := bsc p hp hp'
    traceHellingerSq (dmcRow W false) (dmcRow W true) = 1 - 2 * Real.sqrt (p*(1-p)) := by
  simp [traceHellingerSq, traceAffinity, dmcRow, bsc, mul_comm (1-p) p, two_mul]

private theorem bsc_pinsker {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2 * (p - 1/2)^2 ≤ Real.log 2 * (bsc p hp hp').capacity := by
  let P := dmcRow (bsc p hp hp') false
  have H := pinsker_bool P ProbDist.uniform (absCont_uniform P)
  have he : shannonEntropy P = binaryEntropy p := by
    simp [shannonEntropy, P, dmcRow, bsc, binaryEntropy]
  rw [klDivergence_uniform, he, Fintype.card_bool, Nat.cast_ofNat, log2_nat_two] at H
  rw [Known.bsc_capacity]
  simpa [P, dmcRow, bsc, ProbDist.uniform] using H

private theorem bsc_ratio_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    let W := bsc p hp.le (by linarith)
    let H := traceHellingerSq (dmcRow W false) (dmcRow W true)
    (1+2*Real.sqrt (p*(1-p))) / (2 * Real.log 2) ≤ W.capacity / H ∧
      W.capacity / H ≤ 1 / Real.log 2 := by
  intro W H
  have h₁ : p ≤ 1 := by linarith
  have hs := Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr h₁))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH : H = 1 - 2 * Real.sqrt (p*(1-p)) := bsc_hellinger hp.le h₁
  have hpos : 0 < H := by
    rw [hH]
    nlinarith [sq_pos_of_neg (sub_neg.mpr hp')]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hpos, hH]
    have h : 2 * (p - 1/2)^2 ≤ Real.log 2 * W.capacity := bsc_pinsker hp.le h₁
    nlinarith only [hs, h]
  · rw [div_le_div_iff₀ hpos hl, one_mul]
    exact (le_div_iff₀ hl).mp (binaryCapacity_le_hellinger W)

/-- Along full-support BSC rows tending to the fair law, the actual capacity
divided by squared Hellinger distance tends to the sharp constant. -/
theorem bsc_hellinger_sharp :
    Tendsto (fun p : ℝ => if h : p ∈ Ioo (0 : ℝ) (1/2) then
      let W := bsc p h.1.le (h.2.le.trans (by norm_num))
      W.capacity / traceHellingerSq (dmcRow W false) (dmcRow W true)
      else 0) (𝓝[<] (1/2 : ℝ)) (𝓝 (1 / Real.log 2)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f (x : ℝ) := (1+2*Real.sqrt (x*(1-x))) / (2*Real.log 2)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f (1/2) = 1 / Real.log 2 := by
    unfold f
    rw [show (1/2 : ℝ) * (1-1/2) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have hlim := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (1/2 : ℝ))
    (s := Iio (1/2)))
  rw [he] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  all_goals
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1/2)] with p hp
    rw [dite_eq_left hp]
  · exact (bsc_ratio_bounds hp.1 hp.2).1
  · exact (bsc_ratio_bounds hp.1 hp.2).2

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``bec_tv_sharp, ``bsc_fair_optimal, ``bsc_hellinger, ``bsc_hellinger_sharp] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
