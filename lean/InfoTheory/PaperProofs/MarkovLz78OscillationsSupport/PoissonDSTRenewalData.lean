import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTGrowth
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTRewardLeft
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTRewardRight
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PoissonDSTDataOfEquations
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalRewardTailJoin

/-! The affine Poisson equations imply the renewal data and both reward tails. -/

noncomputable section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem etaRamp_eq_zero {x : ℝ} (hx : x ≤ 0) : etaRamp x = 0 := by
  unfold etaRamp
  rw [min_eq_left (hx.trans zero_le_one), max_eq_left hx]

private theorem rewardCutoff_ge_one {s : ℕ} (M : PosMarkov s) :
    1 ≤ 1 - Real.log M.eps := by
  let i : Fin s := ⟨0, M.s_pos⟩
  have he : M.eps ≤ 1 := (M.eps_le i i).trans (M.P_lt_one i i).le
  linarith [Real.log_nonpos M.eps_pos.le he]

private theorem rewardCutoff_shift_ge_one {s : ℕ} (M : PosMarkov s)
    {x : ℝ} (hx : 1 - Real.log M.eps ≤ x) (i j : Fin s) :
    1 ≤ x - M.cost i j := by
  have h := Real.log_le_log M.eps_pos (M.eps_le i j)
  unfold PosMarkov.cost
  linarith

private theorem continuous_centered_dst_residual {s : ℕ} (M : PosMarkov s)
    (F J : Fin s → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) (hJ : ∀ i, Continuous (J i))
    (i : Fin s) :
    Continuous (fun x => F i (Real.exp x) / Real.exp x - J i x -
      renewalOp M (fun j y => F j (Real.exp y) / Real.exp y - J j y) i x) := by
  let g := fun j y => F j (Real.exp y) / Real.exp y - J j y
  have hg (j : Fin s) : Continuous (g j) :=
    (((hF j).comp Real.continuous_exp).div Real.continuous_exp
      (fun x => (Real.exp_pos x).ne')).sub (hJ j)
  change Continuous (fun x => g i x - renewalOp M g i x)
  apply (hg i).sub
  unfold renewalOp
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((hg j).comp (continuous_id.sub continuous_const))

/-- The depth reward from a smooth solution of the affine Poisson equation
has two-sided exponential decay. -/
theorem dstDepth_reward_decay_of_equation {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (hzero : ∀ i, F i 0 = 0)
    (hrec : ∀ i x, deriv (F i) x + F i x = 1 + x + ∑ j, F j (M.P i j * x)) :
    IsExpDecayReward (rewardF M (fun i x => F i (Real.exp x) / Real.exp x)) := by
  have hF0 (i : Fin s) : HasDerivAt (F i) 1 0 := by
    have h := (dstAffine_initial_derivatives M F (fun _ => 1) (fun _ => 1)
      hF hzero (fun i z => by simpa only [one_mul] using hrec i z) i).1
    simpa only [h] using ((hF i).differentiable (by simp) 0).hasDerivAt
  obtain ⟨L, hL, hleft⟩ := normalized_dst_residual_left_bound M F (fun _ => 1) hF hzero hF0
  let R := 8 / (1 - M.pMax)
  have hp := sub_pos.mpr M.pMax_lt_one
  have hbase_cont (j : Fin s) : Continuous (baselineF M j) := by
    unfold baselineF etaRamp
    fun_prop
  apply isExpDecayReward_of_dst_tails M _ (r := 1 - Real.log M.eps) (L := L) (R := R)
    (continuous_centered_dst_residual M F (baselineF M) (fun j => (hF j).continuous) hbase_cont)
    (zero_le_one.trans (rewardCutoff_ge_one M)) hL (div_nonneg (by norm_num) hp.le)
  · intro i x hx
    have hbase (j : Fin s) {y : ℝ} (hy : y ≤ 0) : baselineF M j y = 1 := by
      simp [baselineF, etaRamp_eq_zero hy]
    simpa only [rewardF, renewalOp, hbase i hx,
      fun j => hbase j ((sub_le_self x (M.cost_pos i j).le).trans hx)] using hleft i x hx
  · intro i x hx
    have hx1 := (rewardCutoff_ge_one M).trans hx
    have hx0 := zero_le_one.trans hx1
    change |rewardF M (fun j y => F j (Real.exp y) / Real.exp y) i x| ≤ _
    rw [dstDepth_reward_above_ramp M F hrec i hx1 (rewardCutoff_shift_ge_one M hx i)]
    have hq := dstDepth_deriv_bounds M F hF hzero hrec i (Real.exp_pos x).le
    have hz : 1 ≤ Real.exp x := Real.one_le_exp hx0
    have hs : Real.sqrt (Real.exp x + 1) ≤ 2 * Real.exp (x / 2) := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      have hsquares : (2 * Real.exp (x / 2)) ^ 2 = 4 * Real.exp x := by
        rw [mul_pow, pow_two (Real.exp (x / 2)), ← Real.exp_add, add_halves]
        norm_num
      rw [hsquares]
      linarith
    rw [abs_div, abs_of_pos (Real.exp_pos x), abs_of_nonpos (sub_nonpos.mpr hq.1)]
    calc
      _ ≤ ((4 / (1 - M.pMax)) * Real.sqrt (Real.exp x + 1)) / Real.exp x :=
        div_le_div_of_nonneg_right (by linarith [hq.2]) (Real.exp_pos x).le
      _ ≤ ((4 / (1 - M.pMax)) * (2 * Real.exp (x / 2))) / Real.exp x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
          (Real.exp_pos x).le
      _ = R * Real.exp (-x / 2) := by
        have he : Real.exp (x / 2) / Real.exp x = Real.exp (-x / 2) := by
          rw [← Real.exp_sub]
          congr 1
          ring
        rw [← he]
        dsimp [R]
        ring

/-- Each mark reward from the exact affine equations has two-sided
exponential decay. -/
theorem dstMark_reward_decay_of_equations {s : ℕ} (M : PosMarkov s)
    (G : Fin s → Fin s → ℝ → ℝ)
    (hG : ∀ i j, ContDiff ℝ ⊤ (G i j)) (hzero : ∀ i j, G i j 0 = 0)
    (hrec : ∀ i j x, deriv (G i j) x + G i j x =
      M.P i j + ∑ k, G k j (M.P i k * x))
    (j : Fin s) :
    IsExpDecayReward (rewardG M (fun i j x => G i j (Real.exp x) / Real.exp x) j) := by
  have hG0 (i : Fin s) : HasDerivAt (G i j) (M.P i j) 0 := by
    have h := (dstAffine_initial_derivatives M (fun k => G k j) (fun k => M.P k j)
      (fun _ => 0) (fun k => hG k j) (fun k => hzero k j)
      (fun i z => by simpa only [zero_mul, add_zero] using hrec i j z) i).1
    simpa only [h] using ((hG i j).differentiable (by simp) 0).hasDerivAt
  obtain ⟨L, hL, hleft⟩ := normalized_dst_residual_left_bound M (fun i => G i j)
    (fun i => M.P i j) (fun i => hG i j) (fun i => hzero i j) hG0
  have hbase_cont (k : Fin s) : Continuous (baselineG M k j) := by
    unfold baselineG etaRamp
    fun_prop
  apply isExpDecayReward_of_dst_tails M _ (r := 1 - Real.log M.eps) (L := L) (R := 1)
    (continuous_centered_dst_residual M (fun k => G k j) (fun k => baselineG M k j)
      (fun k => (hG k j).continuous) hbase_cont)
    (zero_le_one.trans (rewardCutoff_ge_one M)) hL zero_le_one
  · intro i x hx
    have hbase (k : Fin s) {y : ℝ} (hy : y ≤ 0) : baselineG M k j y = M.P k j := by
      simp [baselineG, etaRamp_eq_zero hy]
    simpa only [rewardG, renewalOp, hbase i hx,
      fun k => hbase k ((sub_le_self x (M.cost_pos i k).le).trans hx)] using hleft i x hx
  · intro i x hx
    have hx1 := (rewardCutoff_ge_one M).trans hx
    have hx0 := zero_le_one.trans hx1
    change |rewardG M (fun i j y => G i j (Real.exp y) / Real.exp y) j i x| ≤ _
    rw [dstMark_reward_above_ramp M G j (fun k y => hrec k j y) i hx1
      (rewardCutoff_shift_ge_one M hx i)]
    let z := Real.exp x
    have hz : 0 < z := Real.exp_pos x
    have hnonneg (k : Fin s) : 0 ≤ deriv (G i k) z :=
      M.eps_pos.le.trans (dstMark_deriv_ge_column_lower_bound M (fun r => G r k) k M.eps
        (fun r => hG r k) (fun r => hzero r k) (fun r y => hrec r k y)
        (fun r => M.eps_le r k) i hz.le)
    have hsum_deriv : ∑ k, deriv (G i k) z = 1 := by
      have heq : (fun y => ∑ k, G i k y) =ᶠ[𝓝 z] fun y => y := by
        filter_upwards [eventually_ge_nhds hz] with y hy
        exact dstMark_sum_eq_mean M G hG hzero hrec i hy
      have hder := (HasDerivAt.fun_sum (u := Finset.univ)
        (fun k _ => ((hG i k).differentiable (by simp) z).hasDerivAt)).deriv
      rw [← hder, heq.deriv_eq]
      simp
    have hle : deriv (G i j) z ≤ 1 := by
      rw [← hsum_deriv]
      exact Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ j)
    have habs : |M.P i j - deriv (G i j) z| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hle, M.pos i j], by linarith only [hnonneg j, M.P_lt_one i j]⟩
    rw [abs_div, abs_of_pos hz, one_mul]
    refine (div_le_div_of_nonneg_right habs hz.le).trans ?_
    rw [one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith only [hx0])

/-- Smooth Poisson depth and mark solutions with the empty-tree values
determine all normalized renewal data. -/
def poissonDSTData_of_affine_equations {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (G : Fin s → Fin s → ℝ → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (hG : ∀ i j, ContDiff ℝ ⊤ (G i j))
    (hFzero : ∀ i, F i 0 = 0) (hGzero : ∀ i j, G i j 0 = 0)
    (hFrec : ∀ i x, deriv (F i) x + F i x = 1 + x + ∑ j, F j (M.P i j * x))
    (hGrec : ∀ i j x, deriv (G i j) x + G i j x =
      M.P i j + ∑ k, G k j (M.P i k * x)) :
    PoissonDSTData M :=
  poissonDSTData_of_equations M F G hF hG hFzero hGzero hFrec hGrec
    (dstDepth_reward_decay_of_equation M F hF hFzero hFrec)
    (dstMark_reward_decay_of_equations M G hG hGzero hGrec)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
