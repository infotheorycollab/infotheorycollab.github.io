import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.KrawtchoukSphere
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.InteractiveBounds

/-! Theorem 3(3) (Asymptotic tightness of `G(b ln 2, k)` in the sublinear regime)
and Corollary 1 (Exact polynomial-bandwidth exponent `n^{(1 - β + o(1))k}`). -/

open Finset Real Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-! ### Helper: Elementary quadratic bounds on `ln 2 - h_e((1 - δ)/2)` -/

private theorem tendsto_log_natCast : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `h(δ) = ln 2 - h_e((1 - δ)/2)` satisfies `δ²/2 ≤ h(δ)` on `[0, 1)` and
`h(δ) ≤ δ²/2 + δ⁴/4` on `[0, 1/2]`. -/
theorem binaryEntropy_gap_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ 2 / 2 ≤ log 2 - binaryEntropyNats ((1 - δ) / 2) := by
  let h (t : ℝ) : ℝ := log 2 - binaryEntropyNats ((1 - t) / 2)
  have h0 : h 0 = 0 := by
    unfold h binaryEntropyNats
    norm_num
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
  have hd_h : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h ((1 / 2 : ℝ) * log ((1 + t) / (1 - t))) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have hp : HasDerivAt (fun x => (1 - x) / 2) (-(1 / 2)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 2).congr_deriv (by ring)
    have hq : HasDerivAt (fun x => 1 - (1 - x) / 2) (1 / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hp).congr_deriv (by ring)
    have hq_ne : 1 - (1 - t) / 2 ≠ 0 := by
      have : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
      rw [this]; exact (div_pos h1pt (by norm_num)).ne'
    have h1 : HasDerivAt (fun x => -((1 - x) / 2) * log ((1 - x) / 2) -
        (1 - (1 - x) / 2) * log (1 - (1 - x) / 2))
        (-(-(1 / 2)) * log ((1 - t) / 2) + -((1 - t) / 2) * (-(1 / 2) / ((1 - t) / 2)) -
         (1 / 2 * log (1 - (1 - t) / 2) + (1 - (1 - t) / 2) * (1 / 2 / (1 - (1 - t) / 2)))) t :=
      (hp.neg.mul (hp.log (div_pos h1mt (by norm_num)).ne')).sub (hq.mul (hq.log hq_ne))
    have htot : HasDerivAt h
        (0 - (-(-(1 / 2)) * log ((1 - t) / 2) + -((1 - t) / 2) * (-(1 / 2) / ((1 - t) / 2)) -
         (1 / 2 * log (1 - (1 - t) / 2) + (1 - (1 - t) / 2) * (1 / 2 / (1 - (1 - t) / 2))))) t :=
      (hasDerivAt_const t (log 2)).sub h1
    refine htot.congr_deriv ?_
    have heq : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
    rw [heq, Real.log_div h1pt.ne' h1mt.ne', Real.log_div h1pt.ne' (by norm_num),
      Real.log_div h1mt.ne' (by norm_num)]
    field_simp [h1mt.ne', h1pt.ne']
    ring
  have hlog_ge (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 2 * t ≤ log ((1 + t) / (1 - t)) := by
    have hcont : ContinuousOn (fun x => log ((1 + x) / (1 - x)) - 2 * x) (Set.Icc 0 t) := by
      refine (ContinuousOn.log ?_ ?_).sub (continuousOn_const.mul continuousOn_id)
      · exact (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
          (fun x hx => (by linarith [hx.2, ht.2] : (0 : ℝ) < 1 - x).ne')
      · intro x hx; exact (div_pos (by linarith [hx.1]) (by linarith [hx.2, ht.2])).ne'
    have hmono : MonotoneOn (fun x => log ((1 + x) / (1 - x)) - 2 * x) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
      · intro x hx; rw [interior_Icc] at hx
        have hx1 : 0 < 1 - x := by linarith [hx.2, ht.2]
        have hx2 : 0 < 1 + x := by linarith [hx.1]
        have hd1 := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hx1.ne'
        have hd : HasDerivAt (fun s => log ((1 + s) / (1 - s)) - 2 * s)
            (((0 + 1) * (1 - x) - (1 + x) * (0 - 1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x)) - 2 * 1) x :=
          (hd1.log (div_pos hx2 hx1).ne').sub ((hasDerivAt_id x).const_mul 2)
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hx1 : 0 < 1 - x := by linarith [hx.2, ht.2]
        have hx2 : 0 < 1 + x := by linarith [hx.1]
        have hd1 := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hx1.ne'
        have hd : HasDerivAt (fun s => log ((1 + s) / (1 - s)) - 2 * s)
            (((0 + 1) * (1 - x) - (1 + x) * (0 - 1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x)) - 2 * 1) x :=
          (hd1.log (div_pos hx2 hx1).ne').sub ((hasDerivAt_id x).const_mul 2)
        rw [hd.deriv]
        have hcalc : ((0 + 1) * (1 - x) - (1 + x) * (0 - 1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x)) - 2 * 1 =
            2 * x ^ 2 / ((1 - x) * (1 + x)) := by
          field_simp [hx1.ne', hx2.ne']; ring
        rw [hcalc]; positivity
    have hval := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
    simp only [add_zero, sub_zero, div_one, log_one, mul_zero] at hval
    linarith
  have hcont : ContinuousOn (fun x => h x - x ^ 2 / 2) (Set.Icc 0 δ) := by
    refine ContinuousOn.sub ?_ ((continuousOn_id.pow 2).div_const 2)
    dsimp only [h, binaryEntropyNats]
    refine continuousOn_const.sub (ContinuousOn.sub ?_ ?_)
    · refine ((continuousOn_const.sub continuousOn_id).div_const 2).neg.mul
        (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const 2)
          (fun x hx => (by linarith [hx.2, hδ1] : (0 : ℝ) < (1 - x) / 2).ne'))
    · refine (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).div_const 2)).mul
        (ContinuousOn.log (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).div_const 2))
          (fun x hx => (by linarith [hx.1] : (0 : ℝ) < 1 - (1 - x) / 2).ne'))
  have hmono : MonotoneOn (fun x => h x - x ^ 2 / 2) (Set.Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    · intro x hx; rw [interior_Icc] at hx
      have hd1 := hd_h x ⟨hx.1, hx.2.trans hδ1⟩
      have hd2 : HasDerivAt (fun t => t ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hd1 := hd_h x ⟨hx.1, hx.2.trans hδ1⟩
      have hd2 : HasDerivAt (fun t => t ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hd : HasDerivAt (fun s => h s - s ^ 2 / 2) ((1 / 2 : ℝ) * log ((1 + x) / (1 - x)) - x) x :=
        hd1.sub hd2
      rw [hd.deriv]
      linarith [hlog_ge x ⟨hx.1, hx.2.trans hδ1⟩]
  have hval := hmono ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  simp only [h0, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at hval
  linarith

theorem binaryEntropy_gap_upper {δ : ℝ} (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2) :
    log 2 - binaryEntropyNats ((1 - δ) / 2) ≤ δ ^ 2 / 2 + δ ^ 4 / 4 := by
  let h (t : ℝ) : ℝ := log 2 - binaryEntropyNats ((1 - t) / 2)
  have h0 : h 0 = 0 := by
    unfold h binaryEntropyNats
    norm_num
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
  have hd_h : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h ((1 / 2 : ℝ) * log ((1 + t) / (1 - t))) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have hp : HasDerivAt (fun x => (1 - x) / 2) (-(1 / 2)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 2).congr_deriv (by ring)
    have hq : HasDerivAt (fun x => 1 - (1 - x) / 2) (1 / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hp).congr_deriv (by ring)
    have hq_ne : 1 - (1 - t) / 2 ≠ 0 := by
      have : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
      rw [this]; exact (div_pos h1pt (by norm_num)).ne'
    have h1 : HasDerivAt (fun x => -((1 - x) / 2) * log ((1 - x) / 2) -
        (1 - (1 - x) / 2) * log (1 - (1 - x) / 2))
        (-(-(1 / 2)) * log ((1 - t) / 2) + -((1 - t) / 2) * (-(1 / 2) / ((1 - t) / 2)) -
         (1 / 2 * log (1 - (1 - t) / 2) + (1 - (1 - t) / 2) * (1 / 2 / (1 - (1 - t) / 2)))) t :=
      (hp.neg.mul (hp.log (div_pos h1mt (by norm_num)).ne')).sub (hq.mul (hq.log hq_ne))
    have htot : HasDerivAt h
        (0 - (-(-(1 / 2)) * log ((1 - t) / 2) + -((1 - t) / 2) * (-(1 / 2) / ((1 - t) / 2)) -
         (1 / 2 * log (1 - (1 - t) / 2) + (1 - (1 - t) / 2) * (1 / 2 / (1 - (1 - t) / 2))))) t :=
      (hasDerivAt_const t (log 2)).sub h1
    refine htot.congr_deriv ?_
    have heq : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
    rw [heq, Real.log_div h1pt.ne' h1mt.ne', Real.log_div h1pt.ne' (by norm_num),
      Real.log_div h1mt.ne' (by norm_num)]
    field_simp [h1mt.ne', h1pt.ne']; ring
  have hlog_le (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) : log ((1 + t) / (1 - t)) ≤ 2 * t + 2 * t ^ 3 := by
    have hcont : ContinuousOn (fun x => 2 * x + 2 * x ^ 3 - log ((1 + x) / (1 - x))) (Set.Icc 0 t) := by
      refine ContinuousOn.sub
        ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul (continuousOn_id.pow 3)))
        (ContinuousOn.log ?_ ?_)
      · exact (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
          (fun x hx => (by linarith [hx.2, ht.2] : (0 : ℝ) < 1 - x).ne')
      · intro x hx; exact (div_pos (by linarith [hx.1]) (by linarith [hx.2, ht.2])).ne'
    have hmono : MonotoneOn (fun x => 2 * x + 2 * x ^ 3 - log ((1 + x) / (1 - x))) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
      · intro x hx; rw [interior_Icc] at hx
        have hx1 : 0 < 1 - x := by linarith [hx.2, ht.2]
        have hx2 : 0 < 1 + x := by linarith [hx.1]
        have hd1 := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hx1.ne'
        have hd0 : HasDerivAt (fun s => 2 * s + 2 * s ^ 3) (2 + 6 * x ^ 2) x :=
          (((hasDerivAt_id x).const_mul 2).add ((hasDerivAt_pow 3 x).const_mul 2)).congr_deriv (by ring)
        have hd : HasDerivAt (fun s => 2 * s + 2 * s ^ 3 - log ((1 + s) / (1 - s)))
            (2 + 6 * x ^ 2 - ((0 + 1) * (1 - x) - (1 + x) * (0 - 1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x))) x :=
          hd0.sub (hd1.log (div_pos hx2 hx1).ne')
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hx1 : 0 < 1 - x := by linarith [hx.2, ht.2]
        have hx2 : 0 < 1 + x := by linarith [hx.1]
        have hd1 := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hx1.ne'
        have hd0 : HasDerivAt (fun s => 2 * s + 2 * s ^ 3) (2 + 6 * x ^ 2) x :=
          (((hasDerivAt_id x).const_mul 2).add ((hasDerivAt_pow 3 x).const_mul 2)).congr_deriv (by ring)
        have hd : HasDerivAt (fun s => 2 * s + 2 * s ^ 3 - log ((1 + s) / (1 - s)))
            (2 + 6 * x ^ 2 - ((0 + 1) * (1 - x) - (1 + x) * (0 - 1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x))) x :=
          hd0.sub (hd1.log (div_pos hx2 hx1).ne')
        rw [hd.deriv]
        have hcalc : 2 + 6 * x ^ 2 -
            ((0 + 1) * (1 - x) - (1 + x) * (0 - 1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x)) =
            2 * x ^ 2 * (2 - 3 * x ^ 2) / ((1 - x) * (1 + x)) := by
          field_simp [hx1.ne', hx2.ne']; ring
        rw [hcalc]
        have hx_le : x ≤ 1 / 2 := hx.2.le.trans ht.2.le
        have h2m : 0 ≤ 2 - 3 * x ^ 2 := by nlinarith [hx.1]
        exact div_nonneg (mul_nonneg (by positivity) h2m) (mul_nonneg hx1.le hx2.le)
    have hval := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
    simp only [mul_zero, zero_pow (by norm_num : 3 ≠ 0), add_zero, sub_zero, div_one, log_one] at hval
    linarith
  have hcont : ContinuousOn (fun x => x ^ 2 / 2 + x ^ 4 / 4 - h x) (Set.Icc 0 δ) := by
    refine ContinuousOn.sub (((continuousOn_id.pow 2).div_const 2).add ((continuousOn_id.pow 4).div_const 4)) ?_
    dsimp only [h, binaryEntropyNats]
    refine continuousOn_const.sub (ContinuousOn.sub ?_ ?_)
    · refine ((continuousOn_const.sub continuousOn_id).div_const 2).neg.mul
        (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const 2)
          (fun x hx => (by linarith [hx.2, hδh] : (0 : ℝ) < (1 - x) / 2).ne'))
    · refine (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).div_const 2)).mul
        (ContinuousOn.log (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).div_const 2))
          (fun x hx => (by linarith [hx.1] : (0 : ℝ) < 1 - (1 - x) / 2).ne'))
  have hmono : MonotoneOn (fun x => x ^ 2 / 2 + x ^ 4 / 4 - h x) (Set.Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    · intro x hx; rw [interior_Icc] at hx
      have hd1 := hd_h x ⟨hx.1, hx.2.trans_le (hδh.trans (by norm_num))⟩
      have hd2 : HasDerivAt (fun t => t ^ 2 / 2 + t ^ 4 / 4) (x + x ^ 3) x :=
        (((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_pow 4 x).div_const 4)).congr_deriv (by ring)
      exact (hd2.sub hd1).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hd1 := hd_h x ⟨hx.1, hx.2.trans_le (hδh.trans (by norm_num))⟩
      have hd2 : HasDerivAt (fun t => t ^ 2 / 2 + t ^ 4 / 4) (x + x ^ 3) x :=
        (((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_pow 4 x).div_const 4)).congr_deriv (by ring)
      have hd : HasDerivAt (fun s => s ^ 2 / 2 + s ^ 4 / 4 - h s)
          (x + x ^ 3 - (1 / 2 : ℝ) * log ((1 + x) / (1 - x))) x := hd2.sub hd1
      rw [hd.deriv]
      linarith [hlog_le x ⟨hx.1, hx.2.trans_le hδh⟩]
  have hval := hmono ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  simp only [h0, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_div, add_zero, sub_zero] at hval
  linarith

/-! ### Part 1: Theorem 3(3) Asymptotic tightness -/

set_option maxHeartbeats 800000 in
/-- Theorem 3(3): Whenever `b(n), k(n) → ∞` with `b(n) = o(n)` and `k(n) = o(n)`,
`(ln F_{b(n)}(n, k(n)) - G(b(n) ln 2, k(n))) / min(b(n), k(n)) → 0`. -/
theorem sublinear_asymptotic_tightness (hBB : BonamiBecknerHyp) (b k : ℕ → ℕ)
    (hvalid : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n ∧ 1 ≤ b n)
    (hb_inf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    (hk_inf : Tendsto (fun n => (k n : ℝ)) atTop atTop)
    (hb_o : Tendsto (fun n => (b n : ℝ) / n) atTop (nhds 0))
    (hk_o : Tendsto (fun n => (k n : ℝ) / n) atTop (nhds 0)) :
    Tendsto (fun n => (log (F n (k n) (b n)) - G ((b n : ℝ) * log 2) (k n)) /
      min (b n : ℝ) (k n : ℝ)) atTop (nhds 0) := by
  -- Use squeeze: upper bound is 0 (by Theorem 3(1)), lower bound tends to 0 (by Theorem 3(2))
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Show that for large n, 0 ≥ (log F - G) / min(b, k) ≥ -ε
  -- Let d(n) = min (n - k n) (b n ^ 2).
  let d (n : ℕ) : ℕ := min (n - k n) (b n ^ 2)
  have hd_ratio_b : Tendsto (fun n => (b n : ℝ) / (d n : ℝ)) atTop (nhds 0) := by
    -- d n = min (n - k n) (b n ^ 2), so b/d = max (b/(n-k)) (1/b) → 0
    have h1 : Tendsto (fun n => (b n : ℝ) / ((n : ℝ) - k n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n => 1 - (k n : ℝ) / n) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hk_o
      have hq := hb_o.div hden one_ne_zero
      rw [zero_div] at hq
      refine hq.congr' ?_
      filter_upwards [hvalid, eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hnk_ne : (n : ℝ) - k n ≠ 0 := by
        have hlt : (k n : ℝ) < (n : ℝ) := by exact_mod_cast hn.2.1
        linarith
      have h1m_ne : 1 - (k n : ℝ) / n ≠ 0 := by
        have hlt : (k n : ℝ) / n < 1 := (div_lt_one hn_pos).2 (by exact_mod_cast hn.2.1)
        linarith
      simp only [Pi.div_apply]
      field_simp [hn_pos.ne', hnk_ne, h1m_ne]
    have h2 : Tendsto (fun n => (1 : ℝ) / (b n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hb_inf
    have hmax : Tendsto (fun n => max ((b n : ℝ) / ((n : ℝ) - k n)) (1 / (b n : ℝ))) atTop (nhds 0) := by
      simpa using h1.max h2
    refine squeeze_zero' ?_ ?_ hmax
    · filter_upwards [hvalid] with n _; positivity
    · filter_upwards [hvalid] with n hn
      have hbn : (0 : ℝ) < b n := by exact_mod_cast hn.2.2
      have hnk : (0 : ℝ) < (n : ℝ) - k n := by
        have hlt : (k n : ℝ) < (n : ℝ) := by exact_mod_cast hn.2.1
        linarith
      dsimp [d]
      by_cases hle : n - k n ≤ b n ^ 2
      · rw [min_eq_left hle, Nat.cast_sub hn.2.1.le]; exact le_max_left _ _
      · rw [min_eq_right (le_of_not_ge hle), Nat.cast_pow]
        have : (b n : ℝ) / (b n : ℝ) ^ 2 = 1 / (b n : ℝ) := by field_simp [hbn.ne']
        rw [this]; exact le_max_right _ _
  have hlogd_o : Tendsto (fun n => log ((d n : ℝ) + 1) / (b n : ℝ)) atTop (nhds 0) := by
    -- d n + 1 ≤ b n ^ 2 + 1 ≤ 2 b n ^ 2, so log(d+1) / b ≤ (log 2 + 2 log b) / b → 0
    have hlogb_o : Tendsto (fun n => (log 2 + 2 * log (b n : ℝ)) / (b n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => log 2 / (b n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hb_inf
      have h2 : Tendsto (fun n => log (b n : ℝ) / (b n : ℝ)) atTop (nhds 0) := by
        have h2' := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hb_inf
        simpa [Function.comp_def] using h2'
      have h3 := h1.add (h2.const_mul 2)
      simpa [add_div, mul_div_assoc] using h3
    refine squeeze_zero' ?_ ?_ hlogb_o
    · filter_upwards [hvalid] with n _
      exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (d n)])) (Nat.cast_nonneg _)
    · filter_upwards [hvalid] with n hn
      have hbn : (0 : ℝ) < b n := by exact_mod_cast hn.2.2
      have hd_le : (d n : ℝ) + 1 ≤ 2 * (b n : ℝ) ^ 2 := by
        have h1 : (d n : ℝ) ≤ (b n : ℝ) ^ 2 := by exact_mod_cast min_le_right (n - k n) (b n ^ 2)
        have h2 : (1 : ℝ) ≤ (b n : ℝ) ^ 2 := by
          have hb1' : (1 : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hn.2.2
          nlinarith
        linarith
      have hlog_le : log ((d n : ℝ) + 1) ≤ log 2 + 2 * log (b n : ℝ) := by
        calc
          log ((d n : ℝ) + 1) ≤ log (2 * (b n : ℝ) ^ 2) := Real.log_le_log (by positivity) hd_le
          _ = log 2 + 2 * log (b n : ℝ) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      exact div_le_div_of_nonneg_right hlog_le hbn.le
  have hlogmin_o : Tendsto (fun n => (log (min (b n : ℝ) (k n : ℝ)) + 6) / min (b n : ℝ) (k n : ℝ))
      atTop (nhds 0) := by
    have hmin_inf : Tendsto (fun n => min (b n : ℝ) (k n : ℝ)) atTop atTop := by
      rw [tendsto_atTop]
      intro M
      filter_upwards [hb_inf.eventually (eventually_ge_atTop M),
        hk_inf.eventually (eventually_ge_atTop M)] with n h1 h2
      exact le_min h1 h2
    have h1 : Tendsto (fun x : ℝ => (log x + 6) / x) atTop (nhds 0) := by
      have ha : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hb' : Tendsto (fun x : ℝ => (6 : ℝ) / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [add_div] using ha.add hb'
    exact h1.comp hmin_inf
  -- Combine all eventually conditions
  have hev : ∀ᶠ n in atTop,
      (1 ≤ k n ∧ k n < n ∧ 1 ≤ b n) ∧
      2 ≤ b n ∧
      (b n : ℝ) / (d n : ℝ) < 1 / 32 ∧
      log ((d n : ℝ) + 1) / (b n : ℝ) < min (log 2 / 8) (ε * log 2 / 32) ∧
      (b n : ℝ) / (d n : ℝ) < ε / 32 ∧
      (log (min (b n : ℝ) (k n : ℝ)) + 6) / min (b n : ℝ) (k n : ℝ) < ε / 2 ∧
      1 ≤ min (b n : ℝ) (k n : ℝ) := by
    have hlog2_pos : 0 < log 2 := Real.log_pos (by norm_num)
    filter_upwards [hvalid,
      hb_inf.eventually (eventually_ge_atTop (2 : ℝ)),
      hk_inf.eventually (eventually_ge_atTop (1 : ℝ)),
      hd_ratio_b.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)),
      hlogd_o.eventually (gt_mem_nhds (lt_min (by positivity : 0 < log 2 / 8) (by positivity : 0 < ε * log 2 / 32))),
      hd_ratio_b.eventually (gt_mem_nhds (by positivity : 0 < ε / 32)),
      hlogmin_o.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))]
      with n hn hb2 hk1 hdr1 hld hdr2 hlm
    exact ⟨hn, by exact_mod_cast hb2, hdr1, hld, hdr2, hlm, le_min (by linarith) hk1⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨⟨hk1, hkn, hb1⟩, hb2, hdr1, hld, hdr2, hlm, hmin1⟩ := hN0 n hn
  have hlog2_pos : 0 < log 2 := Real.log_pos (by norm_num)
  have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast hb1
  have hkn_pos : (0 : ℝ) < k n := by exact_mod_cast hk1
  have hmin_pos : 0 < min (b n : ℝ) (k n : ℝ) := lt_min hbn_pos hkn_pos
  let B : ℝ := (b n : ℝ) * log 2
  have hB_pos : 0 < B := mul_pos hbn_pos hlog2_pos
  have hd_pos : 0 < d n := by
    have : 0 < n - k n := Nat.sub_pos_of_lt hkn
    have : 0 < b n ^ 2 := by positivity
    exact lt_min ‹0 < n - k n› ‹0 < b n ^ 2›
  have hdr_pos : (0 : ℝ) < d n := by exact_mod_cast hd_pos
  have hdn : d n ≤ n := (min_le_left _ _).trans (Nat.sub_le n (k n))
  have hdn_k : k n ≤ n - d n := by
    have : d n ≤ n - k n := min_le_left _ _
    omega
  -- Upper bound from Theorem 3(1)
  have hub : log (F n (k n) (b n)) ≤ G B (k n) := log_F_le_G hBB hk1 hkn.le hb1
  -- Lower bound from Theorem 3(2): choose minimal t ∈ {0, ..., d n / 2} with C(d, t) / 2^d ≥ 2^{-b}
  have hex_t : ∃ t ≤ d n / 2, (1 : ℝ) / (2 : ℝ) ^ b n ≤ ((d n).choose t : ℝ) / (2 : ℝ) ^ d n := by
    refine ⟨d n / 2, le_rfl, ?_⟩
    -- At t = d/2, choose d (d/2) is the max binomial coefficient, so ≥ 2^d / (d + 1) ≥ 2^d / 2^b
    have hmax : ∀ j ≤ d n, (d n).choose j ≤ (d n).choose (d n / 2) :=
      fun j _ => Nat.choose_le_middle j (d n)
    have hsum : (2 : ℕ) ^ d n ≤ (d n + 1) * (d n).choose (d n / 2) := by
      rw [← Nat.sum_range_choose]
      calc
        ∑ j ∈ range (d n + 1), (d n).choose j
            ≤ ∑ _j ∈ range (d n + 1), (d n).choose (d n / 2) :=
          sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (mem_range.mp hj))
        _ = (d n + 1) * (d n).choose (d n / 2) := by simp
    have hsumR : (2 : ℝ) ^ d n ≤ ((d n : ℝ) + 1) * ((d n).choose (d n / 2) : ℝ) := by
      exact_mod_cast hsum
    have hd1_le : (d n : ℝ) + 1 ≤ (2 : ℝ) ^ b n := by
      -- log(d + 1) < (log 2 / 4) * b < b * log 2 = log(2^b)
      have h1 : log ((d n : ℝ) + 1) < B := by
        have := hld.trans_le (min_le_left _ _)
        rw [div_lt_iff₀ hbn_pos] at this
        dsimp [B]; linarith
      rw [← Real.exp_log (by positivity : (0 : ℝ) < d n + 1)]
      calc
        Real.exp (log ((d n : ℝ) + 1)) ≤ Real.exp B := Real.exp_le_exp.mpr h1.le
        _ = (2 : ℝ) ^ b n := by
          dsimp [B]; rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (d n).choose (d n / 2) by exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)]
  let t : ℕ := Nat.find hex_t
  have ht_spec : t ≤ d n / 2 ∧ (1 : ℝ) / (2 : ℝ) ^ b n ≤ ((d n).choose t : ℝ) / (2 : ℝ) ^ d n :=
    Nat.find_spec hex_t
  have ht_pos : 1 ≤ t := by
    by_contra! ht0
    have htz : t = 0 := by omega
    have hge := ht_spec.2
    rw [htz, Nat.choose_zero_right, Nat.cast_one] at hge
    -- 1 / 2^b ≤ 1 / 2^d implies d ≤ b, contradicting b / d < 1/32
    have hdb : (d n : ℝ) ≤ b n := by
      have hpow : (2 : ℝ) ^ d n ≤ (2 : ℝ) ^ b n := by
        rw [one_div_le_one_div (by positivity) (by positivity)] at hge; exact hge
      have hnat : d n ≤ b n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by exact_mod_cast hpow)
      exact_mod_cast hnat
    have : 1 ≤ (b n : ℝ) / (d n : ℝ) := (one_le_div hdr_pos).2 hdb
    linarith
  have ht_min : ((d n).choose (t - 1) : ℝ) / (2 : ℝ) ^ d n < 1 / (2 : ℝ) ^ b n := by
    have hnot := Nat.find_min hex_t (show t - 1 < t by omega)
    push Not at hnot
    exact hnot (by omega)
  -- Adjacent binomial ratio: C(d, t) ≤ d * C(d, t - 1)
  have hadj : ((d n).choose t : ℝ) ≤ (d n : ℝ) * ((d n).choose (t - 1) : ℝ) := by
    have hnat := Nat.choose_succ_right_eq (d n) (t - 1)
    rw [Nat.sub_add_cancel ht_pos] at hnat
    have hle : (d n).choose t ≤ (d n).choose (t - 1) * (d n) := by
      calc (d n).choose t ≤ (d n).choose t * t := Nat.le_mul_of_pos_right _ ht_pos
        _ = (d n).choose (t - 1) * (d n - (t - 1)) := hnat
        _ ≤ (d n).choose (t - 1) * d n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hR : ((d n).choose t : ℝ) ≤ ((d n).choose (t - 1) : ℝ) * (d n : ℝ) := by exact_mod_cast hle
    linarith
  have hp_upper : ((d n).choose t : ℝ) / (2 : ℝ) ^ d n < (d n : ℝ) / (2 : ℝ) ^ b n := by
    calc
      ((d n).choose t : ℝ) / (2 : ℝ) ^ d n
          ≤ (d n : ℝ) * (((d n).choose (t - 1) : ℝ) / (2 : ℝ) ^ d n) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hadj (by positivity)
      _ < (d n : ℝ) * (1 / (2 : ℝ) ^ b n) := mul_lt_mul_of_pos_left ht_min hdr_pos
      _ = (d n : ℝ) / (2 : ℝ) ^ b n := by ring
  -- Apply binomial entropy bounds to get B - 2 log(d + 1) ≤ d * (log 2 - h_e(t/d)) ≤ B
  have ht_le_d : t ≤ d n := ht_spec.1.trans (Nat.div_le_self _ _)
  have hent_lo2 : B - 2 * log ((d n : ℝ) + 1) ≤ (d n : ℝ) * (log 2 - binaryEntropyNats ((t : ℝ) / d n)) := by
    have h1 := exp_entropy_div_le_choose hd_pos ht_le_d
    have h2 : Real.exp ((d n : ℝ) * binaryEntropyNats ((t : ℝ) / d n)) / ((d n : ℝ) + 1) <
        (d n : ℝ) * (2 : ℝ) ^ d n / (2 : ℝ) ^ b n := by
      have hmul : ((d n).choose t : ℝ) < (d n : ℝ) * (2 : ℝ) ^ d n / (2 : ℝ) ^ b n := by
        have := mul_lt_mul_of_pos_right hp_upper (by positivity : (0 : ℝ) < (2 : ℝ) ^ d n)
        rw [div_mul_cancel₀ _ (by positivity), div_mul_eq_mul_div] at this
        exact this
      exact h1.trans_lt hmul
    have hlog := Real.log_lt_log (by positivity) h2
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
      Real.log_div (by positivity) (by positivity), Real.log_mul hdr_pos.ne' (by positivity),
      Real.log_pow, Real.log_pow] at hlog
    have hld_le : log (d n : ℝ) ≤ log ((d n : ℝ) + 1) := Real.log_le_log hdr_pos (by linarith)
    dsimp [B]; linarith
  have hent_hi : (d n : ℝ) * (log 2 - binaryEntropyNats ((t : ℝ) / d n)) ≤ B := by
    have h1 := choose_le_exp_entropy hd_pos ht_le_d
    have h2 : (2 : ℝ) ^ d n / (2 : ℝ) ^ b n ≤ Real.exp ((d n : ℝ) * binaryEntropyNats ((t : ℝ) / d n)) := by
      have hmul := mul_le_mul_of_nonneg_right ht_spec.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d n)
      rw [div_mul_cancel₀ _ (by positivity), one_div_mul_eq_div] at hmul
      exact hmul.trans h1
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at hlog
    dsimp [B]; linarith
  -- Let δt = (d - 2t) / d ∈ [0, 1). Since t ≥ 1, δt < 1.
  let δt : ℝ := ((d n : ℝ) - 2 * t) / d n
  have hδt_nn : 0 ≤ δt := by
    dsimp [δt]; apply div_nonneg _ hdr_pos.le
    have : 2 * t ≤ d n := by omega
    have : (2 * t : ℝ) ≤ d n := by exact_mod_cast this
    linarith
  have hδt_lt1 : δt < 1 := by
    dsimp [δt]; rw [div_lt_one hdr_pos]
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht_pos
    linarith
  have htd_eq : (t : ℝ) / d n = (1 - δt) / 2 := by dsimp [δt]; field_simp [hdr_pos.ne']; ring
  rw [htd_eq] at hent_lo2 hent_hi
  -- From binaryEntropy_gap_bounds: d * δt^2 / 2 ≤ d * (log 2 - h_e) ≤ B
  have h2A_le_B : (d n : ℝ) * δt ^ 2 / 2 ≤ B := by
    have h := mul_le_mul_of_nonneg_left (binaryEntropy_gap_bounds hδt_nn hδt_lt1) hdr_pos.le
    linarith
  have hδt_le_half : δt ≤ 1 / 2 := by
    -- δt^2 ≤ 2 B / d = 2 (log 2) (b / d) < 2 * 1 * (1/32) = 1/16 < 1/4
    have hlog2_lt1 : log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
    have hsq : δt ^ 2 ≤ 1 / 4 := by
      have h1 : δt ^ 2 ≤ 2 * B / d n := by rw [le_div_iff₀ hdr_pos]; linarith
      have h2 : 2 * B / d n = 2 * log 2 * ((b n : ℝ) / d n) := by dsimp [B]; ring
      nlinarith [h1, h2, hdr1, hlog2_lt1, hlog2_pos]
    nlinarith [hδt_nn]
  -- From binaryEntropy_gap_upper: B - 2 log(d+1) ≤ d * (δt^2 / 2 + δt^4 / 4)
  have h2A_ge : B - 2 * log ((d n : ℝ) + 1) - (d n : ℝ) * δt ^ 4 / 4 ≤ (d n : ℝ) * δt ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left (binaryEntropy_gap_upper hδt_nn hδt_le_half) hdr_pos.le
    linarith
  -- Note 2A = d * δt^2 / 2, and d * δt^4 / 4 ≤ B^2 / d = (log 2)^2 * b * (b / d)
  let A : ℝ := ((d n : ℝ) - 2 * t) ^ 2 / (4 * d n)
  have h2A_eq : 2 * A = (d n : ℝ) * δt ^ 2 / 2 := by
    dsimp [A, δt]; field_simp [hdr_pos.ne']; ring
  have hδ4_bound : (d n : ℝ) * δt ^ 4 / 4 ≤ B ^ 2 / d n := by
    have h1 : δt ^ 2 ≤ 2 * B / d n := by rw [le_div_iff₀ hdr_pos]; linarith
    have h2 : δt ^ 4 = (δt ^ 2) ^ 2 := by ring
    have h3 : (δt ^ 2) ^ 2 ≤ (2 * B / d n) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h4 : (d n : ℝ) * (2 * B / d n) ^ 2 / 4 = B ^ 2 / d n := by field_simp [hdr_pos.ne']; ring
    nlinarith [h2, h3, h4, hdr_pos]
  -- Also 2A ≥ B / 2! (since 2 log(d+1) ≤ B/4 and B^2 / d ≤ B/4)
  have h2A_ge_half : B / 2 ≤ 2 * A := by
    have hld1 : 2 * log ((d n : ℝ) + 1) ≤ B / 4 := by
      have := hld.trans_le (min_le_left _ _)
      rw [div_lt_iff₀ hbn_pos] at this
      dsimp [B]; linarith
    have hB2d : B ^ 2 / d n ≤ B / 4 := by
      have hlog2_lt1 : log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
      have heq : B ^ 2 / d n = B * (log 2 * ((b n : ℝ) / d n)) := by dsimp [B]; ring
      have hprod_le : log 2 * ((b n : ℝ) / d n) ≤ 1 / 4 := by nlinarith [hdr1, hlog2_lt1, hlog2_pos]
      rw [heq]; nlinarith [hprod_le, hB_pos]
    linarith [h2A_ge, h2A_eq, hδ4_bound]
  -- Hence A > 0, so 2*t < d n!
  have h2t_lt : 2 * t < d n := by
    by_contra! hge
    have hδ0 : δt = 0 := by
      have h1 : 2 * t = d n := by omega
      dsimp [δt]; rw [show (2 : ℝ) * t = d n by exact_mod_cast h1, sub_self, zero_div]
    rw [hδ0] at h2A_eq
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div] at h2A_eq
    linarith
  -- Apply Theorem 3(2) (log_F_ge_G_sub)!
  have hkl : k n - min (k n) (Nat.floor A) ≤ n - d n :=
    (Nat.sub_le _ _).trans hdn_k
  have hlb := log_F_ge_G_sub hb2 hk1 hkn.le hd_pos hdn h2t_lt ht_spec.2 hkl
  -- Apply G_lipschitz_B to |G(2A, k) - G(B, k)|
  have hlip := G_lipschitz_B (by linarith : 0 < 2 * A) hB_pos hkn_pos
  have hmin_2A_B : min (2 * A) B = 2 * A := min_eq_left (by linarith [h2A_eq, h2A_le_B])
  rw [hmin_2A_B] at hlip
  have hdiff_2A_B : |2 * A - B| ≤ 2 * log ((d n : ℝ) + 1) + B ^ 2 / d n := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [h2A_eq, h2A_le_B])]
    linarith [h2A_ge, h2A_eq, hδ4_bound]
  -- Bound min(1, 2k/(2A)) * |2A - B| ≤ (ε / 2) * min(b, k)
  have hG_err : |G (2 * A) (k n) - G B (k n)| ≤ (ε / 2) * min (b n : ℝ) (k n : ℝ) := by
    have hcoeff : min 1 (2 * (k n : ℝ) / (2 * A)) ≤ 4 * min (b n : ℝ) (k n : ℝ) / B := by
      -- min(1, k/A) ≤ 4 min(b, k) / B:
      -- If b ≤ k: min(1, k/A) ≤ 1 ≤ 4 / log 2 * (b / b) = 4 b / B (since log 2 < 1 < 4)
      -- If k < b: min(1, k/A) ≤ k / A = 2 k / (2 A) ≤ 2 k / (B / 2) = 4 k / B!
      by_cases hbk : (b n : ℝ) ≤ k n
      · rw [min_eq_left hbk]
        have hlog2_lt4 : log 2 < 4 := by
          have : log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
          linarith
        calc
          min 1 (2 * (k n : ℝ) / (2 * A)) ≤ 1 := min_le_left _ _
          _ ≤ 4 * (b n : ℝ) / B := by
            rw [le_div_iff₀ hB_pos]; dsimp [B]; nlinarith [hbn_pos]
      · push Not at hbk
        rw [min_eq_right hbk.le]
        calc
          min 1 (2 * (k n : ℝ) / (2 * A)) ≤ 2 * (k n : ℝ) / (2 * A) := min_le_right _ _
          _ ≤ 2 * (k n : ℝ) / (B / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2A_ge_half
          _ = 4 * (k n : ℝ) / B := by ring
    have h1 : (2 * log ((d n : ℝ) + 1) + B ^ 2 / d n) / B ≤ ε / 8 := by
      have hld_e : 2 * log ((d n : ℝ) + 1) / B < ε / 8 * (1 / 2) := by
        have hld' := hld.trans_le (min_le_right _ _)
        rw [div_lt_iff₀ hbn_pos] at hld'
        rw [div_lt_iff₀ hB_pos]; dsimp [B]; nlinarith [hld', hlog2_pos]
      have hB2_e : B ^ 2 / d n / B < ε / 32 := by
        have hlog2_lt1 : log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
        have : B ^ 2 / d n / B = log 2 * ((b n : ℝ) / d n) := by dsimp [B]; field_simp [hB_pos.ne', hdr_pos.ne']
        rw [this]; nlinarith [hdr2, hlog2_lt1, hlog2_pos]
      rw [add_div]; linarith
    calc
      |G (2 * A) (k n) - G B (k n)|
          ≤ min 1 (2 * (k n : ℝ) / (2 * A)) * |2 * A - B| := hlip
      _ ≤ (4 * min (b n : ℝ) (k n : ℝ) / B) * (2 * log ((d n : ℝ) + 1) + B ^ 2 / d n) :=
        mul_le_mul hcoeff hdiff_2A_B (abs_nonneg _) (by positivity)
      _ = 4 * min (b n : ℝ) (k n : ℝ) * ((2 * log ((d n : ℝ) + 1) + B ^ 2 / d n) / B) := by ring
      _ ≤ 4 * min (b n : ℝ) (k n : ℝ) * (ε / 8) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (ε / 2) * min (b n : ℝ) (k n : ℝ) := by ring
  -- Bound log(max ℓ 1) + 6 ≤ (ε / 2) * min(b, k)
  have hℓ_le_min : ((max (min (k n) (Nat.floor A)) 1 : ℕ) : ℝ) ≤ min (b n : ℝ) (k n : ℝ) := by
    have hfl_le_b : (Nat.floor A : ℝ) ≤ b n := by
      have hlog2_lt1 : log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hA_le_b : A ≤ b n := by
        have h1 : 2 * A ≤ (b n : ℝ) * log 2 := by linarith [h2A_eq, h2A_le_B]
        have h2 : (b n : ℝ) * log 2 ≤ (b n : ℝ) := mul_le_of_le_one_right hbn_pos.le hlog2_lt1.le
        linarith
      exact (Nat.floor_le (by linarith)).trans hA_le_b
    have hmin_le : ((min (k n) (Nat.floor A) : ℕ) : ℝ) ≤ min (b n : ℝ) (k n : ℝ) := by
      rw [Nat.cast_min]
      exact le_min ((min_le_right _ _).trans hfl_le_b) (min_le_left _ _)
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hmin_le hmin1
  have hlogℓ_le : log ((max (min (k n) (Nat.floor A)) 1 : ℕ) : ℝ) + 6 <
      (ε / 2) * min (b n : ℝ) (k n : ℝ) := by
    have hlog_mono : log ((max (min (k n) (Nat.floor A)) 1 : ℕ) : ℝ) ≤ log (min (b n : ℝ) (k n : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < max (min (k n) (Nat.floor A)) 1 by omega)) hℓ_le_min
    have hlm' : log (min (b n : ℝ) (k n : ℝ)) + 6 < (ε / 2) * min (b n : ℝ) (k n : ℝ) :=
      (div_lt_iff₀ hmin_pos).mp hlm
    linarith
  -- Finish the ε-bound!
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · rw [lt_div_iff₀ hmin_pos]
    have hG_lb : G B (k n) - (ε / 2) * min (b n : ℝ) (k n : ℝ) ≤ G (2 * A) (k n) := by
      linarith [(abs_le.mp hG_err).1]
    linarith [hlb, hG_lb, hlogℓ_le]
  · rw [div_lt_iff₀ hmin_pos]
    linarith [hub, mul_pos hε hmin_pos]

/-! ### Part 2: Corollary 1 (Exact polynomial-bandwidth exponent) -/

/-- Elementary binomial bounds: `(n / k)^k ≤ C(n, k) ≤ (e * n / k)^k` for `1 ≤ k ≤ n`. -/
theorem choose_bounds_elementary {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / k) ^ k ≤ (n.choose k : ℝ) ∧
      (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hk1.trans hkn)
  constructor
  · -- (n/k)^k ≤ C(n, k): by induction on k? Simpler: ∏_{i=0}^{k-1} (n - i) / (k - i) ≥ (n / k)^k
    -- since for 0 ≤ i < k ≤ n, (n - i) / (k - i) ≥ n / k ↔ k(n - i) ≥ n(k - i) ↔ i(n - k) ≥ 0!
    have hprod : (n.choose k : ℝ) * (k.factorial : ℝ) = ∏ i ∈ range k, ((n : ℝ) - i) := by
      have hnat : n.choose k * k.factorial = n.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hcast : ((n.choose k * k.factorial : ℕ) : ℝ) = (n.descFactorial k : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul] at hcast
      rw [hcast, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply prod_congr rfl; intro i hi
      exact Nat.cast_sub ((mem_range.mp hi).le.trans hkn)
    have hfac : (k.factorial : ℝ) = ∏ i ∈ range k, ((k : ℝ) - i) := by
      have hnat : k.factorial = k.descFactorial k := (Nat.descFactorial_self k).symm
      rw [hnat, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply prod_congr rfl; intro i hi
      exact Nat.cast_sub (mem_range.mp hi).le
    have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [← mul_le_mul_iff_left₀ hfac_pos, hprod, hfac]
    have hcard_r : (range k).card = k := Finset.card_range k
    rw [show ((n : ℝ) / k) ^ k * ∏ i ∈ range k, ((k : ℝ) - i) =
        ∏ i ∈ range k, ((n : ℝ) / k * ((k : ℝ) - i)) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_r]]
    have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ), (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) →
        ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (mem_insert_self a t))
          (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
          (prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
          ((hf a (mem_insert_self a t)).trans (hfg a (mem_insert_self a t)))
    refine hprod_le (range k) (fun i => (n : ℝ) / k * ((k : ℝ) - i)) (fun i => (n : ℝ) - i)
      (fun i hi => mul_nonneg (div_nonneg hn_pos.le hk_pos.le)
        (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hi).le)))
      (fun i hi => ?_)
    have hi_le : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
    have hk_le_n : (k : ℝ) ≤ n := by exact_mod_cast hkn
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    nlinarith
  · -- C(n, k) ≤ (e * n / k)^k: follows from C(n, k) ≤ n^k / k! and k! ≥ (k / e)^k
    have hchoose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
      have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      rw [le_div_iff₀ hfac_pos]
      have hnat : n.choose k * k.factorial = n.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hle : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
      exact_mod_cast hnat ▸ hle
    have hfac_ge : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
      -- (k^k / k!) ≤ exp(k) by Taylor series Real.sum_le_exp_of_nonneg!
      have hexp := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) hk_pos.le (k + 1)
      have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
        (single_le_sum (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_self k))).trans hexp
      have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
      rw [div_le_iff₀ hfac_pos] at hterm
      linarith
    have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    calc
      (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := hchoose_le
      _ ≤ (n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
      _ = (Real.exp 1 * n / k) ^ k := by
        rw [div_pow, div_div_eq_mul_div, div_pow, mul_pow]
        ring

/-- Corollary 1 (Fourier energy ratio exponent):
Fix `β ∈ (0, 1)`. If `b(n) = n^{β + o(1)}` and `1 ≤ k(n) = n^{o(1)}`, then
`ln(N / F_{b(n)}(n, k(n))) / (k(n) ln n) → 1 - β`. -/
theorem poly_bandwidth_energy_exponent (hBB : BonamiBecknerHyp) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (b k : ℕ → ℕ)
    (hvalid : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n ∧ 1 ≤ b n)
    (hb_exp : Tendsto (fun n => log (b n : ℝ) / log (n : ℝ)) atTop (nhds β))
    (hk_exp : Tendsto (fun n => log (k n : ℝ) / log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => log ((n.choose (k n) : ℝ) / F n (k n) (b n)) / ((k n : ℝ) * log (n : ℝ)))
      atTop (nhds (1 - β)) := by
  -- Step 1: log N / (k log n) → 1
  have hlogN : Tendsto (fun n => log (n.choose (k n) : ℝ) / ((k n : ℝ) * log (n : ℝ)))
      atTop (nhds 1) := by
    have hlo : Tendsto (fun n => 1 - log (k n : ℝ) / log (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hk_exp
    have hhi : Tendsto (fun n => 1 + (1 - log (k n : ℝ)) / log (n : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / log (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_natCast
      simpa [sub_div] using tendsto_const_nhds.add (h1.sub hk_exp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hvalid, eventually_ge_atTop 2] with n hn hn2
      have hkn_pos : (0 : ℝ) < k n := by exact_mod_cast hn.1
      have hlogn_pos : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hc := (choose_bounds_elementary hn.1 hn.2.1.le).1
      have hlog := Real.log_le_log (by positivity) hc
      rw [Real.log_pow, Real.log_div (by positivity) hkn_pos.ne'] at hlog
      rw [le_div_iff₀ (mul_pos hkn_pos hlogn_pos)]
      have : (1 - log (k n : ℝ) / log (n : ℝ)) * ((k n : ℝ) * log (n : ℝ)) =
          (k n : ℝ) * (log (n : ℝ) - log (k n : ℝ)) := by field_simp [hlogn_pos.ne']
      linarith
    · filter_upwards [hvalid, eventually_ge_atTop 2] with n hn hn2
      have hkn_pos : (0 : ℝ) < k n := by exact_mod_cast hn.1
      have hlogn_pos : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hc := (choose_bounds_elementary hn.1 hn.2.1.le).2
      have hlog := Real.log_le_log (by exact_mod_cast Nat.choose_pos hn.2.1.le) hc
      rw [Real.log_pow, Real.log_div (by positivity) hkn_pos.ne',
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at hlog
      rw [div_le_iff₀ (mul_pos hkn_pos hlogn_pos)]
      have : (1 + (1 - log (k n : ℝ)) / log (n : ℝ)) * ((k n : ℝ) * log (n : ℝ)) =
          (k n : ℝ) * (1 + log (n : ℝ) - log (k n : ℝ)) := by field_simp [hlogn_pos.ne']; ring
      linarith
  -- Step 2: log F / (k log n) → β
  -- Upper bound: log F ≤ G(b log 2, k) ≤ k * log(2 e b log 2 / k) + ...
  -- Actually G(B, k) ≤ Gobj(B, k, k / (2B)) = 2B * (k/(2B)) / (1 + k/(2B)) + k log(2B/k) ≤ k + k log(2B/k) = k log(2eB/k)!
  -- Look how clean that is — works for ALL k ≤ 2B without even needing small-ratio bound!
  have hlogF : Tendsto (fun n => log (F n (k n) (b n)) / ((k n : ℝ) * log (n : ℝ)))
      atTop (nhds β) := by
    -- Show b(n) - 1 ≥ k(n) and b(n) - 1 ≤ n eventually, and log(b(n) - 1) / log n → β
    have hbm1_exp : Tendsto (fun n => log ((b n : ℝ) - 1) / log (n : ℝ)) atTop (nhds β) := by
      have hb_inf : Tendsto (fun n => (b n : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        have hlogn := tendsto_log_natCast
        have hev : ∀ᶠ (n : ℕ) in atTop, (β / 2) * log (n : ℝ) ≤ log (b n : ℝ) ∧ log (max M 1) ≤ (β / 2) * log (n : ℝ) ∧ 2 ≤ n := by
          filter_upwards [hb_exp.eventually (lt_mem_nhds (by linarith : β / 2 < β)),
            hlogn.eventually (eventually_ge_atTop (log (max M 1) / (β / 2))),
            eventually_ge_atTop 2] with n h1 h2 hn2
          have hlp : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
          exact ⟨(lt_div_iff₀ hlp).mp h1 |>.le, by rw [div_le_iff₀ (by positivity)] at h2; linarith, hn2⟩
        obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
        refine ⟨N0, fun n hn => ?_⟩
        obtain ⟨h1, h2, _⟩ := hN0 n hn
        have h3 : log (max M 1) ≤ log (b n : ℝ) := h2.trans h1
        have h4 : max M 1 ≤ (b n : ℝ) := by
          by_contra! hlt
          by_cases hb0 : b n = 0
          · have h1' : (β / 2) * log (n : ℝ) ≤ 0 := by simpa [hb0] using h1
            have hlt1 : 1 < n := by have := (hN0 n hn).2.2; omega
            have : 0 < (β / 2) * log (n : ℝ) := mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hlt1))
            linarith
          · have hbp : (0 : ℝ) < b n := by exact_mod_cast Nat.pos_of_ne_zero hb0
            linarith [Real.log_lt_log hbp hlt]
        exact (le_max_left M 1).trans h4
      have hdiff : Tendsto (fun n => log (1 - 1 / (b n : ℝ)) / log (n : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n => log (1 - 1 / (b n : ℝ))) atTop (nhds 0) := by
          have h10 : Tendsto (fun n => (1 : ℝ) - (1 : ℝ) / (b n : ℝ)) atTop (nhds 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hb_inf)
          have h11 := (Real.continuousAt_log one_ne_zero).tendsto.comp h10
          simpa [Function.comp_def] using h11
        have h2 : Tendsto (fun n : ℕ => (log (n : ℝ))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_log_natCast
        simpa [div_eq_mul_inv] using h1.mul h2
      have hsum := hb_exp.add hdiff
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [hb_inf.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop 2] with n hb2 _
      have hb_pos : (0 : ℝ) < b n := by linarith
      have h1m : 0 < 1 - 1 / (b n : ℝ) := by
        have : 1 / (b n : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hb_pos (by norm_num)).2 (by linarith)
        linarith
      have heq : (b n : ℝ) - 1 = (b n : ℝ) * (1 - 1 / (b n : ℝ)) := by field_simp [hb_pos.ne']
      rw [heq, Real.log_mul hb_pos.ne' h1m.ne', add_div]
    have hlo : Tendsto (fun n => log ((b n : ℝ) - 1) / log (n : ℝ) - log (k n : ℝ) / log (n : ℝ))
        atTop (nhds β) := by simpa using hbm1_exp.sub hk_exp
    have hhi : Tendsto (fun n : ℕ => (1 + log (2 * log 2)) / log (n : ℝ) +
        log (b n : ℝ) / log (n : ℝ) - log (k n : ℝ) / log (n : ℝ)) atTop (nhds β) := by
      have h1 : Tendsto (fun n : ℕ => (1 + log (2 * log 2)) / log (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_natCast
      simpa using (h1.add hb_exp).sub hk_exp
    -- Show eventually k n ≤ b n - 1 ≤ n and k n ≤ 2 * b n * log 2
    have hord : ∀ᶠ n in atTop, k n ≤ b n - 1 ∧ b n - 1 ≤ n ∧ (k n : ℝ) ≤ 2 * ((b n : ℝ) * log 2) := by
      have hlogn := tendsto_log_natCast
      filter_upwards [hvalid,
        hbm1_exp.eventually (lt_mem_nhds (by linarith : β / 2 < β)),
        hb_exp.eventually (gt_mem_nhds (by linarith : β < (1 + β) / 2)),
        hk_exp.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < β / 4)),
        hlogn.eventually (eventually_ge_atTop (4 / β)),
        eventually_ge_atTop 2] with n hn hbm1 hb_lt hk_lt hln hn2
      have hlp : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hbm1_pos : (0 : ℝ) < (b n : ℝ) - 1 := by
        by_contra! hle
        have hb1_le : b n ≤ 1 := by exact_mod_cast (show (b n : ℝ) ≤ 1 by linarith)
        have hb1 : b n = 1 := by omega
        rw [hb1, Nat.cast_one, sub_self, Real.log_zero, zero_div] at hbm1
        linarith
      have hk_le_bm1 : (k n : ℝ) ≤ (b n : ℝ) - 1 := by
        have h1 : log (k n : ℝ) < (β / 4) * log (n : ℝ) := (div_lt_iff₀ hlp).mp hk_lt
        have h2 : (β / 2) * log (n : ℝ) < log ((b n : ℝ) - 1) := (lt_div_iff₀ hlp).mp hbm1
        have h3 : log (k n : ℝ) < log ((b n : ℝ) - 1) := by nlinarith
        exact (Real.log_lt_log_iff (by exact_mod_cast hn.1) hbm1_pos).mp h3 |>.le
      have hb_le_n : (b n : ℝ) ≤ n := by
        have h1 : log (b n : ℝ) < ((1 + β) / 2) * log (n : ℝ) := (div_lt_iff₀ hlp).mp hb_lt
        have h2 : log (b n : ℝ) < log (n : ℝ) := by nlinarith
        exact (Real.log_lt_log_iff (by exact_mod_cast hn.2.2) (by exact_mod_cast (by omega : 0 < n))).mp h2 |>.le
      have hlog2_ge : (1 / 2 : ℝ) < log 2 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 4) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
        norm_num at hb; linarith [(abs_le.mp hb).2]
      refine ⟨?_, ?_, ?_⟩
      · have h1 : (k n : ℝ) ≤ ((b n - 1 : ℕ) : ℝ) := by rwa [Nat.cast_sub hn.2.2, Nat.cast_one]
        exact_mod_cast h1
      · have h1 : ((b n - 1 : ℕ) : ℝ) ≤ n := by rw [Nat.cast_sub hn.2.2, Nat.cast_one]; linarith
        exact_mod_cast h1
      · nlinarith [hk_le_bm1, hlog2_ge]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hvalid, hord, eventually_ge_atTop 2] with n hn ho hn2
      have hkn_pos : (0 : ℝ) < k n := by exact_mod_cast hn.1
      have hlogn_pos : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      -- Coordinate revelation bound: F_b ≥ C(b-1, k) ≥ ((b-1)/k)^k
      have hF_ge : (((b n - 1 : ℕ) : ℝ) / k n) ^ k n ≤ F n (k n) (b n) := by
        have h1 := (choose_bounds_elementary hn.1 ho.1).1
        have h2 := coordinate_revelation_bound (n := n) (k := k n) (b := b n) hn.2.2
        rw [min_eq_left ho.2.1] at h2
        exact h1.trans h2
      have hbm1_pos : (0 : ℝ) < (b n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ ((b n - 1 : ℕ) : ℝ) := by exact_mod_cast (hn.1.trans ho.1)
        rw [Nat.cast_sub hn.2.2, Nat.cast_one] at this; linarith
      have hbm1_nat_pos : (0 : ℝ) < ((b n - 1 : ℕ) : ℝ) := by exact_mod_cast (hn.1.trans ho.1)
      have hlog := Real.log_le_log (pow_pos (div_pos hbm1_nat_pos hkn_pos) _) hF_ge
      rw [Real.log_pow, Nat.cast_sub hn.2.2, Nat.cast_one,
        Real.log_div hbm1_pos.ne' hkn_pos.ne'] at hlog
      rw [le_div_iff₀ (mul_pos hkn_pos hlogn_pos)]
      have : (log ((b n : ℝ) - 1) / log (n : ℝ) - log (k n : ℝ) / log (n : ℝ)) *
          ((k n : ℝ) * log (n : ℝ)) = (k n : ℝ) * (log ((b n : ℝ) - 1) - log (k n : ℝ)) := by
        field_simp [hlogn_pos.ne']
      linarith
    · filter_upwards [hvalid, hord, eventually_ge_atTop 2] with n hn ho hn2
      have hkn_pos : (0 : ℝ) < k n := by exact_mod_cast hn.1
      have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast hn.2.2
      have hlogn_pos : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hlog2_pos : 0 < log 2 := Real.log_pos (by norm_num)
      let B : ℝ := (b n : ℝ) * log 2
      have hB_pos : 0 < B := mul_pos hbn_pos hlog2_pos
      have hz_mem : (k n : ℝ) / (2 * B) ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).2 ho.2.2⟩
      have hG_le : G B (k n) ≤ (k n : ℝ) * (1 + log (2 * log 2) + log (b n : ℝ) - log (k n : ℝ)) := by
        have h1 := G_le_Gobj hB_pos hkn_pos hz_mem
        unfold Gobj at h1
        have hterm1 : 2 * B * ((k n : ℝ) / (2 * B)) / (1 + (k n : ℝ) / (2 * B)) ≤ k n := by
          have hnum : 2 * B * ((k n : ℝ) / (2 * B)) = k n := by field_simp [hB_pos.ne']
          rw [hnum]
          exact div_le_self hkn_pos.le (by linarith [hz_mem.1])
        have hterm2 : -(k n : ℝ) * log ((k n : ℝ) / (2 * B)) =
            (k n : ℝ) * (log (2 * log 2) + log (b n : ℝ) - log (k n : ℝ)) := by
          rw [Real.log_div hkn_pos.ne' (by positivity),
            show 2 * B = (2 * log 2) * (b n : ℝ) by dsimp [B]; ring,
            Real.log_mul (by positivity) hbn_pos.ne']
          ring
        linarith
      have hF_le := (log_F_le_G hBB hn.1 hn.2.1.le hn.2.2).trans hG_le
      rw [div_le_iff₀ (mul_pos hkn_pos hlogn_pos)]
      have : ((1 + log (2 * log 2)) / log (n : ℝ) + log (b n : ℝ) / log (n : ℝ) -
          log (k n : ℝ) / log (n : ℝ)) * ((k n : ℝ) * log (n : ℝ)) =
          (k n : ℝ) * (1 + log (2 * log 2) + log (b n : ℝ) - log (k n : ℝ)) := by
        field_simp [hlogn_pos.ne']
      linarith
  -- Step 3: Subtract!
  have hsub := hlogN.sub hlogF
  refine hsub.congr' ?_
  filter_upwards [hvalid, eventually_ge_atTop 2] with n hn _
  have hN_pos : (0 : ℝ) < n.choose (k n) := by exact_mod_cast Nat.choose_pos hn.2.1.le
  have hF_pos : 0 < F n (k n) (b n) := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hn.2.1.le hn.2.2)
  rw [Real.log_div hN_pos.ne' hF_pos.ne', sub_div]

/-- Corollary 1 (Operational threshold exponent):
For fixed `β ∈ (0, 1)` and `η ∈ (0, 1/2)`, if `b(n) = n^{β + o(1)}` and `1 ≤ k(n) = n^{o(1)}`,
then both the Theorem 2 interactive lower bound and the Theorem 1 simultaneous upper bound
satisfy `ln(m) / (k(n) ln n) → 1 - β`. -/
theorem poly_bandwidth_threshold_exponents (hBB : BonamiBecknerHyp) {β η : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (b k : ℕ → ℕ)
    (hvalid : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n ∧ 1 ≤ b n)
    (hb_exp : Tendsto (fun n => log (b n : ℝ) / log (n : ℝ)) atTop (nhds β))
    (hk_exp : Tendsto (fun n => log (k n : ℝ) / log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n =>
        log (binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) / reversePenalty (1 - 2 * η) *
          ((n.choose (k n) : ℝ) / F n (k n) (b n))) / ((k n : ℝ) * log (n : ℝ)))
      atTop (nhds (1 - β)) ∧
    Tendsto (fun n =>
        log (8 * log (3 * ((n.choose (k n) : ℝ) - 1)) / (1 - 2 * η) ^ 2 *
          ((n.choose (k n) : ℝ) / F n (k n) (b n))) / ((k n : ℝ) * log (n : ℝ)))
      atTop (nhds (1 - β)) := by
  have hbase := poly_bandwidth_energy_exponent hBB hβ0 hβ1 b k hvalid hb_exp hk_exp
  have hρ : 1 - 2 * η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
  have hpen_pos : 0 < reversePenalty (1 - 2 * η) := reversePenalty_pos hρ
  have hklogn_inf : Tendsto (fun n : ℕ => (k n : ℝ) * log (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_log_natCast
    filter_upwards [hvalid, eventually_ge_atTop 2] with n hn hn2
    have h1 : (1 : ℝ) ≤ k n := by exact_mod_cast hn.1
    have hlp : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    nlinarith
  have hN_ge2 : ∀ᶠ (n : ℕ) in atTop, 2 ≤ n.choose (k n) := by
    filter_upwards [hvalid, eventually_ge_atTop 2] with n hn hn2
    have h1 : 1 ≤ k n := hn.1
    have h2 : k n < n := hn.2.1
    have hsplit : n.choose (k n) = (n - 1).choose (k n - 1) + (n - 1).choose (k n) := by
      have := Nat.choose_succ_succ (n - 1) (k n - 1)
      rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n),
        Nat.sub_add_cancel h1] at this
    have hp1 : 1 ≤ (n - 1).choose (k n - 1) := Nat.choose_pos (by omega)
    have hp2 : 1 ≤ (n - 1).choose (k n) := Nat.choose_pos (by omega)
    omega
  constructor
  · -- Interactive prefactor log(d_KL(1/N ‖ 2/3) / ψ(η)) is O(1), so / (k log n) → 0
    have hpref : Tendsto (fun n =>
        log (binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) / reversePenalty (1 - 2 * η)) /
          ((k n : ℝ) * log (n : ℝ))) atTop (nhds 0) := by
      have hlo : Tendsto (fun n => log (0.0588 / reversePenalty (1 - 2 * η)) / ((k n : ℝ) * log (n : ℝ)))
          atTop (nhds 0) := tendsto_const_nhds.div_atTop hklogn_inf
      have hhi : Tendsto (fun n => log (log 3 / reversePenalty (1 - 2 * η)) / ((k n : ℝ) * log (n : ℝ)))
          atTop (nhds 0) := tendsto_const_nhds.div_atTop hklogn_inf
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hvalid, hN_ge2, eventually_ge_atTop 2] with n hn hN2 hn2
        have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
        have hd_gt : (0.0588 : ℝ) < binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) :=
          reverseGuessing_two_gt.trans_le (reverseGuessing_ge_two hN2R)
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hd_gt.le hpen_pos.le))
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
      · filter_upwards [hvalid, hN_ge2, eventually_ge_atTop 2] with n hn hN2 hn2
        have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
        have hd_pos : 0 < binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) :=
          (by norm_num : (0 : ℝ) < 0.0588).trans (reverseGuessing_two_gt.trans_le (reverseGuessing_ge_two hN2R))
        have hd_le : binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) ≤ log 3 := by
          unfold binaryDivergence
          have hNpos : (0 : ℝ) < n.choose (k n) := by linarith
          have h1 : (1 / (n.choose (k n) : ℝ)) / (2 / 3 : ℝ) ≤ 1 := by
            rw [div_le_one (by norm_num)]; rw [div_le_iff₀ hNpos]; linarith
          have h2 : (1 - 1 / (n.choose (k n) : ℝ)) / (1 - 2 / 3 : ℝ) ≤ 3 := by
            rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, div_le_iff₀ (by norm_num)]
            have : 0 ≤ 1 / (n.choose (k n) : ℝ) := by positivity
            linarith
          have hlog1 : log ((1 / (n.choose (k n) : ℝ)) / (2 / 3 : ℝ)) ≤ 0 :=
            Real.log_nonpos (by positivity) h1
          have hlog2 : log ((1 - 1 / (n.choose (k n) : ℝ)) / (1 - 2 / 3 : ℝ)) ≤ log 3 :=
            Real.log_le_log (by
              have : 1 / (n.choose (k n) : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hNpos (by norm_num)).2 (by linarith)
              exact div_pos (by linarith) (by norm_num)) h2
          have h1m_le1 : 1 - 1 / (n.choose (k n) : ℝ) ≤ 1 := sub_le_self _ (by positivity)
          have h1m_nn : 0 ≤ 1 - 1 / (n.choose (k n) : ℝ) := by
            have : 1 / (n.choose (k n) : ℝ) ≤ 1 := (div_le_one hNpos).2 (by linarith); linarith
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 / (n.choose (k n) : ℝ)) hlog1,
            Real.log_pos (by norm_num : (1 : ℝ) < 3)]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos hd_pos hpen_pos) (div_le_div_of_nonneg_right hd_le hpen_pos.le))
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
    have hsum := hpref.add hbase
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hvalid, hN_ge2] with n hn hN2
    have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
    have hd_pos : 0 < binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) :=
      (by norm_num : (0 : ℝ) < 0.0588).trans (reverseGuessing_two_gt.trans_le (reverseGuessing_ge_two hN2R))
    have hF_pos : 0 < F n (k n) (b n) := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hn.2.1.le hn.2.2)
    rw [Real.log_mul (div_pos hd_pos hpen_pos).ne' (div_pos (by linarith) hF_pos).ne', add_div]
  · -- Simultaneous prefactor log(8 log(3(N-1)) / ρ²) = O(log(k log n)) = o(k log n)
    have hpref : Tendsto (fun n =>
        log (8 * log (3 * ((n.choose (k n) : ℝ) - 1)) / (1 - 2 * η) ^ 2) /
          ((k n : ℝ) * log (n : ℝ))) atTop (nhds 0) := by
      have hlo : Tendsto (fun n => log (8 * log 3 / (1 - 2 * η) ^ 2) / ((k n : ℝ) * log (n : ℝ)))
          atTop (nhds 0) := tendsto_const_nhds.div_atTop hklogn_inf
      -- Upper bound: 3(N - 1) ≤ 3 n^k, so log(3(N-1)) ≤ log 3 + k log n ≤ 2 k log n for large n
      have hhi : Tendsto (fun n =>
          log (16 * ((k n : ℝ) * log (n : ℝ)) / (1 - 2 * η) ^ 2) / ((k n : ℝ) * log (n : ℝ)))
          atTop (nhds 0) := by
        have hx : Tendsto (fun x : ℝ => log (16 / (1 - 2 * η) ^ 2 * x) / x) atTop (nhds 0) := by
          have h1 : Tendsto (fun x : ℝ => log (16 / (1 - 2 * η) ^ 2) / x) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have h2 : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have h3 := h1.add h2
          rw [add_zero] at h3
          refine h3.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Real.log_mul (div_pos (by norm_num : (0 : ℝ) < 16) (sq_pos_of_pos hρ.1)).ne' hx.ne', add_div]
        refine (hx.comp hklogn_inf).congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n _
        dsimp only [Function.comp_def]
        congr 1; congr 1; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hvalid, hN_ge2, eventually_ge_atTop 2] with n hn hN2 hn2
        have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
        have h1 : log 3 ≤ log (3 * ((n.choose (k n) : ℝ) - 1)) :=
          Real.log_le_log (by norm_num) (by linarith)
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 3)))
              (sq_pos_of_pos hρ.1))
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (sq_nonneg _)))
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
      · filter_upwards [hvalid, hN_ge2, eventually_ge_atTop 3] with n hn hN2 hn3
        have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
        have hN_le : (n.choose (k n) : ℝ) ≤ (n : ℝ) ^ k n := by
          exact_mod_cast (Nat.descFactorial_le_pow n (k n) |> le_trans (by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)))
        have hlog_le : log (3 * ((n.choose (k n) : ℝ) - 1)) ≤ 2 * ((k n : ℝ) * log (n : ℝ)) := by
          have h1 : 3 * ((n.choose (k n) : ℝ) - 1) ≤ 3 * (n : ℝ) ^ k n := by linarith
          have h2 := Real.log_le_log (by linarith) h1
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          conv_rhs at h2 => rw [Real.log_mul (by norm_num) (pow_pos hn_pos _).ne', Real.log_pow]
          have h3 : log 3 ≤ (k n : ℝ) * log (n : ℝ) := by
            have hln : log 3 ≤ log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn3)
            have hk1 : (1 : ℝ) ≤ k n := by exact_mod_cast hn.1
            nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
          linarith
        have hpos_l : 0 < log (3 * ((n.choose (k n) : ℝ) - 1)) :=
          Real.log_pos (by linarith)
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (mul_pos (by norm_num) hpos_l) (sq_pos_of_pos hρ.1))
            (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
    have hsum := hpref.add hbase
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hvalid, hN_ge2] with n hn hN2
    have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
    have hpos_l : 0 < log (3 * ((n.choose (k n) : ℝ) - 1)) := Real.log_pos (by linarith)
    have hF_pos : 0 < F n (k n) (b n) := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hn.2.1.le hn.2.2)
    rw [Real.log_mul (div_pos (by positivity) (pow_pos hρ.1 2)).ne' (div_pos (by linarith) hF_pos).ne', add_div]

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
