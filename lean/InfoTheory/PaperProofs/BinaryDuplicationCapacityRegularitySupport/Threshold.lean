import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Exact

/-! # Bounds and asymptotics for the threshold -/

open scoped BigOperators
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

variable {p : ℝ}

/-- `e^{b_p(1)} ≥ e^{-h(p)/(1-p)}`: the right side is the exponential of minus the entropy of a
single repetition count. -/
lemma first_lower (h0 : 0 < p) (h1 : p < 1) :
    Real.exp (-(Real.binEntropy p / (1 - p))) ≤ Real.exp (bfun p 1) := by
  obtain ⟨μ, H⟩ := dualData h0 h1
  have hq : 0 < 1 - p := by linarith
  have hh : HasSum (fun s => W p 0 s * Real.log (W p 0 s))
      (1 * Real.log (1 - p) + (((0 + 1 : ℕ) : ℝ) / (1 - p) - 1) * Real.log p) := by
    have := ((W_hasSum h0 h1 0).mul_right (Real.log (1 - p))).add
      (((W_mean h0 h1 0).sub (W_hasSum h0 h1 0)).mul_right (Real.log p))
    refine this.congr_fun fun s => ?_
    have e : W p 0 s = (1 - p) * p ^ s := by rw [W_eq (Nat.zero_le s)]; simp
    rw [e, Real.log_mul hq.ne' (by positivity), Real.log_pow]; push_cast; ring
  have h2 := H.row_le h0 h1 hh
  refine Real.exp_le_exp.2 (le_trans (le_of_eq ?_) h2)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  push_cast; field_simp; ring

lemma Psi_le (h0 : 0 < p) (h1 : p < 1 / 2) : Psi p ≤ 2 * p / (1 - 2 * p) := by
  have hs := (hasSum_geometric_of_lt_one (r := 2 * p) (by linarith) (by linarith)).mul_left (2 * p)
  rw [div_eq_mul_inv, ← hs.tsum_eq]
  refine Summable.tsum_le_tsum (fun s => ?_)
    (Zf_summable h0 (by linarith) (by linarith) (by linarith)) hs.summable
  have := mul_le_mul_of_nonneg_right (ebfun_le h0 (by linarith) (s + 1))
    (pow_nonneg (by linarith : 0 ≤ 2 * p) (s + 1))
  rw [one_mul] at this
  exact this.trans (le_of_eq (by ring))

lemma Psi_ge (h0 : 0 < p) (h1 : p < 1 / 2) : Real.exp (bfun p 1) * (2 * p) ≤ Psi p := by
  have := (Zf_summable h0 (by linarith : p < 1) (by linarith : 0 ≤ 2 * p) (by linarith)).le_tsum 0
    fun s _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  unfold Psi Zf
  simpa using this

/-- **Two-sided bounds for the threshold** with `Ψ(p) = 1/(m-1)`. -/
theorem threshold_bounds {m : ℝ} (hm : 1 < m) (h0 : 0 < p) (h1 : p < 1 / 2)
    (h : Psi p = 1 / (m - 1)) :
    1 / (2 * m) ≤ p ∧ p ≤ Real.exp (Real.binEntropy p / (1 - p)) / (2 * (m - 1)) ∧
      p ≤ 2 / (m - 1) := by
  have hm1 : 0 < m - 1 := by linarith
  have u := Psi_le h0 h1
  have l := Psi_ge h0 h1
  rw [h] at u l
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hm1 (by linarith)] at u
    rw [div_le_iff₀ (by linarith)]; nlinarith
  · have f := mul_le_mul_of_nonneg_right (first_lower h0 (by linarith)) (by linarith : 0 ≤ 2 * p)
    have g := f.trans l
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one_div, le_div_iff₀ hm1] at g
    rw [le_div_iff₀ (by linarith)]; linarith
  · obtain ⟨μ, H⟩ := dualData h0 (by linarith : p < 1)
    have f := mul_le_mul_of_nonneg_right (H.first_ge h0 h1.le) (by linarith : 0 ≤ 2 * p)
    have g := f.trans l
    rw [le_div_iff₀ hm1] at g ⊢; linarith

/-- **The threshold is asymptotic to `1/(2m)`.** -/
theorem threshold_asymptotics {ps : ℕ → ℝ}
    (h : ∀ m, 2 ≤ m → 0 < ps m ∧ ps m < 1 / 2 ∧ Psi (ps m) = 1 / ((m : ℝ) - 1)) :
    Tendsto (fun m : ℕ => (m : ℝ) * ps m) atTop (𝓝 (1 / 2)) := by
  have hcast : Tendsto (fun m : ℕ => (m : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : ∀ m : ℕ, 2 ≤ m → 1 / (2 * (m : ℝ)) ≤ ps m ∧
      ps m ≤ Real.exp (Real.binEntropy (ps m) / (1 - ps m)) / (2 * ((m : ℝ) - 1)) ∧
      ps m ≤ 2 / ((m : ℝ) - 1) := fun m hm =>
    threshold_bounds (by exact_mod_cast (by omega : 1 < m)) (h m hm).1 (h m hm).2.1 (h m hm).2.2
  have hz : Tendsto ps atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hcast : Tendsto (fun m : ℕ => 2 / ((m : ℝ) - 1)) atTop (𝓝 0))
      ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with m hm using (h m hm).1.le
    · filter_upwards [eventually_ge_atTop 2] with m hm using (hb m hm).2.2
  have hE : Tendsto (fun m => Real.exp (Real.binEntropy (ps m) / (1 - ps m))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m => Real.binEntropy (ps m)) atTop (𝓝 0) := by
      have := (Real.binEntropy_continuous.tendsto 0).comp hz
      rw [Real.binEntropy_zero] at this; exact this
    have h2 : Tendsto (fun m => Real.binEntropy (ps m) / (1 - ps m)) atTop (𝓝 0) := by
      have := h1.div (hz.const_sub 1) (by norm_num)
      rw [zero_div] at this; exact this
    have h3 := (Real.continuous_exp.tendsto _).comp h2
    rw [Real.exp_zero] at h3; exact h3
  have hr : Tendsto (fun m : ℕ => (1 + 1 / ((m : ℝ) - 1)) / 2) atTop (𝓝 (1 / 2)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hcast).const_add 1
    simpa using this.div_const 2
  have hu : Tendsto (fun m : ℕ => Real.exp (Real.binEntropy (ps m) / (1 - ps m)) *
      ((1 + 1 / ((m : ℝ) - 1)) / 2)) atTop (𝓝 (1 / 2)) := by simpa using hE.mul hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hm0 : (0 : ℝ) < m := by positivity
    have := mul_le_mul_of_nonneg_left (hb m hm).1 hm0.le
    refine le_trans (le_of_eq ?_) this
    field_simp
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have := mul_le_mul_of_nonneg_left (hb m hm).2.1 (by linarith : (0 : ℝ) ≤ m)
    refine this.trans (le_of_eq ?_)
    field_simp; ring

/-- For large alphabets the short-run condition `p (m-1)^{1-p} ≥ 1` holds from `p = c/m` on, for
every fixed `c > 1`.  Stated in logarithmic form. -/
theorem short_run_condition {c : ℝ} (hc : 1 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ p : ℝ, c / m ≤ p → p < 1 →
      0 ≤ Real.log p + (1 - p) * Real.log ((m : ℝ) - 1) := by
  have hc0 : 0 < c := by linarith
  have hlc : 0 < Real.log c := Real.log_pos hc
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- value at the left endpoint
  have hlim : Tendsto (fun m : ℕ => Real.log c - (Real.log m - Real.log ((m : ℝ) - 1)) -
      c * (Real.log m / m)) atTop (𝓝 (Real.log c)) := by
    have h1 : Tendsto (fun m : ℕ => Real.log m / (m : ℝ)) atTop (𝓝 0) := by
      have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hcast
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun m : ℕ => Real.log m - Real.log ((m : ℝ) - 1)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun m : ℕ => -Real.log (1 - 1 / (m : ℝ))) atTop (𝓝 0) := by
        have h4 : Tendsto (fun m : ℕ => 1 - 1 / (m : ℝ)) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hcast).const_sub 1
        simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h4).neg
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with m hm
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / m := by field_simp
      rw [this, Real.log_div (by linarith) (by linarith)]; ring
    simpa using (h2.const_sub (Real.log c)).sub (h1.const_mul c)
  filter_upwards [hlim.eventually (lt_mem_nhds hlc), eventually_ge_atTop 2,
    hcast.eventually (eventually_gt_atTop c)] with m hm hm2 hmc p hp hp1
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by linarith
  set L := Real.log ((m : ℝ) - 1) with hL
  have hLm : L ≤ Real.log m := Real.log_le_log (by linarith) (by linarith)
  set a := c / (m : ℝ) with ha
  have ha0 : 0 < a := div_pos hc0 hm0
  have ha1 : a < 1 := by rw [ha, div_lt_one hm0]; exact hmc
  have hfa : 0 ≤ Real.log a + (1 - a) * L := by
    have e : Real.log a = Real.log c - Real.log m := Real.log_div hc0.ne' hm0.ne'
    have : a * L ≤ c * (Real.log m / m) := by
      have := mul_le_mul_of_nonneg_left hLm ha0.le
      refine this.trans (le_of_eq ?_); rw [ha]; ring
    rw [e]; linarith
  -- concavity of the logarithm between `a` and `1`
  have hp0 : 0 < p := ha0.trans_le hp
  set t := (1 - p) / (1 - a) with ht
  have h1a : 0 < 1 - a := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) h1a.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one h1a]; linarith
  have hta : t * (1 - a) = 1 - p := div_mul_cancel₀ _ h1a.ne'
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 ha0)
    (Set.mem_Ioi.2 (zero_lt_one' ℝ)) ht0 (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul, mul_one, Real.log_one, mul_zero, add_zero] at hconc
  have e2 : t * a + (1 - t) = p := by linarith
  rw [e2] at hconc
  have := mul_nonneg ht0 hfa
  have e3 : t * (Real.log a + (1 - a) * L) = t * Real.log a + (1 - p) * L := by
    rw [mul_add, ← mul_assoc, hta]
  linarith

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
