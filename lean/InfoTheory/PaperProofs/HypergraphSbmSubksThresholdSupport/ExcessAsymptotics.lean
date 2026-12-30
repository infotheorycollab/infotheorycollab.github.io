import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.ComponentCriterion

/-! Behaviour of the percolation excess `γ(s, d)` just above the percolation boundary. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

theorem neg_log_one_sub_ge {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    x + x ^ 2 / 2 ≤ -Real.log (1 - x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg hx])
  have h1 := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  norm_num at h1
  linarith

/-- Above the percolation boundary the extinction probability is below one. -/
theorem extinctionProb_lt_one {k : ℕ} {s : ℝ} (hs : 1 < (k : ℝ) * s) :
    extinctionProb k s < 1 := by
  let f (x : ℝ) : ℝ := x - Real.exp (-(s * (1 - x ^ k)))
  have hd : HasDerivAt f (1 - Real.exp (-(s * (1 - 1 ^ k))) * (-(s * (0 - k * 1 ^ (k - 1))))) 1 := by
    have h1 : HasDerivAt (fun x : ℝ => -(s * (1 - x ^ k))) (-(s * (0 - k * 1 ^ (k - 1)))) 1 :=
      (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_pow k 1)).const_mul s).neg
    exact (hasDerivAt_id (1 : ℝ)).sub h1.exp
  have hval : 1 - Real.exp (-(s * (1 - 1 ^ k))) * (-(s * (0 - k * 1 ^ (k - 1)))) = 1 - k * s := by
    simp; ring
  rw [hval] at hd
  have hslope := hd.tendsto_slope
  have hev := (hslope.mono_left (nhdsWithin_mono (1 : ℝ)
    (fun x hx => ne_of_lt hx : Set.Iio (1 : ℝ) ⊆ {1}ᶜ))).eventually_lt_const
      (show 1 - k * s < 0 by linarith)
  have hmem : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < 1 := self_mem_nhdsWithin
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
  obtain ⟨x, hx, hx1, hx0⟩ := (hev.and (hmem.and hpos)).exists
  have hx1' : x < 1 := hx1
  have hf1 : f 1 = 0 := by simp [f]
  have hfx : 0 ≤ f x := by
    rw [slope_def_field, hf1, sub_zero] at hx
    by_contra hlt
    push Not at hlt
    have : 0 < f x / (x - 1) := div_pos_of_neg_of_neg hlt (by linarith)
    linarith
  have hf0 : f 0 ≤ 0 := by simp only [f]; linarith [Real.exp_pos (-(s * (1 - (0 : ℝ) ^ k)))]
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx0.le
    (by fun_prop : ContinuousOn f (Set.Icc 0 x)) ⟨hf0, hfx⟩
  have hroot : y ∈ extinctionRoots k s :=
    ⟨⟨hy.1, hy.2.trans hx1'.le⟩, by simp only [f] at hy0; linarith⟩
  exact ((extinctionProb_isLeast k s).2 hroot).trans_lt (hy.2.trans_lt hx1')

/-- Quantitative control: `1 - u ≤ 2 (k s - 1)`. -/
theorem one_sub_extinctionProb_le {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 1 < (k : ℝ) * s) :
    1 - extinctionProb k s ≤ 2 * (k * s - 1) := by
  obtain ⟨h0, -⟩ := extinctionProb_mem k s
  have h1 := extinctionProb_lt_one hs
  set u := extinctionProb k s with hu
  have hy1 : u ^ k < 1 := pow_lt_one₀ h0.le h1 (by omega)
  have hy0 : 0 < u ^ k := pow_pos h0 k
  have hlog : -Real.log (u ^ k) = k * s * (1 - u ^ k) := by
    rw [Real.log_pow]
    have : Real.log u = -(s * (1 - u ^ k)) := by
      conv_lhs => rw [hu, extinctionProb_eq k s, Real.log_exp, ← hu]
    rw [this]; ring
  have h2 := neg_log_one_sub_ge (x := 1 - u ^ k) (by linarith) (by linarith)
  rw [sub_sub_cancel, hlog] at h2
  have h3 : u ^ k ≤ u := pow_le_of_le_one h0.le h1.le (by omega)
  have h4 : 0 < 1 - u ^ k := by linarith
  have h5 : (1 - u ^ k) * (1 + (1 - u ^ k) / 2) ≤ (1 - u ^ k) * (k * s) := by nlinarith
  have h6 := le_of_mul_le_mul_left h5 h4
  linarith

/-- Fourth-order expansion of `(1 - δ)^m` with a continuous remainder. -/
theorem one_sub_pow_expansion (m : ℕ) : ∃ R : ℝ → ℝ, Continuous R ∧ ∀ δ : ℝ,
    (1 - δ) ^ m = 1 - m * δ + m * (m - 1) / 2 * δ ^ 2 - m * (m - 1) * (m - 2) / 6 * δ ^ 3 +
      δ ^ 4 * R δ := by
  induction m with
  | zero => exact ⟨fun _ => 0, continuous_const, fun δ => by simp⟩
  | succ m ih =>
    obtain ⟨R, hR, h⟩ := ih
    refine ⟨fun δ => (m : ℝ) * (m - 1) * (m - 2) / 6 + (1 - δ) * R δ, by fun_prop, fun δ => ?_⟩
    rw [pow_succ, h]
    push_cast
    ring

/-- Third-order remainder of `-log (1 - δ)`. -/
noncomputable def logRem (δ : ℝ) : ℝ := (-Real.log (1 - δ) - δ - δ ^ 2 / 2 - δ ^ 3 / 3) / δ ^ 3

theorem logRem_tendsto : Tendsto logRem (𝓝[>] 0) (𝓝 0) := by
  have hb : Tendsto (fun δ : ℝ => δ / (1 - δ)) (𝓝[>] 0) (𝓝 0) := by
    have hne : (1 : ℝ) - 0 ≠ 0 := by norm_num
    have : ContinuousAt (fun δ : ℝ => δ / (1 - δ)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) hne
    have h := this.tendsto
    simp only [zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with δ h0 h1
  have h0' : (0 : ℝ) < δ := h0
  have h := Real.abs_log_sub_add_sum_range_le (x := δ) (by rwa [abs_of_pos h0']) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_of_pos h0'] at h
  have e1 : -Real.log (1 - δ) - δ - δ ^ 2 / 2 - δ ^ 3 / 3 =
      -((0 + δ ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) + δ ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) +
        δ ^ (2 + 1) / (((2 : ℕ) : ℝ) + 1)) + Real.log (1 - δ)) := by push_cast; ring
  have h2 : 0 < 1 - δ := by linarith
  rw [logRem, Real.norm_eq_abs, abs_div, e1, abs_neg, abs_of_pos (by positivity : 0 < δ ^ 3),
    div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  field_simp

/-- **Cubic onset of the percolation excess.** `γ((1 + ε)/k, d) / ε³ → 2 / (3 k²)`. -/
theorem percolationExcess_asymptotic {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun ε : ℝ => percolationExcess d ((1 + ε) / ((d - 1 : ℕ) : ℝ)) / ε ^ 3) (𝓝[>] 0)
      (𝓝 (2 / (3 * ((d - 1 : ℕ) : ℝ) ^ 2))) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  rw [Nat.add_sub_cancel]
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  have hdr : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
  let δ (ε : ℝ) : ℝ := 1 - extinctionProb k ((1 + ε) / k)
  have hks (ε : ℝ) : (k : ℝ) * ((1 + ε) / k) = 1 + ε := by field_simp
  have hδ0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < δ ε ∧ δ ε < 1 ∧ δ ε ≤ 2 * ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    have h1 : 1 < (k : ℝ) * ((1 + ε) / k) := by rw [hks]; linarith
    have h2 := extinctionProb_lt_one h1
    have h3 := one_sub_extinctionProb_le hk1 h1
    have h4 := (extinctionProb_mem k ((1 + ε) / k)).1
    rw [hks] at h3
    simp only [δ]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hδ : Tendsto δ (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hδ0.mono fun _ h => h.1⟩
    have h2 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (hδ0.mono fun _ h => h.1.le) (hδ0.mono fun _ h => h.2.2)
  obtain ⟨Rk, hRk, hPk⟩ := one_sub_pow_expansion k
  obtain ⟨Rd, hRd, hPd⟩ := one_sub_pow_expansion (k + 1)
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hRk' : Tendsto Rk (𝓝[>] 0) (𝓝 (Rk 0)) := (hRk.tendsto 0).mono_left nhdsWithin_le_nhds
  have hRd' : Tendsto Rd (𝓝[>] 0) (𝓝 (Rd 0)) := (hRd.tendsto 0).mono_left nhdsWithin_le_nhds
  -- the three quotients as functions of `δ`
  let P (x : ℝ) : ℝ := k - (k : ℝ) * (k - 1) / 2 * x + (k : ℝ) * (k - 1) * (k - 2) / 6 * x ^ 2 -
    x ^ 3 * Rk x
  let E₁ (x : ℝ) : ℝ := k * (1 / 2 + x / 3 + x * logRem x) + (k : ℝ) * (k - 1) / 2 -
    (k : ℝ) * (k - 1) * (k - 2) / 6 * x + x ^ 2 * Rk x
  let Q (x : ℝ) : ℝ := (k + 1 : ℝ) - (k + 1 : ℝ) * k / 2 * x +
    (k + 1 : ℝ) * k * (k - 1) / 6 * x ^ 2 - x ^ 3 * Rd x
  let N (x : ℝ) : ℝ := (k : ℝ) ^ 2 / 12 + k / (k + 1) * logRem x * Q x +
    k / (k + 1) * x * (-((k + 1 : ℝ) * k / 2) / 3 + (k + 1 : ℝ) * k * (k - 1) / 6 / 2 -
      Rd x * (1 + x / 2 + x ^ 2 / 3)) +
    k / (k + 1) * x ^ 2 * ((k + 1 : ℝ) * k * (k - 1) / 6 / 3) + x * Rk x
  have hPl : Tendsto P (𝓝[>] 0) (𝓝 k) := by
    have := ((tendsto_const_nhds (x := (k : ℝ))).sub (hid.const_mul ((k : ℝ) * (k - 1) / 2))).add
      ((hid.pow 2).const_mul ((k : ℝ) * (k - 1) * (k - 2) / 6)) |>.sub ((hid.pow 3).mul hRk')
    simpa using this
  have hE₁l : Tendsto E₁ (𝓝[>] 0) (𝓝 ((k : ℝ) ^ 2 / 2)) := by
    have := ((((tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hid.div_const 3)).add
      (hid.mul logRem_tendsto)).const_mul (k : ℝ)).add
        (tendsto_const_nhds (x := (k : ℝ) * (k - 1) / 2)) |>.sub
          (hid.const_mul ((k : ℝ) * (k - 1) * (k - 2) / 6)) |>.add ((hid.pow 2).mul hRk')
    convert this using 2
    ring
  have hQl : Tendsto Q (𝓝[>] 0) (𝓝 (k + 1)) := by
    have := ((tendsto_const_nhds (x := (k + 1 : ℝ))).sub (hid.const_mul ((k + 1 : ℝ) * k / 2))).add
      ((hid.pow 2).const_mul ((k + 1 : ℝ) * k * (k - 1) / 6)) |>.sub ((hid.pow 3).mul hRd')
    simpa using this
  have hNl : Tendsto N (𝓝[>] 0) (𝓝 ((k : ℝ) ^ 2 / 12)) := by
    have h1 := (tendsto_const_nhds (x := (k : ℝ) ^ 2 / 12)).add
      ((logRem_tendsto.const_mul ((k : ℝ) / (k + 1))).mul hQl)
    have h2 := (hid.const_mul ((k : ℝ) / (k + 1))).mul
      ((tendsto_const_nhds (x := -((k + 1 : ℝ) * k / 2) / 3 + (k + 1 : ℝ) * k * (k - 1) / 6 / 2)).sub
        (hRd'.mul (((tendsto_const_nhds (x := (1 : ℝ))).add (hid.div_const 2)).add
          ((hid.pow 2).div_const 3))))
    have h3 := ((hid.pow 2).const_mul ((k : ℝ) / (k + 1))).mul_const
      ((k + 1 : ℝ) * k * (k - 1) / 6 / 3)
    have := ((h1.add h2).add h3).add (hid.mul hRk')
    simpa using this
  have hmain := ((hNl.div hPl hk.ne').div ((hE₁l.div hPl hk.ne').pow 3)
    (by positivity)).comp hδ
  have hval : (k : ℝ) ^ 2 / 12 / k / ((k : ℝ) ^ 2 / 2 / k) ^ 3 = 2 / (3 * (k : ℝ) ^ 2) := by
    field_simp; norm_num
  rw [hval] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hδ0, hδ.eventually (hPl.eventually_const_lt hk)]
    with ε hε h1 hPpos
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨hx0, hx1, -⟩ := h1
  simp only [Function.comp_apply, Pi.div_apply, Pi.pow_apply]
  set x := δ ε with hx
  set u := extinctionProb k ((1 + ε) / k) with hu
  have hux : u = 1 - x := by simp only [hx, δ]; ring
  have hu0 : 0 < u := (extinctionProb_mem k _).1
  have hlogu : -Real.log (1 - x) = (1 + ε) / k * (1 - u ^ k) := by
    rw [← hux]
    conv_lhs => rw [hu, extinctionProb_eq k, Real.log_exp, neg_neg, ← hu]
  have hA : -Real.log (1 - x) = x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 3 * logRem x := by
    unfold logRem; field_simp; ring
  have hpk : 1 - u ^ k = x * P x := by rw [hux, hPk]; simp only [P]; ring
  have hpd : 1 - u ^ (k + 1) = x * Q x := by
    rw [hux, hPd]; simp only [Q]; push_cast; ring
  have hεeq : ε = x * (E₁ x / P x) := by
    rw [hA, hpk] at hlogu
    have h2 : k * (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 3 * logRem x) = (1 + ε) * (x * P x) := by
      rw [hlogu]; field_simp
    have h3 : ε * (x * P x) = x * (x * E₁ x) := by
      have : ε * (x * P x) = k * (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 3 * logRem x) - x * P x := by
        rw [h2]; ring
      rw [this]; simp only [P, E₁]; ring
    rw [← mul_div_assoc, eq_div_iff hPpos.ne']
    have h4 : x * (ε * P x) = x * (x * E₁ x) := by rw [← h3]; ring
    exact mul_left_cancel₀ hx0.ne' h4
  have hγ : percolationExcess (k + 1) ((1 + ε) / k) = x ^ 3 * (N x / P x) := by
    unfold percolationExcess componentFactor
    rw [Nat.add_sub_cancel, ← hu, hdr]
    have h2 : (k : ℝ) * ((1 + ε) / k) / (k + 1) - 1 + (u - k / (k + 1) * ((1 + ε) / k) *
        u ^ (k + 1)) = (1 + ε) / (k + 1) * (1 - u ^ (k + 1)) - (1 - u) := by field_simp; ring
    rw [h2, hpd]
    have h3 : 1 - u = x := by rw [hux]; ring
    rw [h3]
    have h4 : (1 + ε) * P x = k * (1 + x / 2 + x ^ 2 / 3 + x ^ 2 * logRem x) := by
      rw [hA, hpk] at hlogu
      have h5 : x * ((1 + ε) * P x) = x * (k * (1 + x / 2 + x ^ 2 / 3 + x ^ 2 * logRem x)) := by
        have : k * (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 3 * logRem x) = (1 + ε) * (x * P x) := by
          rw [hlogu]; field_simp
        linarith
      exact mul_left_cancel₀ hx0.ne' h5
    rw [← mul_div_assoc, eq_div_iff hPpos.ne']
    have h6 : ((1 + ε) / (k + 1) * (x * Q x) - x) * P x =
        ((1 + ε) * P x) / (k + 1) * (x * Q x) - x * P x := by ring
    rw [h6, h4]
    simp only [N, P, Q]
    field_simp
    ring
  rw [hγ]
  have hEne : E₁ x ≠ 0 := by
    intro h0
    rw [h0, zero_div, mul_zero] at hεeq
    exact hε'.ne' hεeq
  conv_rhs => rw [hεeq]
  field_simp

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
