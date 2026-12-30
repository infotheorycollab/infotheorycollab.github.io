import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.FastTransition
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.PaleyWiener

/-! # Exact quadrature at the integers, and the lower bound `1 ≤ D` -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set Asymptotics FourierTransform
open scoped Topology

lemma summable_int_inv : Summable fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹ := by
  have h1 : Summable fun n : ℕ => (1 + ((n : ℤ) : ℝ) ^ 2)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left 2)
    rw [mul_one_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith [sq_nonneg ((n : ℝ) - 1)]
  exact Summable.of_nat_of_neg h1 (by simpa using h1)

lemma shift_inv_le (x : ℝ) (k : ℝ) :
    (1 + (x - k) ^ 2)⁻¹ ≤ 2 * (1 + x ^ 2) * (1 + k ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x + (x - k)), sq_nonneg (x * (x - k))]

/-- For an integrable function of exponential type `2 π` (band `[-1, 1]`) the sum over any translate
of the integers equals the integral. -/
theorem hasSum_int_eq_integral {h : ℝ → ℝ} (hB : IsBernstein (2 * Real.pi) h) {C : ℝ}
    (hC : ∀ t, (1 + t ^ 2) * |h t| ≤ C) (x : ℝ) :
    HasSum (fun k : ℤ => h (x + k)) (∫ t, h t) := by
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  have hdec : ∀ t, |h t| ≤ C * (1 + t ^ 2)⁻¹ := fun t => by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact hC t
  -- the slowed-down function has band `[-1/2, 1/2]`
  set y : ℝ → ℝ := fun t => h (1 / 2 * t) with hy
  have hyB : IsBernstein Real.pi y := by
    have h1 := hB.comp_affine (show (0 : ℝ) ≤ 1 / 2 by norm_num) 0
    have e : 1 / 2 * (2 * Real.pi) = Real.pi := by ring
    rw [e] at h1; simpa [hy] using h1
  have hyC : ∀ t, (1 + t ^ 2) * |y t| ≤ 4 * C := fun t => by
    have h1 := hC (1 / 2 * t)
    have h2 : 1 + t ^ 2 ≤ 4 * (1 + (1 / 2 * t) ^ 2) := by nlinarith
    calc (1 + t ^ 2) * |y t| ≤ 4 * (1 + (1 / 2 * t) ^ 2) * |y t| := by gcongr
      _ = 4 * ((1 + (1 / 2 * t) ^ 2) * |h (1 / 2 * t)|) := by ring
      _ ≤ _ := by gcongr
  set f : ℝ → ℂ := fun t => (h t : ℂ) with hf
  set fy : ℝ → ℂ := fun t => (y t : ℂ) with hfy
  have hc : Continuous f := Complex.continuous_ofReal.comp hB.continuous
  have hcy : Continuous fy := Complex.continuous_ofReal.comp hyB.continuous
  have hfyi : Integrable fy := by
    refine (integrable_inv_one_add_sq.const_mul (4 * C)).mono' hcy.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [hfy, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      mul_comm]
    exact hyC t
  have hFc : Continuous (𝓕 fy) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hfyi
  -- the transform vanishes on and outside the band edge
  have hvan : ∀ ξ : ℝ, 1 / 2 ≤ |ξ| → 𝓕 fy ξ = 0 := fun ξ hξ => by
    rcases eq_or_lt_of_le hξ with h1 | h1
    · have h2 : Tendsto (fun s : ℝ => 𝓕 fy (s * ξ)) (𝓝[>] 1) (𝓝 (𝓕 fy ξ)) := by
        have h3 : Continuous fun s : ℝ => 𝓕 fy (s * ξ) := hFc.comp (by fun_prop)
        have := (h3.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
        simpa using this
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      refine (fourier_eq_zero_of_decay hyB hyC ?_).symm
      rw [abs_mul, ← h1, abs_of_pos (by linarith)]; linarith
    · exact fourier_eq_zero_of_decay hyB hyC h1
  have hF : ∀ ξ : ℝ, 𝓕 f ξ = 1 / 2 * 𝓕 fy (ξ / 2) := fun ξ => by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    have h1 := Measure.integral_comp_mul_left
      (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * (ξ / 2)) * Complex.I) • fy v) 2
    have h2 : ∀ v : ℝ, fy (2 * v) = f v := fun v => by
      simp only [hfy, hy, hf]; congr 2; ring
    simp only [h2] at h1
    have h3 : ∀ v : ℝ, -2 * Real.pi * (2 * v) * (ξ / 2) = -2 * Real.pi * v * ξ := fun v => by ring
    simp only [h3] at h1
    rw [h1, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Complex.real_smul]
    push_cast; ring
  have hFn : ∀ n : ℤ, n ≠ 0 → 𝓕 f (n : ℝ) = 0 := fun n hn => by
    rw [hF, hvan, mul_zero]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    linarith
  have hbig : f =O[cocompact ℝ] fun t : ℝ => |t| ^ (-(2 : ℝ)) := by
    refine IsBigO.of_bound C ?_
    have h1 : ∀ᶠ t : ℝ in cocompact ℝ, t ≠ 0 := by
      have := (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact
      filter_upwards [this] with t ht using ht
    filter_upwards [h1] with t ht
    rw [hf, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), Real.rpow_neg (abs_nonneg t),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    refine (hdec t).trans ?_
    have : 0 < t ^ 2 := by positivity
    gcongr; linarith
  have hsum0 : HasSum (fun n : ℤ => 𝓕 f (n : ℝ) * fourier n (x : UnitAddCircle))
      (𝓕 f ((0 : ℤ) : ℝ) * fourier 0 (x : UnitAddCircle)) :=
    hasSum_single 0 fun n hn => by rw [hFn n hn, zero_mul]
  have hsumF : Summable fun n : ℤ => 𝓕 f (n : ℝ) :=
    (hasSum_single 0 fun n hn => hFn n hn).summable
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two hbig hsumF x
  rw [hsum0.tsum_eq] at hP
  have h0 : 𝓕 f ((0 : ℤ) : ℝ) = ((∫ t, h t : ℝ) : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [hf]
  rw [h0, _root_.fourier_zero, mul_one] at hP
  -- summability of the samples
  have hsm : Summable fun k : ℤ => h (x + k) := by
    refine Summable.of_norm_bounded
      (((summable_int_inv.mul_left (2 * (1 + (-x) ^ 2))).mul_left C)) fun k => ?_
    rw [Real.norm_eq_abs]
    refine (hdec _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have h1 := shift_inv_le (-x) k
    rwa [show (-x - (k : ℝ)) ^ 2 = (x + k) ^ 2 by ring] at h1
  have hfin : ∑' k : ℤ, h (x + k) = ∫ t, h t := by
    have h1 : ((∑' k : ℤ, h (x + k) : ℝ) : ℂ) = ((∫ t, h t : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; exact hP
    exact_mod_cast h1
  rw [← hfin]; exact hsm.hasSum

/-- The deficit of a function of type at most `π` has type `2 π`. -/
lemma deficit_bernstein {τ : ℝ} {g : ℝ → ℝ} (hg : IsBernstein τ g) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ Real.pi) : IsBernstein (2 * Real.pi) fun t => 1 - g t ^ 2 := by
  have h1 := (hg.mul hg).const_mul (-1)
  have h2 := ((IsBernstein.const 1).mono (add_nonneg hτ0 hτ0)).add h1
  have h3 := h2.mono (τ' := 2 * Real.pi) (by linarith)
  convert h3 using 2 with t
  ring

/-- **Lower bound on the transition cost.** -/
theorem one_le_transitionCost : 1 ≤ transitionCost := by
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  obtain ⟨g, κ, K, hκ0, hκ1, hK, hB, hb, -, hcost, hL, hR⟩ := exists_fast hτ
  refine le_trans ?_ hcost
  have hπ := Real.pi_pos
  have hgc := hB.continuous
  have tail : ∀ t : ℝ, K / (1 + |t|) ^ 8 ≤ K * (1 + t ^ 2)⁻¹ := fun t => by
    rw [div_eq_mul_inv]
    have h1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have h2 : 1 + t ^ 2 ≤ (1 + |t|) ^ 8 := by
      calc 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
        _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
    gcongr
  have hdec : ∀ t, (1 + t ^ 2) * |1 - g t ^ 2| ≤ 2 * K := fun t => by
    have hbt := abs_le.1 (hb t)
    have h1 : |1 - g t ^ 2| ≤ 2 * (K * (1 + t ^ 2)⁻¹) := by
      rw [abs_of_nonneg (deficit_nonneg hb t)]
      rcases le_total t 0 with ht | ht
      · have h2 := ((abs_le.1 (hL t ht)).2).trans (tail t); nlinarith
      · have h2 := (abs_le.1 (hR t ht)).1
        have h3 := tail t; nlinarith
    calc _ ≤ (1 + t ^ 2) * (2 * (K * (1 + t ^ 2)⁻¹)) := by gcongr
      _ = 2 * K := by field_simp
  have hsum := hasSum_int_eq_integral
    (deficit_bernstein hB (mul_nonneg (by linarith) hπ.le) (by nlinarith)) hdec
  -- a zero of `g`
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ K * (1 + T ^ 2)⁻¹ < 1 := by
    refine ⟨K, hK.le, ?_⟩
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]; nlinarith [sq_nonneg (K - 1)]
  have hneg : g (-T) ≤ 0 := by
    have h1 := (abs_le.1 (hL (-T) (by linarith))).2
    have h2 := tail (-T)
    rw [neg_sq] at h2; linarith
  have hpos : 0 ≤ g T := by
    have h1 := (abs_le.1 (hR T hT0)).1
    have h2 := tail T; linarith
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show -T ≤ T by linarith) hgc.continuousOn
    (show (0 : ℝ) ∈ Icc (g (-T)) (g T) from ⟨hneg, hpos⟩)
  have h1 := le_hasSum (hsum z) 0 fun k _ => deficit_nonneg hb _
  simpa [hz] using h1

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
