import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Damping
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Proposition 3: Skewed-BKM obstruction and boundary algebraic protection. -/

open Filter
open scoped Topology Matrix

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-- The logarithmic (BKM) mean `L(a, b) = (a - b) / (log a - log b)` with `L(a, a) = a`. -/
def logMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

theorem logMean_self (a : ℝ) : logMean a a = a := by
  simp [logMean]

theorem logMean_symm (a b : ℝ) : logMean a b = logMean b a := by
  unfold logMean
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp only [h, h', ↓reduceIte]
    rw [← neg_sub a b, ← neg_sub (Real.log a) (Real.log b), neg_div_neg_eq]

theorem logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b := by
  unfold logMean
  by_cases h : a = b
  · subst h; simpa using ha
  · simp only [h, ↓reduceIte]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt)
        (sub_neg.mpr (Real.log_lt_log ha hlt))
    · exact div_pos (sub_pos.mpr hgt) (sub_pos.mpr (Real.log_lt_log hb hgt))

theorem logMean_eq_div_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logMean a b = (a - b) / Real.log (a / b) := by
  simp only [logMean, hab, ↓reduceIte, Real.log_div ha.ne' hb.ne']

theorem logMean_mul_left {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    logMean (c * a) (c * b) = c * logMean a b := by
  unfold logMean
  by_cases h : a = b
  · subst h; simp
  · have h' : c * a ≠ c * b := fun hc' => h (mul_left_cancel₀ hc.ne' hc')
    simp only [h, h', ↓reduceIte, Real.log_mul hc.ne' ha.ne', Real.log_mul hc.ne' hb.ne']
    ring

/-- The skewed BKM quadratic form on `2 × 2` matrices for diagonal reference `diag(a, b)`
and skew ratio `r > 0`. -/
def skewedBkmForm (a b r : ℝ) (Y : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    Complex.normSq (Y i j) / logMean (r * (if i = 0 then a else b)) (if j = 0 then a else b)

/-- The skewed BKM ratio `R_r` in Proposition 3(1) for `Y = |1⟩⟨0|`. -/
def skewedBkmRatio (γ q r : ℝ) : ℝ :=
  (1 - γ) * (logMean (r * q) (1 - q) / logMean (r * (1 - γ) * q) (1 - (1 - γ) * q))

private def e10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

private theorem damp_e10 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (damp γ hγ0 hγ1).applyMat e10 = (Real.sqrt (1 - γ) : ℂ) • e10 := by
  change (∑ a : Fin 2, (damp γ hγ0 hγ1).kraus a * e10 * ((damp γ hγ0 hγ1).kraus a)ᴴ) = _
  rw [Fin.sum_univ_two]
  change !![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)] * e10 *
      (!![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)])ᴴ +
    !![0, (Real.sqrt (1 - (Real.sqrt (1 - γ)) ^ 2) : ℂ); 0, 0] * e10 *
      (!![0, (Real.sqrt (1 - (Real.sqrt (1 - γ)) ^ 2) : ℂ); 0, 0])ᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e10, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct]

/-- Proposition 3(1) (exact formula): on `Y = |1⟩⟨0|`, the skewed BKM form ratio under
`damp γ` at `σ_q = diag(1 - q, q)` equals `skewedBkmRatio γ q r`. -/
theorem skewedBkmForm_damp_e10 (γ q r : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (_hq0 : 0 < q) (_hq1 : q < 1) (_hr : 0 < r) :
    skewedBkmForm (1 - (1 - γ) * q) ((1 - γ) * q) r ((damp γ hγ0.le hγ1.le).applyMat e10) /
      skewedBkmForm (1 - q) q r e10 = skewedBkmRatio γ q r := by
  rw [damp_e10]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hnum : skewedBkmForm (1 - (1 - γ) * q) ((1 - γ) * q) r ((Real.sqrt (1 - γ) : ℂ) • e10) =
      (1 - γ) / logMean (r * ((1 - γ) * q)) (1 - (1 - γ) * q) := by
    unfold skewedBkmForm
    simp only [Fin.sum_univ_two, e10, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero,
      mul_one, map_zero, zero_div, add_zero, zero_add, Fin.isValue, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide : (1 : Fin 2) ≠ 0)),
      Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt h1γ.le]
  have hden : skewedBkmForm (1 - q) q r e10 = 1 / logMean (r * q) (1 - q) := by
    unfold skewedBkmForm
    simp only [Fin.sum_univ_two, e10, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_zero, map_one, zero_div, add_zero, zero_add,
      Fin.isValue, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide : (1 : Fin 2) ≠ 0))]
  rw [hnum, hden]
  unfold skewedBkmRatio
  have hmul : r * ((1 - γ) * q) = r * (1 - γ) * q := by ring
  rw [hmul, one_div, div_inv_eq_mul, div_mul_eq_mul_div, mul_div_assoc]

private theorem logMean_tendsto_asymptotic {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun r : ℝ => logMean (r * c) d / (r * c / Real.log r)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => 1 - d / (r * c)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    exact tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const hc tendsto_id)
  have h2 : Tendsto (fun r : ℝ => 1 + Real.log (c / d) / Real.log r) atTop (𝓝 (1 + 0)) := by
    refine tendsto_const_nhds.add ?_
    exact tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hq : Tendsto (fun r : ℝ => (1 - d / (r * c)) / (1 + Real.log (c / d) / Real.log r))
      atTop (𝓝 1) := by
    have h := h1.div h2 (by norm_num)
    rw [sub_zero, add_zero, div_one] at h
    exact h
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (max (max 1 (d / c)) (d / c + 1))] with r hr
  have hr1 : 1 < r := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hrc : d < r * c := (div_lt_iff₀ hc).mp
    (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hr)
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  have hne : r * c ≠ d := hrc.ne'
  rw [logMean_eq_div_log_div (mul_pos hr0 hc) hd hne]
  have hlog_eq : Real.log (r * c / d) = Real.log r + Real.log (c / d) := by
    rw [mul_div_assoc, Real.log_mul hr0.ne' (div_pos hc hd).ne']
  have hlog_pos : 0 < Real.log (r * c / d) := Real.log_pos ((one_lt_div hd).mpr hrc)
  rw [hlog_eq]
  have hden0 : Real.log r + Real.log (c / d) ≠ 0 := by rw [← hlog_eq]; exact hlog_pos.ne'
  have hden1 : 1 + Real.log (c / d) / Real.log r ≠ 0 := by
    intro h0
    apply hden0
    have := mul_eq_zero_of_left h0 (Real.log r)
    field_simp [hlogr.ne'] at this
    linarith
  field_simp [hlogr.ne', hr0.ne', hc.ne', hden0, hden1]

/-- Proposition 3(1): `R_r → 1 > √(1 - γ)` as `r → ∞` for every `γ, q ∈ (0, 1)`. -/
theorem skewedBkmRatio_tendsto_one (γ q : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun r => skewedBkmRatio γ q r) atTop (𝓝 1) ∧ Real.sqrt (1 - γ) < 1 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1γq : 0 < 1 - (1 - γ) * q := by nlinarith
  have hA := logMean_tendsto_asymptotic hq0 h1q
  have hB := logMean_tendsto_asymptotic (mul_pos h1γ hq0) h1γq
  have hQ : Tendsto (fun r => (logMean (r * q) (1 - q) / (r * q / Real.log r)) /
      (logMean (r * ((1 - γ) * q)) (1 - (1 - γ) * q) / (r * ((1 - γ) * q) / Real.log r)))
      atTop (𝓝 1) := by
    have h := hA.div hB one_ne_zero
    rw [div_one] at h
    exact h
  constructor
  · refine hQ.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hlogr : 0 < Real.log r := Real.log_pos hr
    have hL2 : 0 < logMean (r * (1 - γ) * q) (1 - (1 - γ) * q) :=
      logMean_pos (mul_pos (mul_pos hr0 h1γ) hq0) h1γq
    unfold skewedBkmRatio
    have hmul : r * ((1 - γ) * q) = r * (1 - γ) * q := by ring
    rw [hmul]
    field_simp [hr0.ne', hq0.ne', h1γ.ne', hlogr.ne', hL2.ne']
  · exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith)

/-- The BKM `n`-copy coherence ratio on `A_γ^{⊗ n}` at `σ_p^{⊗ n}` in Proposition 3(2). -/
def bkmCoherenceRatio (γ p : ℝ) (n : ℕ) : ℝ :=
  (1 - γ) ^ n * (logMean ((1 - p) ^ n) (p ^ n) /
    logMean ((1 - (1 - γ) * p) ^ n) (((1 - γ) * p) ^ n))

/-- Proposition 3(2) (asymptotic): for `γ ∈ (0, 1/2)` and `n ≥ 1`,
`bkmCoherenceRatio γ p n * log(1 / (1 - p)) → log((1 - γ) / γ) / (1 - (γ / (1 - γ))^n)`
as `p → 1⁻`, and the prefactor `1 / (1 - (γ / (1 - γ))^n)` strictly decreases in `n`. -/
theorem bkmCoherenceRatio_asymptotic (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun p => bkmCoherenceRatio γ p n * Real.log (1 / (1 - p))) (𝓝[<] 1)
      (𝓝 (Real.log ((1 - γ) / γ) / (1 - (γ / (1 - γ)) ^ n))) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hγlt : γ < 1 - γ := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpow_lt : γ ^ n < (1 - γ) ^ n := pow_lt_pow_left₀ hγlt hγ0.le (by omega)
  have hden_lim : 0 < (1 - γ) ^ n - γ ^ n := sub_pos.mpr hpow_lt
  have hlog_pos : 0 < Real.log ((1 - γ) / γ) := Real.log_pos ((one_lt_div hγ0).mpr hγlt)
  -- As p → 1⁻, `(1 - (1 - γ) p)^n → γ^n` and `((1 - γ) p)^n → (1 - γ)^n`
  have hLden : Tendsto (fun p : ℝ => logMean ((1 - (1 - γ) * p) ^ n) (((1 - γ) * p) ^ n))
      (𝓝[<] 1) (𝓝 (logMean (γ ^ n) ((1 - γ) ^ n))) := by
    have h1 : ContinuousAt (fun p : ℝ => (1 - (1 - γ) * p) ^ n) 1 := by fun_prop
    have h2 : ContinuousAt (fun p : ℝ => ((1 - γ) * p) ^ n) 1 := by fun_prop
    have hlog1 : ContinuousAt (fun p : ℝ => Real.log ((1 - (1 - γ) * p) ^ n)) 1 :=
      (Real.continuousAt_log (by simpa using (pow_pos hγ0 n).ne')).comp h1
    have hlog2 : ContinuousAt (fun p : ℝ => Real.log (((1 - γ) * p) ^ n)) 1 :=
      (Real.continuousAt_log (by simpa using (pow_pos h1γ n).ne')).comp h2
    have hdiff_ne : Real.log (γ ^ n) - Real.log ((1 - γ) ^ n) ≠ 0 :=
      (sub_neg.mpr (Real.log_lt_log (pow_pos hγ0 n) hpow_lt)).ne
    have hcont : ContinuousAt (fun p : ℝ =>
        ((1 - (1 - γ) * p) ^ n - ((1 - γ) * p) ^ n) /
          (Real.log ((1 - (1 - γ) * p) ^ n) - Real.log (((1 - γ) * p) ^ n))) 1 :=
      (h1.sub h2).div (hlog1.sub hlog2) (by simpa using hdiff_ne)
    have hlim : Tendsto (fun p : ℝ =>
        ((1 - (1 - γ) * p) ^ n - ((1 - γ) * p) ^ n) /
          (Real.log ((1 - (1 - γ) * p) ^ n) - Real.log (((1 - γ) * p) ^ n)))
        (𝓝[<] 1) (𝓝 (logMean (γ ^ n) ((1 - γ) ^ n))) := by
      have heq : ((1 - (1 - γ) * 1) ^ n - ((1 - γ) * 1) ^ n) /
          (Real.log ((1 - (1 - γ) * 1) ^ n) - Real.log (((1 - γ) * 1) ^ n)) =
          logMean (γ ^ n) ((1 - γ) ^ n) := by
        simp [logMean, hpow_lt.ne]
      rw [← heq]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    have hev : ∀ᶠ p in 𝓝[<] (1 : ℝ), (1 - (1 - γ) * p) ^ n < ((1 - γ) * p) ^ n := by
      have hlt : (1 - (1 - γ) * 1) ^ n < ((1 - γ) * 1) ^ n := by simpa using hpow_lt
      exact ((h1.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt
        (h2.tendsto.mono_left nhdsWithin_le_nhds) hlt)
    filter_upwards [hev] with p hp
    simp [logMean, hp.ne]
  -- As p → 1⁻, `logMean ((1 - p)^n) (p^n) * log(1/(1-p)) → 1/n`
  have hLnum : Tendsto (fun p : ℝ => logMean ((1 - p) ^ n) (p ^ n) * Real.log (1 / (1 - p)))
      (𝓝[<] 1) (𝓝 (1 / (n : ℝ))) := by
    have h1 : Tendsto (fun p : ℝ => p ^ n - (1 - p) ^ n) (𝓝[<] 1) (𝓝 (1 ^ n - (1 - 1) ^ n)) :=
      ((continuous_pow n).tendsto 1 |>.sub
        ((continuous_const.sub continuous_id).pow n |>.tendsto 1)).mono_left nhdsWithin_le_nhds
    have h1' : Tendsto (fun p : ℝ => p ^ n - (1 - p) ^ n) (𝓝[<] 1) (𝓝 1) := by
      simpa [zero_pow (show n ≠ 0 by omega)] using h1
    have hlogp : Tendsto (fun p : ℝ => Real.log p) (𝓝[<] 1) (𝓝 0) := by
      simpa [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
    have hinv_inf : Tendsto (fun p : ℝ => (1 - p)⁻¹) (𝓝[<] 1) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun p hp => sub_pos.mpr (Set.mem_Iio.mp hp)⟩
      have hsub : Tendsto (fun p : ℝ => (1 : ℝ) - p) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at hsub
      exact hsub.mono_left nhdsWithin_le_nhds
    have hlog_inf : Tendsto (fun p : ℝ => Real.log (1 / (1 - p))) (𝓝[<] 1) atTop := by
      have h := Real.tendsto_log_atTop.comp hinv_inf
      refine h.congr fun p => ?_
      simp only [Function.comp_apply, one_div]
    have hratio : Tendsto (fun p : ℝ => Real.log p / Real.log (1 / (1 - p))) (𝓝[<] 1) (𝓝 0) :=
      hlogp.div_atTop hlog_inf
    have hden' : Tendsto (fun p : ℝ => (n : ℝ) * (1 + Real.log p / Real.log (1 / (1 - p))))
        (𝓝[<] 1) (𝓝 (n : ℝ)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hratio).const_mul (n : ℝ)
      simpa only [add_zero, mul_one] using h
    have hquot : Tendsto (fun p : ℝ => (p ^ n - (1 - p) ^ n) /
        ((n : ℝ) * (1 + Real.log p / Real.log (1 / (1 - p))))) (𝓝[<] 1) (𝓝 (1 / (n : ℝ))) :=
      h1'.div hden' hn0
    refine hquot.congr' ?_
    have hev1 : ∀ᶠ p in 𝓝[<] (1 : ℝ), (1 / 2 : ℝ) < p :=
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [hev1, self_mem_nhdsWithin] with p hp12 hp1
    simp only [Set.mem_Iio] at hp1
    have hp0 : 0 < p := by linarith
    have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
    have hlt : 1 - p < p := by linarith
    have hpowlt : (1 - p) ^ n < p ^ n := pow_lt_pow_left₀ hlt h1p0.le (by omega)
    have hlog1p : 0 < Real.log (1 / (1 - p)) :=
      Real.log_pos ((one_lt_div h1p0).mpr (by linarith))
    rw [logMean, ite_eq_right_iff.mpr (fun h => absurd h hpowlt.ne), Real.log_pow, Real.log_pow]
    have hlog_inv : Real.log (1 / (1 - p)) = -Real.log (1 - p) := by
      rw [one_div, Real.log_inv]
    have hsub_ne : (n : ℝ) * Real.log (1 - p) - (n : ℝ) * Real.log p ≠ 0 := by
      have := Real.log_lt_log h1p0 hlt
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      nlinarith
    have hfac_ne : 1 + Real.log p / Real.log (1 / (1 - p)) ≠ 0 := by
      rw [hlog_inv]
      intro h0
      apply hsub_ne
      have hlog1p_ne : Real.log (1 - p) ≠ 0 := by linarith
      have := mul_eq_zero_of_left h0 (Real.log (1 - p))
      field_simp [hlog1p_ne] at this
      nlinarith
    rw [hlog_inv]
    field_simp [hn0, hsub_ne, hfac_ne, (show Real.log (1 - p) ≠ 0 by linarith)]
    ring
  -- Combine numerator and denominator limits
  have hLden_pos : 0 < logMean (γ ^ n) ((1 - γ) ^ n) :=
    logMean_pos (pow_pos hγ0 n) (pow_pos h1γ n)
  have hcomb : Tendsto (fun p => (1 - γ) ^ n *
      ((logMean ((1 - p) ^ n) (p ^ n) * Real.log (1 / (1 - p))) /
        logMean ((1 - (1 - γ) * p) ^ n) (((1 - γ) * p) ^ n)))
      (𝓝[<] 1)
      (𝓝 ((1 - γ) ^ n * ((1 / (n : ℝ)) / logMean (γ ^ n) ((1 - γ) ^ n)))) :=
    (hLnum.div hLden hLden_pos.ne').const_mul ((1 - γ) ^ n)
  have htarget : (1 - γ) ^ n * ((1 / (n : ℝ)) / logMean (γ ^ n) ((1 - γ) ^ n)) =
      Real.log ((1 - γ) / γ) / (1 - (γ / (1 - γ)) ^ n) := by
    rw [logMean_symm, logMean_eq_div_log_div (pow_pos h1γ n) (pow_pos hγ0 n) hpow_lt.ne',
      ← div_pow, Real.log_pow, div_pow]
    have h1γn : (1 - γ) ^ n ≠ 0 := (pow_pos h1γ n).ne'
    have h1sub : 1 - γ ^ n / (1 - γ) ^ n ≠ 0 := by
      rw [sub_ne_zero]; exact ((div_lt_one (pow_pos h1γ n)).mpr hpow_lt).ne'
    field_simp [hn0, h1γn, hden_lim.ne', h1sub]
  rw [htarget] at hcomb
  refine hcomb.congr fun p => ?_
  unfold bkmCoherenceRatio
  ring

/-- The BKM prefactor `1 / (1 - (γ / (1 - γ))^n)` strictly decreases in `n ≥ 1`. -/
theorem bkmPrefactor_strictAnti (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    StrictAntiOn (fun n : ℕ => (1 : ℝ) / (1 - (γ / (1 - γ)) ^ n)) (Set.Ici 1) := by
  intro m hm n _ hmn
  have h1γ : 0 < 1 - γ := by linarith
  have hr0 : 0 < γ / (1 - γ) := div_pos hγ0 h1γ
  have hr1 : γ / (1 - γ) < 1 := (div_lt_one h1γ).mpr (by linarith)
  have hpow : (γ / (1 - γ)) ^ n < (γ / (1 - γ)) ^ m :=
    pow_lt_pow_right_of_lt_one₀ hr0 hr1 hmn
  have hm1 : 0 < 1 - (γ / (1 - γ)) ^ m :=
    sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by simp only [Set.mem_Ici] at hm; omega))
  exact one_div_lt_one_div_of_lt hm1 (by linarith)

/-- The boundary protection function `f(s) = s / (e^s - 1)` with `f(0) = 1`. -/
def bkmProtectF (s : ℝ) : ℝ :=
  if s = 0 then 1 else s / (Real.exp s - 1)

theorem bkmProtectF_pos (s : ℝ) : 0 < bkmProtectF s := by
  unfold bkmProtectF
  by_cases h : s = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_pos_of_neg_of_neg hlt (sub_neg.mpr (Real.exp_lt_one_iff.mpr hlt))
    · exact div_pos hgt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt))

private theorem exp_mul_one_sub_lt_one {s : ℝ} (hs : s ≠ 0) :
    Real.exp s * (1 - s) < 1 := by
  have h1 : 1 - s < Real.exp (-s) := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr hs)
    linarith
  have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos s)
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2

private theorem bkmProtectF_strictAnti_pos :
    StrictAntiOn bkmProtectF (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hexp : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
    have hcont : ContinuousAt (fun s => s / (Real.exp s - 1)) x :=
      continuousAt_id.div (Real.continuous_exp.continuousAt.sub continuousAt_const) hexp
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    simp [bkmProtectF, ne_of_gt (Set.mem_Ioi.mp hy)]
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hexp : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
    have hderiv : HasDerivAt (fun s => s / (Real.exp s - 1))
        ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x :=
      (hasDerivAt_id x).div ((Real.hasDerivAt_exp x).sub_const 1) hexp
    have hderiv' : HasDerivAt bkmProtectF
        ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
      refine hderiv.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      simp [bkmProtectF, ne_of_gt (Set.mem_Ioi.mp hy)]
    rw [hderiv'.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero hexp)
    have := exp_mul_one_sub_lt_one hx0
    linarith

private theorem bkmProtectF_strictAnti_neg :
    StrictAntiOn bkmProtectF (Set.Iio 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iio 0) ?_ ?_
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_lt hx
    have hexp : Real.exp x - 1 ≠ 0 := (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx)).ne
    have hcont : ContinuousAt (fun s => s / (Real.exp s - 1)) x :=
      continuousAt_id.div (Real.continuous_exp.continuousAt.sub continuousAt_const) hexp
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    simp [bkmProtectF, ne_of_lt (Set.mem_Iio.mp hy)]
  · intro x hx
    rw [interior_Iio] at hx
    have hx0 : x ≠ 0 := ne_of_lt hx
    have hexp : Real.exp x - 1 ≠ 0 := (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx)).ne
    have hderiv : HasDerivAt (fun s => s / (Real.exp s - 1))
        ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x :=
      (hasDerivAt_id x).div ((Real.hasDerivAt_exp x).sub_const 1) hexp
    have hderiv' : HasDerivAt bkmProtectF
        ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
      refine hderiv.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      simp [bkmProtectF, ne_of_lt (Set.mem_Iio.mp hy)]
    rw [hderiv'.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero hexp)
    have := exp_mul_one_sub_lt_one hx0
    linarith

theorem bkmProtectF_strictAnti : StrictAnti bkmProtectF := by
  have hgt0 : ∀ x > 0, bkmProtectF x < 1 := by
    intro x hx
    simp only [bkmProtectF, ne_of_gt hx, ↓reduceIte]
    rw [div_lt_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))]
    linarith [Real.add_one_lt_exp (ne_of_gt hx)]
  have hlt0 : ∀ x < 0, 1 < bkmProtectF x := by
    intro x hx
    simp only [bkmProtectF, ne_of_lt hx, ↓reduceIte]
    rw [one_lt_div_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx))]
    linarith [Real.add_one_lt_exp (ne_of_lt hx)]
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact bkmProtectF_strictAnti_neg ha hb hab
    · simpa [bkmProtectF] using hlt0 a ha
    · exact (hgt0 b hb).trans (hlt0 a ha)
  · simpa [bkmProtectF] using hgt0 b hab
  · exact bkmProtectF_strictAnti_pos ha (ha.trans hab) hab

/-- Proposition 3(2) (eq. (27)): `(1/2) f(s₁ + s₂) < max(f(s₁), f(s₂))` for all `s₁, s₂ ∈ ℝ`. -/
theorem bkmProtectF_half_add_lt_max (s₁ s₂ : ℝ) :
    (1 / 2 : ℝ) * bkmProtectF (s₁ + s₂) < max (bkmProtectF s₁) (bkmProtectF s₂) := by
  have hkey : ∀ a b : ℝ, a ≤ b → (1 / 2 : ℝ) * bkmProtectF (a + b) < bkmProtectF a := by
    intro a b hab
    have h1 : bkmProtectF (a + b) ≤ bkmProtectF (2 * a) :=
      bkmProtectF_strictAnti.antitone (by linarith)
    have h2 : (1 / 2 : ℝ) * bkmProtectF (2 * a) = (1 / (Real.exp a + 1)) * bkmProtectF a := by
      unfold bkmProtectF
      by_cases ha : a = 0
      · subst ha; norm_num
      · have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
        simp only [ha, h2a, ↓reduceIte]
        have hsq : Real.exp (2 * a) - 1 = (Real.exp a + 1) * (Real.exp a - 1) := by
          rw [two_mul, Real.exp_add]; ring
        rw [hsq]
        have he1 : Real.exp a + 1 ≠ 0 := (add_pos (Real.exp_pos a) one_pos).ne'
        have he2 : Real.exp a - 1 ≠ 0 := by
          rcases lt_or_gt_of_ne ha with hlt | hgt
          · exact (sub_neg.mpr (Real.exp_lt_one_iff.mpr hlt)).ne
          · exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt)).ne'
        field_simp [he1, he2]
    have h3 : (1 / (Real.exp a + 1)) * bkmProtectF a < bkmProtectF a := by
      have hlt : 1 / (Real.exp a + 1) < 1 := by
        rw [div_lt_one (add_pos (Real.exp_pos a) one_pos)]
        linarith [Real.exp_pos a]
      nlinarith [bkmProtectF_pos a]
    linarith
  rcases le_total s₁ s₂ with h | h
  · exact (hkey s₁ s₂ h).trans_le (le_max_left _ _)
  · rw [add_comm]
    exact (hkey s₂ s₁ h).trans_le (le_max_right _ _)

private theorem logMean_eq_div_bkmProtectF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b = b / bkmProtectF (Real.log (a / b)) := by
  by_cases h : a = b
  · subst h
    simp [logMean, bkmProtectF, div_self ha.ne']
  · have hlog : Real.log (a / b) ≠ 0 := by
      intro hz
      have h1 := congrArg Real.exp hz
      rw [Real.exp_log (div_pos ha hb), Real.exp_zero] at h1
      exact h ((div_eq_one_iff_eq hb.ne').mp h1)
    rw [logMean_eq_div_log_div ha hb h, bkmProtectF, ite_eq_right_iff.mpr (fun hz => absurd hz hlog),
      Real.exp_log (div_pos ha hb)]
    have hsub : a / b - 1 ≠ 0 := by
      intro hz; exact h ((div_eq_one_iff_eq hb.ne').mp (sub_eq_zero.mp hz))
    field_simp [hb.ne', hlog, hsub]

/-- Appendix B asymmetric boundary-skew BKM protection inequality (Proposition 3(2)). -/
theorem bkm_asymmetric_boundary_protection {a₁ b₁ a₂ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hc₁ : c₁ ^ 2 ≤ b₁) (hc₂ : c₂ ^ 2 ≤ a₂) :
    c₁ ^ 2 * c₂ ^ 2 / (2 * logMean (a₁ * b₂) (b₁ * a₂)) ≤
      max (c₁ ^ 2 / logMean a₁ b₁) (c₂ ^ 2 / logMean a₂ b₂) := by
  let s₁ := Real.log (a₁ / b₁)
  let s₂ := Real.log (b₂ / a₂)
  have h1 : logMean a₁ b₁ = b₁ / bkmProtectF s₁ := logMean_eq_div_bkmProtectF ha₁ hb₁
  have h2 : logMean a₂ b₂ = a₂ / bkmProtectF s₂ := by
    rw [logMean_symm]; exact logMean_eq_div_bkmProtectF hb₂ ha₂
  have h12 : logMean (a₁ * b₂) (b₁ * a₂) = (b₁ * a₂) / bkmProtectF (s₁ + s₂) := by
    have hlog : Real.log ((a₁ * b₂) / (b₁ * a₂)) = s₁ + s₂ := by
      dsimp [s₁, s₂]
      rw [← Real.log_mul (div_pos ha₁ hb₁).ne' (div_pos hb₂ ha₂).ne']
      congr 1; ring
    rw [← hlog]
    exact logMean_eq_div_bkmProtectF (mul_pos ha₁ hb₂) (mul_pos hb₁ ha₂)
  have hlhs : c₁ ^ 2 * c₂ ^ 2 / (2 * logMean (a₁ * b₂) (b₁ * a₂)) =
      (c₁ ^ 2 / b₁) * (c₂ ^ 2 / a₂) * ((1 / 2 : ℝ) * bkmProtectF (s₁ + s₂)) := by
    rw [h12]
    have hf := (bkmProtectF_pos (s₁ + s₂)).ne'
    field_simp [hb₁.ne', ha₂.ne', hf]
  have hr1 : c₁ ^ 2 / logMean a₁ b₁ = (c₁ ^ 2 / b₁) * bkmProtectF s₁ := by
    rw [h1]; field_simp [hb₁.ne', (bkmProtectF_pos s₁).ne']
  have hr2 : c₂ ^ 2 / logMean a₂ b₂ = (c₂ ^ 2 / a₂) * bkmProtectF s₂ := by
    rw [h2]; field_simp [ha₂.ne', (bkmProtectF_pos s₂).ne']
  rw [hlhs, hr1, hr2]
  have hbound := bkmProtectF_half_add_lt_max s₁ s₂
  have hrat1 : c₁ ^ 2 / b₁ ≤ 1 := (div_le_one hb₁).mpr hc₁
  have hrat2 : c₂ ^ 2 / a₂ ≤ 1 := (div_le_one ha₂).mpr hc₂
  have hrat1_nn : 0 ≤ c₁ ^ 2 / b₁ := div_nonneg (sq_nonneg c₁) hb₁.le
  have hrat2_nn : 0 ≤ c₂ ^ 2 / a₂ := div_nonneg (sq_nonneg c₂) ha₂.le
  rcases le_total (bkmProtectF s₂) (bkmProtectF s₁) with h | h
  · rw [max_eq_left h] at hbound
    calc (c₁ ^ 2 / b₁) * (c₂ ^ 2 / a₂) * ((1 / 2) * bkmProtectF (s₁ + s₂))
        ≤ (c₁ ^ 2 / b₁) * 1 * bkmProtectF s₁ := by
          have hf0 : 0 ≤ (1 / 2 : ℝ) * bkmProtectF (s₁ + s₂) :=
            mul_nonneg (by norm_num) (bkmProtectF_pos _).le
          have hstep1 : (c₁ ^ 2 / b₁) * (c₂ ^ 2 / a₂) ≤ (c₁ ^ 2 / b₁) * 1 :=
            mul_le_mul_of_nonneg_left hrat2 hrat1_nn
          exact mul_le_mul hstep1 hbound.le hf0 (by positivity)
      _ = (c₁ ^ 2 / b₁) * bkmProtectF s₁ := by ring
      _ ≤ _ := le_max_left _ _
  · rw [max_eq_right h] at hbound
    calc (c₁ ^ 2 / b₁) * (c₂ ^ 2 / a₂) * ((1 / 2) * bkmProtectF (s₁ + s₂))
        ≤ 1 * (c₂ ^ 2 / a₂) * bkmProtectF s₂ := by
          have hf0 : 0 ≤ (1 / 2 : ℝ) * bkmProtectF (s₁ + s₂) :=
            mul_nonneg (by norm_num) (bkmProtectF_pos _).le
          have hstep1 : (c₁ ^ 2 / b₁) * (c₂ ^ 2 / a₂) ≤ 1 * (c₂ ^ 2 / a₂) :=
            mul_le_mul_of_nonneg_right hrat1 hrat2_nn
          exact mul_le_mul hstep1 hbound.le hf0 (by positivity)
      _ = (c₂ ^ 2 / a₂) * bkmProtectF s₂ := by ring
      _ ≤ _ := le_max_right _ _

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
