import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianEntropyAsymptotic
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.HighSnrMarginMultipliers
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.HighSnrEqualMarginTrial
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrAntipodalTrial

/-! High-SNR channel invariants `(K, c)` and sharp achievability upper bound on the capacity deficit. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalCdf normalCdf_pos)
open scoped Topology BigOperators

variable {n r : ℕ}

/-- The unique unit-margin minimizer `z_y ∈ [1, ∞)^r` for orthant `y`. -/
noncomputable def highSnrUnitMargin (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) : Fin r → ℝ :=
  Classical.choose (receiveMarginPower_exists_unique_min H hH y)

theorem highSnrUnitMargin_spec (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) :
    (∀ i, 1 ≤ highSnrUnitMargin H hH y i) ∧
      IsMinOn (receiveMarginPower H y) {u | ∀ i, 1 ≤ u i} (highSnrUnitMargin H hH y) :=
  (Classical.choose_spec (receiveMarginPower_exists_unique_min H hH y)).1

/-- The KKT multiplier vector `μ_y = G_y z_y ∈ [0, ∞)^r` for orthant `y`. -/
noncomputable def highSnrMultiplier (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) : Fin r → ℝ :=
  receiveMarginMultiplier H y (highSnrUnitMargin H hH y)

/-- The optimal unit-margin power `k_y = p_y(z_y)` for orthant `y`. -/
noncomputable def highSnrOrthantPower (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) : ℝ :=
  receiveMarginPower H y (highSnrUnitMargin H hH y)

/-- The mean unit-margin power invariant `K = 2^{-r} ∑_y k_y`. -/
noncomputable def highSnrK (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) : ℝ :=
  uniformSignMass r * ∑ y : Fin r → Bool, highSnrOrthantPower H hH y

/-- The high-SNR prefactor invariant `c = exp(-(1/K) * 2^{-r} ∑_y ∑_i μ_{y,i} log μ_{y,i})`. -/
noncomputable def highSnrC (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) : ℝ :=
  exp (-(highSnrK H hH)⁻¹ *
    (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
      highSnrMultiplier H hH y i * log (highSnrMultiplier H hH y i)))

theorem highSnrMultiplier_nonneg (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) (i : Fin r) :
    0 ≤ highSnrMultiplier H hH y i :=
  (receiveMarginMultiplier_optimal H hH y (highSnrUnitMargin_spec H hH y).1
    (highSnrUnitMargin_spec H hH y).2 i).1

theorem highSnrMultiplier_slack (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) (i : Fin r) :
    highSnrMultiplier H hH y i * (highSnrUnitMargin H hH y i - 1) = 0 :=
  (receiveMarginMultiplier_optimal H hH y (highSnrUnitMargin_spec H hH y).1
    (highSnrUnitMargin_spec H hH y).2 i).2

theorem highSnrOrthantPower_eq_sum_multipliers (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) :
    highSnrOrthantPower H hH y = ∑ i : Fin r, highSnrMultiplier H hH y i :=
  receiveMarginPower_eq_sum_multipliers H hH y (highSnrUnitMargin_spec H hH y).1
    (highSnrUnitMargin_spec H hH y).2

theorem receiveMarginPower_nonneg (H : Matrix (Fin r) (Fin n) ℝ) (y : Fin r → Bool) (t : Fin r → ℝ) :
    0 ≤ receiveMarginPower H y t := by
  unfold receiveMarginPower inputPower
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem receiveMarginPower_pos_of_ne_zero (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) {t : Fin r → ℝ} (ht : t ≠ 0) :
    0 < receiveMarginPower H y t := by
  have hne : receiveInverseGram H *ᵥ signedReceiveMargins y t ≠ 0 := by
    intro h0
    have h1 := receiveInverseGram_rightInverse H hH (signedReceiveMargins y t)
    rw [h0, mulVec_zero] at h1
    apply ht
    have h2 := congrArg (signedReceiveMargins y) h1.symm
    rw [signedReceiveMargins_involutive] at h2
    funext i
    rw [h2]
    simp [signedReceiveMargins]
  exact inputPower_pos_of_nonzero hne

theorem highSnrOrthantPower_pos (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) :
    0 < highSnrOrthantPower H hH y := by
  refine receiveMarginPower_pos_of_ne_zero H hH y ?_
  intro h0
  have h1 := (highSnrUnitMargin_spec H hH y).1 ⟨0, hr⟩
  rw [h0] at h1
  norm_num at h1

theorem highSnrK_pos (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec) : 0 < highSnrK H hH := by
  unfold highSnrK uniformSignMass
  refine mul_pos (by positivity) ?_
  exact Finset.sum_pos (fun y _ => highSnrOrthantPower_pos H hr hH y) Finset.univ_nonempty

theorem highSnrC_pos (H : Matrix (Fin r) (Fin n) ℝ) (hH : Function.Surjective H.mulVec) :
    0 < highSnrC H hH :=
  exp_pos _

/-- Exact quadratic expansion of `receiveMarginPower H y (u + v)`. -/
theorem receiveMarginPower_add (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) (u v : Fin r → ℝ) :
    receiveMarginPower H y (u + v) =
      receiveMarginPower H y u + 2 * (receiveMarginMultiplier H y u ⬝ᵥ v) +
        receiveMarginPower H y v := by
  let A := (H * Hᵀ)⁻¹
  let su := signedReceiveMargins y u
  let sv := signedReceiveMargins y v
  have hA : Aᵀ = A := by
    simp only [A, transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have hsadd : signedReceiveMargins y (u + v) = su + sv := by
    funext i; simp [signedReceiveMargins, su, sv, mul_add]
  have hsymm : su ⬝ᵥ (A *ᵥ sv) = sv ⬝ᵥ (A *ᵥ su) := by
    calc su ⬝ᵥ (A *ᵥ sv) = su ⬝ᵥ (Aᵀ *ᵥ sv) := by rw [hA]
      _ = sv ⬝ᵥ (A *ᵥ su) := dotProduct_transpose_mulVec A su sv
  have hcross : sv ⬝ᵥ (A *ᵥ su) = receiveMarginMultiplier H y u ⬝ᵥ v := by
    simp only [dotProduct, sv, signedReceiveMargins, receiveMarginMultiplier]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [receiveMarginPower_eq_inverseGram H hH, receiveMarginPower_eq_inverseGram H hH,
    receiveMarginPower_eq_inverseGram H hH, hsadd]
  change (su + sv) ⬝ᵥ (A *ᵥ (su + sv)) = _
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm, hcross]
  ring

theorem receiveMarginPower_smul (H : Matrix (Fin r) (Fin n) ℝ)
    (y : Fin r → Bool) (a : ℝ) (t : Fin r → ℝ) :
    receiveMarginPower H y (a • t) = a ^ 2 * receiveMarginPower H y t := by
  have hs : signedReceiveMargins y (a • t) = a • signedReceiveMargins y t := by
    funext i; simp [signedReceiveMargins]; ring
  unfold receiveMarginPower
  rw [hs, mulVec_smul, inputPower_smul]

theorem receiveMarginMultiplier_smul (H : Matrix (Fin r) (Fin n) ℝ)
    (y : Fin r → Bool) (a : ℝ) (t : Fin r → ℝ) :
    receiveMarginMultiplier H y (a • t) = a • receiveMarginMultiplier H y t := by
  have hs : signedReceiveMargins y (a • t) = a • signedReceiveMargins y t := by
    funext i; simp [signedReceiveMargins]; ring
  funext i
  unfold receiveMarginMultiplier
  rw [hs, mulVec_smul]
  simp only [signedReceiveMargins, Pi.smul_apply, smul_eq_mul]
  ring

theorem gaussianConditionalEntropy_pos (t : ℝ) : 0 < gaussianConditionalEntropy t := by
  unfold gaussianConditionalEntropy
  have hsum := gaussianPlus_neg t
  simp only [gaussianPlus_eq_normalCdf] at hsum
  exact binEntropy_pos (normalCdf_pos (-t)) (by linarith [normalCdf_pos t])

/-- Uniform inverse-margin shift limit when the shift sequence converges to `d`. -/
theorem gaussianConditionalEntropy_shift_tendsto_of_tendsto {a : ℝ → ℝ} {d : ℝ}
    (ha : Tendsto a atTop (𝓝 d)) :
    Tendsto (fun t : ℝ => gaussianConditionalEntropy (t + a t / t) / gaussianConditionalEntropy t)
      atTop (𝓝 (exp (-d))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun x : ℝ => exp (-x)) d := by fun_prop
  obtain ⟨δ, hδ, hδ_exp⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let d₁ := d - δ / 2
  let d₂ := d + δ / 2
  have h1 := gaussianConditionalEntropy_inverse_margin_shift_tendsto d₁
  have h2 := gaussianConditionalEntropy_inverse_margin_shift_tendsto d₂
  have he1 : |exp (-d₁) - exp (-d)| < ε / 2 := by
    simpa [Real.dist_eq] using hδ_exp (by
      rw [Real.dist_eq, show d₁ - d = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
      linarith)
  have he2 : |exp (-d₂) - exp (-d)| < ε / 2 := by
    simpa [Real.dist_eq] using hδ_exp (by
      rw [Real.dist_eq, show d₂ - d = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      linarith)
  have ha_ev : ∀ᶠ t in atTop, d₁ ≤ a t ∧ a t ≤ d₂ := by
    have h := (Metric.tendsto_nhds.mp ha) (δ / 2) (half_pos hδ)
    filter_upwards [h] with t ht
    rw [Real.dist_eq, abs_lt] at ht
    exact ⟨by dsimp [d₁]; linarith, by dsimp [d₂]; linarith⟩
  have h1_ev := (Metric.tendsto_nhds.mp h1) (ε / 2) (half_pos hε)
  have h2_ev := (Metric.tendsto_nhds.mp h2) (ε / 2) (half_pos hε)
  have hpos1 : ∀ᶠ t : ℝ in atTop, 0 ≤ t + d₁ / t := by
    have hdiv : Tendsto (fun t : ℝ => d₁ / t) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul d₁
    exact (tendsto_id.atTop_add hdiv).eventually (eventually_ge_atTop 0)
  filter_upwards [eventually_gt_atTop (0 : ℝ), ha_ev, h1_ev, h2_ev, hpos1] with t ht ha_t h1_t h2_t hp1
  have hg_pos : 0 < gaussianConditionalEntropy t := gaussianConditionalEntropy_pos t
  have hle1 : t + d₁ / t ≤ t + a t / t := by gcongr; exact ha_t.1
  have hle2 : t + a t / t ≤ t + d₂ / t := by gcongr; exact ha_t.2
  have hmono1 : gaussianConditionalEntropy (t + a t / t) ≤ gaussianConditionalEntropy (t + d₁ / t) :=
    antitoneOn_gaussianConditionalEntropy hp1 (hp1.trans hle1) hle1
  have hmono2 : gaussianConditionalEntropy (t + d₂ / t) ≤ gaussianConditionalEntropy (t + a t / t) :=
    antitoneOn_gaussianConditionalEntropy (hp1.trans hle1) (hp1.trans (hle1.trans hle2)) hle2
  have hd1 := div_le_div_of_nonneg_right hmono1 hg_pos.le
  have hd2 := div_le_div_of_nonneg_right hmono2 hg_pos.le
  rw [Real.dist_eq] at h1_t h2_t ⊢
  rw [abs_lt] at h1_t h2_t he1 he2 ⊢
  constructor <;> linarith

/-- When the inverse-margin shift diverges to `+∞`, the entropy ratio tends to `0`. -/
theorem gaussianConditionalEntropy_shift_tendsto_zero_of_atTop {a : ℝ → ℝ}
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun t : ℝ => gaussianConditionalEntropy (t + a t / t) / gaussianConditionalEntropy t)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max 1 (-log (ε / 2))
  have hexpM : exp (-M) ≤ ε / 2 := by
    have h1 : -M ≤ log (ε / 2) := by
      have : -log (ε / 2) ≤ M := le_max_right _ _
      linarith
    calc exp (-M) ≤ exp (log (ε / 2)) := exp_le_exp.mpr h1
      _ = ε / 2 := exp_log (half_pos hε)
  have hM_ev := ha.eventually (eventually_ge_atTop M)
  have hlim := (Metric.tendsto_nhds.mp (gaussianConditionalEntropy_inverse_margin_shift_tendsto M))
    (ε / 2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hM_ev, hlim] with t ht hMt hlim_t
  have hg_pos : 0 < gaussianConditionalEntropy t := gaussianConditionalEntropy_pos t
  have hM_nonneg : 0 ≤ M := by positivity
  have htM_nonneg : 0 ≤ t + M / t := by positivity
  have hle : t + M / t ≤ t + a t / t := by gcongr
  have hmono : gaussianConditionalEntropy (t + a t / t) ≤ gaussianConditionalEntropy (t + M / t) :=
    antitoneOn_gaussianConditionalEntropy htM_nonneg (htM_nonneg.trans hle) hle
  have hdiv_le := div_le_div_of_nonneg_right hmono hg_pos.le
  have hdiv_nonneg : 0 ≤ gaussianConditionalEntropy (t + a t / t) / gaussianConditionalEntropy t :=
    div_nonneg (gaussianConditionalEntropy_nonneg _) hg_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg]
  rw [Real.dist_eq, abs_lt] at hlim_t
  linarith

/-- For sufficiently small tail probability `Q(t) ≤ e^{-1}`, `Q(t) ≤ g(t)`. -/
theorem normalCdf_neg_le_gaussianConditionalEntropy_eventually :
    ∀ᶠ t : ℝ in atTop, normalCdf (-t) ≤ gaussianConditionalEntropy t := by
  have hq : Tendsto (fun t : ℝ => normalCdf (-t)) atTop (𝓝 0) := by
    have h1 : Tendsto gaussianPlus atTop (𝓝 1) := tendsto_cdf_atTop (gaussianReal 0 1)
    simp_rw [← gaussianPlus_eq_normalCdf, gaussianPlus_neg]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  filter_upwards [(tendsto_order.1 hq).2 (exp (-1)) (exp_pos _)] with t ht
  have hq_pos : 0 < normalCdf (-t) := normalCdf_pos (-t)
  have hq_le1 : normalCdf (-t) ≤ 1 := by
    have hsum := gaussianPlus_neg t
    simp only [gaussianPlus_eq_normalCdf] at hsum
    linarith [normalCdf_pos t]
  have hlog : 1 ≤ -log (normalCdf (-t)) := by
    have h1 := log_le_log hq_pos ht.le
    rw [log_exp] at h1
    linarith
  unfold gaussianConditionalEntropy
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hrem : 0 ≤ negMulLog (1 - normalCdf (-t)) :=
    negMulLog_nonneg (sub_nonneg.mpr hq_le1) (by linarith)
  have hmain : normalCdf (-t) ≤ negMulLog (normalCdf (-t)) := by
    unfold negMulLog; nlinarith
  linarith

private theorem prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∀ i ∈ s, q i ≤ 1) :
    1 - ∑ i ∈ s, q i ≤ ∏ i ∈ s, (1 - q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih (fun i hi => hq0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hq1 i (Finset.mem_insert_of_mem hi))
    have ha0 := hq0 a (Finset.mem_insert_self a s)
    have ha1 := hq1 a (Finset.mem_insert_self a s)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, q i :=
      Finset.sum_nonneg fun i hi => hq0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem uniformSignMass_sum_eq (r : ℕ) :
    ∑ _ : Fin r → Bool, uniformSignMass r = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, uniformSignMass]
  exact mul_inv_cancel₀ (pow_ne_zero r (by norm_num))

private theorem uniformSignMass_pos' (r : ℕ) : 0 < uniformSignMass r := by
  unfold uniformSignMass; positivity

private noncomputable def highSnrTrialShift (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (T : ℝ) (y : Fin r → Bool) (i : Fin r) : ℝ :=
  if 0 < highSnrMultiplier H hH y i then
    -log (highSnrC H hH * highSnrMultiplier H hH y i)
  else log T

private noncomputable def highSnrTrialUnscaled (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (P : ℝ) (y : Fin r → Bool) : Fin r → ℝ :=
  sqrt (P / highSnrK H hH) • highSnrUnitMargin H hH y +
    (sqrt (P / highSnrK H hH))⁻¹ • highSnrTrialShift H hH (P / highSnrK H hH) y

private noncomputable def highSnrTrialRawPower (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (P : ℝ) : ℝ :=
  uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (highSnrTrialUnscaled H hH P y)

private noncomputable def highSnrTrialScale (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (P : ℝ) : ℝ :=
  sqrt (P / highSnrTrialRawPower H hH P)

private noncomputable def highSnrTrialMargin (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (P : ℝ) (y : Fin r → Bool) : Fin r → ℝ :=
  highSnrTrialScale H hH P • highSnrTrialUnscaled H hH P y

private theorem highSnr_trial_cross_zero (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec) (T : ℝ) :
    uniformSignMass r * ∑ y : Fin r → Bool,
      (highSnrMultiplier H hH y ⬝ᵥ highSnrTrialShift H hH T y) = 0 := by
  let K := highSnrK H hH
  let c := highSnrC H hH
  let μ := highSnrMultiplier H hH
  have hK : 0 < K := highSnrK_pos H hr hH
  have hc : 0 < c := highSnrC_pos H hH
  have hterm (y : Fin r → Bool) (i : Fin r) :
      μ y i * highSnrTrialShift H hH T y i = -(μ y i * log c + μ y i * log (μ y i)) := by
    unfold highSnrTrialShift
    split_ifs with hpos
    · rw [log_mul hc.ne' hpos.ne']; ring
    · have h0 : μ y i = 0 := le_antisymm (le_of_not_gt hpos) (highSnrMultiplier_nonneg H hH y i)
      simp [h0]
  have hsum : ∑ y : Fin r → Bool, (μ y ⬝ᵥ highSnrTrialShift H hH T y) =
      -((∑ y : Fin r → Bool, ∑ i : Fin r, μ y i) * log c +
        ∑ y : Fin r → Bool, ∑ i : Fin r, μ y i * log (μ y i)) := by
    simp_rw [dotProduct, hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hsum]
  have hsumK : uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r, μ y i = K := by
    unfold K highSnrK
    congr 1
    exact Finset.sum_congr rfl fun y _ => (highSnrOrthantPower_eq_sum_multipliers H hH y).symm
  have hlogc : log c = -K⁻¹ * (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
      μ y i * log (μ y i)) := log_exp _
  have h1 : uniformSignMass r * ((∑ y : Fin r → Bool, ∑ i : Fin r, μ y i) * log c) = K * log c := by
    rw [← mul_assoc, hsumK]
  rw [mul_neg, mul_add, h1, hlogc]
  field_simp [hK.ne']
  ring

private theorem receiveMarginPower_le_card_mul_sum_sq (H : Matrix (Fin r) (Fin n) ℝ)
    (y : Fin r → Bool) (v : Fin r → ℝ) :
    receiveMarginPower H y v ≤
      (r : ℝ) * ∑ i : Fin r, v i ^ 2 * receiveMarginPower H y (Pi.single i 1) := by
  classical
  have hlin : receiveInverseGram H *ᵥ signedReceiveMargins y v =
      ∑ i : Fin r, v i • (receiveInverseGram H *ᵥ signedReceiveMargins y (Pi.single i 1)) := by
    have hs : signedReceiveMargins y v = ∑ i : Fin r, v i • signedReceiveMargins y (Pi.single i 1) := by
      funext j
      simp only [signedReceiveMargins, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hs, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul]
  unfold receiveMarginPower inputPower
  rw [hlin]
  have hcoord (k : Fin n) :
      ((∑ i : Fin r, v i • (receiveInverseGram H *ᵥ signedReceiveMargins y (Pi.single i 1))) k) ^ 2 ≤
        (r : ℝ) * ∑ i : Fin r,
          v i ^ 2 * ((receiveInverseGram H *ᵥ signedReceiveMargins y (Pi.single i 1)) k) ^ 2 := by
    rw [Finset.sum_apply]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : Fin r => v i * (receiveInverseGram H *ᵥ signedReceiveMargins y (Pi.single i 1)) k)
    simp only [Finset.card_univ, Fintype.card_fin, mul_pow] at hcs
    simpa only [Pi.smul_apply, smul_eq_mul] using hcs
  calc
    ∑ k : Fin n, ((∑ i : Fin r, v i • (receiveInverseGram H *ᵥ signedReceiveMargins y (Pi.single i 1))) k) ^ 2
      ≤ ∑ k : Fin n, (r : ℝ) * ∑ i : Fin r,
          v i ^ 2 * ((receiveInverseGram H *ᵥ signedReceiveMargins y (Pi.single i 1)) k) ^ 2 :=
        Finset.sum_le_sum fun k _ => hcoord k
    _ = (r : ℝ) * ∑ i : Fin r, v i ^ 2 *
          ∑ k : Fin n, ((receiveInverseGram H *ᵥ signedReceiveMargins y (Pi.single i 1)) k) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

private theorem highSnr_trial_alpha_tendsto (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec) :
    (∀ P > 0, P ≤ highSnrTrialRawPower H hH P) ∧
    Tendsto (fun P => (1 - highSnrTrialScale H hH P) * (P / highSnrK H hH)) atTop (𝓝 0) ∧
    Tendsto (highSnrTrialScale H hH) atTop (𝓝 1) := by
  classical
  let K := highSnrK H hH
  let c := highSnrC H hH
  let μ := highSnrMultiplier H hH
  have hK : 0 < K := highSnrK_pos H hr hH
  have hN_pos : 0 < uniformSignMass r := uniformSignMass_pos' r
  have hN_sum : ∑ _ : Fin r → Bool, uniformSignMass r = 1 := uniformSignMass_sum_eq r
  have hT_atTop : Tendsto (fun P : ℝ => P / K) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hK).mpr tendsto_id
  have hP_raw_eq (P : ℝ) (hP : 0 < P) :
      highSnrTrialRawPower H hH P = P + (P / K)⁻¹ * (uniformSignMass r * ∑ y : Fin r → Bool,
        receiveMarginPower H y (highSnrTrialShift H hH (P / K) y)) := by
    have hTpos : 0 < P / K := div_pos hP hK
    have ht0_sq : sqrt (P / K) ^ 2 = P / K := sq_sqrt hTpos.le
    have ht0_pos : 0 < sqrt (P / K) := sqrt_pos.mpr hTpos
    have hterm (y : Fin r → Bool) :
        receiveMarginPower H y (highSnrTrialUnscaled H hH P y) =
          (P / K) * highSnrOrthantPower H hH y + 2 * (μ y ⬝ᵥ highSnrTrialShift H hH (P / K) y) +
            (P / K)⁻¹ * receiveMarginPower H y (highSnrTrialShift H hH (P / K) y) := by
      unfold highSnrTrialUnscaled
      change receiveMarginPower H y
        (sqrt (P / K) • highSnrUnitMargin H hH y + (sqrt (P / K))⁻¹ • highSnrTrialShift H hH (P / K) y) = _
      rw [receiveMarginPower_add H hH, receiveMarginPower_smul, receiveMarginPower_smul,
        receiveMarginMultiplier_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        inv_pow, ht0_sq]
      have hcancel : sqrt (P / K) * ((sqrt (P / K))⁻¹ * (μ y ⬝ᵥ highSnrTrialShift H hH (P / K) y)) =
          μ y ⬝ᵥ highSnrTrialShift H hH (P / K) y := by
        rw [← mul_assoc, mul_inv_cancel₀ ht0_pos.ne', one_mul]
      change (P / K) * highSnrOrthantPower H hH y +
        2 * (sqrt (P / K) * ((sqrt (P / K))⁻¹ * (μ y ⬝ᵥ highSnrTrialShift H hH (P / K) y))) +
        (P / K)⁻¹ * receiveMarginPower H y (highSnrTrialShift H hH (P / K) y) = _
      rw [hcancel]
    unfold highSnrTrialRawPower
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mul_add, mul_add]
    have h1 : uniformSignMass r * ((P / K) * ∑ y : Fin r → Bool, highSnrOrthantPower H hH y) = P := by
      calc uniformSignMass r * ((P / K) * ∑ y : Fin r → Bool, highSnrOrthantPower H hH y)
          = (P / K) * K := by unfold K highSnrK; ring
        _ = P := div_mul_cancel₀ P hK.ne'
    have h2 : uniformSignMass r * (2 * ∑ y : Fin r → Bool, μ y ⬝ᵥ highSnrTrialShift H hH (P / K) y) = 0 := by
      have := highSnr_trial_cross_zero H hr hH (P / K)
      linarith
    rw [h1, h2, add_zero]
    ring
  have hP_le_raw (P : ℝ) (hP : 0 < P) : P ≤ highSnrTrialRawPower H hH P := by
    rw [hP_raw_eq P hP]
    have hnn : 0 ≤ (P / K)⁻¹ * (uniformSignMass r * ∑ y : Fin r → Bool,
        receiveMarginPower H y (highSnrTrialShift H hH (P / K) y)) :=
      mul_nonneg (inv_nonneg.mpr (div_pos hP hK).le) (mul_nonneg hN_pos.le
        (Finset.sum_nonneg fun y _ => receiveMarginPower_nonneg H y _))
    linarith
  let termB : (Fin r → Bool) → Fin r → ℝ := fun y i =>
    |if 0 < μ y i then -log (c * μ y i) else 0|
  let B₀ : ℝ := 1 + ∑ y : Fin r → Bool, ∑ i : Fin r, termB y i
  let C_pow : ℝ := ∑ y : Fin r → Bool, ∑ i : Fin r, receiveMarginPower H y (Pi.single i 1)
  have hB₀_pos : 0 < B₀ := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hd_bound (T : ℝ) (hT : 1 ≤ T) (y : Fin r → Bool) :
      receiveMarginPower H y (highSnrTrialShift H hH T y) ≤ (r : ℝ) * (B₀ + log T) ^ 2 * C_pow := by
    have hlogT : 0 ≤ log T := log_nonneg hT
    have hdi (i : Fin r) : |highSnrTrialShift H hH T y i| ≤ B₀ + log T := by
      unfold highSnrTrialShift
      split_ifs with hpos
      · have h1 : termB y i ≤ ∑ j : Fin r, termB y j :=
          Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        have h2 : (∑ j : Fin r, termB y j) ≤ ∑ y' : Fin r → Bool, ∑ j : Fin r, termB y' j :=
          Finset.single_le_sum (f := fun y' => ∑ j : Fin r, termB y' j)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ y)
        have hpos' : 0 < μ y i := hpos
        have h3 : |-log (c * μ y i)| = termB y i := by simp only [termB, hpos', ↓reduceIte]
        dsimp [B₀]; linarith
      · rw [abs_of_nonneg hlogT]; linarith
    calc
      receiveMarginPower H y (highSnrTrialShift H hH T y)
        ≤ (r : ℝ) * ∑ i : Fin r, (highSnrTrialShift H hH T y i) ^ 2 *
            receiveMarginPower H y (Pi.single i 1) :=
          receiveMarginPower_le_card_mul_sum_sq H y _
      _ ≤ (r : ℝ) * ∑ i : Fin r, (B₀ + log T) ^ 2 * receiveMarginPower H y (Pi.single i 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (receiveMarginPower_nonneg H y _)
          have hsq := (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr (hdi i)
          simpa [sq_abs] using hsq
      _ = (r : ℝ) * (B₀ + log T) ^ 2 * ∑ i : Fin r, receiveMarginPower H y (Pi.single i 1) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (r : ℝ) * (B₀ + log T) ^ 2 * C_pow := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.single_le_sum (f := fun y' => ∑ i : Fin r, receiveMarginPower H y' (Pi.single i 1))
            (fun _ _ => Finset.sum_nonneg fun _ _ => receiveMarginPower_nonneg H _ _) (Finset.mem_univ y)
  have h1_sub_α : Tendsto (fun P => (1 - highSnrTrialScale H hH P) * (P / K)) atTop (𝓝 0) := by
    have hlog_sq_div : Tendsto (fun T : ℝ => (B₀ + log T) ^ 2 / T) atTop (𝓝 0) := by
      have hlog : Tendsto (fun T : ℝ => log T / T ^ (1/2 : ℝ)) atTop (𝓝 0) :=
        isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2) |>.tendsto_div_nhds_zero
      have hB : Tendsto (fun T : ℝ => B₀ / T ^ (1/2 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2))).const_mul B₀
      have hsum : Tendsto (fun T : ℝ => (B₀ + log T) / T ^ (1/2 : ℝ)) atTop (𝓝 0) := by
        simpa only [add_div, add_zero] using hB.add hlog
      have hsq : Tendsto (fun T : ℝ => ((B₀ + log T) / T ^ (1/2 : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using hsum.pow 2
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [div_pow]
      have hTpow : (T ^ (1/2 : ℝ)) ^ (2 : ℕ) = T := by
        rw [← Real.rpow_natCast (T ^ (1/2 : ℝ)) 2, ← Real.rpow_mul hT.le]
        norm_num
      rw [hTpow]
    have hupper : Tendsto (fun P : ℝ => ((r : ℝ) * C_pow / K) * ((B₀ + log (P / K)) ^ 2 / (P / K)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (hlog_sq_div.comp hT_atTop).const_mul ((r : ℝ) * C_pow / K)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hT_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
        eventually_gt_atTop (0 : ℝ)] with P hT hP
      have hraw_ge := hP_le_raw P hP
      have hα_le : highSnrTrialScale H hH P ≤ 1 := by
        unfold highSnrTrialScale
        rw [← sqrt_one]
        exact sqrt_le_sqrt ((div_le_one (hP.trans_le hraw_ge)).mpr hraw_ge)
      exact mul_nonneg (sub_nonneg.mpr hα_le) (by linarith)
    · filter_upwards [hT_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
        eventually_gt_atTop (0 : ℝ)] with P hT hP
      have hraw_ge := hP_le_raw P hP
      have hraw_pos : 0 < highSnrTrialRawPower H hH P := hP.trans_le hraw_ge
      have hα_nonneg : 0 ≤ highSnrTrialScale H hH P := sqrt_nonneg _
      have hα_le1 : highSnrTrialScale H hH P ≤ 1 := by
        unfold highSnrTrialScale
        rw [← sqrt_one]
        exact sqrt_le_sqrt ((div_le_one hraw_pos).mpr hraw_ge)
      have hα_sq : highSnrTrialScale H hH P ^ 2 = P / highSnrTrialRawPower H hH P :=
        sq_sqrt (div_nonneg hP.le hraw_pos.le)
      have h1sub : 1 - highSnrTrialScale H hH P ≤ (highSnrTrialRawPower H hH P - P) / P := by
        have hle1 : 1 - highSnrTrialScale H hH P ≤ 1 - highSnrTrialScale H hH P ^ 2 := by nlinarith
        rw [hα_sq] at hle1
        have hle2 : 1 - P / highSnrTrialRawPower H hH P =
            (highSnrTrialRawPower H hH P - P) / highSnrTrialRawPower H hH P := by
          field_simp [hraw_pos.ne']
        have hle3 : (highSnrTrialRawPower H hH P - P) / highSnrTrialRawPower H hH P ≤
            (highSnrTrialRawPower H hH P - P) / P :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hraw_ge) hP hraw_ge
        linarith
      have hraw_diff : highSnrTrialRawPower H hH P - P ≤
          (P / K)⁻¹ * ((r : ℝ) * (B₀ + log (P / K)) ^ 2 * C_pow) := by
        rw [hP_raw_eq P hP, add_sub_cancel_left]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
        calc
          uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (highSnrTrialShift H hH (P / K) y)
            ≤ uniformSignMass r * ∑ _y : Fin r → Bool, (r : ℝ) * (B₀ + log (P / K)) ^ 2 * C_pow :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hd_bound (P / K) hT y) hN_pos.le
          _ = (r : ℝ) * (B₀ + log (P / K)) ^ 2 * C_pow := by
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
              have hcard : uniformSignMass r * (Finset.univ : Finset (Fin r → Bool)).card = 1 := by
                simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hN_sum
              rw [hcard, one_mul]
      have hP_eq : P = K * (P / K) := (mul_div_cancel₀ P hK.ne').symm
      calc
        (1 - highSnrTrialScale H hH P) * (P / K)
          ≤ ((highSnrTrialRawPower H hH P - P) / P) * (P / K) :=
            mul_le_mul_of_nonneg_right h1sub (by linarith)
        _ = (highSnrTrialRawPower H hH P - P) / K := by
            conv_lhs => rw [hP_eq]
            field_simp [hK.ne', (by linarith : P / K ≠ 0)]
        _ ≤ ((P / K)⁻¹ * ((r : ℝ) * (B₀ + log (P / K)) ^ 2 * C_pow)) / K :=
            div_le_div_of_nonneg_right hraw_diff hK.le
        _ = ((r : ℝ) * C_pow / K) * ((B₀ + log (P / K)) ^ 2 / (P / K)) := by ring
  have hα_lim : Tendsto (highSnrTrialScale H hH) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun P => (1 - highSnrTrialScale H hH P) * (P / K) * (P / K)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        h1_sub_α.mul (tendsto_inv_atTop_zero.comp hT_atTop)
    have h1sub : Tendsto (fun P => 1 - highSnrTrialScale H hH P) atTop (𝓝 0) := by
      refine hdiv.congr' ?_
      filter_upwards [hT_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with P hT
      rw [mul_assoc, mul_inv_cancel₀ hT.ne', mul_one]
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h1sub
    simpa only [sub_sub_cancel, sub_zero] using hsub
  exact ⟨hP_le_raw, h1_sub_α, hα_lim⟩

private theorem highSnr_trial_coord_tendsto (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) (i : Fin r) :
    Tendsto (fun P => gaussianConditionalEntropy (highSnrTrialMargin H hH P y i) /
        gaussianConditionalEntropy (sqrt (P / highSnrK H hH)))
      atTop (𝓝 (highSnrC H hH * highSnrMultiplier H hH y i)) ∧
    Tendsto (fun P => highSnrTrialMargin H hH P y i) atTop atTop := by
  let K := highSnrK H hH
  let c := highSnrC H hH
  let z := highSnrUnitMargin H hH
  let μ := highSnrMultiplier H hH
  have hK : 0 < K := highSnrK_pos H hr hH
  have hc : 0 < c := highSnrC_pos H hH
  have hT_atTop : Tendsto (fun P : ℝ => P / K) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hK).mpr tendsto_id
  have ht0_atTop : Tendsto (fun P : ℝ => sqrt (P / K)) atTop atTop := tendsto_sqrt_atTop.comp hT_atTop
  obtain ⟨_, h1_sub_α, hα_lim⟩ := highSnr_trial_alpha_tendsto H hr hH
  have hsq_atTop : Tendsto (fun s : ℝ => K * s ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop hK (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  constructor
  · by_cases hpos : 0 < μ y i
    · have hzi : z y i = 1 := by
        have := (mul_eq_zero.mp (highSnrMultiplier_slack H hH y i)).resolve_left hpos.ne'
        linarith
      let a : ℝ → ℝ := fun s =>
        highSnrTrialScale H hH (K * s ^ 2) * (-log (c * μ y i)) -
          (1 - highSnrTrialScale H hH (K * s ^ 2)) * s ^ 2
      have ha_lim : Tendsto a atTop (𝓝 (-log (c * μ y i))) := by
        have h1 : Tendsto (fun s : ℝ => highSnrTrialScale H hH (K * s ^ 2) * (-log (c * μ y i))) atTop
            (𝓝 (1 * (-log (c * μ y i)))) := (hα_lim.comp hsq_atTop).mul_const _
        have h2 : Tendsto (fun s : ℝ => (1 - highSnrTrialScale H hH (K * s ^ 2)) * s ^ 2) atTop (𝓝 0) := by
          refine (h1_sub_α.comp hsq_atTop).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
          simp only [Function.comp_apply]
          have hcancel : K * s ^ 2 / K = s ^ 2 := mul_div_cancel_left₀ (s ^ 2) hK.ne'
          rw [hcancel]
        simpa only [one_mul, sub_zero] using h1.sub h2
      have hshift := (gaussianConditionalEntropy_shift_tendsto_of_tendsto ha_lim).comp ht0_atTop
      have hexp_eq : exp (- -log (c * μ y i)) = c * μ y i := by
        rw [neg_neg, exp_log (mul_pos hc hpos)]
      rw [hexp_eq] at hshift
      refine hshift.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
      have hTpos : 0 < P / K := div_pos hP hK
      have ht0_pos : 0 < sqrt (P / K) := sqrt_pos.mpr hTpos
      have hKs : K * sqrt (P / K) ^ 2 = P := by
        rw [sq_sqrt hTpos.le]; exact mul_div_cancel₀ P hK.ne'
      simp only [Function.comp_apply]
      congr 2
      unfold highSnrTrialMargin highSnrTrialUnscaled
      change sqrt (P / K) + a (sqrt (P / K)) / sqrt (P / K) =
        highSnrTrialScale H hH P * (sqrt (P / K) * z y i +
          (sqrt (P / K))⁻¹ * highSnrTrialShift H hH (P / K) y i)
      rw [hzi, mul_one]
      have hshift_eq : highSnrTrialShift H hH (P / K) y i = -log (c * μ y i) := by
        unfold highSnrTrialShift; simp [hpos, c, μ]
      rw [hshift_eq]
      dsimp only [a]
      rw [hKs, sq_sqrt hTpos.le]
      field_simp [ht0_pos.ne', hK.ne']
      rw [sq_sqrt hTpos.le]
      field_simp [hK.ne']
      ring
    · have hμ0 : μ y i = 0 := le_antisymm (le_of_not_gt hpos) (highSnrMultiplier_nonneg H hH y i)
      rw [show highSnrC H hH * highSnrMultiplier H hH y i = 0 by simp [hμ0, μ]]
      have hzi : 1 ≤ z y i := (highSnrUnitMargin_spec H hH y).1 i
      let a : ℝ → ℝ := fun s =>
        highSnrTrialScale H hH (K * s ^ 2) * log (s ^ 2) -
          (1 - highSnrTrialScale H hH (K * s ^ 2)) * s ^ 2 * z y i
      have ha_atTop : Tendsto a atTop atTop := by
        have h1 : Tendsto (fun s : ℝ => highSnrTrialScale H hH (K * s ^ 2) * log (s ^ 2)) atTop atTop :=
          Filter.Tendsto.pos_mul_atTop zero_lt_one (hα_lim.comp hsq_atTop)
            (tendsto_log_atTop.comp (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)))
        have h2 : Tendsto (fun s : ℝ => (1 - highSnrTrialScale H hH (K * s ^ 2)) * s ^ 2 * z y i) atTop (𝓝 0) := by
          have h := (h1_sub_α.comp hsq_atTop).mul_const (z y i)
          rw [zero_mul] at h
          refine h.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
          simp only [Function.comp_apply]
          have hcancel : K * s ^ 2 / K = s ^ 2 := mul_div_cancel_left₀ (s ^ 2) hK.ne'
          rw [hcancel]
        exact Filter.Tendsto.atTop_add h1 (by simpa using h2.neg)
      have hshift := (gaussianConditionalEntropy_shift_tendsto_zero_of_atTop ha_atTop).comp ht0_atTop
      have hnonneg : ∀ᶠ P in atTop, 0 ≤ sqrt (P / K) + a (sqrt (P / K)) / sqrt (P / K) := by
        have h0 : Tendsto (fun s : ℝ => s + a s / s) atTop atTop := by
          have hdiv : ∀ᶠ s : ℝ in atTop, 0 ≤ a s / s := by
            filter_upwards [eventually_gt_atTop (0 : ℝ), ha_atTop.eventually (eventually_ge_atTop 0)] with s hs ha
            exact div_nonneg ha hs.le
          exact tendsto_atTop_mono' atTop
            (by filter_upwards [hdiv] with s hs; simp only [id]; linarith) tendsto_id
        exact (h0.comp ht0_atTop).eventually (eventually_ge_atTop 0)
      refine squeeze_zero' ?_ ?_ hshift
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P _
        exact div_nonneg (gaussianConditionalEntropy_nonneg _) (gaussianConditionalEntropy_nonneg _)
      · filter_upwards [eventually_gt_atTop (0 : ℝ), hnonneg] with P hP hnn
        have hTpos : 0 < P / K := div_pos hP hK
        have ht0_pos : 0 < sqrt (P / K) := sqrt_pos.mpr hTpos
        have hg_pos := gaussianConditionalEntropy_pos (sqrt (P / K))
        have hKs : K * sqrt (P / K) ^ 2 = P := by
          rw [sq_sqrt hTpos.le]; exact mul_div_cancel₀ P hK.ne'
        have hshift_eq : highSnrTrialShift H hH (P / K) y i = log (P / K) := by
          unfold highSnrTrialShift; simp [hpos, μ]
        have hle : sqrt (P / K) + a (sqrt (P / K)) / sqrt (P / K) ≤ highSnrTrialMargin H hH P y i := by
          unfold highSnrTrialMargin highSnrTrialUnscaled
          change sqrt (P / K) + a (sqrt (P / K)) / sqrt (P / K) ≤
            highSnrTrialScale H hH P * (sqrt (P / K) * z y i +
              (sqrt (P / K))⁻¹ * highSnrTrialShift H hH (P / K) y i)
          rw [hshift_eq]
          dsimp only [a]
          rw [hKs, sq_sqrt hTpos.le]
          have h1 : sqrt (P / K) * z y i ≥ sqrt (P / K) := by nlinarith
          have h2 : sqrt (P / K) + (highSnrTrialScale H hH P * log (P / K) -
              (1 - highSnrTrialScale H hH P) * (P / K) * z y i) / sqrt (P / K) =
              sqrt (P / K) - (1 - highSnrTrialScale H hH P) * sqrt (P / K) * z y i +
                highSnrTrialScale H hH P * (sqrt (P / K))⁻¹ * log (P / K) := by
            field_simp [ht0_pos.ne', hK.ne']
            rw [sq_sqrt hTpos.le]
            field_simp [hK.ne']
            ring
          rw [h2]
          have h3 : highSnrTrialScale H hH P * (sqrt (P / K) * z y i + (sqrt (P / K))⁻¹ * log (P / K)) =
              sqrt (P / K) * z y i - (1 - highSnrTrialScale H hH P) * sqrt (P / K) * z y i +
                highSnrTrialScale H hH P * (sqrt (P / K))⁻¹ * log (P / K) := by ring
          rw [h3]
          linarith
        exact div_le_div_of_nonneg_right
          (antitoneOn_gaussianConditionalEntropy hnn (hnn.trans hle) hle) hg_pos.le
  · have hzi : 1 ≤ z y i := (highSnrUnitMargin_spec H hH y).1 i
    have h1 : Tendsto (fun P => highSnrTrialScale H hH P * sqrt (P / K) * z y i) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (by linarith)
        (Filter.Tendsto.pos_mul_atTop zero_lt_one hα_lim ht0_atTop)
    let C₀ : ℝ := |if 0 < μ y i then -log (c * μ y i) else 0|
    have h2 : ∀ᶠ P in atTop,
        highSnrTrialScale H hH P * (sqrt (P / K))⁻¹ * highSnrTrialShift H hH (P / K) y i ≥ -C₀ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hT_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
        (tendsto_order.1 hα_lim).2 2 (by norm_num), ht0_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with
        P _ hT hα2 ht2
      have hα0 : 0 ≤ highSnrTrialScale H hH P := sqrt_nonneg _
      unfold highSnrTrialShift
      split_ifs with hpos
      · have hfac : highSnrTrialScale H hH P * (sqrt (P / K))⁻¹ ≤ 1 := by
          have : (sqrt (P / K))⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht2
          nlinarith
        have hlow : -C₀ ≤ -log (c * μ y i) := by
          have hC : C₀ = |-log (c * μ y i)| := by simp [C₀, hpos, μ]
          rw [hC]; exact neg_abs_le _
        have hC0 : 0 ≤ C₀ := abs_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hlow
          (by positivity : 0 ≤ highSnrTrialScale H hH P * (sqrt (P / K))⁻¹)
        nlinarith
      · have hlog : 0 ≤ log (P / K) := log_nonneg hT
        have hnn : 0 ≤ highSnrTrialScale H hH P * (sqrt (P / K))⁻¹ * log (P / K) := by positivity
        have hC0 : 0 ≤ C₀ := abs_nonneg _
        linarith
    refine tendsto_atTop_mono' atTop ?_ (h1.atTop_add (tendsto_const_nhds (x := -C₀)))
    filter_upwards [h2] with P hP2
    unfold highSnrTrialMargin highSnrTrialUnscaled
    change highSnrTrialScale H hH P * sqrt (P / K) * z y i + -C₀ ≤
      highSnrTrialScale H hH P * (sqrt (P / K) * z y i +
        (sqrt (P / K))⁻¹ * highSnrTrialShift H hH (P / K) y i)
    linarith

/-- Theorem 4 (Step 2, Achievability): For every `ε > 0`, eventually as `P → ∞`,
`Δ(P) / g(√(P/K)) ≤ c * K + ε`. -/
theorem gaussianMimo_highSnr_achievability (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop,
      ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) /
        gaussianConditionalEntropy (sqrt (P / highSnrK H hH)) ≤
      highSnrC H hH * highSnrK H hH + ε := by
  classical
  let K := highSnrK H hH
  let c := highSnrC H hH
  let μ := highSnrMultiplier H hH
  have hK : 0 < K := highSnrK_pos H hr hH
  have hc : 0 < c := highSnrC_pos H hH
  have hN_pos : 0 < uniformSignMass r := uniformSignMass_pos' r
  have hN_sum : ∑ _ : Fin r → Bool, uniformSignMass r = 1 := uniformSignMass_sum_eq r
  have hT_atTop : Tendsto (fun P : ℝ => P / K) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hK).mpr tendsto_id
  have ht0_atTop : Tendsto (fun P : ℝ => sqrt (P / K)) atTop atTop := tendsto_sqrt_atTop.comp hT_atTop
  obtain ⟨hP_le_raw, _, _⟩ := highSnr_trial_alpha_tendsto H hr hH
  have hcoord (y : Fin r → Bool) (i : Fin r) := highSnr_trial_coord_tendsto H hr hH y i
  have hcond_lim : Tendsto (fun P =>
      (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
        gaussianConditionalEntropy (highSnrTrialMargin H hH P y i)) /
        gaussianConditionalEntropy (sqrt (P / K)))
      atTop (𝓝 (c * K)) := by
    have hsum : Tendsto (fun P =>
        uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
          gaussianConditionalEntropy (highSnrTrialMargin H hH P y i) /
            gaussianConditionalEntropy (sqrt (P / K)))
        atTop (𝓝 (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r, c * μ y i)) :=
      (tendsto_sum_finset _ _ _ fun y _ =>
        tendsto_sum_finset _ _ _ fun i _ => (hcoord y i).1).const_mul _
    have htarget : uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r, c * μ y i = c * K := by
      dsimp only [μ]
      simp_rw [← Finset.mul_sum, ← highSnrOrthantPower_eq_sum_multipliers H hH]
      unfold K highSnrK; ring
    rw [htarget] at hsum
    refine hsum.congr fun P => ?_
    rw [mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => (Finset.sum_div _ _ _).symm
  have hg0_lim : Tendsto (fun P => gaussianConditionalEntropy (sqrt (P / K))) atTop (𝓝 0) := by
    have hq : Tendsto (fun t : ℝ => normalCdf (-t)) atTop (𝓝 0) := by
      have h1 : Tendsto gaussianPlus atTop (𝓝 1) := tendsto_cdf_atTop (gaussianReal 0 1)
      simp_rw [← gaussianPlus_eq_normalCdf, gaussianPlus_neg]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have hb : Tendsto (fun t : ℝ => binEntropy (normalCdf (-t))) atTop (𝓝 0) := by
      have h := (binEntropy_continuous.continuousAt (x := (0 : ℝ))).tendsto.comp hq
      rw [binEntropy_zero] at h
      exact h
    exact hb.comp ht0_atTop
  let M_ent : ℝ := 1 + ∑ y : Fin r → Bool, ∑ i : Fin r, (c * μ y i + 1)
  have hM_ent_pos : 0 < M_ent :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ => by
      have := highSnrMultiplier_nonneg H hH y i; positivity)
  have hcoord_ub : ∀ᶠ P in atTop, ∀ y i,
      gaussianConditionalEntropy (highSnrTrialMargin H hH P y i) /
        gaussianConditionalEntropy (sqrt (P / K)) ≤ c * μ y i + 1 := by
    rw [eventually_all]; intro y; rw [eventually_all]; intro i
    filter_upwards [(tendsto_order.1 (hcoord y i).1).2 (c * μ y i + 1) (by linarith)] with P hP
    exact hP.le
  have htail_le : ∀ᶠ P in atTop, ∀ y i,
      normalCdf (-(highSnrTrialMargin H hH P y i)) ≤
        gaussianConditionalEntropy (highSnrTrialMargin H hH P y i) := by
    rw [eventually_all]; intro y; rw [eventually_all]; intro i
    exact (hcoord y i).2.eventually normalCdf_neg_le_gaussianConditionalEntropy_eventually
  have htTrial_pos : ∀ᶠ P in atTop, ∀ y i, 0 ≤ highSnrTrialMargin H hH P y i := by
    rw [eventually_all]; intro y; rw [eventually_all]; intro i
    exact (hcoord y i).2.eventually (eventually_ge_atTop 0)
  have hcond_ev := (tendsto_order.1 hcond_lim).2 (c * K + ε / 2) (by linarith)
  let C_def : ℝ := (2 : ℝ) ^ r * ((2 : ℝ) ^ r) * (2 * M_ent) ^ 2
  have hdef_small : ∀ᶠ P in atTop, C_def * gaussianConditionalEntropy (sqrt (P / K)) ≤ ε / 2 := by
    have hlim : Tendsto (fun P => C_def * gaussianConditionalEntropy (sqrt (P / K))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hg0_lim.const_mul C_def
    filter_upwards [(tendsto_order.1 hlim).2 (ε / 2) (half_pos hε)] with P hP
    exact hP.le
  filter_upwards [eventually_gt_atTop (0 : ℝ), hcoord_ub, htail_le, htTrial_pos, hcond_ev, hdef_small] with
    P hP hcub htle htpos hcev hdefev
  have hg0_pos := gaussianConditionalEntropy_pos (sqrt (P / K))
  let xTrial : (Fin r → Bool) → (Fin n → ℝ) := fun y =>
    receiveInverseGram H *ᵥ signedReceiveMargins y (highSnrTrialMargin H hH P y)
  let ν := atomicInput xTrial (fun _ => uniformSignMass r) (fun _ => hN_pos.le) hN_sum
  have hP_raw_pos : 0 < highSnrTrialRawPower H hH P := hP.trans_le (hP_le_raw P hP)
  have hν_feas : ν ∈ powerFeasible n P := by
    refine (powerFeasible_iff hP.le ν).mpr ⟨atomicInput_integrable _ _ _ _ _, ?_⟩
    dsimp only [ν]
    rw [atomicInput_integral]
    have hp (y : Fin r → Bool) :
        uniformSignMass r * inputPower (xTrial y) =
          highSnrTrialScale H hH P ^ 2 *
            (uniformSignMass r * receiveMarginPower H y (highSnrTrialUnscaled H hH P y)) := by
      change uniformSignMass r * receiveMarginPower H y (highSnrTrialScale H hH P • highSnrTrialUnscaled H hH P y) = _
      rw [receiveMarginPower_smul]; ring
    simp_rw [hp, ← Finset.mul_sum]
    have hsq : highSnrTrialScale H hH P ^ 2 = P / highSnrTrialRawPower H hH P :=
      sq_sqrt (div_nonneg hP.le hP_raw_pos.le)
    rw [hsq]
    change (P / highSnrTrialRawPower H hH P) * highSnrTrialRawPower H hH P ≤ P
    rw [div_mul_cancel₀ P hP_raw_pos.ne']
  have hcond_ν : (∫ x, conditionalSignEntropy (H : Fin r → Fin n → ℝ) x ∂ν.toMeasure) =
      uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
        gaussianConditionalEntropy (highSnrTrialMargin H hH P y i) := by
    dsimp only [ν]
    rw [atomicInput_integral, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [conditionalSignEntropy_eq_sum (H : Fin r → Fin n → ℝ) (xTrial y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow : rowReadout (H i) (xTrial y) = outputSign (y i) * highSnrTrialMargin H hH P y i := by
      change (H *ᵥ xTrial y) i = signedReceiveMargins y (highSnrTrialMargin H hH P y) i
      rw [receiveInverseGram_rightInverse H hH]
    rw [hrow, ← gaussianConditionalEntropy_abs]
    have habs : |outputSign (y i) * highSnrTrialMargin H hH P y i| = highSnrTrialMargin H hH P y i := by
      rw [abs_mul, abs_of_nonneg (htpos y i)]
      cases y i <;> simp [outputSign]
    rw [habs]
  have h1subW (y : Fin r → Bool) :
      1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) y ≤
        M_ent * gaussianConditionalEntropy (sqrt (P / K)) := by
    have hmass : gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) y =
        ∏ i : Fin r, (1 - normalCdf (-(highSnrTrialMargin H hH P y i))) := by
      unfold gaussianMimoMass
      refine Finset.prod_congr rfl fun i _ => ?_
      have hrow : rowReadout (H i) (xTrial y) = outputSign (y i) * highSnrTrialMargin H hH P y i := by
        change (H *ᵥ xTrial y) i = signedReceiveMargins y (highSnrTrialMargin H hH P y) i
        rw [receiveInverseGram_rightInverse H hH]
      rw [hrow]
      have hcomp : normalCdf (highSnrTrialMargin H hH P y i) =
          1 - normalCdf (-(highSnrTrialMargin H hH P y i)) := by
        have := gaussianPlus_neg (highSnrTrialMargin H hH P y i)
        simp only [gaussianPlus_eq_normalCdf] at this; linarith
      cases y i <;> simp [outputSign, gaussianPlus_eq_normalCdf, hcomp]
    rw [hmass]
    have hprod := prod_one_sub_ge_one_sub_sum Finset.univ
      (fun i => normalCdf (-(highSnrTrialMargin H hH P y i)))
      (fun i _ => (normalCdf_pos _).le)
      (fun i _ => by
        have := gaussianPlus_neg (highSnrTrialMargin H hH P y i)
        simp only [gaussianPlus_eq_normalCdf] at this
        linarith [normalCdf_pos (highSnrTrialMargin H hH P y i)])
    have hsum_le : ∑ i : Fin r, normalCdf (-(highSnrTrialMargin H hH P y i)) ≤
        M_ent * gaussianConditionalEntropy (sqrt (P / K)) := by
      calc
        ∑ i : Fin r, normalCdf (-(highSnrTrialMargin H hH P y i))
          ≤ ∑ i : Fin r, gaussianConditionalEntropy (highSnrTrialMargin H hH P y i) :=
            Finset.sum_le_sum fun i _ => htle y i
        _ ≤ ∑ i : Fin r, (c * μ y i + 1) * gaussianConditionalEntropy (sqrt (P / K)) :=
            Finset.sum_le_sum fun i _ => (div_le_iff₀ hg0_pos).mp (hcub y i)
        _ = (∑ i : Fin r, (c * μ y i + 1)) * gaussianConditionalEntropy (sqrt (P / K)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ M_ent * gaussianConditionalEntropy (sqrt (P / K)) := by
            refine mul_le_mul_of_nonneg_right ?_ hg0_pos.le
            have h1 : (∑ i : Fin r, (c * μ y i + 1)) ≤
                ∑ y' : Fin r → Bool, ∑ i : Fin r, (c * μ y' i + 1) :=
              Finset.single_le_sum (f := fun y' => ∑ i : Fin r, (c * μ y' i + 1))
                (fun y' _ => Finset.sum_nonneg fun i _ => by
                  have := highSnrMultiplier_nonneg H hH y' i; positivity) (Finset.mem_univ y)
            dsimp [M_ent]; linarith
    linarith
  have hout_diff (z' : Fin r → Bool) :
      |gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) ν z' - ((2 : ℝ) ^ r)⁻¹| ≤
        2 * M_ent * gaussianConditionalEntropy (sqrt (P / K)) := by
    have hout_eq : gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) ν z' =
        uniformSignMass r * ∑ y : Fin r → Bool, gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) z' := by
      unfold gaussianMimoOutputMass ν
      rw [atomicInput_integral, Finset.mul_sum]
    have hdiff : gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) ν z' - ((2 : ℝ) ^ r)⁻¹ =
        uniformSignMass r * (gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial z') z' - 1) +
        uniformSignMass r * ∑ y ∈ Finset.univ.erase z',
          gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) z' := by
      rw [hout_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z')]
      unfold uniformSignMass; ring
    rw [hdiff]
    have hdiag : |gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial z') z' - 1| ≤
        M_ent * gaussianConditionalEntropy (sqrt (P / K)) := by
      have hle1 : gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial z') z' ≤ 1 := by
        rw [← gaussianMimoMass_sum (H : Fin r → Fin n → ℝ) (xTrial z')]
        exact Finset.single_le_sum
          (fun u _ => (gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (xTrial z') u).le)
          (Finset.mem_univ z')
      rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
      linarith [h1subW z']
    have hoff (y : Fin r → Bool) (hy : y ≠ z') :
        gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) z' ≤
          M_ent * gaussianConditionalEntropy (sqrt (P / K)) := by
      have hsum1 := gaussianMimoMass_sum (H : Fin r → Fin n → ℝ) (xTrial y)
      have hpair : gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) z' +
          gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) y ≤ 1 := by
        rw [← hsum1]
        have h := Finset.sum_le_sum_of_subset_of_nonneg
          (show ({z', y} : Finset (Fin r → Bool)) ⊆ Finset.univ from Finset.subset_univ _)
          (fun u _ _ => (gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (xTrial y) u).le)
        rwa [Finset.sum_pair hy.symm] at h
      linarith [h1subW y]
    have hN_le1 : uniformSignMass r ≤ 1 := by
      unfold uniformSignMass
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hsum_off : |uniformSignMass r * ∑ y ∈ Finset.univ.erase z',
        gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) z'| ≤
        M_ent * gaussianConditionalEntropy (sqrt (P / K)) := by
      have hnn : 0 ≤ ∑ y ∈ Finset.univ.erase z',
          gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) z' :=
        Finset.sum_nonneg fun y _ => (gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (xTrial y) z').le
      rw [abs_of_nonneg (mul_nonneg hN_pos.le hnn)]
      calc
        uniformSignMass r * ∑ y ∈ Finset.univ.erase z',
            gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) z'
          ≤ uniformSignMass r * ∑ _y ∈ Finset.univ.erase z',
              M_ent * gaussianConditionalEntropy (sqrt (P / K)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy =>
              hoff y (Finset.ne_of_mem_erase hy)) hN_pos.le
        _ ≤ uniformSignMass r * ∑ _y : Fin r → Bool,
              M_ent * gaussianConditionalEntropy (sqrt (P / K)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset z' _) (fun _ _ _ => by positivity)) hN_pos.le
        _ = M_ent * gaussianConditionalEntropy (sqrt (P / K)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
            have hcard : uniformSignMass r * (Finset.univ : Finset (Fin r → Bool)).card = 1 := by
              simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hN_sum
            rw [hcard, one_mul]
    calc
      _ ≤ |uniformSignMass r * (gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial z') z' - 1)| +
          |uniformSignMass r * ∑ y ∈ Finset.univ.erase z',
            gaussianMimoMass (H : Fin r → Fin n → ℝ) (xTrial y) z'| := abs_add_le _ _
      _ ≤ 1 * (M_ent * gaussianConditionalEntropy (sqrt (P / K))) +
            M_ent * gaussianConditionalEntropy (sqrt (P / K)) := by
        refine add_le_add ?_ hsum_off
        rw [abs_mul, abs_of_pos hN_pos]
        exact mul_le_mul hN_le1 hdiag (abs_nonneg _) zero_le_one
      _ = 2 * M_ent * gaussianConditionalEntropy (sqrt (P / K)) := by ring
  have hdef_ν : gaussianSignOutputDeficit (H : Fin r → Fin n → ℝ) ν ≤
      C_def * gaussianConditionalEntropy (sqrt (P / K)) ^ 2 := by
    calc
      gaussianSignOutputDeficit (H : Fin r → Fin n → ℝ) ν
        ≤ ∑ z' : Fin r → Bool,
            (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) ν z' - ((2 : ℝ) ^ r)⁻¹) ^ 2 * (2 : ℝ) ^ r :=
          gaussianSignOutputDeficit_le_pearson (H : Fin r → Fin n → ℝ) ν
      _ ≤ ∑ _z' : Fin r → Bool,
            (2 * M_ent * gaussianConditionalEntropy (sqrt (P / K))) ^ 2 * (2 : ℝ) ^ r := by
          refine Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hout_diff z')
          simpa [sq_abs] using hsq
      _ = C_def * gaussianConditionalEntropy (sqrt (P / K)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          dsimp [C_def]; ring
  have hcap := gaussianMimoInformation_le_capacity (H : Fin r → Fin n → ℝ) hP.le hν_feas
  have hinfo : (r : ℝ) * log 2 - gaussianMimoInformation (H : Fin r → Fin n → ℝ) ν =
      gaussianSignOutputDeficit (H : Fin r → Fin n → ℝ) ν +
        ∫ x, conditionalSignEntropy (H : Fin r → Fin n → ℝ) x ∂ν.toMeasure := by
    unfold gaussianMimoInformation gaussianSignOutputDeficit; ring
  have hgap_le : (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P ≤
      C_def * gaussianConditionalEntropy (sqrt (P / K)) ^ 2 +
        uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
          gaussianConditionalEntropy (highSnrTrialMargin H hH P y i) := by
    linarith [hcap, hinfo, hcond_ν, hdef_ν]
  have hdiv : ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) /
      gaussianConditionalEntropy (sqrt (P / K)) ≤
      C_def * gaussianConditionalEntropy (sqrt (P / K)) +
        (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
          gaussianConditionalEntropy (highSnrTrialMargin H hH P y i)) /
          gaussianConditionalEntropy (sqrt (P / K)) := by
    have h1 := div_le_div_of_nonneg_right hgap_le hg0_pos.le
    rw [add_div] at h1
    have h2 : C_def * gaussianConditionalEntropy (sqrt (P / K)) ^ 2 /
        gaussianConditionalEntropy (sqrt (P / K)) =
        C_def * gaussianConditionalEntropy (sqrt (P / K)) := by field_simp [hg0_pos.ne']
    rwa [h2] at h1
  linarith [hdiv, hcev, hdefev]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``highSnrUnitMargin_spec, ``highSnrMultiplier_nonneg, ``highSnrMultiplier_slack,
      ``highSnrOrthantPower_eq_sum_multipliers, ``highSnrK_pos, ``highSnrC_pos,
      ``receiveMarginPower_add, ``receiveMarginPower_smul, ``receiveMarginMultiplier_smul,
      ``gaussianConditionalEntropy_pos,
      ``gaussianConditionalEntropy_shift_tendsto_of_tendsto,
      ``gaussianConditionalEntropy_shift_tendsto_zero_of_atTop,
      ``normalCdf_neg_le_gaussianConditionalEntropy_eventually,
      ``gaussianMimo_highSnr_achievability] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
