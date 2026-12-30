import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Limits

/-! # The upper bound of Theorem 2: splicing a Poisson measure into the reference -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### A two-ended dominated convergence theorem for sums over `{0,…,n}` -/

lemma sum_split_reflect (n : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range (n + 1), f s =
      ∑ s ∈ Finset.range (n + 1), (if 2 * s ≤ n then f s else 0) +
        ∑ s ∈ Finset.range (n + 1), (if 2 * s < n then f (n - s) else 0) := by
  have h1 : ∑ s ∈ Finset.range (n + 1), (if 2 * s < n then f (n - s) else 0) =
      ∑ s ∈ Finset.range (n + 1), (if 2 * s ≤ n then 0 else f s) := by
    rw [← Finset.sum_range_reflect (fun s => if 2 * s ≤ n then 0 else f s)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := mem_range_succ'.1 hs
    rw [show n + 1 - 1 - s = n - s by omega]
    by_cases h : 2 * s < n
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp

lemma two_ended {f : ℕ → ℕ → ℝ} {a a' b : ℕ → ℝ} (hb : Summable b) (hb0 : ∀ s, 0 ≤ b s)
    (hf : ∀ᶠ n : ℕ in atTop, ∀ s, 2 * s ≤ n → |f n s| ≤ b s ∧ |f n (n - s)| ≤ b s)
    (h1 : ∀ s, Tendsto (fun n => f n s) atTop (𝓝 (a s)))
    (h2 : ∀ s, Tendsto (fun n => f n (n - s)) atTop (𝓝 (a' s))) :
    Tendsto (fun n => ∑ s ∈ Finset.range (n + 1), f n s) atTop (𝓝 (∑' s, a s + ∑' s, a' s)) := by
  have key : ∀ (g : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop) [∀ n s, Decidable (P n s)] (c : ℕ → ℝ),
      (∀ n s, P n s → 2 * s ≤ n) → (∀ s, ∀ᶠ n in atTop, P n s) →
      (∀ᶠ n : ℕ in atTop, ∀ s, 2 * s ≤ n → |g n s| ≤ b s) →
      (∀ s, Tendsto (fun n => g n s) atTop (𝓝 (c s))) →
      Tendsto (fun n => ∑ s ∈ Finset.range (n + 1), (if P n s then g n s else 0)) atTop
        (𝓝 (∑' s, c s)) := by
    intro g P _ c hP hPe hg hc
    have e : ∀ n, ∑ s ∈ Finset.range (n + 1), (if P n s then g n s else 0) =
        ∑' s, (if P n s then g n s else 0) := fun n =>
      (tsum_eq_sum fun s hs => by
        rw [if_neg]; intro h
        have := hP n s h
        exact hs (Finset.mem_range.2 (by omega))).symm
    simp_rw [e]
    refine tendsto_tsum_of_dominated_convergence hb (fun s => ?_) ?_
    · refine (hc s).congr' ?_
      filter_upwards [hPe s] with n hn
      rw [if_pos hn]
    · filter_upwards [hg] with n hn s
      split_ifs with h
      · exact hn s (hP n s h)
      · rw [norm_zero]; exact hb0 s
  have k1 := key f (fun n s => 2 * s ≤ n) a (fun n s h => h) (fun s => eventually_ge_atTop _)
    (hf.mono fun n h s hs => (h s hs).1) h1
  have k2 := key (fun n s => f n (n - s)) (fun n s => 2 * s < n) a' (fun n s h => h.le)
    (fun s => eventually_gt_atTop _) (hf.mono fun n h s hs => (h s hs).2) h2
  exact (k1.add k2).congr fun n => (sum_split_reflect n (f n)).symm

/-! ### The inserted piece -/

/-- `χ_R σ`. -/
noncomputable def cutm (σ : Measure ℝ) (R : ℝ) : Measure ℝ :=
  σ.withDensity fun x => ENNReal.ofReal (chi R x)

lemma cutm_ae {σ : Measure ℝ} (hσ : MemM σ) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂(cutm σ R), x ∈ Icc (0 : ℝ) (4 * R ^ 2) := by
  unfold cutm
  have hm : Measurable fun x => ENNReal.ofReal (chi R x) :=
    (continuous_chi R).measurable.ennreal_ofReal
  rw [ae_withDensity_iff hm]
  filter_upwards [hσ.ae_nonneg] with x hx h
  refine ⟨hx, ?_⟩
  by_contra hcon
  apply h
  rw [chi_eq_zero hR, ENNReal.ofReal_zero]
  apply Real.le_sqrt_of_sq_le
  linarith [not_le.1 hcon]

lemma cutm_finite {σ : Measure ℝ} (hσ : MemM σ) {R : ℝ} (hR : 0 < R) :
    IsFiniteMeasure (cutm σ R) := by
  have h1 := hσ.finite
  refine ⟨?_⟩
  have h2 : cutm σ R univ = cutm σ R (Icc (0 : ℝ) (4 * R ^ 2)) := by
    have h := Measure.restrict_apply_univ (μ := cutm σ R) (Icc (0 : ℝ) (4 * R ^ 2))
    rwa [Measure.restrict_eq_self_of_ae_mem (cutm_ae hσ hR)] at h
  rw [h2]
  have h3 : cutm σ R (Icc (0 : ℝ) (4 * R ^ 2)) ≤ σ (Icc (0 : ℝ) (4 * R ^ 2)) := by
    unfold cutm
    rw [withDensity_apply _ measurableSet_Icc]
    calc _ ≤ ∫⁻ x in Icc (0 : ℝ) (4 * R ^ 2), 1 ∂σ := lintegral_mono fun x => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (chi_le_one R x)
      _ = _ := by simp
  exact h3.trans_lt isCompact_Icc.measure_lt_top

/-- The spliced input: the reference `ν` with its two ends replaced by `χ_R σ`. -/
noncomputable def spl (n : ℕ) (ν σ : Measure ℝ) (R : ℝ) : Measure ℝ :=
  ν.withDensity (fun p => ENNReal.ofReal ((1 - chi R (n * p)) * (1 - chi R (n * (1 - p))))) +
    ((cutm σ R).map (fun x : ℝ => x / (n : ℝ)) + (cutm σ R).map (fun x : ℝ => 1 - x / (n : ℝ)))

lemma chi_mul_chi {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 8 * R ^ 2 ≤ n) (p : ℝ) :
    chi R (n * p) * chi R (n * (1 - p)) = 0 := by
  rcases le_total (4 * R ^ 2) (n * p) with h | h
  · rw [chi_eq_zero hR (Real.le_sqrt_of_sq_le (by linarith)), zero_mul]
  · rw [chi_eq_zero hR (x := n * (1 - p)) (Real.le_sqrt_of_sq_le (by linarith)), mul_zero]

lemma isInput_spl {n : ℕ} (hn : 1 ≤ n) {ν σ : Measure ℝ} (hν : IsInput ν) (hσ : MemM σ) {R : ℝ}
    (hR : 0 < R) (hnR : 8 * R ^ 2 ≤ n) : IsInput (spl n ν σ R) := by
  have hf := hν.finite
  have hc := cutm_finite hσ hR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 : Measurable fun x : ℝ => x / n := by fun_prop
  have m2 : Measurable fun x : ℝ => 1 - x / n := by fun_prop
  have hx : ∀ᵐ x : ℝ ∂(cutm σ R), x / (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [cutm_ae hσ hR] with x hx
    refine ⟨div_nonneg hx.1 hn0.le, (div_le_one hn0).2 (hx.2.trans ?_)⟩
    nlinarith [sq_nonneg R]
  constructor
  · have h1 : IsFiniteMeasure (ν.withDensity
        (fun p => ENNReal.ofReal ((1 - chi R (n * p)) * (1 - chi R (n * (1 - p)))))) := by
      refine isFiniteMeasure_withDensity_ofReal ?_
      refine (Integrable.mono' (integrable_const (1 : ℝ)) (Continuous.aestronglyMeasurable ?_)
        (Eventually.of_forall fun p => ?_)).2
      · have := continuous_chi R; fun_prop
      · have a := one_sub_chi_nonneg R (n * p)
        have b := one_sub_chi_nonneg R (n * (1 - p))
        rw [Real.norm_of_nonneg (mul_nonneg a b)]
        exact mul_le_one₀ (one_sub_chi_le_one _ _) b (one_sub_chi_le_one _ _)
    have h2 := Measure.isFiniteMeasure_map (cutm σ R) (fun x : ℝ => x / (n : ℝ))
    have h3 := Measure.isFiniteMeasure_map (cutm σ R) (fun x : ℝ => 1 - x / (n : ℝ))
    unfold spl; infer_instance
  · unfold spl
    rw [Measure.add_apply, Measure.add_apply, Measure.map_apply m1 measurableSet_Icc.compl,
      Measure.map_apply m2 measurableSet_Icc.compl]
    have a1 := withDensity_absolutelyContinuous ν
      (fun p => ENNReal.ofReal ((1 - chi R (n * p)) * (1 - chi R (n * (1 - p))))) hν.supp
    have a2 : cutm σ R ((fun x : ℝ => x / n) ⁻¹' (Icc 0 1)ᶜ) = 0 := by
      rw [ae_iff] at hx; exact hx
    have a3 : cutm σ R ((fun x : ℝ => 1 - x / n) ⁻¹' (Icc 0 1)ᶜ) = 0 := by
      have : ∀ᵐ x : ℝ ∂(cutm σ R), 1 - x / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        hx.mono fun x h => ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [ae_iff] at this; exact this
    rw [a1, a2, a3]; simp

/-- Integral of `χ_R(x) f(x/n)` against `σ` minus that against `τ`. -/
noncomputable def Dl (n : ℕ) (σ τ : Measure ℝ) (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x, chi R x * f (x / n) ∂σ - ∫ x, chi R x * f (x / n) ∂τ

/-- Integrals against the spliced input. -/
lemma integral_spl {n : ℕ} (hn : 1 ≤ n) {ν σ : Measure ℝ} (hν : IsInput ν) (hσ : MemM σ) {R : ℝ}
    (hR : 0 < R) (hnR : 8 * R ^ 2 ≤ n) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∫ p, f p ∂(spl n ν σ R) = ∫ p, f p ∂ν + Dl n σ (imL n ν) R f +
      Dl n σ (imR n ν) R (fun p => f (1 - p)) := by
  have hsi := (isInput_spl hn hν hσ hR hnR).integrable hf
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc := continuous_chi R
  have hcn : ∀ x, 0 ≤ chi R x := chi_nonneg R
  unfold spl at hsi ⊢
  rw [integrable_add_measure, integrable_add_measure] at hsi
  obtain ⟨i1, i2, i3⟩ := hsi
  rw [integral_add_measure i1 (integrable_add_measure.2 ⟨i2, i3⟩), integral_add_measure i2 i3]
  have hemb : MeasurableEmbedding fun x : ℝ => x / (n : ℝ) := by
    have h := (Homeomorph.mulRight₀ ((n : ℝ)⁻¹) (inv_ne_zero hn0)).measurableEmbedding
    rw [Homeomorph.coe_mulRight₀] at h
    simpa only [div_eq_mul_inv] using h
  have hemb2 : MeasurableEmbedding fun x : ℝ => 1 - x / (n : ℝ) :=
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding.comp hemb
  have e2 : ∫ p, f p ∂((cutm σ R).map fun x : ℝ => x / (n : ℝ)) = ∫ x, chi R x * f (x / n) ∂σ := by
    have h := hemb.integral_map (μ := cutm σ R) f
    refine h.trans ?_
    exact integral_withDensity_ofReal hc hcn fun x => f (x / n)
  have e3 : ∫ p, f p ∂((cutm σ R).map fun x : ℝ => 1 - x / (n : ℝ)) =
      ∫ x, chi R x * f (1 - x / n) ∂σ := by
    have h := hemb2.integral_map (μ := cutm σ R) f
    refine h.trans ?_
    exact integral_withDensity_ofReal hc hcn fun x => f (1 - x / n)
  have hfi := hν.integrable hf
  have w1 : Integrable (fun p => chi R (n * p) * f p) ν :=
    integrable_mul_weight (w := fun p => chi R (n * p)) (hc.comp (by fun_prop))
      (fun p => hcn _) (fun p => chi_le_one R _) hfi
  have w2 : Integrable (fun p => chi R (n * (1 - p)) * f p) ν :=
    integrable_mul_weight (w := fun p => chi R (n * (1 - p))) (hc.comp (by fun_prop))
      (fun p => hcn _) (fun p => chi_le_one R _) hfi
  have w3 : Integrable (fun p => f p - chi R (n * p) * f p) ν := hfi.sub w1
  have e1 : ∫ p, f p ∂(ν.withDensity
      (fun p => ENNReal.ofReal ((1 - chi R (n * p)) * (1 - chi R (n * (1 - p)))))) =
      ∫ p, f p ∂ν - ∫ p, chi R (n * p) * f p ∂ν - ∫ p, chi R (n * (1 - p)) * f p ∂ν := by
    rw [integral_withDensity_ofReal (w := fun p =>
        (1 - chi R (n * p)) * (1 - chi R (n * (1 - p)))) (by fun_prop)
        (fun p => mul_nonneg (one_sub_chi_nonneg _ _) (one_sub_chi_nonneg _ _)),
      ← integral_sub hfi w1, ← integral_sub w3 w2]
    congr 1; ext p
    have := chi_mul_chi hR hnR p
    linear_combination (f p) * this
  have e4 : ∫ x, chi R x * f (x / n) ∂(imL n ν) = ∫ p, chi R (n * p) * f p ∂ν := by
    rw [integral_imL hn]; congr 1; ext p; rw [mul_div_cancel_left₀ _ hn0]
  have e5 : ∫ x, chi R x * f (1 - x / n) ∂(imR n ν) = ∫ p, chi R (n * (1 - p)) * f p ∂ν := by
    rw [imR_eq, integral_imL hn, integral_refl]
    congr 1; ext p; rw [mul_div_cancel_left₀ _ hn0, sub_sub_cancel]
  unfold Dl
  rw [e1, e2, e3, e4, e5]; ring

/-! ### Bounds and limits of the corrections -/

/-- Bound on the output corrections. -/
lemma Dl_bound {D : ℝ≥0∞} (hD : D ≠ ⊤) {τ : Measure ℝ} (hτ : WB D τ) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hn : 1 ≤ n) (hnR : 8 * R ^ 2 ≤ n) (s : ℕ) :
    |∫ x, chi R x * binW n (x / n) s ∂τ| ≤
      (4 * R ^ 2) ^ s / (s ! : ℝ) * (Real.exp (4 * R ^ 2 / 32) * D.toReal) := by
  rw [← mul_assoc]
  refine hτ.abs_integral_le hD (by positivity) ?_
  filter_upwards [hτ.ae_nonneg] with x hx
  rcases le_or_gt x (4 * R ^ 2) with h | h
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hxn : x ≤ n := by nlinarith [sq_nonneg R]
    have hb := binW_le_pow hn s hx hxn
    have hb0 : 0 ≤ binW n (x / n) s :=
      binW_nonneg (div_nonneg hx hn0.le) ((div_le_one hn0).2 hxn) s
    rw [abs_mul, abs_of_nonneg (chi_nonneg R x), abs_of_nonneg hb0, mul_assoc, ← Real.exp_add]
    calc chi R x * binW n (x / n) s ≤ 1 * (x ^ s / (s ! : ℝ)) := by
          gcongr; exact chi_le_one R x
      _ ≤ (4 * R ^ 2) ^ s / (s ! : ℝ) * 1 := by rw [one_mul, mul_one]; gcongr
      _ ≤ _ := by
          gcongr; apply Real.one_le_exp; linarith
  · rw [chi_eq_zero hR (Real.le_sqrt_of_sq_le (by linarith)), zero_mul, abs_zero]; positivity

lemma UC_chi {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : UC f g) (R : ℝ) :
    UC (fun n x => chi R x * f n x) (fun x => chi R x * g x) := by
  intro ε hε
  filter_upwards [h ε hε] with n hn x h0 h1
  rw [← mul_sub, abs_mul, abs_of_nonneg (chi_nonneg R x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (chi_le_one R x)).trans (hn x h0 h1)

lemma abs_chi_mul_le {g : ℝ → ℝ} {A : ℝ}
    (hb : ∀ x : ℝ, 0 ≤ x → |g x| ≤ A * Real.exp (-(x / 2))) (R : ℝ) :
    ∀ x : ℝ, 0 ≤ x → |chi R x * g x| ≤ A * Real.exp (-(x / 2)) := fun x hx => by
  rw [abs_mul, abs_of_nonneg (chi_nonneg R x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (chi_le_one R x)).trans (hb x hx)

/-- Limits of `∫ χ_R(x) f_n(x) dσ` for a fixed `σ ∈ 𝓜`. -/
lemma tendsto_fixed {σ : Measure ℝ} (hσ : MemM σ) {R : ℝ} (hR : 0 < R) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {A : ℝ} (hA : 0 ≤ A) (hg : ContinuousOn g (Ici 0))
    (hb : ∀ x : ℝ, 0 ≤ x → |g x| ≤ A * Real.exp (-(x / 2))) (h : UC f g)
    (hf : ∀ n : ℕ, 1 ≤ n → ContinuousOn (f n) (Icc 0 (n : ℝ))) :
    Tendsto (fun n => ∫ x, chi R x * f n x ∂σ) atTop (𝓝 (∫ x, chi R x * g x ∂σ)) := by
  obtain ⟨D, hD, hw⟩ := hσ.exists_WB
  have hwc : WB D (cutm σ R) := by
    refine ⟨withDensity_absolutelyContinuous _ _ hw.1, le_trans ?_ hw.2⟩
    unfold cutm
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (continuous_chi R).measurable.ennreal_ofReal.aemeasurable (by fun_prop)]
    refine lintegral_mono fun x => ?_
    have h1 : ENNReal.ofReal (chi R x) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (chi_le_one R x)
    exact (mul_le_mul' h1 le_rfl).trans (one_mul _).le
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 * R ^ 2 ≤ n :=
    (eventually_ge_atTop ⌈4 * R ^ 2⌉₊).mono fun n hn => Nat.ceil_le.1 hn
  have h1 := vague_UC (l := atTop) (μ := fun _ => cutm σ R) (σ := cutm σ R) le_rfl hD hwc
    (Eventually.of_forall fun _ => hwc) ?_ (fun f _ _ => tendsto_const_nhds) hA hg hb h ?_
  · refine (h1.congr fun n => ?_).trans (le_of_eq ?_)
    · exact integral_withDensity_ofReal (continuous_chi R) (chi_nonneg R) _
    · congr 1; exact integral_withDensity_ofReal (continuous_chi R) (chi_nonneg R) _
  · filter_upwards [hlarge] with n hn
    have := cutm_ae hσ hR
    rw [ae_iff] at this
    refine measure_mono_null (fun x hx => ?_) this
    exact fun h => absurd (h.2.trans hn) (not_le.2 hx)
  · filter_upwards [hlarge, eventually_ge_atTop 1] with n hn hn1
    have : (cutm σ R).restrict (Icc 0 (n : ℝ)) = cutm σ R :=
      Measure.restrict_eq_self_of_ae_mem ((cutm_ae hσ hR).mono fun x hx => ⟨hx.1, hx.2.trans hn⟩)
    rw [← this]; exact (hf n hn1).aestronglyMeasurable measurableSet_Icc

/-- Output corrections converge to `∫ χ_R k_s dσ - ∫ χ_R k_s dρ`. -/
lemma tendsto_Dl_out {ν : ℕ → Measure ℝ} (h : Cheap ν) {ρ σ : Measure ℝ} (hρ : MemM ρ)
    (hσ : MemM σ) (hv : VagueTendsto (fun n => imL n (ν n)) atTop ρ) {R : ℝ} (hR : 0 < R) (s : ℕ) :
    Tendsto (fun n => Dl n σ (imL n (ν n)) R (fun p => binW n p s)) atTop
      (𝓝 (∫ x, chi R x * kk s x ∂σ - ∫ x, chi R x * kk s x ∂ρ)) := by
  have hb : ∀ x : ℝ, 0 ≤ x → |kk s x| ≤ 2 ^ s * Real.exp (-(x / 2)) := fun x hx => by
    rw [abs_of_nonneg (kk_nonneg s hx)]; exact kk_tail s hx
  refine (tendsto_fixed hσ hR (by positivity) (continuous_kk s).continuousOn hb (UC_binW s)
    fun n _ => (continuous_binW_scaled n s).continuousOn).sub ?_
  exact vague_UC le_rfl D0_ne_top (h.WB_limit le_rfl hρ hv) (h.WB le_rfl) (h.far le_rfl) hv
    (A := 2 ^ s) (by positivity) ((continuous_chi R).mul (continuous_kk s)).continuousOn
    (abs_chi_mul_le hb R) (UC_chi (UC_binW s) R)
    (Eventually.of_forall fun n =>
      ((continuous_chi R).mul (continuous_binW_scaled n s)).aestronglyMeasurable)

lemma rr_decay (x : ℝ) (hx : 0 ≤ x) : |rr x| ≤ 1 * Real.exp (-(x / 2)) := by
  rw [abs_of_nonneg (rr_nonneg hx)]; exact (rr_lt_exp hx).le.trans (exp_neg_le_half hx)

/-- Penalty corrections. -/
lemma tendsto_Dl_RL {ν : ℕ → Measure ℝ} (h : Cheap ν) {ρ σ : Measure ℝ} (hρ : MemM ρ)
    (hσ : MemM σ) (hv : VagueTendsto (fun n => imL n (ν n)) atTop ρ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => Dl n σ (imL n (ν n)) R (RL n)) atTop
      (𝓝 (∫ x, chi R x * rr x ∂σ - ∫ x, chi R x * rr x ∂ρ)) := by
  refine (tendsto_fixed hσ hR zero_le_one continuousOn_rr rr_decay UC_RL
    fun n hn => continuousOn_RL_scaled hn).sub ?_
  exact vague_UC le_rfl D0_ne_top (h.WB_limit le_rfl hρ hv) (h.WB le_rfl) (h.far le_rfl) hv
    (A := 1) zero_le_one ((continuous_chi R).continuousOn.mul continuousOn_rr)
    (abs_chi_mul_le rr_decay R) (UC_chi UC_RL R)
    ((eventually_ge_atTop 1).mono fun n hn => aesm_imL (h n hn).1
      ((continuous_chi R).continuousOn.mul (continuousOn_RL_scaled hn)))

/-- The far-end penalty of the inserted piece is negligible. -/
lemma tendsto_cross {σ : Measure ℝ} (hσ : MemM σ) {R : ℝ} (hR : 0 < R) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n : ℕ, 1 ≤ n → 8 * R ^ 2 ≤ n →
      ∫ x, chi R x * RL n (1 - x / n) ∂σ ≤ e n := by
  have hfin := cutm_finite hσ hR
  refine ⟨fun n => (1 / 2 : ℝ) ^ n * (cutm σ R).real univ, ?_, fun n hn hnR => ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const ((cutm σ R).real univ)
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : ∫ x, chi R x * RL n (1 - x / n) ∂σ = ∫ x, RL n (1 - x / n) ∂(cutm σ R) :=
      (integral_withDensity_ofReal (continuous_chi R) (chi_nonneg R) _).symm
    rw [e1]
    have h1 := norm_integral_le_of_norm_le_const (μ := cutm σ R) (C := (1 / 2 : ℝ) ^ n)
      (f := fun x => RL n (1 - x / n)) (by
        filter_upwards [cutm_ae hσ hR] with x hx
        have a0 : 0 ≤ x / n := div_nonneg hx.1 hn0.le
        have a1 : x / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith [hx.2]
        have b := RL_le n hn (p := 1 - x / n) (by linarith) (by linarith)
        rw [Real.norm_of_nonneg (RL_nonneg n (by linarith) (by linarith))]
        rw [sub_sub_cancel] at b
        exact b.trans (pow_le_pow_left₀ a0 a1 n))
    exact (le_abs_self _).trans h1

/-- A quadratic majorant of `X^t/t!`. -/
lemma pow_div_factorial_le {X : ℝ} (hX : 0 ≤ X) : ∃ G : ℝ, 0 < G ∧ ∀ t : ℕ,
    X ^ t / (t ! : ℝ) ≤ G / ((t : ℝ) + 1) ^ 2 := by
  obtain ⟨B, hB⟩ := (summable_sq_Ms X).tendsto_atTop_zero.bddAbove_range
  refine ⟨max B 1, by positivity, fun t => ?_⟩
  have h1 : ((t : ℝ) + 1) ^ 2 * Ms X t ≤ B := hB ⟨t, rfl⟩
  have h2 : X ^ t / (t ! : ℝ) ≤ Ms X t := by
    unfold Ms
    rw [mul_div_right_comm]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp hX)
  rw [le_div_iff₀ (by positivity)]
  calc X ^ t / (t ! : ℝ) * ((t : ℝ) + 1) ^ 2 ≤ Ms X t * ((t : ℝ) + 1) ^ 2 := by gcongr
    _ = ((t : ℝ) + 1) ^ 2 * Ms X t := by ring
    _ ≤ _ := h1.trans (le_max_left _ _)

/-- **Upper bound of Theorem 2** at finite cutoff `R`. -/
theorem upper_splice {ν : ℕ → Measure ℝ} (h : Cheap ν)
    (hout : ∀ n : ℕ, 1 ≤ n → ∀ s ≤ n, out n (ν n) s = vv n s) {ρ σ : Measure ℝ} (hρ : MemM ρ)
    (hd : ∀ s, Kop ρ s = dd s) (hσ : MemM σ)
    (hvL : VagueTendsto (fun n => imL n (ν n)) atTop ρ)
    (hvR : VagueTendsto (fun n => imR n (ν n)) atTop ρ) {R : ℝ} (hR : 0 < R)
    (hF : FF (splice ρ σ R) ≠ ⊤) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 (2 * (FF (splice ρ σ R)).toReal)) ∧
      ∀ᶠ n in atTop, ZZ n - Real.exp (Cap n) ≤ u n := by
  have h' := h.refl
  have hvR' : VagueTendsto (fun n => imL n
      (InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder.refl (ν n))) atTop ρ := by
    simpa only [← imR_eq] using hvR
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 8 * R ^ 2 ≤ n :=
    (eventually_ge_atTop 1).and
      ((eventually_ge_atTop ⌈8 * R ^ 2⌉₊).mono fun n hn => Nat.ceil_le.1 hn)
  -- outputs of the spliced input
  set L : ℕ → ℕ → ℝ := fun n s => Dl n σ (imL n (ν n)) R (fun p => binW n p s) with hL
  set L' : ℕ → ℕ → ℝ := fun n s => Dl n σ (imR n (ν n)) R (fun p => binW n p s) with hL'
  have hsplout : ∀ n : ℕ, 1 ≤ n → 8 * R ^ 2 ≤ (n : ℝ) → ∀ s ≤ n,
      out n (spl n (ν n) σ R) s = vv n s + L n s + L' n (n - s) := by
    intro n hn hnR s hs
    have e := integral_spl hn (h n hn).1 hσ hR hnR (continuous_binW n s).continuousOn
    have e2 : (fun p => binW n (1 - p) s) = fun p => binW n p (n - s) := by
      ext p
      have := binW_symm hs (1 - p)
      rw [sub_sub_cancel] at this; exact this.symm
    rw [e2] at e
    have e3 := hout n hn s hs
    unfold out at e3 ⊢
    rw [e, e3]
  -- bounds
  obtain ⟨Dσ, hDσ, hwσ⟩ := hσ.exists_WB
  obtain ⟨G, hG0, hG⟩ := pow_div_factorial_le (by positivity : (0 : ℝ) ≤ 4 * R ^ 2)
  set A := Real.exp (4 * R ^ 2 / 32) * Dσ.toReal + Real.exp (4 * R ^ 2 / 32) * D0.toReal with hA
  have hA0 : 0 ≤ A := by positivity
  have hLb : ∀ n : ℕ, 1 ≤ n → 8 * R ^ 2 ≤ (n : ℝ) → ∀ s : ℕ, |L n s| ≤ A * (G / ((s : ℝ) + 1) ^ 2) ∧
      |L' n s| ≤ A * (G / ((s : ℝ) + 1) ^ 2) := by
    intro n hn hnR s
    have key : ∀ τ, WB D0 τ → |Dl n σ τ R (fun p => binW n p s)| ≤
        A * (G / ((s : ℝ) + 1) ^ 2) := by
      intro τ hτ
      have a := Dl_bound hDσ hwσ hR hn hnR s
      have b := Dl_bound D0_ne_top hτ hR hn hnR s
      unfold Dl
      refine (abs_sub _ _).trans ((add_le_add a b).trans ?_)
      rw [← mul_add, ← hA, mul_comm]
      exact mul_le_mul_of_nonneg_left (hG s) hA0
    refine ⟨key _ (WB_imL hn (h n hn).1 (h n hn).2), key _ ?_⟩
    rw [imR_eq]; exact WB_imL hn (h' n hn).1 (h' n hn).2
  -- limits
  set ℓ : ℕ → ℝ := fun s => ∫ x, chi R x * kk s x ∂σ - ∫ x, chi R x * kk s x ∂ρ with hℓ
  have hLl : ∀ s, Tendsto (fun n => L n s) atTop (𝓝 (ℓ s)) := fun s =>
    tendsto_Dl_out h hρ hσ hvL hR s
  have hLl' : ∀ s, Tendsto (fun n => L' n s) atTop (𝓝 (ℓ s)) := fun s => by
    have := tendsto_Dl_out h' hρ hσ hvR' hR s
    simpa only [hL', imR_eq] using this
  have hfar : ∀ (M : ℕ → ℕ → ℝ), (∀ n : ℕ, 1 ≤ n → 8 * R ^ 2 ≤ (n : ℝ) → ∀ s : ℕ,
      |M n s| ≤ A * (G / ((s : ℝ) + 1) ^ 2)) →
      ∀ s : ℕ, Tendsto (fun n => M n (n - s)) atTop (𝓝 0) := by
    intro M hM s
    have h1 : Tendsto (fun n : ℕ => A * (G / (((n - s : ℕ) : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t : ℕ => A * (G / ((t : ℝ) + 1) ^ 2)) atTop (𝓝 (A * 0)) := by
        refine Tendsto.const_mul A (Tendsto.div_atTop tendsto_const_nhds ?_)
        exact (tendsto_pow_atTop two_ne_zero).comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h2
      exact h2.comp (tendsto_sub_atTop_nat s)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hlarge] with n hn using hM n hn.1 hn.2 _
  have hKs : ∀ s, Kop (splice ρ σ R) s = dd s + ℓ s := fun s => by
    rw [Kop_splice hρ hσ, hd]
  -- the output cost
  set T : ℕ → ℕ → ℝ := fun n s => Hent (vv n s + L n s + L' n (n - s)) (vv n s) with hT
  have hTlim : Tendsto (fun n => ∑ s ∈ Finset.range (n + 1), T n s) atTop
      (𝓝 (∑' s, Hent (Kop (splice ρ σ R) s) (dd s) +
        ∑' s, Hent (Kop (splice ρ σ R) s) (dd s))) := by
    refine two_ended (b := fun s => 100 * (2 * A * G) ^ 2 * (1 / ((s : ℝ) + 1) ^ 2)) ?_ ?_ ?_ ?_ ?_
    · have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
      exact (this.congr fun s => by push_cast; rfl).mul_left _
    · intro s; positivity
    · filter_upwards [hlarge] with n hn s hs
      have hs1 : s ≤ n := by omega
      have hcost : ∀ t ≤ n, t = s ∨ t = n - s →
          |T n t| ≤ 100 * (2 * A * G) ^ 2 * (1 / ((s : ℝ) + 1) ^ 2) := by
        intro t ht hts
        have hvp := vv_pos ht
        have hout0 : 0 ≤ vv n t + L n t + L' n (n - t) := by
          rw [← hsplout n hn.1 hn.2 t ht]
          exact out_nonneg (isInput_spl hn.1 (h n hn.1).1 hσ hR hn.2) n t
        have hvl : 1 / (100 * √((s : ℝ) + 1)) ≤ vv n t := by
          rcases hts with rfl | rfl
          · exact (vv_bounds_left hs).1
          · rw [vv_symm hs1]; exact (vv_bounds_left hs).1
        have hmaj : ∀ r : ℕ, s ≤ r → A * (G / ((r : ℝ) + 1) ^ 2) ≤ A * (G / ((s : ℝ) + 1) ^ 2) := by
          intro r hr; gcongr
        have hst : s ≤ t := by rcases hts with rfl | rfl <;> omega
        have hst2 : s ≤ n - t := by rcases hts with rfl | rfl <;> omega
        have hdiff : |L n t + L' n (n - t)| ≤ 2 * A * G / ((s : ℝ) + 1) ^ 2 := by
          have a := ((hLb n hn.1 hn.2 t).1).trans (hmaj t hst)
          have b := ((hLb n hn.1 hn.2 (n - t)).2).trans (hmaj _ hst2)
          refine (abs_add_le _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
          ring
        rw [abs_of_nonneg (Hent_nonneg hout0 hvp)]
        refine (Hent_le_sq hout0 hvp).trans ?_
        have e : vv n t + L n t + L' n (n - t) - vv n t = L n t + L' n (n - t) := by ring
        rw [e, ← sq_abs, div_le_iff₀ hvp]
        have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
        have hs1' : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
        have hsq : √((s : ℝ) + 1) ≤ ((s : ℝ) + 1) ^ 2 := by
          rw [Real.sqrt_le_left (by positivity)]
          calc (s : ℝ) + 1 = ((s : ℝ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ ((s : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hs1' (by norm_num)
            _ = _ := by ring
        have hp : 0 < √((s : ℝ) + 1) := by positivity
        calc |L n t + L' n (n - t)| ^ 2 ≤ (2 * A * G / ((s : ℝ) + 1) ^ 2) ^ 2 := by gcongr
          _ = (2 * A * G) ^ 2 * (1 / ((s : ℝ) + 1) ^ 2) * (1 / ((s : ℝ) + 1) ^ 2) := by
              field_simp
          _ ≤ (2 * A * G) ^ 2 * (1 / ((s : ℝ) + 1) ^ 2) * (1 / √((s : ℝ) + 1)) := by gcongr
          _ = 100 * (2 * A * G) ^ 2 * (1 / ((s : ℝ) + 1) ^ 2) * (1 / (100 * √((s : ℝ) + 1))) := by
              field_simp
          _ ≤ _ := by gcongr
      exact ⟨hcost s hs1 (Or.inl rfl), hcost (n - s) (Nat.sub_le _ _) (Or.inr rfl)⟩
    · intro s
      refine tendsto_Hent (dd_pos s) ?_ (tendsto_vv s)
      have := ((tendsto_vv s).add (hLl s)).add
        (hfar L' (fun n a b s => (hLb n a b s).2) s)
      rw [add_zero, ← hKs] at this; exact this
    · intro s
      refine tendsto_Hent (dd_pos s) ?_ (tendsto_vv_right s)
      have := ((tendsto_vv_right s).add (hfar L (fun n a b s => (hLb n a b s).1) s)).add (hLl' s)
      rw [add_zero, ← hKs] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop s] with n hn
      rw [Nat.sub_sub_self hn]
  -- the penalty
  obtain ⟨e, he, hecross⟩ := tendsto_cross hσ hR
  have hpen := ((h.tendsto_RL le_rfl hρ hvL).add (tendsto_Dl_RL h hρ hσ hvL hR)).add
    ((h'.tendsto_RL le_rfl hρ hvR').add (tendsto_Dl_RL h' hρ hσ hvR' hR))
  have hMs := MemM_splice hρ hσ R
  have hpenlim : ∫ x, rr x ∂ρ + (∫ x, chi R x * rr x ∂σ - ∫ x, chi R x * rr x ∂ρ) =
      ∫ x, rr x ∂(splice ρ σ R) := by
    have i1 := hρ.integrable_rr
    have i2 := hσ.integrable_rr
    unfold splice
    rw [integral_add_measure
      (integrable_withDensity_ofReal (continuous_one_sub_chi R) (one_sub_chi_nonneg R)
        (one_sub_chi_le_one R) i1)
      (integrable_withDensity_ofReal (continuous_chi R) (chi_nonneg R) (chi_le_one R) i2),
      integral_withDensity_ofReal (continuous_one_sub_chi R) (one_sub_chi_nonneg R),
      integral_withDensity_ofReal (continuous_chi R) (chi_nonneg R)]
    have e : ∫ x, (1 - chi R x) * rr x ∂ρ = ∫ x, rr x ∂ρ - ∫ x, chi R x * rr x ∂ρ := by
      rw [← integral_sub i1 (integrable_mul_weight (continuous_chi R) (chi_nonneg R)
        (chi_le_one R) i1)]
      congr 1; ext x; ring
    rw [e]; ring
  rw [hpenlim] at hpen
  refine ⟨fun n => ∑ s ∈ Finset.range (n + 1), T n s +
      ((∫ p, RL n p ∂(ν n) + Dl n σ (imL n (ν n)) R (RL n) +
        (∫ p, RL n p ∂(InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder.refl (ν n)) +
          Dl n σ (imL n (InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder.refl (ν n))) R
            (RL n))) + (e n + e n)), ?_, ?_⟩
  · have := hTlim.add (hpen.add (he.add he))
    refine this.trans (le_of_eq ?_)
    rw [hMs.FF_toReal hF]; congr 1; ring
  · filter_upwards [hlarge] with n hn
    have hi := isInput_spl hn.1 (h n hn.1).1 hσ hR hn.2
    refine (Fn_ge hn.1 hi).trans ?_
    unfold Fn
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun s hs => ?_)) ?_
    · rw [hsplout n hn.1 hn.2 s (mem_range_succ'.1 hs)]
    · -- split `R_n = R^L(p) + R^L(1-p)`
      have hRL := continuousOn_RL n hn.1
      have hRL' : ContinuousOn (fun p => RL n (1 - p)) (Icc 0 1) :=
        hRL.comp (by fun_prop) fun p hp => ⟨by linarith [hp.2], by linarith [hp.1]⟩
      have e1 : ∫ p, RR n p ∂(spl n (ν n) σ R) = ∫ p, RL n p ∂(spl n (ν n) σ R) +
          ∫ p, RL n (1 - p) ∂(spl n (ν n) σ R) :=
        integral_add (hi.integrable hRL) (hi.integrable hRL')
      rw [e1, integral_spl hn.1 (h n hn.1).1 hσ hR hn.2 hRL,
        integral_spl hn.1 (h n hn.1).1 hσ hR hn.2 hRL', integral_refl]
      simp only [sub_sub_cancel]
      have hcross : ∀ τ : Measure ℝ, (∀ᵐ x ∂τ, x ∈ Icc (0 : ℝ) n) →
          Dl n σ τ R (fun p => RL n (1 - p)) ≤ e n := by
        intro τ hτ
        have a := hecross n hn.1 hn.2
        have b : 0 ≤ ∫ x, chi R x * RL n (1 - x / n) ∂τ := by
          refine integral_nonneg_of_ae (hτ.mono fun x hx => ?_)
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
          have a0 : 0 ≤ x / n := div_nonneg hx.1 hn0.le
          have a1 : x / n ≤ 1 := (div_le_one hn0).2 hx.2
          exact mul_nonneg (chi_nonneg R x) (RL_nonneg n (by linarith) (by linarith))
        unfold Dl; linarith
      have c1 := hcross (imL n (ν n)) (imL_ae (h n hn.1).1)
      have c2 := hcross (imR n (ν n)) (by rw [imR_eq]; exact imL_ae (h' n hn.1).1)
      rw [← imR_eq]
      have e3 : Dl n σ (imR n (ν n)) R (fun p => RL n p) = Dl n σ (imR n (ν n)) R (RL n) := rfl
      linarith

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
