/-
# Lemmas 3–5 and Theorem 2 (Nonincreasing Case): Profile, Bookkeeping, and Gain–Loss

This module proves Lemmas 3, 4, and 5 of *The Sharp Constant in the Reverse Entropy Power
Inequality for Log-Concave Random Variables on the Line*, and derives Theorem 2 (the
Gini–entropy inequality with stability term and equality case) for log-concave densities
whose density-quantile function `p` is nonincreasing on `(0, 1)` (in particular, all
nonincreasing log-concave densities on `[0, ∞)`).

All layer-cake integration-by-parts identities (`∫ K z = A²/2`, `∫ e⁻ᵗ (B + w) = A`,
`∫ e⁻ᵗ (B² + 2 w B) = A²`) are proved directly via Tonelli's theorem on nonnegative functions.
-/

import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.DensityQuantile
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.GiniScalar

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-! ### Section 1: Profile `ℓ(u) = log ((1 - u) / p(u))` and Lemma 3 -/

/-- The profile function `ℓ(u) = log ((1 - u) / p(u))` for a density-quantile function `p`. -/
noncomputable def giniProfile (p : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.log ((1 - u) / p u)

/-- Helper: `∫ u in Ioo 0 1, Real.log (1 - u) = -1` and `u ↦ Real.log (1 - u)` is integrable on `(0, 1)`. -/
lemma integrableOn_log_one_sub_Ioo :
    IntegrableOn (fun u : ℝ => Real.log (1 - u)) (Ioo (0 : ℝ) 1) volume ∧
    ∫ u in Ioo (0 : ℝ) 1, Real.log (1 - u) = -1 := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)
  have hpre : (fun u : ℝ => 1 - u) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  obtain ⟨hint0, hval0⟩ := integrableOn_log_Ioo
  have hint : IntegrableOn (fun u : ℝ => Real.log (1 - u)) (Ioo (0 : ℝ) 1) volume := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding).mpr hint0
  refine ⟨hint, ?_⟩
  rw [← hval0]
  have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
    Real.log (Ioo (0 : ℝ) 1)
  simpa [hpre] using hcomp

/-- **Lemma 3 (Profile properties):**
Let `p : ℝ → ℝ` be concave, positive, and antitone on `(0, 1)` with `log ∘ p` integrable on
`(0, 1)` and `∫_0^1 log p(u) du = -1` (i.e. `h(Z) = 1`, `s_Z = 1`).
Then `ℓ(u) = log ((1 - u) / p(u))` is continuous and antitone on `(0, 1)`, satisfies
`log ((1 - u₂) / (1 - u₁)) ≤ ℓ(u₂) - ℓ(u₁) ≤ 0` for `0 < u₁ < u₂ < 1`, has `∫_0^1 ℓ = 0`,
and `ℓ(u) ≤ 1` for all `u ∈ (0, 1)`. -/
theorem profile_properties {p : ℝ → ℝ}
    (hp_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 1) p)
    (hp_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < p u)
    (hp_ant : AntitoneOn p (Ioo (0 : ℝ) 1))
    (hp_log_int : IntegrableOn (fun u => Real.log (p u)) (Ioo (0 : ℝ) 1) volume)
    (hp_ent : ∫ u in Ioo (0 : ℝ) 1, Real.log (p u) = -1) :
    ContinuousOn (giniProfile p) (Ioo (0 : ℝ) 1) ∧
    AntitoneOn (giniProfile p) (Ioo (0 : ℝ) 1) ∧
    (∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
      Real.log ((1 - u₂) / (1 - u₁)) ≤ giniProfile p u₂ - giniProfile p u₁ ∧
      giniProfile p u₂ - giniProfile p u₁ ≤ 0) ∧
    IntegrableOn (giniProfile p) (Ioo (0 : ℝ) 1) volume ∧
    (∫ u in Ioo (0 : ℝ) 1, giniProfile p u = 0) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, giniProfile p u ≤ 1) := by
  have hp_cont : ContinuousOn p (Ioo (0 : ℝ) 1) := by
    have hconv : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun u => -p u) := hp_conc.neg
    have hc := hconv.continuousOn_interior.neg
    rw [isOpen_Ioo.interior_eq] at hc
    exact hc.congr fun u _ => (neg_neg _).symm
  have hell_cont : ContinuousOn (giniProfile p) (Ioo (0 : ℝ) 1) := by
    refine Real.continuousOn_log.comp
      ((continuousOn_const.sub continuousOn_id).div hp_cont fun u hu => (hp_pos u hu).ne') ?_
    intro u hu
    exact (div_pos (by linarith [hu.2]) (hp_pos u hu)).ne'
  -- Key increment bounds for `0 < u₁ < u₂ < 1`:
  have hinc : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
      Real.log ((1 - u₂) / (1 - u₁)) ≤ giniProfile p u₂ - giniProfile p u₁ ∧
      giniProfile p u₂ - giniProfile p u₁ ≤ 0 := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have h1mu1 : 0 < 1 - u₁ := by linarith [hu₁.2]
    have h1mu2 : 0 < 1 - u₂ := by linarith [hu₂.2]
    have hp1 : 0 < p u₁ := hp_pos u₁ hu₁
    have hp2 : 0 < p u₂ := hp_pos u₂ hu₂
    have heq_diff : giniProfile p u₂ - giniProfile p u₁ =
        Real.log ((1 - u₂) / (1 - u₁)) + Real.log (p u₁ / p u₂) := by
      unfold giniProfile
      rw [Real.log_div h1mu2.ne' hp2.ne', Real.log_div h1mu1.ne' hp1.ne',
        Real.log_div h1mu2.ne' h1mu1.ne', Real.log_div hp1.ne' hp2.ne']
      ring
    constructor
    · -- Lower bound: `p u₂ ≤ p u₁` ⇒ `log (p u₁ / p u₂) ≥ 0`:
      have hge1 : 1 ≤ p u₁ / p u₂ := (one_le_div hp2).mpr (hp_ant hu₁ hu₂ hlt.le)
      have hnn : 0 ≤ Real.log (p u₁ / p u₂) := Real.log_nonneg hge1
      linarith
    · -- Upper bound: `((1 - u₂) / (1 - u₁)) * p u₁ ≤ p u₂` by concavity of `p` on `[u₁, 1 - δ]`:
      have hconc_bd : (1 - u₂) / (1 - u₁) * p u₁ ≤ p u₂ := by
        by_contra hbad; push Not at hbad
        have hlim : Tendsto (fun δ : ℝ => (1 - δ - u₂) / (1 - δ - u₁) * p u₁) (𝓝[>] 0)
            (𝓝 ((1 - u₂) / (1 - u₁) * p u₁)) := by
          have hcont : ContinuousAt (fun δ : ℝ => (1 - δ - u₂) / (1 - δ - u₁) * p u₁) 0 :=
            (((continuousAt_const.sub continuousAt_id).sub continuousAt_const).div
              ((continuousAt_const.sub continuousAt_id).sub continuousAt_const)
              (by show 1 - 0 - u₁ ≠ 0; rw [sub_zero]; exact h1mu1.ne')).mul continuousAt_const
          simpa [sub_zero] using hcont.continuousWithinAt.tendsto (s := Ioi 0)
        have hev := (hlim.eventually (lt_mem_nhds hbad)).and (Ioo_mem_nhdsGT h1mu2)
        obtain ⟨δ, hδ_gt, hδ_mem⟩ := hev.exists
        have h1mδ : 1 - δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu₂.1, hδ_mem.2], by linarith [hδ_mem.1]⟩
        have hden : 0 < 1 - δ - u₁ := by linarith [hδ_mem.2]
        have ha : 0 ≤ (1 - δ - u₂) / (1 - δ - u₁) := div_nonneg (by linarith [hδ_mem.2]) hden.le
        have hb : 0 ≤ (u₂ - u₁) / (1 - δ - u₁) := div_nonneg (by linarith) hden.le
        have hsum : (1 - δ - u₂) / (1 - δ - u₁) + (u₂ - u₁) / (1 - δ - u₁) = 1 := by
          field_simp [hden.ne']; ring
        have hcomb : ((1 - δ - u₂) / (1 - δ - u₁)) • u₁ + ((u₂ - u₁) / (1 - δ - u₁)) • (1 - δ) = u₂ := by
          simp only [smul_eq_mul]; field_simp [hden.ne']; ring
        have hc := hp_conc.2 hu₁ h1mδ ha hb hsum
        rw [hcomb] at hc; simp only [smul_eq_mul] at hc
        have hpos_t : 0 ≤ (u₂ - u₁) / (1 - δ - u₁) * p (1 - δ) := mul_nonneg hb (hp_pos _ h1mδ).le
        linarith
      have hdiv_le : (1 - u₂) / p u₂ ≤ (1 - u₁) / p u₁ := by
        rw [div_le_div_iff₀ hp2 hp1]
        have hmul := mul_le_mul_of_nonneg_left hconc_bd h1mu1.le
        have hl : (1 - u₁) * ((1 - u₂) / (1 - u₁) * p u₁) = (1 - u₂) * p u₁ := by field_simp [h1mu1.ne']
        linarith
      unfold giniProfile
      linarith [Real.log_le_log (div_pos h1mu2 hp2) hdiv_le]
  have hell_ant : AntitoneOn (giniProfile p) (Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · linarith [(hinc u₁ hu₁ u₂ hu₂ hlt).2]
  -- Integrability and mean zero: `ℓ(u) = log(1 - u) - log(p u)`
  obtain ⟨hlog1m_int, hlog1m_val⟩ := integrableOn_log_one_sub_Ioo
  have hcongr_ell : ∀ u ∈ Ioo (0 : ℝ) 1, giniProfile p u = Real.log (1 - u) - Real.log (p u) :=
    fun u hu => Real.log_div (by linarith [hu.2]) (hp_pos u hu).ne'
  have hell_int : IntegrableOn (giniProfile p) (Ioo (0 : ℝ) 1) volume :=
    (hlog1m_int.sub hp_log_int).congr_fun (fun u hu => (hcongr_ell u hu).symm) measurableSet_Ioo
  have hell_mean : ∫ u in Ioo (0 : ℝ) 1, giniProfile p u = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_ell, integral_sub hlog1m_int hp_log_int,
      hlog1m_val, hp_ent]
    ring
  -- Upper bound `ℓ(u) ≤ 1` for all `u ∈ (0, 1)`:
  -- For any `u₁ ∈ (0, 1)` and `u ∈ (0, 1)`, `ℓ(u) ≥ ℓ(u₁) + log((1 - u)/(1 - u₁))`? Wait:
  -- For `u > u₁`, `ℓ(u) ≥ ℓ(u₁) + log((1-u)/(1-u₁)) ≥ ℓ(u₁) + log(1 - u)`.
  -- For `u ≤ u₁`, `ℓ(u) ≥ ℓ(u₁) ≥ ℓ(u₁) + log(1 - u)` (since `log(1 - u) ≤ 0`).
  -- Integrating over `u ∈ (0, 1)` gives `0 = ∫ ℓ ≥ ℓ(u₁) - 1`, hence `ℓ(u₁) ≤ 1`!
  have hell_le1 : ∀ u₁ ∈ Ioo (0 : ℝ) 1, giniProfile p u₁ ≤ 1 := by
    intro u₁ hu₁
    have hpt : ∀ u ∈ Ioo (0 : ℝ) 1, giniProfile p u₁ + Real.log (1 - u) ≤ giniProfile p u := by
      intro u hu
      rcases le_or_gt u u₁ with hle | hgt
      · have h1 : giniProfile p u₁ ≤ giniProfile p u := hell_ant hu hu₁ hle
        have h2 : Real.log (1 - u) ≤ 0 := Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1])
        linarith
      · have h1 := (hinc u₁ hu₁ u hu hgt).1
        have h2 : Real.log (1 - u) ≤ Real.log ((1 - u) / (1 - u₁)) := by
          apply Real.log_le_log (by linarith [hu.2])
          exact le_div_iff₀ (by linarith [hu₁.2]) |>.mpr (by nlinarith [hu₁.1, hu.2])
        linarith
    have hsum_int : IntegrableOn (fun u => giniProfile p u₁ + Real.log (1 - u)) (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add hlog1m_int
    have hint_le := setIntegral_mono_on hsum_int hell_int measurableSet_Ioo hpt
    rw [integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hlog1m_int,
      setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num),
      sub_zero, one_smul, hlog1m_val, hell_mean] at hint_le
    linarith
  exact ⟨hell_cont, hell_ant, hinc, hell_int, hell_mean, hell_le1⟩

/-! ### Section 2: Lemma 4 (Bookkeeping: `q, A, P, J, D`) -/

/-- Helper: `∫ w in Ioo 0 1, (2 * w - 1) * Real.log w = 1 / 2`. -/
lemma integral_two_mul_sub_one_log :
    IntegrableOn (fun w : ℝ => (2 * w - 1) * Real.log w) (Ioo (0 : ℝ) 1) volume ∧
    ∫ w in Ioo (0 : ℝ) 1, (2 * w - 1) * Real.log w = 1 / 2 := by
  have hint_log : IntegrableOn Real.log (Ioo (0 : ℝ) 1) volume := integrableOn_log_Ioo.1
  have hint : IntegrableOn (fun w : ℝ => (2 * w - 1) * Real.log w) (Ioo (0 : ℝ) 1) volume := by
    refine hint_log.norm.mono'
      (((continuous_const.mul continuous_id |>.sub continuous_const).aestronglyMeasurable).mul
        Real.measurable_log.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hbd : |2 * w - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
    calc |2 * w - 1| * |Real.log w| ≤ 1 * |Real.log w| := mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      _ = |Real.log w| := one_mul _
  refine ⟨hint, ?_⟩
  -- For `a ∈ (0, 1)`, compute `∫ w in Ioc a 1, (2 * w - 1) * log w` via FTC:
  have hF : ∀ a : ℝ, 0 < a → a < 1 →
      ∫ w in Ioc a 1, (2 * w - 1) * Real.log w =
        1 / 2 - ((a ^ 2 - a) * Real.log a - a ^ 2 / 2 + a) := by
    intro a ha ha1
    rw [← intervalIntegral.integral_of_le ha1.le]
    have hderiv : ∀ w ∈ Set.uIcc a 1,
        HasDerivAt (fun w => (w ^ 2 - w) * Real.log w - w ^ 2 / 2 + w) ((2 * w - 1) * Real.log w) w := by
      intro w hw
      rw [Set.uIcc_of_le ha1.le] at hw
      have hwpos : 0 < w := lt_of_lt_of_le ha hw.1
      have h1 : HasDerivAt (fun w => w ^ 2 - w) (2 * w - 1) w :=
        ((hasDerivAt_pow 2 w).sub (hasDerivAt_id w)).congr_deriv (by norm_num)
      have h2 : HasDerivAt Real.log w⁻¹ w := Real.hasDerivAt_log hwpos.ne'
      have h3 : HasDerivAt (fun w => (w ^ 2 - w) * Real.log w)
          ((2 * w - 1) * Real.log w + (w ^ 2 - w) * w⁻¹) w := h1.mul h2
      have h4 : HasDerivAt (fun w => w ^ 2 / 2) w w :=
        ((hasDerivAt_pow 2 w).div_const 2).congr_deriv (by norm_num)
      have h5 := (h3.sub h4).add (hasDerivAt_id w)
      refine h5.congr_deriv ?_
      field_simp [hwpos.ne']; ring
    have hint_ii : IntervalIntegrable (fun w => (2 * w - 1) * Real.log w) volume a 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha1.le]
      exact hint.mono_set (Ioo_subset_Ioo_left ha.le)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ii]
    norm_num
  -- Pass to the limit `a = 1 / (n + 2) → 0⁺`:
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < a n := fun n => by dsimp only [a]; positivity
  have ha_lt1 : ∀ n, a n < 1 := fun n => by
    dsimp only [a]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim_lhs : Tendsto (fun n => ∫ w in Ioc (a n) 1, (2 * w - 1) * Real.log w) atTop
      (𝓝 (∫ w in Ioo (0 : ℝ) 1, (2 * w - 1) * Real.log w)) := by
    have h1 : Tendsto (fun n => ∫ w, (Ioc (a n) 1).indicator (fun w => (2 * w - 1) * Real.log w) w) atTop
        (𝓝 (∫ w, (Ioo (0 : ℝ) 1).indicator (fun w => (2 * w - 1) * Real.log w) w)) :=
      tendsto_integral_of_dominated_convergence
        (fun w => ‖(Ioo (0 : ℝ) 1).indicator (fun w => (2 * w - 1) * Real.log w) w‖)
        (fun n => (((hint.mono_set (Ioo_subset_Ioo_left (ha_pos n).le)).congr_set_ae Ioo_ae_eq_Ioc.symm).integrable_indicator measurableSet_Ioc).aestronglyMeasurable)
        (hint.integrable_indicator measurableSet_Ioo).norm
        (fun n => Eventually.of_forall fun w => by
          by_cases hw : w ∈ Ioo (a n) 1
          · simp [Set.indicator_of_mem (Ioo_subset_Ioc_self hw), Set.indicator_of_mem (Ioo_subset_Ioo_left (ha_pos n).le hw)]
          · by_cases hw' : w = 1
            · subst hw'; simp [Real.log_one]
            · have hnot : w ∉ Ioc (a n) 1 := fun h => by
                rcases eq_or_lt_of_le h.2 with rfl | hlt
                · exact hw' rfl
                · exact hw ⟨h.1, hlt⟩
              simp [Set.indicator_of_notMem hnot])
        (Eventually.of_forall fun w => by
          by_cases hw : w ∈ Ioo (0 : ℝ) 1
          · obtain ⟨N, hN⟩ := exists_nat_gt (1 / w)
            refine tendsto_const_nhds.congr' (by
              filter_upwards [eventually_ge_atTop N] with n hn
              have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
              have hmem : w ∈ Ioc (a n) 1 := by
                refine ⟨?_, hw.2.le⟩
                dsimp only [a]
                rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
                have h1 : 1 / w < (n : ℝ) + 2 := by linarith
                have h2 := (div_lt_iff₀ hw.1).mp h1
                linarith
              simp [Set.indicator_of_mem hw, Set.indicator_of_mem hmem])
          · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
            by_cases hw1 : w = 1
            · subst hw1
              dsimp only
              rw [Set.indicator_of_notMem hw, Set.indicator_of_mem (show (1 : ℝ) ∈ Ioc (a n) 1 from ⟨ha_lt1 n, le_rfl⟩)]
              simp [Real.log_one]
            · have hnot : w ∉ Ioc (a n) 1 := fun h => by
                rcases eq_or_lt_of_le h.2 with rfl | hlt
                · exact hw1 rfl
                · exact hw ⟨lt_trans (ha_pos n) h.1, hlt⟩
              simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hnot])
    simpa only [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioo] using h1
  have ha_tendsto : Tendsto a atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ha_pos⟩
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [a, one_div] using h1
  have hlim_rhs : Tendsto (fun n => 1 / 2 - ((a n ^ 2 - a n) * Real.log (a n) - a n ^ 2 / 2 + a n))
      atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.log_zero] using h
    have ha0 : Tendsto a atTop (𝓝 0) := ha_tendsto.mono_right nhdsWithin_le_nhds
    have hmul : Tendsto (fun n => a n * Real.log (a n)) atTop (𝓝 0) := h0.comp ha_tendsto
    have hterm1 : Tendsto (fun n => (a n - 1) * (a n * Real.log (a n))) atTop (𝓝 ((0 - 1) * 0)) :=
      (ha0.sub tendsto_const_nhds).mul hmul
    have hterm1' : Tendsto (fun n => (a n ^ 2 - a n) * Real.log (a n)) atTop (𝓝 0) := by
      simpa [show ∀ x : ℝ, (x - 1) * (x * Real.log x) = (x ^ 2 - x) * Real.log x by intro x; ring] using hterm1
    have hterm2 : Tendsto (fun n => a n ^ 2 / 2) atTop (𝓝 0) := by
      simpa using (ha0.pow 2).div_const 2
    have hsub := tendsto_const_nhds (x := (1 / 2 : ℝ)).sub ((hterm1'.sub hterm2).add ha0)
    simpa using hsub
  have heq_n : (fun n => ∫ w in Ioc (a n) 1, (2 * w - 1) * Real.log w) =
      (fun n => 1 / 2 - ((a n ^ 2 - a n) * Real.log (a n) - a n ^ 2 / 2 + a n)) :=
    funext fun n => hF (a n) (ha_pos n) (ha_lt1 n)
  rw [heq_n] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Helper: `∫ u in Ioo 0 1, (1 - 2 * u) * Real.log (2 * (1 - u)) = 1 / 2`. -/
lemma integral_one_sub_two_u_log_two_one_sub :
    IntegrableOn (fun u : ℝ => (1 - 2 * u) * Real.log (2 * (1 - u))) (Ioo (0 : ℝ) 1) volume ∧
    ∫ u in Ioo (0 : ℝ) 1, (1 - 2 * u) * Real.log (2 * (1 - u)) = 1 / 2 := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)
  have hpre : (fun u : ℝ => 1 - u) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  obtain ⟨hint_w, hval_w⟩ := integral_two_mul_sub_one_log
  have hlog2_int : IntegrableOn (fun w : ℝ => (2 * w - 1) * Real.log 2) (Ioo (0 : ℝ) 1) volume :=
    ((continuous_const.mul continuous_id |>.sub continuous_const).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlog2_val : ∫ w in Ioo (0 : ℝ) 1, (2 * w - 1) * Real.log 2 = 0 := by
    rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun w => w ^ 2 - w) (2 * w - 1) w := fun w _ =>
      ((hasDerivAt_pow 2 w).sub (hasDerivAt_id w)).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id |>.sub continuous_const).intervalIntegrable _ _)]
    norm_num
  have hcongr_w : ∀ w ∈ Ioo (0 : ℝ) 1, (2 * w - 1) * Real.log (2 * w) =
      (2 * w - 1) * Real.log 2 + (2 * w - 1) * Real.log w := fun w hw => by
    rw [Real.log_mul (by norm_num) hw.1.ne']; ring
  have hint_2w : IntegrableOn (fun w : ℝ => (2 * w - 1) * Real.log (2 * w)) (Ioo (0 : ℝ) 1) volume :=
    (hlog2_int.add hint_w).congr_fun (fun w hw => (hcongr_w w hw).symm) measurableSet_Ioo
  have hval_2w : ∫ w in Ioo (0 : ℝ) 1, (2 * w - 1) * Real.log (2 * w) = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_w, integral_add hlog2_int hint_w, hlog2_val, hval_w, zero_add]
  have hpre_eq : ∀ u : ℝ, (2 * (1 - u) - 1) * Real.log (2 * (1 - u)) =
      (1 - 2 * u) * Real.log (2 * (1 - u)) := fun u => by ring
  have hint_u : IntegrableOn (fun u : ℝ => (1 - 2 * u) * Real.log (2 * (1 - u))) (Ioo (0 : ℝ) 1) volume := by
    have h := (hmp.integrableOn_comp_preimage (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding).mpr hint_2w
    rw [hpre] at h
    exact h.congr_fun (fun u _ => hpre_eq u) measurableSet_Ioo
  refine ⟨hint_u, ?_⟩
  rw [← hval_2w]
  have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
    (fun w => (2 * w - 1) * Real.log (2 * w)) (Ioo (0 : ℝ) 1)
  rw [hpre] at hcomp
  rw [← hcomp]
  exact setIntegral_congr_fun measurableSet_Ioo fun u _ => (hpre_eq u).symm

/-- **Lemma 4 (Bookkeeping):**
Let `ℓ : ℝ → ℝ` be continuous, antitone on `(0, 1)`, satisfying the increment bound
`log ((1 - u₂) / (1 - u₁)) ≤ ℓ(u₂) - ℓ(u₁) ≤ 0` for `0 < u₁ < u₂ < 1`, `∫_0^1 ℓ = 0`, `ℓ ≤ 1`,
and suppose `ℓ` is not identically `0` on `(0, 1)`.
Then there exists `q ∈ (0, 1)` with `ℓ(q) = 0` (`ℓ ≥ 0` on `(0, q]`, `ℓ ≤ 0` on `[q, 1)`),
and the quantities
`A = ∫_0^1 max(ℓ, 0)`, `P = ∫_0^1 2 u max(ℓ, 0)`, `J = q * A - P`, `D = -∫_0^1 2 u ℓ`
satisfy `0 < A`, `A ≤ q`, `A ≤ 1 - q`, `0 ≤ J`, `0 ≤ D ≤ 1/2`, `D ≤ (2 - q) * A + J`, `D ≤ 2 * A`,
and `1 - ∫_0^1 2 (1 - u) exp(-ℓ(u)) ≤ D`. -/
theorem profile_bookkeeping {ℓ : ℝ → ℝ}
    (hcont : ContinuousOn ℓ (Ioo (0 : ℝ) 1))
    (hant : AntitoneOn ℓ (Ioo (0 : ℝ) 1))
    (hinc : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
      Real.log ((1 - u₂) / (1 - u₁)) ≤ ℓ u₂ - ℓ u₁ ∧ ℓ u₂ - ℓ u₁ ≤ 0)
    (hint : IntegrableOn ℓ (Ioo (0 : ℝ) 1) volume)
    (hmean : ∫ u in Ioo (0 : ℝ) 1, ℓ u = 0)
    (hle1 : ∀ u ∈ Ioo (0 : ℝ) 1, ℓ u ≤ 1)
    (hnonzero : ∃ u ∈ Ioo (0 : ℝ) 1, ℓ u ≠ 0) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ℓ q = 0 ∧
      let ℓp := fun u => max (ℓ u) 0
      let ℓm := fun u => max (-ℓ u) 0
      let A := ∫ u in Ioo (0 : ℝ) 1, ℓp u
      let P := ∫ u in Ioo (0 : ℝ) 1, 2 * u * ℓp u
      let J := q * A - P
      let D := - ∫ u in Ioo (0 : ℝ) 1, 2 * u * ℓ u
      (∫ u in Ioo (0 : ℝ) 1, ℓm u = A) ∧
      0 < A ∧ A ≤ q ∧ A ≤ 1 - q ∧ 0 ≤ J ∧ 0 ≤ D ∧ D ≤ 1 / 2 ∧
      D ≤ (2 - q) * A + J ∧ D ≤ 2 * A ∧
      (∀ T : ℝ, ∫ u in Ioo (0 : ℝ) 1, 2 * (1 - u) * Real.exp (-ℓ u) = T →
        IntegrableOn (fun u => 2 * (1 - u) * Real.exp (-ℓ u)) (Ioo (0 : ℝ) 1) volume →
        max (1 - T) 0 ≤ D) := by
  -- Step 1: Find `u_pos, u_neg ∈ (0, 1)` with `ℓ(u_pos) > 0` and `ℓ(u_neg) < 0`, then apply IVT.
  have hex_pos : ∃ u ∈ Ioo (0 : ℝ) 1, 0 < ℓ u := by
    by_contra hall; push Not at hall
    -- If `ℓ ≤ 0` everywhere on `(0, 1)` and `∫ ℓ = 0`, then by continuity `ℓ = 0` on `(0, 1)`:
    obtain ⟨u₀, hu₀, hne⟩ := hnonzero
    have hlt : ℓ u₀ < 0 := lt_of_le_of_ne (hall u₀ hu₀) hne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont u₀ hu₀) (-ℓ u₀ / 2) (by linarith)
    obtain ⟨ε, hε, hsub_Ioo⟩ := Metric.isOpen_iff.mp isOpen_Ioo u₀ hu₀
    set r := min (δ / 2) (ε / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
    have hIoo_sub : Ioo (u₀ - r) (u₀ + r) ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
      hsub_Ioo (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_right (δ / 2) (ε / 2)])
    have hneg_on : ∀ u ∈ Ioo (u₀ - r) (u₀ + r), ℓ u ≤ ℓ u₀ / 2 := fun u hu => by
      have hdist := hball (hIoo_sub hu) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_left (δ / 2) (ε / 2)])
      rw [Real.dist_eq, abs_lt] at hdist; linarith [hdist.2]
    have hle_int : ∫ u in Ioo (0 : ℝ) 1, ℓ u ≤ ∫ u in Ioo (u₀ - r) (u₀ + r), ℓ u := by
      have h1 : ∫ u in Ioo (0 : ℝ) 1, (-ℓ u) ≥ ∫ u in Ioo (u₀ - r) (u₀ + r), (-ℓ u) :=
        setIntegral_mono_set hint.neg (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          change 0 ≤ -ℓ u; linarith [hall u hu])
          (Eventually.of_forall hIoo_sub)
      rw [integral_neg, integral_neg] at h1; linarith
    have hneg_int : ∫ u in Ioo (u₀ - r) (u₀ + r), ℓ u ≤ (2 * r) * (ℓ u₀ / 2) := by
      have hmono := setIntegral_mono_on (hint.mono_set hIoo_sub) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        measurableSet_Ioo hneg_on
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hmono
      have hlen : u₀ + r - (u₀ - r) = 2 * r := by ring
      rw [hlen] at hmono; exact hmono
    nlinarith
  have hex_neg : ∃ u ∈ Ioo (0 : ℝ) 1, ℓ u < 0 := by
    by_contra hall; push Not at hall
    obtain ⟨u₀, hu₀, hpos⟩ := hex_pos
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont u₀ hu₀) (ℓ u₀ / 2) (by linarith)
    obtain ⟨ε, hε, hsub_Ioo⟩ := Metric.isOpen_iff.mp isOpen_Ioo u₀ hu₀
    set r := min (δ / 2) (ε / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
    have hIoo_sub : Ioo (u₀ - r) (u₀ + r) ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
      hsub_Ioo (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_right (δ / 2) (ε / 2)])
    have hpos_on : ∀ u ∈ Ioo (u₀ - r) (u₀ + r), ℓ u₀ / 2 ≤ ℓ u := fun u hu => by
      have hdist := hball (hIoo_sub hu) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_left (δ / 2) (ε / 2)])
      rw [Real.dist_eq, abs_lt] at hdist; linarith [hdist.1]
    have hge_int : ∫ u in Ioo (u₀ - r) (u₀ + r), ℓ u ≤ ∫ u in Ioo (0 : ℝ) 1, ℓ u :=
      setIntegral_mono_set hint (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hall u hu)
        (Eventually.of_forall hIoo_sub)
    have hpos_int : (2 * r) * (ℓ u₀ / 2) ≤ ∫ u in Ioo (u₀ - r) (u₀ + r), ℓ u := by
      have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (hint.mono_set hIoo_sub)
        measurableSet_Ioo hpos_on
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hmono
      have hlen : u₀ + r - (u₀ - r) = 2 * r := by ring
      rw [hlen] at hmono; exact hmono
    nlinarith
  obtain ⟨u₁, hu₁, hℓ1⟩ := hex_pos
  obtain ⟨u₂, hu₂, hℓ2⟩ := hex_neg
  have hu12 : u₁ < u₂ := by
    by_contra hge
    have := hant hu₂ hu₁ (not_lt.mp hge); linarith
  have hIcc_sub : Icc u₁ u₂ ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨lt_of_lt_of_le hu₁.1 hu.1, lt_of_le_of_lt hu.2 hu₂.2⟩
  obtain ⟨q, hq_Icc, hq0⟩ := intermediate_value_Icc' hu12.le (hcont.mono hIcc_sub) ⟨hℓ2.le, hℓ1.le⟩
  have hq : q ∈ Ioo (0 : ℝ) 1 := hIcc_sub hq_Icc
  refine ⟨q, hq, hq0, ?_⟩
  intro ℓp ℓm A P J D
  have hℓp_int : IntegrableOn ℓp (Ioo (0 : ℝ) 1) volume := hint.pos_part
  have hℓm_int : IntegrableOn ℓm (Ioo (0 : ℝ) 1) volume := hint.neg.pos_part
  have h2u_ℓ_int : IntegrableOn (fun u => 2 * u * ℓ u) (Ioo (0 : ℝ) 1) volume := by
    refine (hint.norm.const_mul 2).mono' ((continuous_const.mul continuous_id).aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (by linarith [hu.1] : 0 < 2 * u)]
    have : 2 * u ≤ 2 := by linarith [hu.2]
    nlinarith [abs_nonneg (ℓ u)]
  have h2u_ℓp_int : IntegrableOn (fun u => 2 * u * ℓp u) (Ioo (0 : ℝ) 1) volume := by
    refine (hℓp_int.norm.const_mul 2).mono' ((continuous_const.mul continuous_id).aestronglyMeasurable.mul hℓp_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (by linarith [hu.1] : 0 < 2 * u)]
    nlinarith [abs_nonneg (ℓp u), hu.2]
  have h2u_ℓm_int : IntegrableOn (fun u => 2 * u * ℓm u) (Ioo (0 : ℝ) 1) volume := by
    refine (hℓm_int.norm.const_mul 2).mono' ((continuous_const.mul continuous_id).aestronglyMeasurable.mul hℓm_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (by linarith [hu.1] : 0 < 2 * u)]
    nlinarith [abs_nonneg (ℓm u), hu.2]
  -- `∫ ℓm = A` (since `ℓ = ℓp - ℓm` and `∫ ℓ = 0`):
  have hℓm_eq_A : ∫ u in Ioo (0 : ℝ) 1, ℓm u = A := by
    have hsub : (fun u => ℓp u - ℓm u) = ℓ := by
      funext u; dsimp only [ℓp, ℓm]; rcases le_total 0 (ℓ u) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have := integral_sub hℓp_int hℓm_int
    rw [hsub, hmean] at this
    linarith
  -- `0 < A` (since `ℓ(u₁) > 0` and `ℓp` is continuous and nonnegative):
  have hA_pos : 0 < A := by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont u₁ hu₁) (ℓ u₁ / 2) (by linarith)
    obtain ⟨ε, hε, hsub_Ioo⟩ := Metric.isOpen_iff.mp isOpen_Ioo u₁ hu₁
    set r := min (δ / 2) (ε / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
    have hIoo_sub : Ioo (u₁ - r) (u₁ + r) ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
      hsub_Ioo (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_right (δ / 2) (ε / 2)])
    have hpos_on : ∀ u ∈ Ioo (u₁ - r) (u₁ + r), ℓ u₁ / 2 ≤ ℓp u := fun u hu => by
      have hdist := hball (hIoo_sub hu) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_left (δ / 2) (ε / 2)])
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_trans (by linarith [hdist.1]) (le_max_left _ _)
    have h1 : (2 * r) * (ℓ u₁ / 2) ≤ ∫ u in Ioo (u₁ - r) (u₁ + r), ℓp u := by
      have hm := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hℓp_int.mono_set hIoo_sub) measurableSet_Ioo hpos_on
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hm
      have hlen : u₁ + r - (u₁ - r) = 2 * r := by ring
      rw [hlen] at hm; exact hm
    have h2 : ∫ u in Ioo (u₁ - r) (u₁ + r), ℓp u ≤ A :=
      setIntegral_mono_set hℓp_int (Eventually.of_forall fun _ => le_max_right _ _) (Eventually.of_forall hIoo_sub)
    nlinarith
  -- Split `(0, 1) = (0, q) ∪ (q, 1)` a.e.:
  have hae_split : (Ioo (0 : ℝ) q ∪ Ioo q 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
    have hsub : Ioo (0 : ℝ) q ∪ Ioo q 1 ⊆ Ioo 0 1 := union_subset
      (Ioo_subset_Ioo_right hq.2.le) (Ioo_subset_Ioo_left hq.1.le)
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
    have hdiff : Ioo (0 : ℝ) 1 \ (Ioo 0 q ∪ Ioo q 1) = {q} := by
      ext u; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff, not_or]
      constructor
      · rintro ⟨⟨h0, h1⟩, hL, hR⟩
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hL ⟨h0, hlt⟩
        · exact hR ⟨hgt, h1⟩
      · rintro rfl; exact ⟨hq, fun h => lt_irrefl _ h.2, fun h => lt_irrefl _ h.1⟩
    rw [hdiff, Real.volume_singleton]
  have hdisj : Disjoint (Ioo (0 : ℝ) q) (Ioo q 1) :=
    Set.disjoint_left.mpr fun u hL hR => not_lt.mpr hL.2.le hR.1
  have hℓp_zero_R : ∀ u ∈ Ioo q 1, ℓp u = 0 := fun u hu =>
    max_eq_right (by have := hant hq (Ioo_subset_Ioo_left hq.1.le hu) hu.1.le; linarith)
  have hℓm_zero_L : ∀ u ∈ Ioo 0 q, ℓm u = 0 := fun u hu =>
    max_eq_right (by have := hant (Ioo_subset_Ioo_right hq.2.le hu) hq hu.2.le; linarith)
  have hℓp_eq_L : ∀ u ∈ Ioo 0 q, ℓp u = ℓ u := fun u hu =>
    max_eq_left (by have := hant (Ioo_subset_Ioo_right hq.2.le hu) hq hu.2.le; linarith)
  have hℓm_eq_R : ∀ u ∈ Ioo q 1, ℓm u = -ℓ u := fun u hu =>
    max_eq_left (by have := hant hq (Ioo_subset_Ioo_left hq.1.le hu) hu.1.le; linarith)
  have hA_eq_L : A = ∫ u in Ioo 0 q, ℓ u := by
    dsimp only [A]
    rw [← setIntegral_congr_set hae_split,
      setIntegral_union hdisj measurableSet_Ioo (hℓp_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
        (hℓp_int.mono_set (Ioo_subset_Ioo_left hq.1.le)),
      setIntegral_eq_zero_of_forall_eq_zero hℓp_zero_R, add_zero]
    exact setIntegral_congr_fun measurableSet_Ioo hℓp_eq_L
  have hP_eq_L : P = ∫ u in Ioo 0 q, 2 * u * ℓ u := by
    dsimp only [P]
    have hR0 : ∫ u in Ioo q 1, 2 * u * ℓp u = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => by rw [hℓp_zero_R u hu, mul_zero]
    rw [← setIntegral_congr_set hae_split,
      setIntegral_union hdisj measurableSet_Ioo (h2u_ℓp_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
        (h2u_ℓp_int.mono_set (Ioo_subset_Ioo_left hq.1.le)),
      hR0, add_zero]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu => by rw [hℓp_eq_L u hu]
  have hA_eq_R : A = ∫ u in Ioo q 1, (-ℓ u) := by
    have h1 : ∫ u in Ioo (0 : ℝ) 1, ℓm u = ∫ u in Ioo q 1, ℓm u := by
      rw [← setIntegral_congr_set hae_split,
        setIntegral_union hdisj measurableSet_Ioo (hℓm_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
          (hℓm_int.mono_set (Ioo_subset_Ioo_left hq.1.le)),
        setIntegral_eq_zero_of_forall_eq_zero hℓm_zero_L, zero_add]
    rw [← hℓm_eq_A, h1]
    exact setIntegral_congr_fun measurableSet_Ioo hℓm_eq_R
  -- `A ≤ q` (since `ℓ ≤ 1` on `(0, q)`):
  have hA_le_q : A ≤ q := by
    rw [hA_eq_L]
    have hm := setIntegral_mono_on (hint.mono_set (Ioo_subset_Ioo_right hq.2.le))
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
      fun u hu => hle1 u (Ioo_subset_Ioo_right hq.2.le hu)
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hq.1.le, smul_eq_mul] at hm
    linarith
  -- `A ≤ 1 - q` (since `-ℓ u ≤ log ((1 - q) / (1 - u))` on `(q, 1)`, whose integral is `1 - q`):
  have hA_le_1mq : A ≤ 1 - q := by
    rw [hA_eq_R]
    have hlog_bd : ∀ u ∈ Ioo q 1, -ℓ u ≤ Real.log ((1 - q) / (1 - u)) := fun u hu => by
      have h1 := (hinc q hq u (Ioo_subset_Ioo_left hq.1.le hu) hu.1).1
      rw [hq0, sub_zero] at h1
      have hinv : Real.log ((1 - u) / (1 - q)) = -Real.log ((1 - q) / (1 - u)) := by
        rw [Real.log_div (by linarith [hu.2]) (by linarith [hq.2]),
          Real.log_div (by linarith [hq.2]) (by linarith [hu.2])]; ring
      linarith
    -- Compute `∫ u in Ioo q 1, log ((1 - q) / (1 - u)) = 1 - q` via `v = 1 - u`:
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)
    have hpre : (fun u : ℝ => 1 - u) ⁻¹' Ioo 0 (1 - q) = Ioo q 1 := by
      ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    have h1mq : 0 < 1 - q := by linarith [hq.2]
    have hlog_on : IntegrableOn Real.log (Ioo 0 (1 - q)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h1mq.le).mp intervalIntegral.intervalIntegrable_log'
    have hcongr_v : ∀ v ∈ Ioo 0 (1 - q), Real.log ((1 - q) / v) = Real.log (1 - q) - Real.log v :=
      fun v hv => Real.log_div h1mq.ne' hv.1.ne'
    have hint_v : IntegrableOn (fun v => Real.log ((1 - q) / v)) (Ioo 0 (1 - q)) volume :=
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).sub hlog_on).congr_fun
        (fun v hv => (hcongr_v v hv).symm) measurableSet_Ioo
    have hval_v : ∫ v in Ioo 0 (1 - q), Real.log ((1 - q) / v) = 1 - q := by
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_v,
        integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hlog_on,
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h1mq.le, smul_eq_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1mq.le, integral_log]
      simp
    have hint_u : IntegrableOn (fun u => Real.log ((1 - q) / (1 - u))) (Ioo q 1) volume := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding).mpr hint_v
    have hval_u : ∫ u in Ioo q 1, Real.log ((1 - q) / (1 - u)) = 1 - q := by
      have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
        (fun v => Real.log ((1 - q) / v)) (Ioo 0 (1 - q))
      rw [hpre] at hcomp; exact hcomp.trans hval_v
    calc ∫ u in Ioo q 1, -ℓ u ≤ ∫ u in Ioo q 1, Real.log ((1 - q) / (1 - u)) :=
          setIntegral_mono_on (hint.neg.mono_set (Ioo_subset_Ioo_left hq.1.le)) hint_u measurableSet_Ioo hlog_bd
      _ = 1 - q := hval_u
  -- `J = ∫_0^q (q - 2u) (ℓ(u) - ℓ(q/2)) du ≥ 0` (pointwise nonnegative on `(0, q)`!):
  have hJ_nn : 0 ≤ J := by
    have hq2_mem : q / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hq_mean : ∫ u in Ioo 0 q, (q - 2 * u) * ℓ (q / 2) = 0 := by
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq.1.le]
      have hd : ∀ u ∈ Set.uIcc 0 q, HasDerivAt (fun u => q * u - u ^ 2) (q - 2 * u) u := fun u _ =>
        (((hasDerivAt_id u).const_mul q).sub (hasDerivAt_pow 2 u)).congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      ring
    have hJ_eq : J = ∫ u in Ioo 0 q, (q - 2 * u) * ℓ u := by
      dsimp only [J]
      rw [hA_eq_L, hP_eq_L, ← integral_const_mul,
        ← integral_sub ((hint.mono_set (Ioo_subset_Ioo_right hq.2.le)).const_mul q)
          (h2u_ℓ_int.mono_set (Ioo_subset_Ioo_right hq.2.le))]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ => by ring
    have h1 : IntegrableOn (fun u => (q - 2 * u) * ℓ u) (Ioo 0 q) volume := by
      have hsub_int : IntegrableOn (fun u => q * ℓ u - 2 * u * ℓ u) (Ioo 0 q) volume :=
        ((hint.mono_set (Ioo_subset_Ioo_right hq.2.le)).const_mul q).sub
          (h2u_ℓ_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
      exact hsub_int.congr_fun (fun u _ => by ring) measurableSet_Ioo
    have h2 : IntegrableOn (fun u => (q - 2 * u) * ℓ (q / 2)) (Ioo 0 q) volume :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hJ_diff : J = ∫ u in Ioo 0 q, (q - 2 * u) * (ℓ u - ℓ (q / 2)) := by
      have hsub := integral_sub h1 h2
      rw [hq_mean, sub_zero, ← hJ_eq] at hsub
      rw [← hsub]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ => by ring
    rw [hJ_diff]
    refine setIntegral_nonneg measurableSet_Ioo fun u hu => ?_
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hq.2.le hu
    rcases le_total u (q / 2) with hle | hge
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr (hant hu01 hq2_mem hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (hant hq2_mem hu01 hge))
  -- `D = ∫_0^1 (1 - 2u) (ℓ(u) - ℓ(1/2)) du ≥ 0` (pointwise nonnegative on `(0, 1)`!):
  have hD_eq : D = ∫ u in Ioo (0 : ℝ) 1, (1 - 2 * u) * ℓ u := by
    dsimp only [D]
    have hsub : (fun u => (1 - 2 * u) * ℓ u) = (fun u => ℓ u - 2 * u * ℓ u) := by funext u; ring
    rw [hsub, integral_sub hint h2u_ℓ_int, hmean, zero_sub]
  have hhalf_int : ∫ u in Ioo (0 : ℝ) 1, (1 - 2 * u) * ℓ (1 / 2) = 0 := by
    rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u => u - u ^ 2) (1 - 2 * u) u := fun u _ =>
      ((hasDerivAt_id u).sub (hasDerivAt_pow 2 u)).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    norm_num
  have h1D : IntegrableOn (fun u => (1 - 2 * u) * ℓ u) (Ioo (0 : ℝ) 1) volume :=
    (hint.sub h2u_ℓ_int).congr_fun (fun u _ => by change ℓ u - 2 * u * ℓ u = (1 - 2 * u) * ℓ u; ring) measurableSet_Ioo
  have h2D : IntegrableOn (fun u => (1 - 2 * u) * ℓ (1 / 2)) (Ioo (0 : ℝ) 1) volume :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hdiff_int : IntegrableOn (fun u => (1 - 2 * u) * (ℓ u - ℓ (1 / 2))) (Ioo (0 : ℝ) 1) volume :=
    (h1D.sub h2D).congr_fun (fun u _ => by change (1 - 2 * u) * ℓ u - (1 - 2 * u) * ℓ (1 / 2) = (1 - 2 * u) * (ℓ u - ℓ (1 / 2)); ring) measurableSet_Ioo
  have hdiff_eq : D = ∫ u in Ioo (0 : ℝ) 1, (1 - 2 * u) * (ℓ u - ℓ (1 / 2)) := by
    have hsub := integral_sub h1D h2D
    rw [hhalf_int, sub_zero, ← hD_eq] at hsub
    rw [← hsub]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ => by ring
  have hD_nn : 0 ≤ D := by
    rw [hdiff_eq]
    refine setIntegral_nonneg measurableSet_Ioo fun u hu => ?_
    rcases le_total u (1 / 2) with hle | hge
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr (hant hu (by norm_num) hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (hant (by norm_num) hu hge))
  -- `D ≤ 1 / 2`: pointwise `(1 - 2u) * (ℓ(u) - ℓ(1/2)) ≤ (1 - 2u) * log (2 * (1 - u))`!
  have hD_half : D ≤ 1 / 2 := by
    obtain ⟨hlog_int, hlog_val⟩ := integral_one_sub_two_u_log_two_one_sub
    calc D = ∫ u in Ioo (0 : ℝ) 1, (1 - 2 * u) * (ℓ u - ℓ (1 / 2)) := hdiff_eq
      _ ≤ ∫ u in Ioo (0 : ℝ) 1, (1 - 2 * u) * Real.log (2 * (1 - u)) := by
          refine setIntegral_mono_on hdiff_int hlog_int measurableSet_Ioo fun u hu => ?_
          rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
          · have hbd := (hinc u hu (1 / 2) (by norm_num) hlt).1
            have hlog_eq : Real.log ((1 - (1 / 2 : ℝ)) / (1 - u)) = -Real.log (2 * (1 - u)) := by
              rw [show (1 - (1 / 2 : ℝ)) / (1 - u) = (2 * (1 - u))⁻¹ by field_simp [(by linarith [hu.2] : 1 - u ≠ 0)]; ring,
                Real.log_inv]
            rw [hlog_eq] at hbd
            exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          · norm_num
          · have hbd := (hinc (1 / 2) (by norm_num) u hu hgt).1
            have hlog_eq : Real.log ((1 - u) / (1 - (1 / 2 : ℝ))) = Real.log (2 * (1 - u)) := by
              congr 1; ring
            rw [hlog_eq] at hbd
            exact mul_le_mul_of_nonpos_left (by linarith) (by linarith)
      _ = 1 / 2 := hlog_val
  -- `D = ∫ 2 u ℓm - P ≤ 2 A - P = (2 - q) A + J` and `D ≤ 2 A`:
  have hD_le_2AmP : D ≤ 2 * A - P := by
    have hD_split : D = (∫ u in Ioo (0 : ℝ) 1, 2 * u * ℓm u) - P := by
      dsimp only [D, P]
      rw [← integral_sub h2u_ℓm_int h2u_ℓp_int, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      dsimp only [ℓp, ℓm]; rcases le_total 0 (ℓ u) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hle2A : ∫ u in Ioo (0 : ℝ) 1, 2 * u * ℓm u ≤ 2 * A := by
      rw [← hℓm_eq_A, ← integral_const_mul]
      refine setIntegral_mono_on h2u_ℓm_int (hℓm_int.const_mul 2) measurableSet_Ioo fun u hu => ?_
      have hnn : 0 ≤ ℓm u := le_max_right _ _
      nlinarith [hu.2]
    linarith
  have hP_nn : 0 ≤ P :=
    setIntegral_nonneg measurableSet_Ioo fun u hu => mul_nonneg (by linarith [hu.1]) (le_max_right _ _)
  have hD_le_q : D ≤ (2 - q) * A + J := by dsimp only [J]; linarith
  have hD_le_2A : D ≤ 2 * A := by linarith
  -- `x_Z = max(1 - T, 0) ≤ D` via `exp(-ℓ) ≥ 1 - ℓ`:
  have hx_le_D : ∀ T : ℝ, ∫ u in Ioo (0 : ℝ) 1, 2 * (1 - u) * Real.exp (-ℓ u) = T →
      IntegrableOn (fun u => 2 * (1 - u) * Real.exp (-ℓ u)) (Ioo (0 : ℝ) 1) volume →
      max (1 - T) 0 ≤ D := by
    intro T hT hT_int
    have h1_int : IntegrableOn (fun u => 2 * (1 - u) * (1 - ℓ u)) (Ioo (0 : ℝ) 1) volume := by
      have ha : IntegrableOn (fun u : ℝ => 2 * (1 - u)) (Ioo (0 : ℝ) 1) volume :=
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hb : IntegrableOn (fun u => 2 * ℓ u - 2 * u * ℓ u) (Ioo (0 : ℝ) 1) volume :=
        (hint.const_mul 2).sub h2u_ℓ_int
      exact (ha.sub hb).congr_fun (fun u _ => by change 2 * (1 - u) - (2 * ℓ u - 2 * u * ℓ u) = 2 * (1 - u) * (1 - ℓ u); ring) measurableSet_Ioo
    have hle_T : ∫ u in Ioo (0 : ℝ) 1, 2 * (1 - u) * (1 - ℓ u) ≤ T := by
      rw [← hT]
      refine setIntegral_mono_on h1_int hT_int measurableSet_Ioo fun u hu => ?_
      have hexp : 1 - ℓ u ≤ Real.exp (-ℓ u) := by linarith [Real.add_one_le_exp (-ℓ u)]
      exact mul_le_mul_of_nonneg_left hexp (by linarith [hu.2])
    have heval : ∫ u in Ioo (0 : ℝ) 1, 2 * (1 - u) * (1 - ℓ u) = 1 - D := by
      have ha : IntegrableOn (fun u : ℝ => 2 * (1 - u)) (Ioo (0 : ℝ) 1) volume :=
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hb : IntegrableOn (fun u => 2 * ℓ u - 2 * u * ℓ u) (Ioo (0 : ℝ) 1) volume :=
        (hint.const_mul 2).sub h2u_ℓ_int
      have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1, 2 * (1 - u) * (1 - ℓ u) = 2 * (1 - u) - (2 * ℓ u - 2 * u * ℓ u) :=
        fun u _ => by ring
      have h2ell : ∫ u in Ioo (0 : ℝ) 1, 2 * ℓ u = 0 := by rw [integral_const_mul, hmean, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_sub ha hb,
        integral_sub (hint.const_mul 2) h2u_ℓ_int, h2ell, zero_sub]
      have h21 : ∫ u in Ioo (0 : ℝ) 1, 2 * (1 - u) = 1 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u => 2 * u - u ^ 2) (2 * (1 - u)) u := fun u _ =>
          (((hasDerivAt_id u).const_mul 2).sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
        norm_num
      rw [h21]
    exact max_le (by linarith) hD_nn
  exact ⟨hℓm_eq_A, hA_pos, hA_le_q, hA_le_1mq, hJ_nn, hD_nn, hD_half, hD_le_q, hD_le_2A, hx_le_D⟩

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
