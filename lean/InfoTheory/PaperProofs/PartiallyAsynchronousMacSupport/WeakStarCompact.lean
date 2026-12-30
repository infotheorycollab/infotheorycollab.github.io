import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.StepProfiles
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Weak-* Sequential Compactness for Periodic `PhaseProfile`s (Theorem 2)

Provides a self-contained proof of weak-* sequential compactness for `PhaseProfile X` on `[0, 1]`,
avoiding heavy `L^∞ = (L^1)*` Banach–Alaoglu machinery by working with the 1-Lipschitz monotone
cumulative functions `F_k(t) = ∫_0^t p_k(s) ds` on `[0, 1]` and differentiating the uniform limit
via `lintegral_deriv_eq_volume_image_of_monotoneOn`:
1. `lipschitz_monotone_integral_deriv`: if `F` is monotone and 1-Lipschitz on `[0, 1]`, then
   `deriv F ∈ [0, 1]` a.e. on `[0, 1]` and `∫ t in a..b, deriv F t = F b - F a`.
2. `exists_weakStar_subseq_phaseProfile`: every sequence `p : ℕ → PhaseProfile X` has a
   subsequence `φ` and limit `p* : PhaseProfile X` such that
   `∫ t in a..b, (p (φ k)).val t x → ∫ t in a..b, p*.val t x` for all `0 ≤ a ≤ b ≤ 1` and `x : X`.
-/

open scoped BigOperators
open MeasureTheory Filter Topology
open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

set_option maxHeartbeats 400000 in
/-- For a monotone 1-Lipschitz function `F` on `[0, 1]`, `deriv F` lies in `[0, 1]` a.e. on `[0, 1]`,
    is a.e. strongly measurable on `[0, 1]`, and `∫ t in a..b, deriv F t = F b - F a`
    for all `0 ≤ a ≤ b ≤ 1`. -/
theorem lipschitz_monotone_integral_deriv {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Icc 0 1))
    (hlip : LipschitzOnWith 1 F (Set.Icc 0 1)) :
    (∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ deriv F t ∧ deriv F t ≤ 1) ∧
    AEStronglyMeasurable (deriv F) (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ∫ t in a..b, deriv F t = F b - F a) := by
  have hac : AbsolutelyContinuousOnInterval F 0 1 := by
    have hlip' : LipschitzOnWith 1 F (Set.uIcc (0 : ℝ) 1) := by
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hlip'.absolutelyContinuousOnInterval
  have hae_diff : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 → DifferentiableAt ℝ F t := by
    have h := hac.ae_differentiableAt
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
  have hderiv_bounds : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ F t → 0 ≤ deriv F t ∧ deriv F t ≤ 1 := by
    intro t ht hdiff
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hnonneg : 0 ≤ deriv F t := by
      have hd := hdiff.hasDerivAt
      -- Slope `(F (t + h) - F t) / h ≥ 0` for small `h > 0`
      have hslope : Tendsto (fun h : ℝ => (F (t + h) - F t) / h) (𝓝[>] 0) (𝓝 (deriv F t)) := by
        have := hd.tendsto_slope_zero_right
        simpa [smul_eq_mul, div_eq_inv_mul] using this
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith [ht.2] : (0 : ℝ) < 1 - t)] with h hh
      refine div_nonneg (sub_nonneg.mpr (hmono ⟨ht.1.le, ht.2.le⟩ ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩ (by linarith [hh.1]))) hh.1.le
    have hle1 : deriv F t ≤ 1 := by
      have hd := hdiff.hasDerivAt
      have hslope : Tendsto (fun h : ℝ => (F (t + h) - F t) / h) (𝓝[>] 0) (𝓝 (deriv F t)) := by
        have := hd.tendsto_slope_zero_right
        simpa [smul_eq_mul, div_eq_inv_mul] using this
      refine le_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith [ht.2] : (0 : ℝ) < 1 - t)] with h hh
      rw [div_le_one hh.1]
      have hdist := hlip.dist_le_mul (t + h) ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩ t ⟨ht.1.le, ht.2.le⟩
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_left] at hdist
      rw [abs_of_pos hh.1] at hdist
      exact le_trans (le_abs_self _) hdist
    exact ⟨hnonneg, hle1⟩
  have hae_bounds : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ deriv F t ∧ deriv F t ≤ 1 := by
    have hne01 : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 ∧ t ≠ 1 := by
      have h0 : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      have h1 : ∀ᵐ (t : ℝ) ∂volume, t ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [h0, h1] with t ht0 ht1
      exact ⟨ht0, ht1⟩
    filter_upwards [hae_diff, hne01] with t hdiff ⟨h0, h1⟩ ht
    exact hderiv_bounds t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩ (hdiff ht)
  let Fext : ℝ → ℝ := fun t => F (max 0 (min 1 t))
  have hFext_cont : Continuous Fext := by
    have hclamp_cont : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hmaps : ∀ t : ℝ, max (0 : ℝ) (min 1 t) ∈ Set.Icc (0 : ℝ) 1 := fun t =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    exact hlip.continuousOn.comp_continuous hclamp_cont hmaps
  have hmeas01 : AEStronglyMeasurable (deriv F) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k : ℕ => fun t : ℝ => (Fext (t + 1 / ((k : ℝ) + 1)) - Fext t) * ((k : ℝ) + 1))
      (fun k => ((hFext_cont.comp (continuous_id.add continuous_const)).sub hFext_cont).mul continuous_const
        |>.aestronglyMeasurable) ?_
    have hne1 : ∀ᵐ (t : ℝ) ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_diff,
      ae_restrict_of_ae hne1] with t ht hdiff ht1
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
    have hd := (hdiff ⟨ht.1.le, ht.2⟩).hasDerivAt.tendsto_slope_zero_right
    have hseq : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun k => show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    have hlim := hd.comp hseq
    refine hlim.congr' ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - t))
    filter_upwards [Filter.eventually_ge_atTop K] with k hk
    have hstep : 1 / ((k : ℝ) + 1) < 1 - t := by
      have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
      have h1 : 1 / (1 - t) < (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ h1t).mp h1; linarith
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have htk01 : t + 1 / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.1, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity], by linarith⟩
    have hFe1 : Fext t = F t := by dsimp [Fext]; rw [min_eq_right ht01.2, max_eq_right ht01.1]
    have hFe2 : Fext (t + 1 / ((k : ℝ) + 1)) = F (t + 1 / ((k : ℝ) + 1)) := by
      dsimp [Fext]; rw [min_eq_right htk01.2, max_eq_right htk01.1]
    simp only [Function.comp_apply, slope_def_field, hFe1, hFe2, vsub_eq_sub, smul_eq_mul]
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
  refine ⟨hae_bounds, hmeas01, fun a b ha hab hb => ?_⟩
  -- Pick a measurable null superset `N` of the non-differentiability set in `[0, 1]`,
  -- and let `s = Icc a b \ N` (measurable, full measure in `Icc a b`, `F` differentiable on `s`).
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_diff)
  let s : Set ℝ := Set.Icc a b \ N
  have hs_meas : MeasurableSet s := measurableSet_Icc.diff hN_meas
  have hs_sub : s ⊆ Set.Icc a b := Set.diff_subset
  have hs_sub01 : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha hb
  have hs_diff : ∀ t ∈ s, DifferentiableAt ℝ F t := fun t ht => by
    by_contra hnd
    exact ht.2 (hN_sub (fun h => hnd (h (hs_sub01 ht.1))))
  have hnull : volume (Set.Icc a b \ s) = 0 := by
    have hsub : Set.Icc a b \ s ⊆ N := by
      intro t ⟨ht, hns⟩; by_contra htN; exact hns ⟨ht, htN⟩
    exact measure_mono_null hsub hN_null
  have hvol_diff : volume (F '' (Set.Icc a b \ s)) = 0 := by
    rw [← MeasureTheory.hausdorffMeasure_real] at hnull ⊢
    have hsub_diff : Set.Icc a b \ s ⊆ Set.Icc (0 : ℝ) 1 := Set.Subset.trans Set.sdiff_subset hs_sub01
    have hle := (hlip.mono hsub_diff).hausdorffMeasure_image_le (d := 1) zero_le_one
    rw [hnull] at hle; simpa using hle
  have hvol_Icc : volume (F '' Set.Icc a b) = ENNReal.ofReal (F b - F a) := by
    have himg : F '' Set.Icc a b = Set.Icc (F a) (F b) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨hmono (hs_sub01 ⟨le_rfl, hab⟩) (hs_sub01 ht) ht.1,
               hmono (hs_sub01 ht) (hs_sub01 ⟨hab, le_rfl⟩) ht.2⟩
      · exact intermediate_value_Icc hab (hlip.continuousOn.mono hs_sub01)
    rw [himg, Real.volume_Icc]
  have hvol_s : volume (F '' s) = ENNReal.ofReal (F b - F a) := by
    apply le_antisymm
    · rw [← hvol_Icc]; exact measure_mono (Set.image_mono hs_sub)
    · rw [← hvol_Icc]
      have hunion : F '' Set.Icc a b ⊆ F '' s ∪ F '' (Set.Icc a b \ s) := by
        rw [← Set.image_union]; exact Set.image_mono (by intro t ht; by_cases h : t ∈ s <;> simp [h, ht])
      calc volume (F '' Set.Icc a b) ≤ volume (F '' s ∪ F '' (Set.Icc a b \ s)) := measure_mono hunion
        _ ≤ volume (F '' s) + volume (F '' (Set.Icc a b \ s)) := measure_union_le _ _
        _ = volume (F '' s) := by rw [hvol_diff, add_zero]
  have hlint : ∫⁻ t in s, ENNReal.ofReal (deriv F t) ∂volume = ENNReal.ofReal (F b - F a) := by
    rw [← hvol_s]
    exact lintegral_deriv_eq_volume_image_of_monotoneOn hs_meas
      (fun t ht => (hs_diff t ht).hasDerivAt.hasDerivWithinAt) (hmono.mono (Set.Subset.trans hs_sub hs_sub01))
  -- Convert `∫⁻ t in s, ofReal (deriv F t)` to `∫ t in a..b, deriv F t`!
  have hlint_Ioc : ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (deriv F t) ∂volume = ENNReal.ofReal (F b - F a) := by
    have h1 : volume.restrict s = volume.restrict (Set.Icc a b) :=
      Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hs_sub], hnull⟩)
    rw [← hlint, h1, Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
  have hint : IntegrableOn (deriv F) (Set.Ioc a b) volume := by
    have hmeas : AEStronglyMeasurable (deriv F) (volume.restrict (Set.Ioc a b)) :=
      hmeas01.mono_set (Set.Ioc_subset_Ioc ha hb)
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_bounds] with t ht hbd
    have h01 := hbd (hs_sub01 ⟨ht.1.le, ht.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg h01.1]
    exact h01.2
  rw [intervalIntegral.integral_of_le hab]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] deriv F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_bounds] with t ht hbd
    exact (hbd (hs_sub01 ⟨ht.1.le, ht.2⟩)).1
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable, hlint_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hmono (hs_sub01 ⟨le_rfl, hab⟩) (hs_sub01 ⟨hab, le_rfl⟩) hab))]

set_option maxHeartbeats 800000 in
/-- Weak-* sequential compactness for `PhaseProfile X`:
    every sequence `p : ℕ → PhaseProfile X` has a strictly increasing subsequence `φ` and a limit
    `p* : PhaseProfile X` such that `∫ t in a..b, (p (φ k)).val t x → ∫ t in a..b, p*.val t x`
    for all `0 ≤ a ≤ b ≤ 1` and all `x : X`. -/
theorem exists_weakStar_subseq_phaseProfile {X : Type*} [Fintype X] [Nonempty X]
    (p : ℕ → PhaseProfile X) :
    ∃ (φ : ℕ → ℕ) (pstar : PhaseProfile X), StrictMono φ ∧
      ∀ (x : X) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
        Tendsto (fun k => ∫ t in a..b, ((p (φ k)).val t).pmf x) atTop
          (𝓝 (∫ t in a..b, (pstar.val t).pmf x)) := by
  have hint : ∀ (k : ℕ) (x : X) (u v : ℝ),
      IntervalIntegrable (fun s => ((p k).val s).pmf x) volume u v := fun k x u v =>
    (IntegrableOn.of_bound (s := Set.uIcc u v) (by simp [Set.uIcc, Real.volume_Icc])
      ((p k).measurable x).aestronglyMeasurable 1
      (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (((p k).val s).nonneg x)]
        exact le_trans (Finset.single_le_sum (fun y _ => ((p k).val s).nonneg y) (Finset.mem_univ x))
          ((p k).val s).sum_one.le)).intervalIntegrable
  have hlip_k : ∀ (k : ℕ) (x : X) (t₁ t₂ : ℝ),
      |(∫ s in (0 : ℝ)..t₁, ((p k).val s).pmf x) - (∫ s in (0 : ℝ)..t₂, ((p k).val s).pmf x)| ≤
        |t₁ - t₂| := fun k x t₁ t₂ => by
    have hsub : (∫ s in (0 : ℝ)..t₁, ((p k).val s).pmf x) -
        (∫ s in (0 : ℝ)..t₂, ((p k).val s).pmf x) =
        ∫ s in t₂..t₁, ((p k).val s).pmf x :=
      intervalIntegral.integral_interval_sub_left (hint k x 0 t₁) (hint k x 0 t₂)
    rw [hsub]
    rcases le_total t₂ t₁ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs hle) ?_
      have hle1 : ∫ s in t₂..t₁, |((p k).val s).pmf x| ≤ ∫ _s in t₂..t₁, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hle (hint k x _ _).abs intervalIntegrable_const fun s _ => ?_
        rw [abs_of_nonneg (((p k).val s).nonneg x)]
        exact le_trans (Finset.single_le_sum (fun y _ => ((p k).val s).nonneg y) (Finset.mem_univ x))
          ((p k).val s).sum_one.le
      simpa using hle1
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos (sub_nonpos.mpr hle)]
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs hle) ?_
      have hle1 : ∫ s in t₁..t₂, |((p k).val s).pmf x| ≤ ∫ _s in t₁..t₂, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hle (hint k x _ _).abs intervalIntegrable_const fun s _ => ?_
        rw [abs_of_nonneg (((p k).val s).nonneg x)]
        exact le_trans (Finset.single_le_sum (fun y _ => ((p k).val s).nonneg y) (Finset.mem_univ x))
          ((p k).val s).sum_one.le
      simpa using hle1
  let F : ℕ → BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) (X → ℝ) := fun k =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t x => ∫ s in (0 : ℝ)..(t : ℝ), ((p k).val s).pmf x,
        continuous_pi fun x =>
          LipschitzWith.continuous (K := 1) fun t₁ t₂ => by
            rw [edist_dist, edist_dist]; simp only [ENNReal.coe_one, one_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
            exact hlip_k k x t₁ t₂⟩
  -- Use Arzelà–Ascoli to extract a uniformly convergent subsequence `F (φ k) → G`!
  let Kset : Set (X → ℝ) := Set.pi Set.univ fun _ : X => Set.Icc (0 : ℝ) 1
  have hKset_compact : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hF_mem : ∀ k (t : Set.Icc (0 : ℝ) 1), F k t ∈ Kset := fun k t x _ => by
    dsimp only [F, BoundedContinuousFunction.mkOfCompact]
    constructor
    · exact intervalIntegral.integral_nonneg t.2.1 fun s _ => ((p k).val s).nonneg x
    · calc ∫ s in (0 : ℝ)..(t : ℝ), ((p k).val s).pmf x
          ≤ ∫ _s in (0 : ℝ)..(t : ℝ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on t.2.1 (hint k x 0 t) intervalIntegrable_const fun s _ =>
              le_trans (Finset.single_le_sum (fun y _ => ((p k).val s).nonneg y) (Finset.mem_univ x))
                ((p k).val s).sum_one.le
        _ = (t : ℝ) := by simp
        _ ≤ 1 := t.2.2
  have hF_equi : Equicontinuous ((↑) : Set.range F → Set.Icc (0 : ℝ) 1 → (X → ℝ)) := by
    intro t₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun t ht ⟨_, ⟨k, rfl⟩⟩ => ?_⟩
    rw [dist_pi_lt_iff hε]
    intro x
    rw [Real.dist_eq]
    have hle := hlip_k k x t₀ t
    have hlt : |(t₀ : ℝ) - (t : ℝ)| < ε := by
      rw [abs_sub_comm]; simpa [Subtype.dist_eq, Real.dist_eq] using ht
    exact lt_of_le_of_lt hle hlt
  have hrel_compact : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli Kset hKset_compact (Set.range F)
      (by rintro _ t ⟨k, rfl⟩; exact hF_mem k t) hF_equi
  obtain ⟨G, _, φ, hφ_mono, hφ_lim⟩ := hrel_compact.isSeqCompact (fun k => subset_closure (Set.mem_range_self k))
  -- Define `Gx x t = G ⟨max 0 (min 1 t), ...⟩ x` on `ℝ`
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun t => ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let Gx : X → ℝ → ℝ := fun x t => G (clamp t) x
  have hGx_lim : ∀ (x : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      Tendsto (fun k => ∫ s in (0 : ℝ)..t, ((p (φ k)).val s).pmf x) atTop (𝓝 (Gx x t)) := by
    intro x t ht
    have heval_pt : Continuous (fun f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) (X → ℝ) => f ⟨t, ht⟩) :=
      continuous_iff_continuousAt.mpr fun f => Metric.continuousAt_iff.mpr fun ε hε =>
        ⟨ε, hε, fun g hfg => lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)) hfg⟩
    have heval : Continuous (fun f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) (X → ℝ) => f ⟨t, ht⟩ x) :=
      (continuous_apply x).comp heval_pt
    have hlim := (heval.tendsto G).comp hφ_lim
    have hclamp_eq : clamp t = ⟨t, ht⟩ := Subtype.ext (by dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1])
    dsimp only [Gx]; rw [hclamp_eq]
    exact hlim
  have hGx_mono : ∀ x : X, MonotoneOn (Gx x) (Set.Icc 0 1) := by
    intro x a ha b hb hab
    exact le_of_tendsto_of_tendsto (hGx_lim x a ha) (hGx_lim x b hb) (Eventually.of_forall fun k => by
      have hsub : (∫ s in (0 : ℝ)..b, ((p (φ k)).val s).pmf x) -
          (∫ s in (0 : ℝ)..a, ((p (φ k)).val s).pmf x) =
          ∫ s in a..b, ((p (φ k)).val s).pmf x :=
        intervalIntegral.integral_interval_sub_left (hint (φ k) x 0 b) (hint (φ k) x 0 a)
      have hnn : 0 ≤ ∫ s in a..b, ((p (φ k)).val s).pmf x :=
        intervalIntegral.integral_nonneg hab fun s _ => ((p (φ k)).val s).nonneg x
      linarith)
  have hGx_lip : ∀ x : X, LipschitzOnWith 1 (Gx x) (Set.Icc 0 1) := by
    intro x a ha b hb
    rw [edist_dist, edist_dist]; simp only [ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hlim_sub : Tendsto (fun k => |(∫ s in (0 : ℝ)..a, ((p (φ k)).val s).pmf x) -
        (∫ s in (0 : ℝ)..b, ((p (φ k)).val s).pmf x)|) atTop (𝓝 |Gx x a - Gx x b|) :=
      ((hGx_lim x a ha).sub (hGx_lim x b hb)).abs
    exact le_of_tendsto hlim_sub (Eventually.of_forall fun k => hlip_k (φ k) x a b)
  have hGx_sum : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ x : X, Gx x t = t := by
    intro t ht
    have hlim_sum : Tendsto (fun k => ∑ x : X, ∫ s in (0 : ℝ)..t, ((p (φ k)).val s).pmf x) atTop
        (𝓝 (∑ x : X, Gx x t)) := by
      have hrec : ∀ S : Finset X,
          Tendsto (fun k => ∑ x ∈ S, ∫ s in (0 : ℝ)..t, ((p (φ k)).val s).pmf x) atTop
            (𝓝 (∑ x ∈ S, Gx x t)) := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simpa using tendsto_const_nhds
        | insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hGx_lim a t ht).add ih
      exact hrec Finset.univ
    have hconst : ∀ k, ∑ x : X, ∫ s in (0 : ℝ)..t, ((p (φ k)).val s).pmf x = t := fun k => by
      have hsum_int : ∀ S : Finset X,
          ∑ x ∈ S, ∫ s in (0 : ℝ)..t, ((p (φ k)).val s).pmf x =
            ∫ s in (0 : ℝ)..t, ∑ x ∈ S, ((p (φ k)).val s).pmf x := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [ih]
          have hS_int : IntervalIntegrable (fun s => ∑ x ∈ S, ((p (φ k)).val s).pmf x) volume 0 t := by
            convert IntervalIntegrable.sum S fun x _ => hint (φ k) x 0 t using 1
            ext s; simp
          exact (intervalIntegral.integral_add (hint (φ k) a 0 t) hS_int).symm
      rw [hsum_int Finset.univ]
      have h1 : ∀ s, ∑ x : X, ((p (φ k)).val s).pmf x = 1 := fun s => ((p (φ k)).val s).sum_one
      simp_rw [h1]; simp
    simp_rw [hconst] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  -- Differentiate each `Gx x` on `[0, 1]` and package into a 1-periodic `PhaseProfile X`!
  have hFTC := fun x : X => lipschitz_monotone_integral_deriv (hGx_mono x) (hGx_lip x)
  have hae_sum1 : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 → ∑ x : X, deriv (Gx x) t = 1 := by
    have hae_diff_all : ∀ᵐ t ∂volume, ∀ x : X, t ∈ Set.Icc (0 : ℝ) 1 → DifferentiableAt ℝ (Gx x) t := by
      rw [ae_all_iff]
      intro x
      have hac : AbsolutelyContinuousOnInterval (Gx x) 0 1 := by
        have hlip' : LipschitzOnWith 1 (Gx x) (Set.uIcc (0 : ℝ) 1) := by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact hGx_lip x
        exact hlip'.absolutelyContinuousOnInterval
      have h := hac.ae_differentiableAt
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    filter_upwards [hae_diff_all] with t hdiff ht
    have hd_each : ∀ x : X, HasDerivAt (Gx x) (deriv (Gx x) t) t := fun x =>
      (hdiff x ⟨ht.1.le, ht.2.le⟩).hasDerivAt
    have hd_sum : HasDerivAt (fun s => ∑ x : X, Gx x s) (∑ x : X, deriv (Gx x) t) t :=
      HasDerivAt.fun_sum fun x _ => hd_each x
    have hd_id : HasDerivAt (fun s => ∑ x : X, Gx x s) 1 t := by
      refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact hGx_sum s hs
    exact hd_sum.unique hd_id
  -- Pick a strictly `Measurable` representative `gx x` of `deriv (Gx x)` on `(0, 1]`!
  let gx : X → ℝ → ℝ := fun x => (hFTC x).2.1.aemeasurable.mk (deriv (Gx x))
  have hgx_meas : ∀ x : X, Measurable (gx x) := fun x => (hFTC x).2.1.aemeasurable.measurable_mk
  have hgx_ae : ∀ x : X, deriv (Gx x) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] gx x :=
    fun x => (hFTC x).2.1.aemeasurable.ae_eq_mk
  -- Define `pstar : PhaseProfile X` using `t - ⌊t⌋ ∈ [0, 1)`
  have hmeas_fract : Measurable (Int.fract : ℝ → ℝ) :=
    measurable_id.sub ((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp Int.floor_mono.measurable)
  let raw : ℝ → X → ℝ := fun t x => gx x (Int.fract t)
  let good : ℝ → Prop := fun t => (∀ x : X, 0 ≤ raw t x) ∧ ∑ x : X, raw t x = 1
  have hgood_meas : MeasurableSet {t : ℝ | good t} := by
    have hraw_meas : ∀ x : X, Measurable (fun t => raw t x) := fun x =>
      (hgx_meas x).comp hmeas_fract
    have h1 : MeasurableSet {t : ℝ | ∀ x : X, 0 ≤ raw t x} := by
      have : {t : ℝ | ∀ x : X, 0 ≤ raw t x} = ⋂ x : X, {t : ℝ | 0 ≤ raw t x} := by ext t; simp
      rw [this]
      exact MeasurableSet.iInter fun x => measurableSet_le measurable_const (hraw_meas x)
    exact h1.inter (measurableSet_eq_fun (Finset.measurable_sum _ fun x _ => hraw_meas x) measurable_const)
  let pstar : PhaseProfile X :=
    { val := fun t =>
        if h : good t then
          { pmf := fun x => raw t x
            nonneg := h.1
            sum_one := h.2 }
        else (ProbDist.uniform : ProbDist X)
      measurable := fun x => by
        have hraw_meas : Measurable (fun t => raw t x) := (hgx_meas x).comp hmeas_fract
        have heq : (fun t => (if h : good t then ({ pmf := fun x => raw t x, nonneg := h.1, sum_one := h.2 } : ProbDist X)
            else (ProbDist.uniform : ProbDist X)).pmf x) =
            fun t => if t ∈ {t : ℝ | good t} then raw t x else (ProbDist.uniform : ProbDist X).pmf x := by
          funext t; by_cases ht : good t <;> simp [ht]
        rw [heq]
        exact hraw_meas.piecewise hgood_meas measurable_const
      periodic := fun t => by
        have hf : Int.fract (t + 1) = Int.fract t := Int.fract_add_one t
        have hraw_eq : raw (t + 1) = raw t := by funext x; dsimp [raw]; rw [hf]
        have hgood_eq : good (t + 1) ↔ good t := by dsimp [good]; rw [hraw_eq]
        by_cases ht : good t
        · have ht1 : good (t + 1) := hgood_eq.mpr ht
          rw [dif_pos ht1, dif_pos ht]
          congr 1
        · have ht1 : ¬ good (t + 1) := mt hgood_eq.mp ht
          rw [dif_neg ht1, dif_neg ht] }
  refine ⟨φ, pstar, hφ_mono, fun x a b ha hab hb => ?_⟩
  -- On `(0, 1]`, `pstar.val t = raw t = gx · t = deriv (Gx ·) t` a.e., so `∫ a..b pstar = Gx x b - Gx x a`!
  have hae_gx_all : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ y : X, deriv (Gx y) t = gx y t := by
    rw [ae_all_iff]; exact hgx_ae
  have hae_good : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), (pstar.val t).pmf x = deriv (Gx x) t := by
    have hae_nn : ∀ᵐ t ∂volume, ∀ y : X, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ deriv (Gx y) t := by
      rw [ae_all_iff]; intro y
      filter_upwards [(hFTC y).1] with t ht hmem using (ht hmem).1
    have hne1 : ∀ᵐ (t : ℝ) ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_gx_all, ae_restrict_of_ae hae_nn,
      ae_restrict_of_ae hae_sum1, ae_restrict_of_ae hne1] with t ht hgx hnn hsum ht1
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht_oo.1.le, ht_oo.2⟩
    have hg : good t := ⟨fun y => by dsimp [raw]; rw [hfr, ← hgx y]; exact hnn y ⟨ht.1.le, ht.2⟩,
      by dsimp [raw]; simp_rw [hfr, ← hgx]; exact hsum ht_oo⟩
    dsimp only [pstar]; rw [dif_pos hg]; dsimp only [raw]; rw [hfr, ← hgx x]
  have hpstar_int : ∫ t in a..b, (pstar.val t).pmf x = Gx x b - Gx x a := by
    rw [← (hFTC x).2.2 a b ha hab hb]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact MeasureTheory.integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc ha hb) hae_good)
  rw [hpstar_int]
  have hsub_lim : Tendsto (fun k => (∫ s in (0 : ℝ)..b, ((p (φ k)).val s).pmf x) -
      (∫ s in (0 : ℝ)..a, ((p (φ k)).val s).pmf x)) atTop (𝓝 (Gx x b - Gx x a)) :=
    (hGx_lim x b ⟨le_trans ha hab, hb⟩).sub (hGx_lim x a ⟨ha, le_trans hab hb⟩)
  refine hsub_lim.congr fun k => ?_
  exact intervalIntegral.integral_interval_sub_left (hint (φ k) x 0 b) (hint (φ k) x 0 a)

/-! ### `L¹` Convergence of Equal-Cell Averages on `[0, 1]` -/

/-- Equal-cell average of a real function `f` on `n` cells `[j / n, (j + 1) / n)`. -/
noncomputable def cellAvgVal (n : ℕ) (f : ℝ → ℝ) (j : Fin n) : ℝ :=
  (n : ℝ) * ∫ t in ((j.val : ℝ) / (n : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (n : ℝ)), f t

/-- Piecewise-constant equal-cell averaging operator `P_n f` on `ℝ` (1-periodic). -/
noncomputable def cellAvgFn (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  cellAvgVal n f (stepIdx n hn t)

/-- `L¹([0, 1])` convergence of equal-cell averages: for any measurable bounded function
    `f : ℝ → ℝ` on `[0, 1]`, `∫ t in 0..1, |cellAvgFn n hn f t - f t| → 0` as `n → ∞`. -/
theorem cellAvgFn_L1_tendsto {f : ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ t, |f t| ≤ M) :
    ∀ ε > 0, ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
      ∫ t in (0 : ℝ)..1, |cellAvgFn n hn f t - f t| ≤ ε := by
  intro ε hε
  -- Approximate `f * 1_{Ioc 0 1}` in `L¹(volume)` by a compactly supported continuous `g`!
  let fcut : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) f
  have hfcut_int : Integrable fcut volume := by
    refine (IntegrableOn.of_bound measure_Ioc_lt_top hf_meas.aestronglyMeasurable M
      (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hf_bd t)).integrable_indicator measurableSet_Ioc
  obtain ⟨g, _, hg_dist, hg_cont, _⟩ := hfcut_int.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 3)
  have hg_Ioc : ∫ t in (0 : ℝ)..1, |f t - g t| ≤ ε / 3 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, |f t - g t| = ∫ t in Set.Ioc (0 : ℝ) 1, ‖fcut t - g t‖ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp [fcut, ht, Real.norm_eq_abs]
    rw [h1]
    have h2 : ∫ t in Set.Ioc (0 : ℝ) 1, ‖fcut t - g t‖ ≤ ∫ t, ‖fcut t - g t‖ ∂volume :=
      setIntegral_le_integral (hfcut_int.sub (by
        -- `g` is integrable since `HasCompactSupport` + `Continuous` (actually `hg_dist` came from `exists_hasCompactSupport_integral_sub_le`!)
        exact Continuous.integrable_of_hasCompactSupport hg_cont ‹HasCompactSupport g›)).norm
        (ae_of_all _ fun _ => norm_nonneg _)
    linarith
  -- Uniform continuity of `g` on compact `[0, 1]` gives `δ > 0` with `|x - y| < δ → |g x - g y| < ε / 3`!
  have hg_uc : UniformContinuousOn g (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  obtain ⟨δ, hδ, hg_δ⟩ := hg_uc (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max 1 N, fun n hn hnN => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n_lt : 1 / (n : ℝ) < δ := by
    have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_right 1 N) hnN)
    rw [div_lt_iff₀ hn_pos]; have := (div_lt_iff₀ hδ).mp h1; linarith
  -- Integrability helpers on `[0, 1]`
  have hint_f : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    (IntegrableOn.of_bound (s := Set.uIcc a b) (by simp [Set.uIcc, Real.volume_Icc])
      hf_meas.aestronglyMeasurable M
      (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hf_bd t)).intervalIntegrable
  have hint_g : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    hg_cont.intervalIntegrable a b
  have hint_step : ∀ (h : ℝ → ℝ) (a b : ℝ), IntervalIntegrable (cellAvgFn n hn h) volume a b := fun h a b => by
    let B := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => |cellAvgVal n h j|)
    have hmeas : Measurable (cellAvgFn n hn h) :=
      (measurable_of_countable (cellAvgVal n h)).comp (stepIdx_measurable n hn)
    refine (IntegrableOn.of_bound (s := Set.uIcc a b) (by simp [Set.uIcc, Real.volume_Icc])
      hmeas.aestronglyMeasurable B (ae_of_all _ fun t => ?_)).intervalIntegrable
    rw [Real.norm_eq_abs]; exact Finset.le_sup' (f := fun j : Fin n => |cellAvgVal n h j|) (Finset.mem_univ _)
  -- Step 1: `∫ 0..1 |cellAvgFn n hn f - cellAvgFn n hn g| ≤ ∫ 0..1 |f - g| ≤ ε / 3`
  have hcontr : ∫ t in (0 : ℝ)..1, |cellAvgFn n hn f t - cellAvgFn n hn g t| ≤ ε / 3 := by
    have hstep_eq : ∫ t in (0 : ℝ)..1, |cellAvgFn n hn f t - cellAvgFn n hn g t| =
        (1 / (n : ℝ)) * ∑ j : Fin n, |cellAvgVal n f j - cellAvgVal n g j| := by
      have h := stepIdx_integral_affine hn (fun j _ => |cellAvgVal n f j - cellAvgVal n g j|) 0 (θ := 0) le_rfl zero_le_one
      simp only [Int.cast_zero, add_zero, zero_div, sub_zero, one_mul, zero_mul] at h
      exact h
    rw [hstep_eq]
    have hcell_le : ∀ j : Fin n,
        (1 / (n : ℝ)) * |cellAvgVal n f j - cellAvgVal n g j| ≤
          ∫ t in ((j.val : ℝ) / (n : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (n : ℝ)), |f t - g t| := fun j => by
      dsimp only [cellAvgVal]
      rw [← mul_sub, abs_mul, abs_of_pos hn_pos, ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul,
        ← intervalIntegral.integral_sub (hint_f _ _) (hint_g _ _)]
      exact intervalIntegral.abs_integral_le_integral_abs (div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le)
    rw [Finset.mul_sum]
    calc ∑ j : Fin n, (1 / (n : ℝ)) * |cellAvgVal n f j - cellAvgVal n g j|
        ≤ ∑ j : Fin n, ∫ t in ((j.val : ℝ) / (n : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (n : ℝ)), |f t - g t| :=
          Finset.sum_le_sum fun j _ => hcell_le j
      _ = ∫ t in (0 : ℝ)..1, |f t - g t| :=
          (intervalIntegral_split_cells hn (fun t => |f t - g t|) fun j => ((hint_f _ _).sub (hint_g _ _)).abs).symm
      _ ≤ ε / 3 := hg_Ioc
  -- Step 2: `∫ 0..1 |cellAvgFn n hn g - g| ≤ ε / 3` by uniform continuity of `g` on `[0, 1]`!
  have hg_cell : ∫ t in (0 : ℝ)..1, |cellAvgFn n hn g t - g t| ≤ ε / 3 := by
    rw [intervalIntegral_split_cells hn (fun t => |cellAvgFn n hn g t - g t|)
      fun j => ((hint_step g _ _).sub (hint_g _ _)).abs]
    have hcell : ∀ j : Fin n,
        ∫ t in ((j.val : ℝ) / (n : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (n : ℝ)), |cellAvgFn n hn g t - g t| ≤
          (1 / (n : ℝ)) * (ε / 3) := fun j => by
      let a := (j.val : ℝ) / (n : ℝ)
      let b := ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)
      have hab : a ≤ b := div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
      have hsub : b - a = 1 / (n : ℝ) := by dsimp [a, b]; push_cast; rw [← sub_div]; ring
      have hae : ∀ᵐ t ∂volume, t ∈ Set.Icc a b → |cellAvgFn n hn g t - g t| ≤ ε / 3 := by
        have hneb : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
        filter_upwards [hneb] with t htb ht
        have hidx : stepIdx n hn t = j := by
          have := stepIdx_of_Ico hn (k := (j.val : ℤ))
            (by dsimp only [a] at ht; push_cast; exact ht.1)
            (by have : (((j.val : ℤ) + 1 : ℤ) : ℝ) / (n : ℝ) = b := by dsimp [b]; push_cast; rfl
                rw [this]; exact lt_of_le_of_ne ht.2 htb)
          rw [this]; apply Fin.ext; dsimp only
          rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)]; simp
        dsimp only [cellAvgFn]; rw [hidx]
        dsimp only [cellAvgVal]
        have hgt_eq : g t = (n : ℝ) * ∫ _s in a..b, g t := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hsub]; field_simp [hn_pos.ne']
        rw [hgt_eq, ← mul_sub, ← intervalIntegral.integral_sub (hint_g a b) intervalIntegrable_const,
          abs_mul, abs_of_pos hn_pos]
        have h1 : |∫ s in a..b, (g s - g t)| ≤ ∫ s in a..b, |g s - g t| :=
          intervalIntegral.abs_integral_le_integral_abs hab
        have h2 : ∫ s in a..b, |g s - g t| ≤ ∫ _s in a..b, (ε / 3) := by
          refine intervalIntegral.integral_mono_on hab ((hint_g a b).sub intervalIntegrable_const).abs
            intervalIntegrable_const fun s hs => ?_
          have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hs.1,
            le_trans hs.2 (div_le_one_of_le₀ (by exact_mod_cast (by omega : j.val + 1 ≤ n)) hn_pos.le)⟩
          have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ht.1,
            le_trans ht.2 (div_le_one_of_le₀ (by exact_mod_cast (by omega : j.val + 1 ≤ n)) hn_pos.le)⟩
          have hdist : dist s t < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hsub, h1n_lt]
          exact (hg_δ s hs01 t ht01 hdist).le
        rw [intervalIntegral.integral_const, smul_eq_mul, hsub] at h2
        have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hn_pos.le
        field_simp [hn_pos.ne'] at h3 ⊢; linarith
      calc ∫ t in a..b, |cellAvgFn n hn g t - g t|
          ≤ ∫ _t in a..b, (ε / 3) :=
            intervalIntegral.integral_mono_ae_restrict hab (((hint_step g a b).sub (hint_g a b)).abs)
              intervalIntegrable_const (by
                filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae] with t hmem ht
                exact ht hmem)
        _ = (1 / (n : ℝ)) * (ε / 3) := by rw [intervalIntegral.integral_const, smul_eq_mul, hsub]
    calc ∑ j : Fin n, ∫ t in ((j.val : ℝ) / (n : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (n : ℝ)), |cellAvgFn n hn g t - g t|
        ≤ ∑ _j : Fin n, (1 / (n : ℝ)) * (ε / 3) := Finset.sum_le_sum fun j _ => hcell j
      _ = ε / 3 := by simp [hn_pos.ne']
  -- Step 3: Triangle inequality!
  have htri : ∫ t in (0 : ℝ)..1, |cellAvgFn n hn f t - f t| ≤
      (∫ t in (0 : ℝ)..1, |cellAvgFn n hn f t - cellAvgFn n hn g t|) +
      (∫ t in (0 : ℝ)..1, |cellAvgFn n hn g t - g t|) +
      (∫ t in (0 : ℝ)..1, |f t - g t|) := by
    rw [← intervalIntegral.integral_add (((hint_step f 0 1).sub (hint_step g 0 1)).abs)
          (((hint_step g 0 1).sub (hint_g 0 1)).abs),
        ← intervalIntegral.integral_add ((((hint_step f 0 1).sub (hint_step g 0 1)).abs).add
          (((hint_step g 0 1).sub (hint_g 0 1)).abs)) (((hint_f 0 1).sub (hint_g 0 1)).abs)]
    refine intervalIntegral.integral_mono_on (by norm_num) (((hint_step f 0 1).sub (hint_f 0 1)).abs)
      ((((hint_step f 0 1).sub (hint_step g 0 1)).abs).add (((hint_step g 0 1).sub (hint_g 0 1)).abs)
        |>.add (((hint_f 0 1).sub (hint_g 0 1)).abs)) fun t _ => ?_
    have h1 : cellAvgFn n hn f t - f t =
        (cellAvgFn n hn f t - cellAvgFn n hn g t) + ((cellAvgFn n hn g t - g t) - (f t - g t)) := by ring
    rw [h1]
    have h2 := abs_add_le (cellAvgFn n hn f t - cellAvgFn n hn g t) ((cellAvgFn n hn g t - g t) - (f t - g t))
    have h3 := abs_sub (cellAvgFn n hn g t - g t) (f t - g t)
    linarith
  linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
