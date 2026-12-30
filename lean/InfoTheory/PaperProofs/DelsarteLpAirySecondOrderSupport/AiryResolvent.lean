import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryBasis
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The Hilbert–Schmidt Resolvent Operator of the Dirichlet Airy Operator

This module constructs the bounded linear operator `airyResolvent : L2Half →L[ℝ] L2Half`
associated with the Green's kernel `airyGreen`, and proves that it is:
1. Locally Lipschitz on `[0, M]` with uniform decay `O((1 + t)^{-3/4})` at `∞`,
2. Symmetric (`IsSymmetric`),
3. Compact (sequentially precompact image of the unit ball via Arzelà–Ascoli on `[0, 1]`),
4. Injective,
5. Diagonalized on `airyEigLp k` with eigenvalues `(-airyZero k)⁻¹`.
-/

open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace BoundedContinuousFunction

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-- Real Hilbert space `L²(0, ∞)`. -/
noncomputable abbrev L2Half : Type := Lp ℝ 2 halfLineVol

/-- The constant `C > 0` from `exists_airyGreen_L2_row_bound`. -/
noncomputable def airyGreenBoundC : ℝ := Classical.choose exists_airyGreen_L2_row_bound

lemma airyGreenBoundC_pos : 0 < airyGreenBoundC :=
  (Classical.choose_spec exists_airyGreen_L2_row_bound).1

lemma airyGreen_L2_row_bound {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun r => airyGreen t r ^ 2) (Ioi 0) volume ∧
    ∫ r in Ioi (0 : ℝ), airyGreen t r ^ 2 ≤ airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t)) :=
  (Classical.choose_spec exists_airyGreen_L2_row_bound).2 t ht

/-! ### Part 1: Cauchy–Schwarz, pointwise decay, and local Lipschitz regularity -/

/-- Cauchy–Schwarz inequality on `(0, ∞)` for `g ∈ L²(0, ∞)` and `f : L2Half`. -/
lemma abs_integral_mul_le_L2 {g : ℝ → ℝ} (hg : MemLp g 2 halfLineVol) (f : L2Half) :
    IntegrableOn (fun r => g r * f r) (Ioi 0) volume ∧
    |∫ r in Ioi (0 : ℝ), g r * f r| ≤
      Real.sqrt (∫ r in Ioi (0 : ℝ), g r ^ 2) * ‖f‖ := by
  have hf : MemLp (f : ℝ → ℝ) 2 halfLineVol := Lp.memLp f
  have hint : Integrable (fun r => g r * f r) halfLineVol := hg.integrable_mul hf
  refine ⟨hint, ?_⟩
  let gLp : L2Half := hg.toLp g
  have hinner : ∫ r in Ioi (0 : ℝ), g r * f r = ⟪gLp, f⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with r hr
    rw [hr, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
  have hnorm_g : ‖gLp‖ = Real.sqrt (∫ r in Ioi (0 : ℝ), g r ^ 2) := by
    have hsq : ‖gLp‖ ^ 2 = ∫ r in Ioi (0 : ℝ), g r ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with r hr
      rw [hr, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hinner, ← hnorm_g]
  exact abs_real_inner_le_norm gLp f

/-- `r ↦ airyGreen t r` belongs to `L²(0, ∞)` for every `t ≥ 0`. -/
lemma memLp_airyGreen_row {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun r => airyGreen t r) 2 halfLineVol := by
  have hint := (airyGreen_L2_row_bound ht).1
  have hcont : ContinuousOn (fun r => airyGreen t r) (Ici 0) :=
    (continuousOn_airyPhi.comp (continuous_const.min continuous_id).continuousOn fun r hr => le_min ht hr).mul
      (continuous_Ai.continuousOn.comp (continuous_const.max continuous_id).continuousOn fun _ _ => mem_univ _)
  have hmeas : AEStronglyMeasurable (fun r => airyGreen t r) halfLineVol :=
    (hcont.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
  exact (memLp_two_iff_integrable_sq hmeas).mpr hint

/-- Uniform pointwise bound on `airyResolventFun f t` for `f : L2Half` and `t ≥ 0`. -/
lemma abs_airyResolventFun_le (f : L2Half) {t : ℝ} (ht : 0 ≤ t) :
    |airyResolventFun f t| ≤
      Real.sqrt (airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t))) * ‖f‖ := by
  have hcs := (abs_integral_mul_le_L2 (memLp_airyGreen_row ht) f).2
  have hrow := (airyGreen_L2_row_bound ht).2
  exact le_trans hcs (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrow) (norm_nonneg f))

/-- `airyPhi'` is continuous on `[0, ∞)`. -/
lemma continuousOn_airyPhi' : ContinuousOn airyPhi' (Ici 0) := by
  have hcont_inv : ContinuousOn (fun s => (Ai s ^ 2)⁻¹) (Ici 0) :=
    (continuous_Ai.pow 2).continuousOn.inv₀ fun s hs => pow_ne_zero 2 (Ai_pos_of_nonneg hs).ne'
  have hint : ContinuousOn (fun u => ∫ s in (0 : ℝ)..u, (Ai s ^ 2)⁻¹) (Ici 0) := by
    intro t ht
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := (0 : ℝ)) (b := t + 1)
      (by rw [uIcc_of_le (by linarith [Set.mem_Ici.mp ht])]; exact (hcont_inv.mono Icc_subset_Ici_self).integrableOn_Icc)
    have hmem : t ∈ uIcc (0 : ℝ) (t + 1) := by
      rw [uIcc_of_le (by linarith [Set.mem_Ici.mp ht])]; exact ⟨ht, by linarith⟩
    have hsub : Icc (0 : ℝ) (t + 1) ∈ nhdsWithin t (Ici 0) := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith, fun x hx => ⟨hx.2, hx.1.le⟩⟩
    exact (hprim t hmem).mono_of_mem_nhdsWithin (by rwa [uIcc_of_le (by linarith [Set.mem_Ici.mp ht])])
  exact (continuous_Ai'.continuousOn.mul hint).add
    (continuous_Ai.continuousOn.inv₀ fun s hs => (Ai_pos_of_nonneg hs).ne')

/-- Local Lipschitz bound on `airyResolventFun f` over `[0, M]`, uniform in `f : L2Half`. -/
lemma airyResolventFun_lipschitzOn {M : ℝ} (hM : 0 ≤ M) :
    ∃ L > 0, ∀ (f : L2Half), ∀ t₁ ∈ Icc (0 : ℝ) M, ∀ t₂ ∈ Icc (0 : ℝ) M,
      |airyResolventFun f t₂ - airyResolventFun f t₁| ≤ L * ‖f‖ * |t₂ - t₁| := by
  -- Uniform bounds on `|Ai|`, `|Ai'|`, `|airyPhi|`, `|airyPhi'|` on `[0, M]`.
  obtain ⟨M_Ai, hM_Ai⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    continuous_Ai.continuousOn
  obtain ⟨L_Ai, hL_Ai⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    continuous_Ai'.continuousOn
  obtain ⟨M_phi, hM_phi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    (continuousOn_airyPhi.mono Icc_subset_Ici_self)
  obtain ⟨L_phi, hL_phi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    (continuousOn_airyPhi'.mono Icc_subset_Ici_self)
  let M1 := max M_Ai 0
  let L1 := max L_Ai 0
  let M2 := max M_phi 0
  let L2 := max L_phi 0
  let C1 := L2 * M1 + M2 * L1
  let L := Real.sqrt (M * C1 ^ 2 + L2 ^ 2 * Ai' 0 ^ 2) + 1
  refine ⟨L, by positivity, fun f t₁ ht₁ t₂ ht₂ => ?_⟩
  -- Reduce to `t₁ ≤ t₂` by symmetry.
  suffices hord : ∀ a ∈ Icc (0 : ℝ) M, ∀ b ∈ Icc (0 : ℝ) M, a ≤ b →
      |airyResolventFun f b - airyResolventFun f a| ≤ L * ‖f‖ * (b - a) by
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord t₁ ht₁ t₂ ht₂ hle
    · rw [abs_sub_comm (airyResolventFun f t₂), abs_sub_comm t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hord t₂ ht₂ t₁ ht₁ hle
  intro a ha b hb hab
  have hAi_lip : ∀ x ∈ Icc (0 : ℝ) M, ∀ y ∈ Icc (0 : ℝ) M, |Ai y - Ai x| ≤ L1 * |y - x| := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hne
    · simp
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope Ai Ai' hlt continuous_Ai.continuousOn
          (fun t _ => hasDerivAt_Ai t)
        have hcM : c ∈ Icc (0 : ℝ) M := ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hy.2⟩
        have hbd : |Ai' c| ≤ L1 := le_trans (by simpa [Real.norm_eq_abs] using hL_Ai c hcM) (le_max_left _ _)
        have heq : Ai y - Ai x = Ai' c * (y - x) := by rw [hd]; field_simp [(sub_pos.mpr hlt).ne']
        rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right hbd (sub_pos.mpr hlt).le
      · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope Ai Ai' hlt continuous_Ai.continuousOn
          (fun t _ => hasDerivAt_Ai t)
        have hcM : c ∈ Icc (0 : ℝ) M := ⟨le_trans hy.1 hc.1.le, le_trans hc.2.le hx.2⟩
        have hbd : |Ai' c| ≤ L1 := le_trans (by simpa [Real.norm_eq_abs] using hL_Ai c hcM) (le_max_left _ _)
        have heq : Ai x - Ai y = Ai' c * (x - y) := by rw [hd]; field_simp [(sub_pos.mpr hlt).ne']
        rw [abs_sub_comm, heq, abs_mul, abs_sub_comm y x, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right hbd (sub_pos.mpr hlt).le
  have hPhi_lip : ∀ x ∈ Icc (0 : ℝ) M, ∀ y ∈ Icc (0 : ℝ) M, |airyPhi y - airyPhi x| ≤ L2 * |y - x| := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hne
    · simp
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope airyPhi airyPhi' hlt
          (continuousOn_airyPhi.mono (fun t ht => le_trans hx.1 ht.1))
          (fun t ht => hasDerivAt_airyPhi (lt_of_le_of_lt hx.1 ht.1))
        have hcM : c ∈ Icc (0 : ℝ) M := ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hy.2⟩
        have hbd : |airyPhi' c| ≤ L2 := le_trans (by simpa [Real.norm_eq_abs] using hL_phi c hcM) (le_max_left _ _)
        have heq : airyPhi y - airyPhi x = airyPhi' c * (y - x) := by rw [hd]; field_simp [(sub_pos.mpr hlt).ne']
        rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right hbd (sub_pos.mpr hlt).le
      · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope airyPhi airyPhi' hlt
          (continuousOn_airyPhi.mono (fun t ht => le_trans hy.1 ht.1))
          (fun t ht => hasDerivAt_airyPhi (lt_of_le_of_lt hy.1 ht.1))
        have hcM : c ∈ Icc (0 : ℝ) M := ⟨le_trans hy.1 hc.1.le, le_trans hc.2.le hx.2⟩
        have hbd : |airyPhi' c| ≤ L2 := le_trans (by simpa [Real.norm_eq_abs] using hL_phi c hcM) (le_max_left _ _)
        have heq : airyPhi x - airyPhi y = airyPhi' c * (x - y) := by rw [hd]; field_simp [(sub_pos.mpr hlt).ne']
        rw [abs_sub_comm, heq, abs_mul, abs_sub_comm y x, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right hbd (sub_pos.mpr hlt).le
  -- Write difference as a single integral against `g r := airyGreen b r - airyGreen a r`.
  have hmem_a := memLp_airyGreen_row ha.1
  have hmem_b := memLp_airyGreen_row hb.1
  have hmem_diff : MemLp (fun r => airyGreen b r - airyGreen a r) 2 halfLineVol := hmem_b.sub hmem_a
  have hsub_eq : airyResolventFun f b - airyResolventFun f a =
      ∫ r in Ioi (0 : ℝ), (airyGreen b r - airyGreen a r) * f r := by
    unfold airyResolventFun
    rw [← integral_sub (abs_integral_mul_le_L2 hmem_b f).1 (abs_integral_mul_le_L2 hmem_a f).1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => by ring)
  rw [hsub_eq]
  have hcs := (abs_integral_mul_le_L2 hmem_diff f).2
  -- Bound `∫ r in Ioi 0, (airyGreen b r - airyGreen a r)^2 ≤ (M * C1^2 + L2^2 * Ai'(0)^2) * (b - a)^2`.
  have hint_sq : IntegrableOn (fun r => (airyGreen b r - airyGreen a r) ^ 2) (Ioi 0) volume :=
    (memLp_two_iff_integrable_sq hmem_diff.aestronglyMeasurable).mp hmem_diff
  have hunion : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi hM).symm
  have hsq_le : ∫ r in Ioi (0 : ℝ), (airyGreen b r - airyGreen a r) ^ 2 ≤
      (M * C1 ^ 2 + L2 ^ 2 * Ai' 0 ^ 2) * (b - a) ^ 2 := by
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_sq.mono_set Ioc_subset_Ioi_self) (hint_sq.mono_set (Ioi_subset_Ioi hM))]
    have hpt1 : ∀ r ∈ Ioc (0 : ℝ) M, |airyGreen b r - airyGreen a r| ≤ C1 * (b - a) := by
      intro r hr
      have hrM : r ∈ Icc (0 : ℝ) M := ⟨hr.1.le, hr.2⟩
      by_cases hra : r ≤ a
      · have hrb : r ≤ b := le_trans hra hab
        unfold airyGreen
        rw [min_eq_right hrb, max_eq_left hrb, min_eq_right hra, max_eq_left hra, ← mul_sub, abs_mul]
        have hphi_bd : |airyPhi r| ≤ M2 := le_trans (by simpa [Real.norm_eq_abs] using hM_phi r hrM) (le_max_left _ _)
        have hAi_bd := hAi_lip a ha b hb
        rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hAi_bd
        have h1 : |airyPhi r| * |Ai b - Ai a| ≤ M2 * (L1 * (b - a)) :=
          mul_le_mul hphi_bd hAi_bd (abs_nonneg _) (le_max_right _ _)
        have h2 : 0 ≤ L2 * M1 * (b - a) := mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (sub_nonneg.mpr hab)
        dsimp only [C1]; nlinarith
      · push Not at hra
        by_cases hrb : r ≤ b
        · unfold airyGreen
          rw [min_eq_right hrb, max_eq_left hrb, min_eq_left hra.le, max_eq_right hra.le]
          have htri : |airyPhi r * Ai b - airyPhi a * Ai r| ≤
              |airyPhi r - airyPhi a| * |Ai b| + |airyPhi a| * |Ai b - Ai r| := by
            calc |airyPhi r * Ai b - airyPhi a * Ai r|
                = |(airyPhi r - airyPhi a) * Ai b + airyPhi a * (Ai b - Ai r)| := by congr 1; ring
              _ ≤ |(airyPhi r - airyPhi a) * Ai b| + |airyPhi a * (Ai b - Ai r)| := abs_add_le _ _
              _ = |airyPhi r - airyPhi a| * |Ai b| + |airyPhi a| * |Ai b - Ai r| := by rw [abs_mul, abs_mul]
          have h1 : |airyPhi r - airyPhi a| ≤ L2 * (b - a) := by
            have := hPhi_lip a ha r hrM
            rw [abs_of_nonneg (sub_nonneg.mpr hra.le)] at this
            exact le_trans this (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
          have h2 : |Ai b| ≤ M1 := le_trans (by simpa [Real.norm_eq_abs] using hM_Ai b hb) (le_max_left _ _)
          have h3 : |airyPhi a| ≤ M2 := le_trans (by simpa [Real.norm_eq_abs] using hM_phi a ha) (le_max_left _ _)
          have h4 : |Ai b - Ai r| ≤ L1 * (b - a) := by
            have := hAi_lip r hrM b hb
            rw [abs_of_nonneg (sub_nonneg.mpr hrb)] at this
            exact le_trans this (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
          have hm1 : |airyPhi r - airyPhi a| * |Ai b| ≤ L2 * (b - a) * M1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr hab))
          have hm2 : |airyPhi a| * |Ai b - Ai r| ≤ M2 * (L1 * (b - a)) :=
            mul_le_mul h3 h4 (abs_nonneg _) (le_max_right _ _)
          dsimp only [C1]; linarith
        · push Not at hrb
          unfold airyGreen
          rw [min_eq_left hrb.le, max_eq_right hrb.le, min_eq_left hra.le, max_eq_right hra.le, ← sub_mul, abs_mul]
          have h1 : |airyPhi b - airyPhi a| ≤ L2 * (b - a) := by
            have := hPhi_lip a ha b hb
            rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at this
          have h2 : |Ai r| ≤ M1 := le_trans (by simpa [Real.norm_eq_abs] using hM_Ai r hrM) (le_max_left _ _)
          have hm1 : |airyPhi b - airyPhi a| * |Ai r| ≤ L2 * (b - a) * M1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr hab))
          have hm2 : 0 ≤ M2 * L1 * (b - a) :=
            mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (sub_nonneg.mpr hab)
          dsimp only [C1]; linarith
    have hint_part1 : ∫ r in Ioc (0 : ℝ) M, (airyGreen b r - airyGreen a r) ^ 2 ≤ M * C1 ^ 2 * (b - a) ^ 2 := by
      calc ∫ r in Ioc (0 : ℝ) M, (airyGreen b r - airyGreen a r) ^ 2
          ≤ ∫ _ in Ioc (0 : ℝ) M, C1 ^ 2 * (b - a) ^ 2 := by
            refine setIntegral_mono_on (hint_sq.mono_set Ioc_subset_Ioi_self)
              (integrableOn_const (by simp)) measurableSet_Ioc fun r hr => ?_
            rw [← sq_abs, ← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hpt1 r hr) 2
        _ = M * C1 ^ 2 * (b - a) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hM]
            ring
    have hint_part2 : ∫ r in Ioi M, (airyGreen b r - airyGreen a r) ^ 2 ≤ L2 ^ 2 * Ai' 0 ^ 2 * (b - a) ^ 2 := by
      have hdom : IntegrableOn (fun r => (L2 * (b - a)) ^ 2 * Ai r ^ 2) (Ioi M) volume :=
        (integrableOn_Ai_sq_Ioi M).const_mul _
      calc ∫ r in Ioi M, (airyGreen b r - airyGreen a r) ^ 2
          ≤ ∫ r in Ioi M, (L2 * (b - a)) ^ 2 * Ai r ^ 2 := by
            refine setIntegral_mono_on (hint_sq.mono_set (Ioi_subset_Ioi hM)) hdom measurableSet_Ioi fun r hr => ?_
            have hrM : M < r := hr
            have hra : a ≤ r := le_trans ha.2 hrM.le
            have hrb : b ≤ r := le_trans hb.2 hrM.le
            unfold airyGreen
            rw [min_eq_left hrb, max_eq_right hrb, min_eq_left hra, max_eq_right hra, ← sub_mul, mul_pow]
            have h1 : |airyPhi b - airyPhi a| ≤ L2 * (b - a) := by
              have := hPhi_lip a ha b hb
              rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at this
            have hsq1 : (airyPhi b - airyPhi a) ^ 2 ≤ (L2 * (b - a)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            exact mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
        _ = (L2 * (b - a)) ^ 2 * ∫ r in Ioi M, Ai r ^ 2 := integral_const_mul _ _
        _ = (L2 * (b - a)) ^ 2 * airyEnergy M := by rw [integral_Ai_sq_Ioi]
        _ ≤ (L2 * (b - a)) ^ 2 * airyEnergy 0 := mul_le_mul_of_nonneg_left (airyEnergy_antitone hM) (sq_nonneg _)
        _ = L2 ^ 2 * Ai' 0 ^ 2 * (b - a) ^ 2 := by simp [airyEnergy]; ring
    linarith
  have hsqrt_le : Real.sqrt (∫ r in Ioi (0 : ℝ), (airyGreen b r - airyGreen a r) ^ 2) ≤ L * (b - a) := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (sub_nonneg.mpr hab)] at h1
    have h2 : Real.sqrt (M * C1 ^ 2 + L2 ^ 2 * Ai' 0 ^ 2) ≤ L := by dsimp only [L]; linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hab))
  calc |∫ r in Ioi (0 : ℝ), (airyGreen b r - airyGreen a r) * f r|
      ≤ Real.sqrt (∫ r in Ioi (0 : ℝ), (airyGreen b r - airyGreen a r) ^ 2) * ‖f‖ := hcs
    _ ≤ (L * (b - a)) * ‖f‖ := mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg f)
    _ = L * ‖f‖ * (b - a) := by ring

lemma continuousOn_airyResolventFun (f : L2Half) :
    ContinuousOn (airyResolventFun f) (Ici 0) := by
  intro t ht
  obtain ⟨L, _, hL⟩ := airyResolventFun_lipschitzOn (M := t + 1) (by linarith [Set.mem_Ici.mp ht])
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let δ := min 1 (ε / (L * ‖f‖ + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun x hx hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hxM : x ∈ Icc (0 : ℝ) (t + 1) := ⟨hx, by linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).2]⟩
  have htM : t ∈ Icc (0 : ℝ) (t + 1) := ⟨ht, by linarith⟩
  have h1 := hL f t htM x hxM
  have h2 : L * ‖f‖ * |x - t| < (L * ‖f‖ + 1) * (ε / (L * ‖f‖ + 1)) := by
    have hlt : |x - t| < ε / (L * ‖f‖ + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hnn : 0 ≤ L * ‖f‖ := by positivity
    nlinarith [abs_nonneg (x - t)]
  have h3 : (L * ‖f‖ + 1) * (ε / (L * ‖f‖ + 1)) = ε :=
    mul_div_cancel₀ ε (by positivity)
  linarith

/-! ### Part 2: The bounded symmetric operator `airyResolvent : L2Half →L[ℝ] L2Half` -/

lemma memLp_airyResolventFun (f : L2Half) :
    MemLp (airyResolventFun f) 2 halfLineVol := by
  have hmeas : AEStronglyMeasurable (airyResolventFun f) halfLineVol :=
    ((continuousOn_airyResolventFun f).aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  have hdom : IntegrableOn (fun t : ℝ => (airyGreenBoundC * ‖f‖ ^ 2) * ((1 + t) * Real.sqrt (1 + t))⁻¹) (Ioi 0) volume :=
    integrableOn_inv_one_add_mul_sqrt.const_mul _
  refine hdom.mono' (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  have h1 := abs_airyResolventFun_le f ht0
  have hpos_den : 0 < (1 + t) * Real.sqrt (1 + t) := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  have hsq : airyResolventFun f t ^ 2 ≤ (airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t))) * ‖f‖ ^ 2 := by
    rw [← sq_abs]
    calc |airyResolventFun f t| ^ 2
        ≤ (Real.sqrt (airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t))) * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t))) * ‖f‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg airyGreenBoundC_pos.le hpos_den.le)]
  calc airyResolventFun f t ^ 2
      ≤ (airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t))) * ‖f‖ ^ 2 := hsq
    _ = (airyGreenBoundC * ‖f‖ ^ 2) * ((1 + t) * Real.sqrt (1 + t))⁻¹ := by rw [div_eq_mul_inv]; ring

/-- Operator norm constant for `airyResolvent`. -/
noncomputable def airyResolventNormC : ℝ :=
  Real.sqrt (airyGreenBoundC * ∫ t in Ioi (0 : ℝ), ((1 + t) * Real.sqrt (1 + t))⁻¹)

/-- The Hilbert–Schmidt resolvent operator `airyResolvent : L2Half →L[ℝ] L2Half`. -/
noncomputable def airyResolvent : L2Half →L[ℝ] L2Half :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_airyResolventFun f).toLp (airyResolventFun f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_airyResolventFun (f + g)).coeFn_toLp,
          (memLp_airyResolventFun f).coeFn_toLp, (memLp_airyResolventFun g).coeFn_toLp,
          Lp.coeFn_add ((memLp_airyResolventFun f).toLp (airyResolventFun f))
            ((memLp_airyResolventFun g).toLp (airyResolventFun g)),
          ae_restrict_mem measurableSet_Ioi] with t hfg hf hg hadd ht
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        unfold airyResolventFun
        have hmem := memLp_airyGreen_row (Set.mem_Ioi.mp ht).le
        rw [← integral_add (abs_integral_mul_le_L2 hmem f).1 (abs_integral_mul_le_L2 hmem g).1]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with r hr
        rw [hr, Pi.add_apply]; ring
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_airyResolventFun (c • f)).coeFn_toLp,
          (memLp_airyResolventFun f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_airyResolventFun f).toLp (airyResolventFun f)),
          ae_restrict_mem measurableSet_Ioi] with t hcf hf hsmul ht
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf]
        unfold airyResolventFun
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with r hr
        rw [hr, Pi.smul_apply, smul_eq_mul]; ring }
    airyResolventNormC
    (fun f => by
      have hnorm_sq : ‖(memLp_airyResolventFun f).toLp (airyResolventFun f)‖ ^ 2 =
          ∫ t in Ioi (0 : ℝ), airyResolventFun f t ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_airyResolventFun f).coeFn_toLp] with t ht
        rw [ht, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hint_sq : IntegrableOn (fun t => airyResolventFun f t ^ 2) (Ioi 0) volume :=
        (memLp_two_iff_integrable_sq (memLp_airyResolventFun f).aestronglyMeasurable).mp (memLp_airyResolventFun f)
      have hdom : IntegrableOn (fun t : ℝ => (airyGreenBoundC * ‖f‖ ^ 2) * ((1 + t) * Real.sqrt (1 + t))⁻¹) (Ioi 0) volume :=
        integrableOn_inv_one_add_mul_sqrt.const_mul _
      have hle : ∫ t in Ioi (0 : ℝ), airyResolventFun f t ^ 2 ≤
          airyResolventNormC ^ 2 * ‖f‖ ^ 2 := by
        have h1 : ∫ t in Ioi (0 : ℝ), airyResolventFun f t ^ 2 ≤
            ∫ t in Ioi (0 : ℝ), (airyGreenBoundC * ‖f‖ ^ 2) * ((1 + t) * Real.sqrt (1 + t))⁻¹ := by
          refine setIntegral_mono_on hint_sq hdom measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
          have hpos_den : 0 < (1 + t) * Real.sqrt (1 + t) := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
          have hpt := abs_airyResolventFun_le f ht0
          rw [← sq_abs]
          calc |airyResolventFun f t| ^ 2
              ≤ (Real.sqrt (airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t))) * ‖f‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hpt 2
            _ = (airyGreenBoundC * ‖f‖ ^ 2) * ((1 + t) * Real.sqrt (1 + t))⁻¹ := by
                rw [mul_pow, Real.sq_sqrt (div_nonneg airyGreenBoundC_pos.le hpos_den.le), div_eq_mul_inv]; ring
        rw [integral_const_mul] at h1
        have hint_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), ((1 + t) * Real.sqrt (1 + t))⁻¹ :=
          setIntegral_nonneg measurableSet_Ioi fun t ht =>
            inv_nonneg.mpr (mul_nonneg (by linarith [Set.mem_Ioi.mp ht]) (Real.sqrt_nonneg _))
        have hsqC : airyResolventNormC ^ 2 =
            airyGreenBoundC * ∫ t in Ioi (0 : ℝ), ((1 + t) * Real.sqrt (1 + t))⁻¹ :=
          Real.sq_sqrt (mul_nonneg airyGreenBoundC_pos.le hint_nn)
        rw [hsqC]; linarith
      have hnn : 0 ≤ airyResolventNormC * ‖f‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)
      have hsq_final : ‖(memLp_airyResolventFun f).toLp (airyResolventFun f)‖ ^ 2 ≤ (airyResolventNormC * ‖f‖) ^ 2 := by
        rw [hnorm_sq, mul_pow]; exact hle
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [norm_nonneg ((memLp_airyResolventFun f).toLp (airyResolventFun f))])

lemma airyResolvent_ae_eq (f : L2Half) :
    (airyResolvent f : ℝ → ℝ) =ᵐ[halfLineVol] airyResolventFun f :=
  (memLp_airyResolventFun f).coeFn_toLp

/-- Symmetry of `airyResolvent`: `⟪T f, g⟫ = ⟪f, T g⟫`. -/
theorem airyResolvent_isSymmetric : airyResolvent.toLinearMap.IsSymmetric := by
  intro f g
  have h1 : ⟪airyResolvent f, g⟫_ℝ = ∫ t in Ioi (0 : ℝ), g t * ∫ r in Ioi (0 : ℝ), airyGreen t r * f r := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [airyResolvent_ae_eq f] with t ht
    rw [ht, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    rfl
  have h2 : ⟪f, airyResolvent g⟫_ℝ = ∫ r in Ioi (0 : ℝ), f r * ∫ t in Ioi (0 : ℝ), airyGreen r t * g t := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [airyResolvent_ae_eq g] with r hr
    rw [hr, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
    rfl
  change ⟪airyResolvent f, g⟫_ℝ = ⟪f, airyResolvent g⟫_ℝ
  rw [h1, h2]
  -- Joint integrability of `(t, r) ↦ airyGreen t r * f r * g t` on `halfLineVol.prod halfLineVol`:
  have hprod_int : Integrable (fun p : ℝ × ℝ => airyGreen p.1 p.2 * f p.2 * g p.1)
      (halfLineVol.prod halfLineVol) := by
    have hcontG : ContinuousOn (fun p : ℝ × ℝ => airyGreen p.1 p.2) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
      (continuousOn_airyPhi.comp ((continuous_fst.min continuous_snd).continuousOn)
        (fun (p : ℝ × ℝ) (hp : p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) => Set.mem_Ici.mpr (le_min hp.1 hp.2))).mul
        (continuous_Ai.continuousOn.comp ((continuous_fst.max continuous_snd).continuousOn) fun _ _ => mem_univ _)
    have hmeasG : AEStronglyMeasurable (fun p : ℝ × ℝ => airyGreen p.1 p.2) (halfLineVol.prod halfLineVol) := by
      have h1 := hcontG.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
        (measurableSet_Ici.prod measurableSet_Ici)
      have hsub : ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) ⊆ (Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)) :=
        Set.prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
      have hprod_eq : ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) =
          halfLineVol.prod halfLineVol := by
        rw [Measure.prod_restrict]
      rw [← hprod_eq]
      exact h1.mono_set hsub
    have hmeas_f : AEStronglyMeasurable (fun p : ℝ × ℝ => (f : ℝ → ℝ) p.2) (halfLineVol.prod halfLineVol) :=
      (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hmeas_g : AEStronglyMeasurable (fun p : ℝ × ℝ => (g : ℝ → ℝ) p.1) (halfLineVol.prod halfLineVol) :=
      (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hmeas_prod : AEStronglyMeasurable (fun p : ℝ × ℝ => airyGreen p.1 p.2 * f p.2 * g p.1)
        (halfLineVol.prod halfLineVol) := (hmeasG.mul hmeas_f).mul hmeas_g
    rw [integrable_prod_iff hmeas_prod]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hrow := (abs_integral_mul_le_L2 (memLp_airyGreen_row (Set.mem_Ioi.mp ht).le) f).1
      exact hrow.mul_const (g t)
    · -- `t ↦ ∫ r in Ioi 0, |airyGreen t r * f r * g t|` is bounded by `|g t| * √(C / (1+t)^{3/2}) * ‖f‖`, integrable!
      have hdom_g : MemLp (fun t : ℝ => Real.sqrt (airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t))) * ‖f‖) 2 halfLineVol := by
        have hcont : ContinuousOn (fun t : ℝ => Real.sqrt (airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t))) * ‖f‖) (Ici 0) :=
          ((Real.continuous_sqrt.continuousOn.comp
            (continuousOn_const.div
              ((continuous_const.add continuous_id).mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).continuousOn
              fun t ht => mul_ne_zero (show 1 + t ≠ 0 by linarith [Set.mem_Ici.mp ht])
                (Real.sqrt_pos.mpr (show 0 < 1 + t by linarith [Set.mem_Ici.mp ht])).ne')
            (fun _ _ => mem_univ _))).mul continuousOn_const
        have hm := (hcont.aestronglyMeasurable (μ := volume) measurableSet_Ici).mono_set Ioi_subset_Ici_self
        refine (memLp_two_iff_integrable_sq hm).mpr ?_
        have h1 : IntegrableOn (fun t : ℝ => (airyGreenBoundC * ‖f‖ ^ 2) * ((1 + t) * Real.sqrt (1 + t))⁻¹) (Ioi 0) volume :=
          integrableOn_inv_one_add_mul_sqrt.const_mul _
        refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have hpos_den : 0 < (1 + t) * Real.sqrt (1 + t) :=
          mul_pos (by linarith [Set.mem_Ioi.mp ht]) (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp ht]))
        rw [mul_pow, Real.sq_sqrt (div_nonneg airyGreenBoundC_pos.le hpos_den.le), div_eq_mul_inv]; ring
      have hdom_int : Integrable (fun t : ℝ =>
          (Real.sqrt (airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t))) * ‖f‖) * |g t|) halfLineVol :=
        hdom_g.integrable_mul (Lp.memLp g).norm
      refine hdom_int.mono' ?_ ?_
      · exact (((hmeasG.mul hmeas_f).mul hmeas_g).norm).integral_prod_right'
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hrew : ∫ r in Ioi (0 : ℝ), ‖airyGreen t r * f r * g t‖ =
            |g t| * ∫ r in Ioi (0 : ℝ), |airyGreen t r| * |f r| := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
          simp only [Real.norm_eq_abs, abs_mul]; ring
        rw [hrew]
        have hf_abs : MemLp (fun r => |f r|) 2 halfLineVol := (Lp.memLp f).norm
        have hcs := (abs_integral_mul_le_L2 (memLp_airyGreen_row ht0).norm (hf_abs.toLp (fun r => |f r|))).2
        have hnorm_eq : ‖hf_abs.toLp (fun r => |f r|)‖ = ‖f‖ := by
          have hsq1 : ‖hf_abs.toLp (fun r => |f r|)‖ ^ 2 = ∫ r in Ioi (0 : ℝ), f r ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hf_abs.coeFn_toLp] with r hr
            rw [hr, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_abs, sq_abs]
          have hsq2 : ‖f‖ ^ 2 = ∫ r in Ioi (0 : ℝ), f r ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
            dsimp only
            rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (hf_abs.toLp (fun r => |f r|)), norm_nonneg f]
        have hint_eq : ∫ r in Ioi (0 : ℝ), |airyGreen t r| * |f r| =
            ∫ r in Ioi (0 : ℝ), |airyGreen t r| * (hf_abs.toLp (fun r => |f r|) : ℝ → ℝ) r := by
          refine integral_congr_ae ?_
          filter_upwards [hf_abs.coeFn_toLp] with r hr
          rw [hr]
        have hrow_eq : ∫ r in Ioi (0 : ℝ), |airyGreen t r| ^ 2 = ∫ r in Ioi (0 : ℝ), airyGreen t r ^ 2 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun r => sq_abs _)
        rw [hint_eq]
        have hnn : 0 ≤ ∫ r in Ioi (0 : ℝ), |airyGreen t r| * (hf_abs.toLp (fun r => |f r|) : ℝ → ℝ) r := by
          rw [← hint_eq]; exact integral_nonneg fun r => mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [← abs_of_nonneg hnn]
        simp only [Real.norm_eq_abs] at hcs
        rw [hrow_eq, hnorm_eq] at hcs
        have hrow_bd := Real.sqrt_le_sqrt (airyGreen_L2_row_bound ht0).2
        have hmul_bd := le_trans hcs (mul_le_mul_of_nonneg_right hrow_bd (norm_nonneg f))
        nlinarith [abs_nonneg (g t)]
  have hswap := MeasureTheory.integral_integral_swap (f := fun t r : ℝ => airyGreen t r * f r * g t) hprod_int
  have hlhs : ∫ t in Ioi (0 : ℝ), g t * ∫ r in Ioi (0 : ℝ), airyGreen t r * f r =
      ∫ t in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), airyGreen t r * f r * g t := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => by ring)
  have hrhs : ∫ r in Ioi (0 : ℝ), f r * ∫ t in Ioi (0 : ℝ), airyGreen r t * g t =
      ∫ r in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), airyGreen t r * f r * g t := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp only; rw [airyGreen_symm r t]; ring)
  rw [hlhs, hrhs, hswap]

/-! ### Part 3: Compactness of `airyResolvent` via Arzelà–Ascoli on `[0, 1]` -/

/-- Reparametrize `t ∈ [0, ∞)` to `s = t / (1 + t) ∈ [0, 1)` (with `0` at `s = 1`). -/
noncomputable def compactifyResolvent (f : L2Half) : Icc (0 : ℝ) 1 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun s : Icc (0 : ℝ) 1 => if h : s.1 < 1 then airyResolventFun f (s.1 / (1 - s.1)) else 0, by
      rw [continuous_iff_continuousAt]
      intro s
      by_cases hs : s.1 < 1
      · have hopen : IsOpen {u : Icc (0 : ℝ) 1 | u.1 < 1} :=
          isOpen_lt continuous_subtype_val continuous_const
        have hmem : s ∈ {u : Icc (0 : ℝ) 1 | u.1 < 1} := hs
        have hcont_map : ContinuousAt (fun u : Icc (0 : ℝ) 1 => u.1 / (1 - u.1)) s :=
          continuous_subtype_val.continuousAt.div
            (continuousAt_const.sub continuous_subtype_val.continuousAt) (show 1 - s.1 ≠ 0 by linarith)
        have hnonneg : ∀ u : Icc (0 : ℝ) 1, u.1 < 1 → 0 ≤ u.1 / (1 - u.1) :=
          fun u hu => div_nonneg u.2.1 (by linarith)
        have hcont_at : ContinuousAt (fun u : Icc (0 : ℝ) 1 => airyResolventFun f (u.1 / (1 - u.1))) s := by
          have h1 := (continuousOn_airyResolventFun f) (s.1 / (1 - s.1)) (hnonneg s hs)
          rw [ContinuousAt, Metric.tendsto_nhds]
          rw [Metric.continuousWithinAt_iff] at h1
          intro ε hε
          obtain ⟨δ, hδ, hδ'⟩ := h1 ε hε
          have hev1 : ∀ᶠ u : Icc (0 : ℝ) 1 in nhds s, u.1 < 1 := hopen.mem_nhds hmem
          have hev2 : ∀ᶠ u : Icc (0 : ℝ) 1 in nhds s, dist (u.1 / (1 - u.1)) (s.1 / (1 - s.1)) < δ :=
            Metric.tendsto_nhds.mp hcont_map δ hδ
          filter_upwards [hev1, hev2] with u hu1 hu2
          exact hδ' (hnonneg u hu1) hu2
        refine hcont_at.congr ?_
        filter_upwards [hopen.mem_nhds hmem] with u hu
        simp only [hu, dif_pos]
      · have hs1 : s.1 = 1 := le_antisymm s.2.2 (not_lt.mp hs)
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hbound : ∀ u : Icc (0 : ℝ) 1,
            |(if h : u.1 < 1 then airyResolventFun f (u.1 / (1 - u.1)) else 0) - 0| ≤
              Real.sqrt airyGreenBoundC * ‖f‖ * Real.sqrt (1 - u.1) := by
          intro u
          rw [sub_zero]
          by_cases hu : u.1 < 1
          · simp only [hu, dif_pos]
            have ht0 : 0 ≤ u.1 / (1 - u.1) := div_nonneg u.2.1 (by linarith)
            have h1 := abs_airyResolventFun_le f ht0
            have h1t : 1 + u.1 / (1 - u.1) = (1 - u.1)⁻¹ := by
              have hne : 1 - u.1 ≠ 0 := by linarith
              field_simp [hne]; ring
            have hle_sqrt : Real.sqrt (airyGreenBoundC / ((1 + u.1 / (1 - u.1)) * Real.sqrt (1 + u.1 / (1 - u.1)))) ≤
                Real.sqrt airyGreenBoundC * Real.sqrt (1 - u.1) := by
              rw [h1t, div_eq_mul_inv, mul_inv, inv_inv, Real.sqrt_mul airyGreenBoundC_pos.le,
                Real.sqrt_mul (by linarith)]
              have hsr_le : Real.sqrt (Real.sqrt (1 - u.1)⁻¹)⁻¹ ≤ 1 := by
                have hge1 : 1 ≤ (1 - u.1)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith [u.2.1])
                have hsr1 : 1 ≤ Real.sqrt (1 - u.1)⁻¹ := by simpa using Real.sqrt_le_sqrt hge1
                exact Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hsr1)
              have hnn : 0 ≤ Real.sqrt airyGreenBoundC * Real.sqrt (1 - u.1) := by positivity
              nlinarith [Real.sqrt_nonneg airyGreenBoundC, Real.sqrt_nonneg (1 - u.1)]
            calc |airyResolventFun f (u.1 / (1 - u.1))|
                ≤ Real.sqrt (airyGreenBoundC / ((1 + u.1 / (1 - u.1)) * Real.sqrt (1 + u.1 / (1 - u.1)))) * ‖f‖ := h1
              _ ≤ (Real.sqrt airyGreenBoundC * Real.sqrt (1 - u.1)) * ‖f‖ :=
                  mul_le_mul_of_nonneg_right hle_sqrt (norm_nonneg f)
              _ = Real.sqrt airyGreenBoundC * ‖f‖ * Real.sqrt (1 - u.1) := by ring
          · simp only [hu, dif_neg, not_false_eq_true, abs_zero]
            positivity
        have htend : Tendsto (fun u : Icc (0 : ℝ) 1 => Real.sqrt airyGreenBoundC * ‖f‖ * Real.sqrt (1 - u.1))
            (nhds s) (nhds 0) := by
          have hcont : Continuous (fun u : Icc (0 : ℝ) 1 => Real.sqrt airyGreenBoundC * ‖f‖ * Real.sqrt (1 - u.1)) :=
            continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))
          simpa [hs1] using (hcont.continuousAt (x := s)).tendsto
        filter_upwards [htend.eventually (Iio_mem_nhds hε)] with u hu
        have hs0 : (if h : s.1 < 1 then airyResolventFun f (s.1 / (1 - s.1)) else 0) = 0 := by
          simp [hs]
        rw [hs0, Real.dist_eq]
        exact lt_of_le_of_lt (hbound u) hu⟩

lemma abs_compactifyResolvent_le (f : L2Half) (s : Icc (0 : ℝ) 1) :
    |compactifyResolvent f s| ≤ Real.sqrt airyGreenBoundC * ‖f‖ := by
  simp only [compactifyResolvent, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
  by_cases hs : s.1 < 1
  · simp only [hs, dif_pos]
    have ht0 : 0 ≤ s.1 / (1 - s.1) := div_nonneg s.2.1 (by linarith)
    have h1 := abs_airyResolventFun_le f ht0
    have hge1 : 1 ≤ (1 + s.1 / (1 - s.1)) * Real.sqrt (1 + s.1 / (1 - s.1)) := by
      have h1' : 1 ≤ 1 + s.1 / (1 - s.1) := by linarith
      have h2' : 1 ≤ Real.sqrt (1 + s.1 / (1 - s.1)) := by simpa using Real.sqrt_le_sqrt h1'
      nlinarith
    have hdiv : airyGreenBoundC / ((1 + s.1 / (1 - s.1)) * Real.sqrt (1 + s.1 / (1 - s.1))) ≤ airyGreenBoundC :=
      div_le_self airyGreenBoundC_pos.le hge1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiv) (norm_nonneg f))
  · simp only [hs, dif_neg, not_false_eq_true, abs_zero]
    positivity

/-- Compactness of `airyResolvent`: every bounded sequence in `L2Half` has a subsequence whose
image under `airyResolvent` converges in `L2Half`. -/
theorem airyResolvent_compact (x : ℕ → L2Half) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (y : L2Half), StrictMono φ ∧ Tendsto (fun k => airyResolvent (x (φ k))) atTop (nhds y) := by
  let g : ℕ → (Icc (0 : ℝ) 1 →ᵇ ℝ) := fun n => compactifyResolvent (x n)
  let A : Set (Icc (0 : ℝ) 1 →ᵇ ℝ) := Set.range g
  let B : ℝ := Real.sqrt airyGreenBoundC
  have hin : ∀ f ∈ A, ∀ s : Icc (0 : ℝ) 1, f s ∈ Icc (-B) B := by
    rintro _ ⟨n, rfl⟩ s
    have h1 := abs_compactifyResolvent_le (x n) s
    have h2 : |g n s| ≤ B := le_trans h1 (by dsimp only [B]; nlinarith [hx n, Real.sqrt_nonneg airyGreenBoundC])
    exact abs_le.mp h2
  have hequi : Equicontinuous (fun (f : A) (s : Icc (0 : ℝ) 1) => (f : Icc (0 : ℝ) 1 →ᵇ ℝ) s) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    by_cases hs : s.1 < 1
    · -- Near `s < 1`, stay inside `[0, (1 + s)/2]`, where `u ↦ u / (1 - u)` is Lipschitz into `[0, M]`!
      let m := (1 + s.1) / 2
      have hsm : s.1 < m := by unfold m; linarith
      have hm1 : m < 1 := by unfold m; linarith
      let M := m / (1 - m)
      have hM : 0 ≤ M := div_nonneg (by linarith [s.2.1]) (by linarith)
      obtain ⟨L, hL_pos, hL⟩ := airyResolventFun_lipschitzOn hM
      let δ := min (m - s.1) (ε * (1 - m) ^ 2 / (L + 1))
      have hδ : 0 < δ := lt_min (by linarith) (div_pos (mul_pos hε (sq_pos_of_pos (by linarith))) (by positivity))
      refine ⟨δ, hδ, fun u hu ⟨_, n, rfl⟩ => ?_⟩
      have hu_lt_m : u.1 < m := by
        rw [Subtype.dist_eq, Real.dist_eq] at hu
        linarith [(abs_lt.mp (lt_of_lt_of_le hu (min_le_left _ _))).2]
      have hu1 : u.1 < 1 := lt_trans hu_lt_m hm1
      have ht_u : u.1 / (1 - u.1) ∈ Icc (0 : ℝ) M := by
        refine ⟨div_nonneg u.2.1 (by linarith), ?_⟩
        unfold M
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [hu_lt_m]
      have ht_s : s.1 / (1 - s.1) ∈ Icc (0 : ℝ) M := by
        refine ⟨div_nonneg s.2.1 (by linarith), ?_⟩
        unfold M
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [hsm]
      have hdiff_t : |u.1 / (1 - u.1) - s.1 / (1 - s.1)| ≤ |u.1 - s.1| / (1 - m) ^ 2 := by
        have heq : u.1 / (1 - u.1) - s.1 / (1 - s.1) = (u.1 - s.1) / ((1 - u.1) * (1 - s.1)) := by
          have h1 : 1 - u.1 ≠ 0 := by linarith
          have h2 : 1 - s.1 ≠ 0 := by linarith
          field_simp [h1, h2]; ring
        rw [heq, abs_div, abs_of_pos (mul_pos (show 0 < 1 - u.1 by linarith) (show 0 < 1 - s.1 by linarith))]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos (by linarith))
          (by nlinarith [hu_lt_m, hsm])
      have hlip := hL (x n) (s.1 / (1 - s.1)) ht_s (u.1 / (1 - u.1)) ht_u
      dsimp only [g]
      simp only [compactifyResolvent, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        hu1, hs, dif_pos, Real.dist_eq]
      rw [abs_sub_comm (airyResolventFun (x n) (s.1 / (1 - s.1)))]
      have h1 : |airyResolventFun (x n) (u.1 / (1 - u.1)) - airyResolventFun (x n) (s.1 / (1 - s.1))| ≤
          L * (|u.1 - s.1| / (1 - m) ^ 2) := by
        have hxn : L * ‖x n‖ ≤ L := by nlinarith [hx n]
        calc |airyResolventFun (x n) (u.1 / (1 - u.1)) - airyResolventFun (x n) (s.1 / (1 - s.1))|
            ≤ L * ‖x n‖ * |u.1 / (1 - u.1) - s.1 / (1 - s.1)| := hlip
          _ ≤ L * (|u.1 - s.1| / (1 - m) ^ 2) :=
              mul_le_mul hxn hdiff_t (abs_nonneg _) hL_pos.le
      have h2 : |u.1 - s.1| < ε * (1 - m) ^ 2 / (L + 1) := by
        rw [Subtype.dist_eq, Real.dist_eq] at hu
        exact lt_of_lt_of_le hu (min_le_right _ _)
      have hden_pos : 0 < (1 - m) ^ 2 := sq_pos_of_pos (by linarith)
      have h3 : |u.1 - s.1| / (1 - m) ^ 2 < ε / (L + 1) := by
        rw [div_lt_iff₀ hden_pos]
        have : ε / (L + 1) * (1 - m) ^ 2 = ε * (1 - m) ^ 2 / (L + 1) := by ring
        linarith
      have h4 : L * (ε / (L + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      calc |airyResolventFun (x n) (u.1 / (1 - u.1)) - airyResolventFun (x n) (s.1 / (1 - s.1))|
          ≤ L * (|u.1 - s.1| / (1 - m) ^ 2) := h1
        _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left h3.le hL_pos.le
        _ < ε := h4
    · -- At `s = 1`, `|g n u - g n s| = |g n u| ≤ B * √(1 - u.1) < ε` whenever `1 - u.1 < (ε / (B + 1))^2`!
      have hs1 : s.1 = 1 := le_antisymm s.2.2 (not_lt.mp hs)
      let δ := (ε / (B + 1)) ^ 2
      have hδ : 0 < δ := sq_pos_of_pos (div_pos hε (by positivity))
      refine ⟨δ, hδ, fun u hu ⟨_, n, rfl⟩ => ?_⟩
      dsimp only [g]
      simp only [compactifyResolvent, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        hs, dif_neg, not_false_eq_true, Real.dist_eq]
      rw [zero_sub, abs_neg]
      by_cases hu1 : u.1 < 1
      · simp only [hu1, dif_pos]
        have ht0 : 0 ≤ u.1 / (1 - u.1) := div_nonneg u.2.1 (by linarith)
        have h1 := abs_airyResolventFun_le (x n) ht0
        have h1t : 1 + u.1 / (1 - u.1) = (1 - u.1)⁻¹ := by
          have hne : 1 - u.1 ≠ 0 := by linarith
          field_simp [hne]; ring
        have hle_sqrt : Real.sqrt (airyGreenBoundC / ((1 + u.1 / (1 - u.1)) * Real.sqrt (1 + u.1 / (1 - u.1)))) ≤
            B * Real.sqrt (1 - u.1) := by
          rw [h1t, div_eq_mul_inv, mul_inv, inv_inv, Real.sqrt_mul airyGreenBoundC_pos.le,
            Real.sqrt_mul (by linarith)]
          have hsr_le : Real.sqrt (Real.sqrt (1 - u.1)⁻¹)⁻¹ ≤ 1 := by
            have hge1 : 1 ≤ (1 - u.1)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith [u.2.1])
            have hsr1 : 1 ≤ Real.sqrt (1 - u.1)⁻¹ := by simpa using Real.sqrt_le_sqrt hge1
            exact Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hsr1)
          have hnn : 0 ≤ B * Real.sqrt (1 - u.1) := by positivity
          nlinarith [Real.sqrt_nonneg airyGreenBoundC, Real.sqrt_nonneg (1 - u.1)]
        have hdist_u : 1 - u.1 < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, hs1] at hu
          rw [abs_of_neg (by linarith)] at hu; linarith
        have hsr_u : Real.sqrt (1 - u.1) < ε / (B + 1) := by
          calc Real.sqrt (1 - u.1) < Real.sqrt δ := Real.sqrt_lt_sqrt (by linarith) hdist_u
            _ = ε / (B + 1) := Real.sqrt_sq (div_nonneg hε.le (by positivity))
        have hB_le : B * (ε / (B + 1)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [Real.sqrt_nonneg airyGreenBoundC]
        calc |airyResolventFun (x n) (u.1 / (1 - u.1))|
            ≤ Real.sqrt (airyGreenBoundC / ((1 + u.1 / (1 - u.1)) * Real.sqrt (1 + u.1 / (1 - u.1)))) * ‖x n‖ := h1
          _ ≤ (B * Real.sqrt (1 - u.1)) * 1 := mul_le_mul hle_sqrt (hx n) (norm_nonneg _) (by positivity)
          _ = B * Real.sqrt (1 - u.1) := mul_one _
          _ ≤ B * (ε / (B + 1)) := mul_le_mul_of_nonneg_left hsr_u.le (Real.sqrt_nonneg _)
          _ < ε := hB_le
      · simp only [hu1, dif_neg, not_false_eq_true, abs_zero]; exact hε
  -- Apply Arzelà–Ascoli on `Icc (0 : ℝ) 1`!
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A (fun f s hf => hin f hf s) hequi
  obtain ⟨g_lim, _, φ, hφ_mono, hφ_tend⟩ := hcomp.isSeqCompact (fun n => subset_closure ⟨n, rfl⟩)
  -- Convert uniform limit `g_lim` back to `y ∈ L2Half` and apply dominated convergence in `L²`!
  let yFun : ℝ → ℝ := fun t => if h : 0 ≤ t then
    g_lim ⟨t / (1 + t), ⟨div_nonneg h (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩⟩ else 0
  have hpt_tend : ∀ t > (0 : ℝ), Tendsto (fun k => airyResolventFun (x (φ k)) t) atTop (nhds (yFun t)) := by
    intro t ht
    let s : Icc (0 : ℝ) 1 := ⟨t / (1 + t), ⟨div_nonneg ht.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩⟩
    have hs_lt : s.1 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hinv_s : s.1 / (1 - s.1) = t := by
      change (t / (1 + t)) / (1 - t / (1 + t)) = t
      have hne : 1 + t ≠ 0 := by linarith
      field_simp [hne]; ring
    have hpt : Tendsto (fun k => g (φ k) s) atTop (nhds (g_lim s)) := by
      rw [Metric.tendsto_nhds] at hφ_tend ⊢
      intro ε hε
      filter_upwards [hφ_tend ε hε] with k hk
      exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist s) hk
    have hrew : (fun k => g (φ k) s) = fun k => airyResolventFun (x (φ k)) t := by
      ext k
      simp only [g, compactifyResolvent, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        hs_lt, dif_pos, hinv_s]
    rw [hrew] at hpt
    simpa [yFun, ht.le, s] using hpt
  -- Dominated convergence in `L²(0, ∞)`!
  let bound : ℝ → ℝ := fun t => Real.sqrt (airyGreenBoundC / ((1 + t) * Real.sqrt (1 + t)))
  have hbound_L2 : MemLp bound 2 halfLineVol := by
    have hcont : ContinuousOn bound (Ici 0) :=
      Real.continuous_sqrt.continuousOn.comp
        (continuousOn_const.div
          ((continuous_const.add continuous_id).mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).continuousOn
          fun t ht => mul_ne_zero (show 1 + t ≠ 0 by linarith [Set.mem_Ici.mp ht])
            (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp ht])).ne')
        (fun _ _ => mem_univ _)
    have hm := (hcont.aestronglyMeasurable (μ := volume) measurableSet_Ici).mono_set Ioi_subset_Ici_self
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    have h1 : IntegrableOn (fun t : ℝ => airyGreenBoundC * ((1 + t) * Real.sqrt (1 + t))⁻¹) (Ioi 0) volume :=
      integrableOn_inv_one_add_mul_sqrt.const_mul _
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have hpos_den : 0 < (1 + t) * Real.sqrt (1 + t) :=
      mul_pos (by linarith [Set.mem_Ioi.mp ht]) (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp ht]))
    unfold bound
    rw [Real.sq_sqrt (div_nonneg airyGreenBoundC_pos.le hpos_den.le), div_eq_mul_inv]
  have hy_meas : AEStronglyMeasurable yFun halfLineVol :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (memLp_airyResolventFun (x (φ k))).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpt_tend t ht)
  have hy_memLp : MemLp yFun 2 halfLineVol := by
    refine hbound_L2.mono' hy_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    have hlim_abs := (hpt_tend t ht).abs
    exact le_of_tendsto hlim_abs (Filter.Eventually.of_forall fun k => by
      have h1 := abs_airyResolventFun_le (x (φ k)) (Set.mem_Ioi.mp ht).le
      have h2 := hx (φ k)
      have hnn : 0 ≤ bound t := Real.sqrt_nonneg _
      exact le_trans h1 (by unfold bound; nlinarith))
  refine ⟨φ, hy_memLp.toLp yFun, hφ_mono, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Show `∫ t in Ioi 0, (airyResolventFun (x (φ k)) t - yFun t)^2 → 0` by `tendsto_integral_of_dominated_convergence`.
  have hint_tend : Tendsto (fun k => ∫ t in Ioi (0 : ℝ), (airyResolventFun (x (φ k)) t - yFun t) ^ 2)
      atTop (nhds 0) := by
    rw [show (nhds (0 : ℝ)) = nhds (∫ _ in Ioi (0 : ℝ), (0 : ℝ)) by simp]
    refine tendsto_integral_of_dominated_convergence (fun t => 4 * bound t ^ 2) ?_ ?_ ?_ ?_
    · intro k
      exact (((memLp_airyResolventFun (x (φ k))).aestronglyMeasurable).sub hy_meas).pow 2
    · exact ((memLp_two_iff_integrable_sq hbound_L2.aestronglyMeasurable).mp hbound_L2).const_mul 4
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      have h1 : |airyResolventFun (x (φ k)) t| ≤ bound t := by
        have := abs_airyResolventFun_le (x (φ k)) ht0
        have := hx (φ k)
        have : 0 ≤ bound t := Real.sqrt_nonneg _
        unfold bound; nlinarith
      have h2 : |yFun t| ≤ bound t := by
        exact le_of_tendsto (hpt_tend t ht).abs (Filter.Eventually.of_forall fun j => by
          have := abs_airyResolventFun_le (x (φ j)) ht0
          have := hx (φ j)
          have : 0 ≤ bound t := Real.sqrt_nonneg _
          unfold bound; nlinarith)
      have h3 : |airyResolventFun (x (φ k)) t - yFun t| ≤ 2 * bound t :=
        le_trans (abs_sub _ _) (by linarith)
      rw [← sq_abs]
      calc |airyResolventFun (x (φ k)) t - yFun t| ^ 2
          ≤ (2 * bound t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ = 4 * bound t ^ 2 := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa using ((hpt_tend t ht).sub_const (yFun t)).pow 2
  filter_upwards [hint_tend.eventually (Iio_mem_nhds (sq_pos_of_pos hε))] with k hk
  rw [dist_eq_norm]
  have hnorm_sq : ‖airyResolvent (x (φ k)) - hy_memLp.toLp yFun‖ ^ 2 =
      ∫ t in Ioi (0 : ℝ), (airyResolventFun (x (φ k)) t - yFun t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (airyResolvent (x (φ k))) (hy_memLp.toLp yFun),
      airyResolvent_ae_eq (x (φ k)), hy_memLp.coeFn_toLp] with t hsub hx' hy'
    rw [hsub, Pi.sub_apply, hx', hy', real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (airyResolvent (x (φ k)) - hy_memLp.toLp yFun)]

/-! ### Part 4: Green's identity, injectivity, and eigenvalues on `airyEigLp` -/

/-- Green's identity for any `C²` function `ψ` supported in a compact subset `[a, b] ⊂ (0, ∞)`. -/
lemma airyResolventFun_diff_op {ψ ψ' ψ'' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hψ_d : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hψ'_d : ∀ t, HasDerivAt ψ' (ψ'' t) t)
    (hψ''_c : Continuous ψ'')
    (hsupp : ∀ t, t ∉ Ioo a b → ψ t = 0 ∧ ψ' t = 0 ∧ ψ'' t = 0)
    {r : ℝ} (hr : 0 < r) :
    airyResolventFun (fun t => -ψ'' t + t * ψ t) r = ψ r := by
  let M := max b r + 1
  have hMr : r < M := lt_of_le_of_lt (le_max_right b r) (by linarith)
  have hMb : b < M := lt_of_le_of_lt (le_max_left b r) (by linarith)
  have hM0 : 0 < M := lt_trans hr hMr
  -- Split `Ioi 0 = Ioc 0 r ∪ Ioc r M ∪ Ioi M`; integrand vanishes on `Ioi M`!
  let Lψ : ℝ → ℝ := fun t => -ψ'' t + t * ψ t
  have hLψ_c : Continuous Lψ := hψ''_c.neg.add (continuous_id.mul (continuous_iff_continuousAt.mpr fun t => (hψ_d t).continuousAt))
  have hLψ_zero : ∀ t ≥ b, Lψ t = 0 := fun t ht => by
    have h0 := hsupp t (fun h => not_lt.mpr ht h.2)
    simp [Lψ, h0.1, h0.2.2]
  have hLψ_zero_lo : ∀ t ≤ a, Lψ t = 0 := fun t ht => by
    have h0 := hsupp t (fun h => not_lt.mpr ht h.1)
    simp [Lψ, h0.1, h0.2.2]
  have hint_full : IntegrableOn (fun t => airyGreen r t * Lψ t) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun t => airyGreen r t * Lψ t) (Ioc 0 M) volume :=
      ((continuousOn_airyPhi.comp ((continuous_const.min continuous_id).continuousOn) (fun t (ht : t ∈ Icc (0 : ℝ) M) => le_min hr.le ht.1)).mul
        (continuous_Ai.continuousOn.comp ((continuous_const.max continuous_id).continuousOn) (fun _ _ => mem_univ _))
        |>.mul hLψ_c.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun t => airyGreen r t * Lψ t) (Ioi M) volume := by
      refine (integrableOn_zero (s := Ioi M) (μ := volume)).congr_fun (fun t ht => ?_) measurableSet_Ioi
      rw [hLψ_zero t (le_trans hMb.le (Set.mem_Ioi.mp ht).le), mul_zero]
    rw [show Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M from (Ioc_union_Ioi_eq_Ioi hM0.le).symm]
    exact h1.union h2
  have hsplit : airyResolventFun Lψ r =
      (Ai r * ∫ t in (0 : ℝ)..r, airyPhi t * Lψ t) +
      (airyPhi r * ∫ t in r..M, Ai t * Lψ t) := by
    unfold airyResolventFun
    rw [show Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M from (Ioc_union_Ioi_eq_Ioi hM0.le).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi hM0.le))]
    have htail0 : ∫ t in Ioi M, airyGreen r t * Lψ t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
        rw [hLψ_zero t (le_trans hMb.le (Set.mem_Ioi.mp ht).le), mul_zero]
    rw [htail0, add_zero, show Ioc (0 : ℝ) M = Ioc 0 r ∪ Ioc r M from (Ioc_union_Ioc_eq_Ioc hr.le hMr.le).symm,
      setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl r)) measurableSet_Ioc
        (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (fun t ht => lt_trans hr ht.1))]
    congr 1
    · rw [← intervalIntegral.integral_of_le hr.le, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hr.le] at ht
      unfold airyGreen; rw [min_eq_right ht.2, max_eq_left ht.2]; ring
    · rw [← intervalIntegral.integral_of_le hMr.le, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hMr.le] at ht
      unfold airyGreen; rw [min_eq_left ht.1, max_eq_right ht.1]; ring
  rw [hsplit]
  -- Part 1: `∫_0^r φ(t) Lψ(t) dt = -φ(r) ψ'(r) + φ'(r) ψ(r)`!
  -- Notice `Lψ = 0` on `[0, a]`, so `∫_0^r = ∫_{min a r}^r` where `t > 0`!
  have hint1 : ∫ t in (0 : ℝ)..r, airyPhi t * Lψ t = -airyPhi r * ψ' r + airyPhi' r * ψ r := by
    by_cases hra : r ≤ a
    · have h0 : ∀ t ∈ uIcc (0 : ℝ) r, airyPhi t * Lψ t = 0 := fun t ht => by
        rw [uIcc_of_le hr.le] at ht
        rw [hLψ_zero_lo t (le_trans ht.2 hra), mul_zero]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
      have hψ0 := hsupp r (fun h => not_lt.mpr hra h.1)
      simp [hψ0.1, hψ0.2.1]
    · push Not at hra
      have hcont_phiL : ContinuousOn (fun t => airyPhi t * Lψ t) (Ici 0) :=
        continuousOn_airyPhi.mul hLψ_c.continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hcont_phiL.mono (by rw [uIcc_of_le ha.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
        ((hcont_phiL.mono (by rw [uIcc_of_le hra.le]; exact fun t ht => le_trans ha.le ht.1)).intervalIntegrable)]
      have h0a : ∫ t in (0 : ℝ)..a, airyPhi t * Lψ t = 0 := by
        have h0 : ∀ t ∈ uIcc (0 : ℝ) a, airyPhi t * Lψ t = 0 := fun t ht => by
          rw [uIcc_of_le ha.le] at ht; rw [hLψ_zero_lo t ht.2, mul_zero]
        rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
      rw [h0a, zero_add]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := r)
        (f := fun t => -airyPhi t * ψ' t + airyPhi' t * ψ t) (f' := fun t => airyPhi t * Lψ t)
        (fun t ht => by
          rw [uIcc_of_le hra.le] at ht
          have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
          have h1 : HasDerivAt (fun x => -airyPhi x * ψ' x + airyPhi' x * ψ x)
              (-airyPhi' t * ψ' t + -airyPhi t * ψ'' t + (t * airyPhi t * ψ t + airyPhi' t * ψ' t)) t :=
            ((hasDerivAt_airyPhi ht0).neg.mul (hψ'_d t)).add ((hasDerivAt_airyPhi' ht0).mul (hψ_d t))
          exact h1.congr_deriv (by unfold Lψ; ring))
        ((hcont_phiL.mono (by rw [uIcc_of_le hra.le]; exact fun t ht => le_trans ha.le ht.1)).intervalIntegrable)
      have ha0 := hsupp a (fun h => lt_irrefl a h.1)
      rw [hftc, ha0.1, ha0.2.1]; ring
  -- Part 2: `∫_r^M Ai(t) Lψ(t) dt = Ai(r) ψ'(r) - Ai'(r) ψ(r)`!
  have hint2 : ∫ t in r..M, Ai t * Lψ t = Ai r * ψ' r - Ai' r * ψ r := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := M)
      (f := fun t => -Ai t * ψ' t + Ai' t * ψ t) (f' := fun t => Ai t * Lψ t)
      (fun t _ => by
        have h1 : HasDerivAt (fun x => -Ai x * ψ' x + Ai' x * ψ x)
            (-Ai' t * ψ' t + -Ai t * ψ'' t + (t * Ai t * ψ t + Ai' t * ψ' t)) t :=
          ((hasDerivAt_Ai t).neg.mul (hψ'_d t)).add ((hasDerivAt_Ai' t).mul (hψ_d t))
        exact h1.congr_deriv (by unfold Lψ; ring))
      ((continuous_Ai.mul hLψ_c).intervalIntegrable r M)
    have hM_zero := hsupp M (fun h => not_lt.mpr hMb.le h.2)
    rw [hftc, hM_zero.1, hM_zero.2.1]; ring
  rw [hint1, hint2]
  have hw := airy_wronskian_phi r hr.le
  linear_combination -ψ r * hw

/-- Quintic `C²` smooth step on `[0, 1]`: `p(0)=p'(0)=p''(0)=0`, `p(1)=1, p'(1)=p''(1)=0`, `0 ≤ p ≤ 1`. -/
private noncomputable def smoothStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else s ^ 3 * (10 - 15 * s + 6 * s ^ 2)

private noncomputable def smoothStep' (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 30 * s ^ 2 * (1 - s) ^ 2

private noncomputable def smoothStep'' (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 60 * s * (1 - s) * (1 - 2 * s)

private lemma hasDerivAt_smoothStep (s : ℝ) : HasDerivAt smoothStep (smoothStep' s) s := by
  have hpoly : ∀ x, HasDerivAt (fun t : ℝ => t ^ 3 * (10 - 15 * t + 6 * t ^ 2)) (30 * x ^ 2 * (1 - x) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      have := (hasDerivAt_id x).pow 3
      exact this.congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => 10 - 15 * t + 6 * t ^ 2) (-15 + 12 * x) x := by
      have ha : HasDerivAt (fun t : ℝ => 10 - 15 * t) (-15) x := by
        have := (hasDerivAt_const x (10 : ℝ)).sub ((hasDerivAt_id x).const_mul 15)
        exact this.congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ => 6 * t ^ 2) (12 * x) x := by
        have := ((hasDerivAt_id x).pow 2).const_mul (6 : ℝ)
        exact this.congr_deriv (by simp; ring)
      exact ha.add hb
    exact (h1.mul h2).congr_deriv (by ring)
  by_cases hs0 : s < 0
  · have hev : smoothStep =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs0] with t ht
      simp [smoothStep, (Set.mem_Iio.mp ht).le]
    simpa [smoothStep', hs0.le] using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hs1 : 1 < s
    · have hev : smoothStep =ᶠ[nhds s] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs1] with t ht
        have ht1 : 1 < t := Set.mem_Ioi.mp ht
        simp [smoothStep, show ¬ t ≤ 0 by linarith, ht1.le]
      simpa [smoothStep', show ¬ s ≤ 0 by linarith, hs1.le] using (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
    · push Not at hs0 hs1
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · rw [hasDerivAt_iff_tendsto_slope_zero]
        simp only [smoothStep, smoothStep', le_refl, ↓reduceIte, sub_zero, zero_add]
        have hlim : Tendsto (fun t : ℝ => t⁻¹ • smoothStep t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
          have h0 : Tendsto (fun t : ℝ => 31 * |t| ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
            have hc : Continuous (fun t : ℝ => 31 * |t| ^ 2) := continuous_const.mul (continuous_abs.pow 2)
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          refine squeeze_zero_norm' (a := fun t : ℝ => 31 * |t| ^ 2) ?_ h0
          filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          by_cases ht0 : t ≤ 0
          · simp [smoothStep, ht0]; positivity
          · push Not at ht0
            have ht1 : ¬ 1 ≤ t := not_le.mpr ht.2
            simp only [smoothStep, not_le.mpr ht0, ht1, ↓reduceIte]
            have hinv : |t|⁻¹ * |t ^ 3 * (10 - 15 * t + 6 * t ^ 2)| = |t| ^ 2 * |10 - 15 * t + 6 * t ^ 2| := by
              rw [abs_mul, abs_pow]
              have hne : |t| ≠ 0 := abs_ne_zero.mpr ht0.ne'
              field_simp [hne]
            rw [hinv]
            have hbd : |10 - 15 * t + 6 * t ^ 2| ≤ 31 := by
              rw [abs_le]; constructor <;> nlinarith [ht.2]
            nlinarith [sq_nonneg |t|]
        exact hlim
      · rcases eq_or_lt_of_le hs1 with rfl | hs1'
        · rw [hasDerivAt_iff_tendsto_slope_zero]
          simp only [smoothStep, smoothStep', show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte]
          have h0 : Tendsto (fun t : ℝ => 31 * |t| ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
            have hc : Continuous (fun t : ℝ => 31 * |t| ^ 2) := continuous_const.mul (continuous_abs.pow 2)
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          refine squeeze_zero_norm' (a := fun t : ℝ => 31 * |t| ^ 2) ?_ h0
          filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          by_cases ht0 : 0 ≤ t
          · simp [smoothStep, show ¬ (1 + t) ≤ 0 by linarith, show (1 : ℝ) ≤ 1 + t by linarith]; positivity
          · push Not at ht0
            have h1t0 : ¬ (1 + t) ≤ 0 := by linarith [ht.1]
            have h1t1 : ¬ (1 : ℝ) ≤ 1 + t := by linarith
            simp only [smoothStep, h1t0, h1t1, ↓reduceIte]
            have hfac : (1 + t) ^ 3 * (10 - 15 * (1 + t) + 6 * (1 + t) ^ 2) - 1 = t ^ 3 * (10 + 15 * t + 6 * t ^ 2) := by ring
            rw [hfac, abs_mul, abs_pow]
            have hne : |t| ≠ 0 := abs_ne_zero.mpr ht0.ne
            have hinv : |t|⁻¹ * (|t| ^ 3 * |10 + 15 * t + 6 * t ^ 2|) = |t| ^ 2 * |10 + 15 * t + 6 * t ^ 2| := by
              field_simp [hne]
            rw [hinv]
            have hbd : |10 + 15 * t + 6 * t ^ 2| ≤ 31 := by
              rw [abs_le]; constructor <;> nlinarith [ht.1]
            nlinarith [sq_nonneg |t|]
        · have hev : smoothStep =ᶠ[nhds s] fun t => t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := by
            filter_upwards [Ioo_mem_nhds hs0' hs1'] with t ht
            simp [smoothStep, not_le.mpr ht.1, not_le.mpr ht.2]
          simpa [smoothStep', not_le.mpr hs0', not_le.mpr hs1'] using (hpoly s).congr_of_eventuallyEq hev

private lemma hasDerivAt_smoothStep' (s : ℝ) : HasDerivAt smoothStep' (smoothStep'' s) s := by
  have hpoly : ∀ x, HasDerivAt (fun t : ℝ => 30 * t ^ 2 * (1 - t) ^ 2) (60 * x * (1 - x) * (1 - 2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 30 * t ^ 2) (60 * x) x :=
      (((hasDerivAt_id x).pow 2).const_mul (30 : ℝ)).congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - x)) x := by
      have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        have := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        exact this.congr_deriv (by ring)
      exact (ha.pow 2).congr_deriv (by simp)
    exact (h1.mul h2).congr_deriv (by ring)
  by_cases hs0 : s < 0
  · have hev : smoothStep' =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs0] with t ht; simp [smoothStep', (Set.mem_Iio.mp ht).le]
    simpa [smoothStep'', hs0.le] using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hs1 : 1 < s
    · have hev : smoothStep' =ᶠ[nhds s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs1] with t ht
        have ht1 : 1 < t := Set.mem_Ioi.mp ht
        simp [smoothStep', show ¬ t ≤ 0 by linarith, ht1.le]
      simpa [smoothStep'', show ¬ s ≤ 0 by linarith, hs1.le] using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · push Not at hs0 hs1
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · rw [hasDerivAt_iff_tendsto_slope_zero]
        simp only [smoothStep', smoothStep'', le_refl, ↓reduceIte, sub_zero, zero_add]
        have h0 : Tendsto (fun t : ℝ => 30 * |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
          have hc : Continuous (fun t : ℝ => 30 * |t|) := continuous_const.mul continuous_abs
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' (a := fun t : ℝ => 30 * |t|) ?_ h0
        filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
        have ht1' : -1 < t := (Set.mem_Ioo.mp ht).1
        have ht2' : t < 1 := (Set.mem_Ioo.mp ht).2
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases ht0 : t ≤ 0
        · simp [smoothStep', ht0]
        · push Not at ht0
          simp only [smoothStep', not_le.mpr ht0, not_le.mpr ht2', ↓reduceIte]
          have h1 : |t|⁻¹ * |30 * t ^ 2 * (1 - t) ^ 2| = 30 * |t| * (1 - t) ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 30), abs_pow,
              abs_of_nonneg (sq_nonneg (1 - t))]
            have hne : |t| ≠ 0 := abs_ne_zero.mpr ht0.ne'
            field_simp [hne]
          rw [h1]
          have hsq : (1 - t) ^ 2 ≤ 1 := by nlinarith
          nlinarith [abs_nonneg t]
      · rcases eq_or_lt_of_le hs1 with rfl | hs1'
        · rw [hasDerivAt_iff_tendsto_slope_zero]
          simp only [smoothStep', smoothStep'', show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte, sub_zero]
          have h0 : Tendsto (fun t : ℝ => 30 * |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
            have hc : Continuous (fun t : ℝ => 30 * |t|) := continuous_const.mul continuous_abs
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          refine squeeze_zero_norm' (a := fun t : ℝ => 30 * |t|) ?_ h0
          filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
          have ht1' : -1 < t := (Set.mem_Ioo.mp ht).1
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          by_cases ht0 : 0 ≤ t
          · simp [smoothStep', show ¬ (1 + t) ≤ 0 by linarith, show (1 : ℝ) ≤ 1 + t by linarith]
          · push Not at ht0
            simp only [smoothStep', show ¬ (1 + t) ≤ 0 by linarith, show ¬ (1 : ℝ) ≤ 1 + t by linarith, ↓reduceIte]
            have hfac : 30 * (1 + t) ^ 2 * (1 - (1 + t)) ^ 2 = 30 * t ^ 2 * (1 + t) ^ 2 := by ring
            rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 30), abs_pow,
              abs_of_nonneg (sq_nonneg (1 + t))]
            have hne : |t| ≠ 0 := abs_ne_zero.mpr ht0.ne
            have h1 : |t|⁻¹ * (30 * |t| ^ 2 * (1 + t) ^ 2) = 30 * |t| * (1 + t) ^ 2 := by
              field_simp [hne]
            rw [h1]
            have hsq : (1 + t) ^ 2 ≤ 1 := by nlinarith
            nlinarith [abs_nonneg t]
        · have hev : smoothStep' =ᶠ[nhds s] fun t => 30 * t ^ 2 * (1 - t) ^ 2 := by
            filter_upwards [Ioo_mem_nhds hs0' hs1'] with t ht
            simp [smoothStep', not_le.mpr ht.1, not_le.mpr ht.2]
          simpa [smoothStep'', not_le.mpr hs0', not_le.mpr hs1'] using (hpoly s).congr_of_eventuallyEq hev

private lemma continuous_smoothStep'' : Continuous smoothStep'' := by
  rw [continuous_iff_continuousAt]
  intro s
  have hpoly : Continuous (fun t : ℝ => 60 * t * (1 - t) * (1 - 2 * t)) := by fun_prop
  by_cases hs0 : s < 0
  · exact (continuousAt_const (y := smoothStep'' s)).congr (by
      filter_upwards [Iio_mem_nhds hs0] with t ht
      simp [smoothStep'', hs0.le, (Set.mem_Iio.mp ht).le])
  · by_cases hs1 : 1 < s
    · exact (continuousAt_const (y := smoothStep'' s)).congr (by
        filter_upwards [Ioi_mem_nhds hs1] with t ht
        have ht1 : 1 < t := Set.mem_Ioi.mp ht
        simp [smoothStep'', show ¬ s ≤ 0 by linarith, hs1.le, show ¬ t ≤ 0 by linarith, ht1.le])
    · push Not at hs0 hs1
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hp0 : Tendsto (fun t : ℝ => 60 * t * (1 - t) * (1 - 2 * t)) (nhds 0) (nhds 0) := by
          simpa using (hpoly.continuousAt (x := (0 : ℝ))).tendsto
        filter_upwards [Metric.tendsto_nhds.mp hp0 ε hε] with t ht
        simp only [smoothStep'', le_refl, ↓reduceIte, Real.dist_eq, sub_zero] at ht ⊢
        split_ifs
        · simpa using hε
        · simpa using hε
        · exact ht
      · rcases eq_or_lt_of_le hs1 with rfl | hs1'
        · rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          have hp1 : Tendsto (fun t : ℝ => 60 * t * (1 - t) * (1 - 2 * t)) (nhds 1) (nhds 0) := by
            simpa using (hpoly.continuousAt (x := (1 : ℝ))).tendsto
          filter_upwards [Metric.tendsto_nhds.mp hp1 ε hε] with t ht
          simp only [smoothStep'', show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte, Real.dist_eq, sub_zero] at ht ⊢
          split_ifs
          · simpa using hε
          · simpa using hε
          · exact ht
        · exact hpoly.continuousAt.congr (by
            filter_upwards [Ioo_mem_nhds hs0' hs1'] with t ht
            simp [smoothStep'', not_le.mpr ht.1, not_le.mpr ht.2])

private lemma smoothStep_mem_Icc (s : ℝ) : smoothStep s ∈ Icc (0 : ℝ) 1 := by
  have hmono : Monotone smoothStep := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hasDerivAt_smoothStep x).differentiableAt
    · intro x
      rw [(hasDerivAt_smoothStep x).deriv]
      unfold smoothStep'
      split_ifs <;> positivity
  by_cases h0 : s ≤ 0
  · simp [smoothStep, h0]
  · by_cases h1 : 1 ≤ s
    · simp [smoothStep, h0, h1]
    · push Not at h0 h1
      have hlo : smoothStep 0 ≤ smoothStep s := hmono h0.le
      have hhi : smoothStep s ≤ smoothStep 1 := hmono h1.le
      have h0val : smoothStep 0 = 0 := by simp [smoothStep]
      have h1val : smoothStep 1 = 1 := by simp [smoothStep]
      exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 1200000 in
/-- Injectivity of `airyResolvent` on `L2Half`. -/
theorem airyResolvent_injective : Function.Injective airyResolvent := by
  suffices hker : ∀ f : L2Half, airyResolvent f = 0 → f = 0 by
    intro f g hfg
    exact sub_eq_zero.mp (hker (f - g) (by rw [map_sub, hfg, sub_self]))
  intro f hf0
  -- First, `airyResolventFun f t = 0` for ALL `t > 0` (by continuity!).
  have hT0 : ∀ t > (0 : ℝ), airyResolventFun f t = 0 := by
    have hae : airyResolventFun f =ᵐ[halfLineVol] (0 : ℝ → ℝ) :=
      (airyResolvent_ae_eq f).symm.trans (by rw [hf0]; exact Lp.coeFn_zero ℝ 2 halfLineVol)
    intro t ht
    by_contra hne
    have hcont := (continuousOn_airyResolventFun f).continuousAt (Ici_mem_nhds ht)
    have hev : ∀ᶠ x in nhds t, airyResolventFun f x ≠ 0 := hcont.eventually_ne hne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let a := max (t / 2) (t - δ / 2)
    let b := t + δ / 2
    have hab : a < b := by unfold a b; linarith [max_lt (show t / 2 < t + δ / 2 by linarith) (show t - δ / 2 < t + δ / 2 by linarith)]
    have hsub : Ioo a b ⊆ Ioi 0 := fun x hx =>
      lt_trans (by positivity : (0 : ℝ) < t / 2) (lt_of_le_of_lt (le_max_left _ _) hx.1)
    have hvol_pos : 0 < halfLineVol (Ioo a b) := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hzero_on : ∀ x ∈ Ioo a b, airyResolventFun f x ≠ 0 := fun x hx => by
      apply hball
      rw [Real.dist_eq, abs_lt]
      have ha2 : t - δ / 2 ≤ a := le_max_right _ _
      have hxb : x < t + δ / 2 := hx.2
      constructor <;> linarith [hx.1, hxb]
    have hmeas0 : halfLineVol (Ioo a b) = 0 :=
      measure_mono_null (fun x hx => hzero_on x hx) hae
    exact hvol_pos.ne' hmeas0
  -- Second, for every `0 < a < b`, `∫ r in Ioc a b, f r = 0` using `smoothStep` trapezoids!
  have hIoc0 : ∀ a b : ℝ, 0 < a → a < b → ∫ r in Ioc a b, f r = 0 := by
    intro a b ha hab
    -- For `n ≥ 1`, let `δ_n = (b - a) / (4 * n)` and `ψ_n(t) = smoothStep ((t - a) / δ_n) * (1 - smoothStep ((t - (b - δ_n)) / δ_n))`.
    let δ : ℕ → ℝ := fun n => (b - a) / (4 * ((n : ℝ) + 1))
    have hδ_pos : ∀ n, 0 < δ n := fun n => div_pos (sub_pos.mpr hab) (by positivity)
    have hδ_le : ∀ n, 2 * δ n < b - a := fun n => by
      unfold δ
      have h1 : (2 : ℝ) < 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hba : 0 < b - a := sub_pos.mpr hab
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    let ψ : ℕ → ℝ → ℝ := fun n t =>
      smoothStep ((t - a) / δ n) * (1 - smoothStep ((t - (b - δ n)) / δ n))
    have hψ_int0 : ∀ n, ∫ r in Ioi (0 : ℝ), f r * ψ n r = 0 := by
      intro n
      let d := δ n
      have hd : 0 < d := hδ_pos n
      let u1 : ℝ → ℝ := fun t => smoothStep ((t - a) / d)
      let u1' : ℝ → ℝ := fun t => smoothStep' ((t - a) / d) / d
      let u1'' : ℝ → ℝ := fun t => smoothStep'' ((t - a) / d) / d ^ 2
      let u2 : ℝ → ℝ := fun t => 1 - smoothStep ((t - (b - d)) / d)
      let u2' : ℝ → ℝ := fun t => -smoothStep' ((t - (b - d)) / d) / d
      let u2'' : ℝ → ℝ := fun t => -smoothStep'' ((t - (b - d)) / d) / d ^ 2
      have hu1_d : ∀ t, HasDerivAt u1 (u1' t) t := fun t => by
        have hlin : HasDerivAt (fun x => (x - a) / d) (1 / d) t := by
          simpa using ((hasDerivAt_id t).sub_const a).div_const d
        have hc := (hasDerivAt_smoothStep ((t - a) / d)).comp t hlin
        exact hc.congr_deriv (by dsimp only [u1']; ring)
      have hu1'_d : ∀ t, HasDerivAt u1' (u1'' t) t := fun t => by
        have hlin : HasDerivAt (fun x => (x - a) / d) (1 / d) t := by
          simpa using ((hasDerivAt_id t).sub_const a).div_const d
        have hc := ((hasDerivAt_smoothStep' ((t - a) / d)).comp t hlin).div_const d
        exact hc.congr_deriv (by dsimp only [u1'']; ring)
      have hu2_d : ∀ t, HasDerivAt u2 (u2' t) t := fun t => by
        have hlin : HasDerivAt (fun x => (x - (b - d)) / d) (1 / d) t := by
          simpa using ((hasDerivAt_id t).sub_const (b - d)).div_const d
        have hc := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_smoothStep ((t - (b - d)) / d)).comp t hlin)
        exact hc.congr_deriv (by dsimp only [u2']; ring)
      have hu2'_d : ∀ t, HasDerivAt u2' (u2'' t) t := fun t => by
        have hlin : HasDerivAt (fun x => (x - (b - d)) / d) (1 / d) t := by
          simpa using ((hasDerivAt_id t).sub_const (b - d)).div_const d
        have hc := (((hasDerivAt_smoothStep' ((t - (b - d)) / d)).comp t hlin).neg).div_const d
        exact hc.congr_deriv (by dsimp only [u2'']; ring)
      let ψ' : ℝ → ℝ := fun t => u1' t * u2 t + u1 t * u2' t
      let ψ'' : ℝ → ℝ := fun t => u1'' t * u2 t + 2 * u1' t * u2' t + u1 t * u2'' t
      have hψ_d : ∀ t, HasDerivAt (ψ n) (ψ' t) t := fun t => (hu1_d t).mul (hu2_d t)
      have hψ'_d : ∀ t, HasDerivAt ψ' (ψ'' t) t := fun t => by
        have h1 := (hu1'_d t).mul (hu2_d t)
        have h2 := (hu1_d t).mul (hu2'_d t)
        exact (h1.add h2).congr_deriv (by unfold ψ''; ring)
      have hψ''_c : Continuous ψ'' := by
        have h1 : Continuous u1 := continuous_iff_continuousAt.mpr fun t => (hu1_d t).continuousAt
        have h2 : Continuous u1' := continuous_iff_continuousAt.mpr fun t => (hu1'_d t).continuousAt
        have h3 : Continuous u1'' := (continuous_smoothStep''.comp ((continuous_id.sub continuous_const).div_const d)).div_const _
        have h4 : Continuous u2 := continuous_iff_continuousAt.mpr fun t => (hu2_d t).continuousAt
        have h5 : Continuous u2' := continuous_iff_continuousAt.mpr fun t => (hu2'_d t).continuousAt
        have h6 : Continuous u2'' := ((continuous_smoothStep''.comp ((continuous_id.sub continuous_const).div_const d)).neg).div_const _
        exact ((h3.mul h4).add ((continuous_const.mul h2).mul h5)).add (h1.mul h6)
      have hsupp : ∀ t, t ∉ Ioo a b → ψ n t = 0 ∧ ψ' t = 0 ∧ ψ'' t = 0 := by
        intro t ht
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
        rcases ht with hle | hge
        · have hle0 : (t - a) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
          have h1 : u1 t = 0 := by simp [u1, smoothStep, hle0]
          have h2 : u1' t = 0 := by simp [u1', smoothStep', hle0]
          have h3 : u1'' t = 0 := by simp [u1'', smoothStep'', hle0]
          exact ⟨calc ψ n t = u1 t * u2 t := rfl
            _ = 0 * u2 t := by rw [h1]
            _ = 0 := zero_mul _, by simp [ψ', h1, h2], by simp [ψ'', h1, h2, h3]⟩
        · have hge1 : 1 ≤ (t - (b - d)) / d := (one_le_div hd).mpr (by linarith)
          have hge0 : ¬ (t - (b - d)) / d ≤ 0 := by linarith
          have h1 : u2 t = 0 := by simp [u2, smoothStep, hge0, hge1]
          have h2 : u2' t = 0 := by simp [u2', smoothStep', hge0, hge1]
          have h3 : u2'' t = 0 := by simp [u2'', smoothStep'', hge0, hge1]
          exact ⟨calc ψ n t = u1 t * u2 t := rfl
            _ = u1 t * 0 := by rw [h1]
            _ = 0 := mul_zero _,
            by simp [ψ', h1, h2], by simp [ψ'', h1, h2, h3]⟩
      let Lψ : ℝ → ℝ := fun t => -ψ'' t + t * ψ n t
      have hLψ_c : Continuous Lψ := hψ''_c.neg.add (continuous_id.mul (continuous_iff_continuousAt.mpr fun t => (hψ_d t).continuousAt))
      have hLψ_memLp : MemLp Lψ 2 halfLineVol := by
        refine (memLp_two_iff_integrable_sq hLψ_c.aestronglyMeasurable).mpr ?_
        have h1 : IntegrableOn (fun t => Lψ t ^ 2) (Ioc 0 b) volume :=
          (hLψ_c.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have h2 : IntegrableOn (fun t => Lψ t ^ 2) (Ioi b) volume := by
          refine (integrableOn_zero (s := Ioi b) (μ := volume)).congr_fun (fun t ht => ?_) measurableSet_Ioi
          have h0 := hsupp t (fun h => not_lt.mpr (Set.mem_Ioi.mp ht).le h.2)
          simp [Lψ, h0.1, h0.2.2]
        change IntegrableOn (fun t => Lψ t ^ 2) (Ioi 0) volume
        rw [show Ioi (0 : ℝ) = Ioc 0 b ∪ Ioi b from (Ioc_union_Ioi_eq_Ioi (lt_trans ha hab).le).symm]
        exact h1.union h2
      have hsymm := airyResolvent_isSymmetric f (hLψ_memLp.toLp Lψ)
      have hlhs : ⟪airyResolvent f, hLψ_memLp.toLp Lψ⟫_ℝ = 0 := by
        rw [hf0, inner_zero_left]
      have hrhs : ⟪f, airyResolvent (hLψ_memLp.toLp Lψ)⟫_ℝ = ∫ r in Ioi (0 : ℝ), f r * ψ n r := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [airyResolvent_ae_eq (hLψ_memLp.toLp Lψ), ae_restrict_mem measurableSet_Ioi] with r hr hr0
        rw [hr, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
        congr 1
        have hcongr : airyResolventFun (hLψ_memLp.toLp Lψ) r = airyResolventFun Lψ r := by
          unfold airyResolventFun
          refine integral_congr_ae ?_
          filter_upwards [hLψ_memLp.coeFn_toLp] with t ht
          rw [ht]
        rw [hcongr]
        exact airyResolventFun_diff_op ha hab hψ_d hψ'_d hψ''_c hsupp hr0
      change ⟪airyResolvent f, hLψ_memLp.toLp Lψ⟫_ℝ = ⟪f, airyResolvent (hLψ_memLp.toLp Lψ)⟫_ℝ at hsymm
      linarith
    -- Let `n → ∞` by dominated convergence: `f r * ψ n r → f r * 1_{Ioo a b}(r)`!
    have hf_int_ab : IntegrableOn (fun r => (f : ℝ → ℝ) r) (Ioc a b) volume := by
      have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioc a b)) := memLp_const (1 : ℝ)
      have hf_ab : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc a b)) :=
        (Lp.memLp f).mono_measure (Measure.restrict_mono (fun (r : ℝ) (hr : r ∈ Ioc a b) => lt_trans ha hr.1) le_rfl)
      exact (hf_ab.integrable_mul h1).congr (Filter.Eventually.of_forall fun r => mul_one _)
    have hlim : Tendsto (fun n => ∫ r in Ioc a b, f r * ψ n r) atTop (nhds (∫ r in Ioc a b, f r)) := by
      refine tendsto_integral_of_dominated_convergence (fun r => |f r|) ?_ hf_int_ab.norm ?_ ?_
      · intro n
        have hψc : Continuous (ψ n) :=
          (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_smoothStep _).continuousAt.comp
            (((continuous_id.sub continuous_const).div_const _).continuousAt)).mul
            (continuous_const.sub (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_smoothStep _).continuousAt.comp
              (((continuous_id.sub continuous_const).div_const _).continuousAt)))
        exact (Lp.aestronglyMeasurable f).mono_measure
          (Measure.restrict_mono (fun (r : ℝ) (hr : r ∈ Ioc a b) => lt_trans ha hr.1) le_rfl)
          |>.mul hψc.aestronglyMeasurable
      · intro n
        filter_upwards with r
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := smoothStep_mem_Icc ((r - a) / δ n)
        have h2 := smoothStep_mem_Icc ((r - (b - δ n)) / δ n)
        have hψ_nn : 0 ≤ ψ n r := mul_nonneg h1.1 (by linarith [h2.2])
        have hψ_le : ψ n r ≤ 1 := by
          calc ψ n r = smoothStep ((r - a) / δ n) * (1 - smoothStep ((r - (b - δ n)) / δ n)) := rfl
            _ ≤ 1 * 1 := mul_le_mul h1.2 (by linarith [h2.1]) (by linarith [h2.2]) zero_le_one
            _ = 1 := one_mul 1
        rw [abs_of_nonneg hψ_nn]
        exact mul_le_of_le_one_right (abs_nonneg _) hψ_le
      · have hae_ne : ∀ᵐ r ∂(volume.restrict (Ioc a b)), r ≠ b := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have h0 : volume ({b} : Set ℝ) = 0 := Real.volume_singleton
          filter_upwards [compl_mem_ae_iff.mpr h0] with r hr _
          exact hr
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with r hr hrb
        have hr_gt : a < r := hr.1
        have hr_lt : r < b := lt_of_le_of_ne hr.2 hrb
        have hδ_tend : Tendsto δ atTop (nhds 0) := by
          have h1 : Tendsto (fun n : ℕ => (4 : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
          exact tendsto_const_nhds.div_atTop h1
        have hev := hδ_tend.eventually (Iio_mem_nhds (lt_min (sub_pos.mpr hr_gt) (sub_pos.mpr hr_lt)))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        have h1 : 1 ≤ (r - a) / δ n := (one_le_div (hδ_pos n)).mpr (le_of_lt (lt_of_lt_of_le hn (min_le_left _ _)))
        have h2 : (r - (b - δ n)) / δ n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [lt_of_lt_of_le hn (min_le_right _ _)]) (hδ_pos n).le
        have hs1 : smoothStep ((r - a) / δ n) = 1 := by
          unfold smoothStep; rw [if_neg (by linarith), if_pos h1]
        have hs2 : smoothStep ((r - (b - δ n)) / δ n) = 0 := by
          unfold smoothStep; rw [if_pos h2]
        have hψ1 : ψ n r = 1 := by dsimp only [ψ]; rw [hs1, hs2]; ring
        rw [hψ1, mul_one]
    have hseq0 : ∀ n, ∫ r in Ioc a b, f r * ψ n r = 0 := by
      intro n
      rw [← hψ_int0 n, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      by_cases hr : r ∈ Ioc a b
      · have hr0 : r ∈ Ioi (0 : ℝ) := lt_trans ha hr.1
        simp [Set.indicator_of_mem hr, Set.indicator_of_mem hr0]
      · rw [Set.indicator_of_notMem hr]
        by_cases hr0 : r ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hr0]
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hr
          rcases hr with hle | hgt
          · have h1 : (r - a) / δ n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (hδ_pos n).le
            simp [ψ, smoothStep, h1]
          · have h1 : 1 ≤ (r - (b - δ n)) / δ n := (one_le_div (hδ_pos n)).mpr (by linarith)
            have h2 : ¬ (r - (b - δ n)) / δ n ≤ 0 := by linarith
            simp [ψ, smoothStep, h1, h2]
        · rw [Set.indicator_of_notMem hr0]
    have hlim0 : Tendsto (fun n => ∫ r in Ioc a b, f r * ψ n r) atTop (nhds 0) := by
      simp_rw [hseq0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hlim0
  -- Third, deduce `f = 0` in `L2Half` from `hIoc0` using `Measure.ext_of_Ioc` on each `Ioc (1/(k+1)) (k+2)`!
  apply Lp.ext
  have hae_sub : ∀ k : ℕ, (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 2))] (0 : ℝ → ℝ) := by
    intro k
    let a : ℝ := 1 / ((k : ℝ) + 1)
    let b : ℝ := (k : ℝ) + 2
    have ha : 0 < a := by positivity
    have hab : a < b := by
      have h1 : a ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hf_ab : IntegrableOn (fun r => (f : ℝ → ℝ) r) (Ioc a b) volume := by
      have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioc a b)) := memLp_const (1 : ℝ)
      have hf2 : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc a b)) :=
        (Lp.memLp f).mono_measure (Measure.restrict_mono (fun (r : ℝ) (hr : r ∈ Ioc a b) => lt_trans ha hr.1) le_rfl)
      exact (hf2.integrable_mul h1).congr (Filter.Eventually.of_forall fun r => mul_one _)
    let gPos : ℝ → ℝ := (Ioc a b).indicator (fun r => max (f r) 0)
    let gNeg : ℝ → ℝ := (Ioc a b).indicator (fun r => max (-f r) 0)
    have hgPos_int : Integrable gPos volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact hf_ab.pos_part
    have hgNeg_int : Integrable gNeg volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact hf_ab.neg.pos_part
    let μ1 : Measure ℝ := volume.withDensity (fun r => ENNReal.ofReal (gPos r))
    let μ2 : Measure ℝ := volume.withDensity (fun r => ENNReal.ofReal (gNeg r))
    haveI : IsFiniteMeasure μ1 := isFiniteMeasure_withDensity_ofReal hgPos_int.2
    haveI : IsFiniteMeasure μ2 := isFiniteMeasure_withDensity_ofReal hgNeg_int.2
    have hμ_eq : μ1 = μ2 := by
      apply Measure.ext_of_Ioc
      intro x y hxy
      rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc]
      rw [← ofReal_integral_eq_lintegral_ofReal hgPos_int.integrableOn
        (Filter.Eventually.of_forall fun r => by unfold gPos; apply Set.indicator_nonneg; intro _ _; exact le_max_right _ _),
        ← ofReal_integral_eq_lintegral_ofReal hgNeg_int.integrableOn
        (Filter.Eventually.of_forall fun r => by unfold gNeg; apply Set.indicator_nonneg; intro _ _; exact le_max_right _ _)]
      congr 1
      have hdiff : (∫ r in Ioc x y, gPos r) - (∫ r in Ioc x y, gNeg r) =
          ∫ r in Ioc x y ∩ Ioc a b, f r := by
        rw [← integral_sub hgPos_int.integrableOn hgNeg_int.integrableOn]
        have hrew : (fun r => gPos r - gNeg r) = (Ioc a b).indicator (f : ℝ → ℝ) := by
          ext r
          by_cases hr : r ∈ Ioc a b
          · simp only [gPos, gNeg, Set.indicator_of_mem hr]
            rcases le_total (f r) 0 with hle | hge
            · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
            · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
          · simp [gPos, gNeg, hr]
        rw [hrew, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm]
      have hinter_zero : ∫ r in Ioc x y ∩ Ioc a b, f r = 0 := by
        rw [Ioc_inter_Ioc]
        by_cases hlt : max x a < min y b
        · exact hIoc0 (max x a) (min y b) (lt_of_lt_of_le ha (le_max_right x a)) hlt
        · rw [Ioc_eq_empty hlt, setIntegral_empty]
      rw [hinter_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    have hae_ofReal : (fun r => ENNReal.ofReal (gPos r)) =ᵐ[volume] fun r => ENNReal.ofReal (gNeg r) :=
      (MeasureTheory.withDensity_eq_iff_of_sigmaFinite
        hgPos_int.aemeasurable.ennreal_ofReal
        hgNeg_int.aemeasurable.ennreal_ofReal).mp hμ_eq
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae_ofReal] with r hr hr_mem
    have hr_mem' : r ∈ Ioc a b := hr_mem
    have hnn1 : 0 ≤ gPos r := Set.indicator_nonneg (fun _ _ => le_max_right _ _) r
    have hnn2 : 0 ≤ gNeg r := Set.indicator_nonneg (fun _ _ => le_max_right _ _) r
    have heq_g : gPos r = gNeg r := (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hr
    simp only [gPos, gNeg, Set.indicator_of_mem hr_mem'] at heq_g
    rcases le_total (f r) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by linarith)] at heq_g; change f r = 0; linarith
    · rw [max_eq_left hge, max_eq_right (by linarith)] at heq_g; change f r = 0; linarith
  -- Union over all `k : ℕ` covers `Ioi 0`:
  have hunion : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 2) := by
    ext r
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hr
      obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / r)
      obtain ⟨N2, hN2⟩ := exists_nat_gt r
      let k := max N1 N2
      refine ⟨k, ?_, ?_⟩
      · have hk1 : 1 / r < (k : ℝ) + 1 := lt_of_lt_of_le hN1 (by
          have : (N1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
          linarith)
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hr).mp hk1
        linarith
      · have hk2 : r < (k : ℝ) := lt_of_lt_of_le hN2 (Nat.cast_le.mpr (le_max_right _ _))
        linarith
    · rintro ⟨k, hk1, _⟩
      exact lt_trans (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hk1
  have hae_zero : (f : ℝ → ℝ) =ᵐ[halfLineVol] (0 : ℝ → ℝ) := by
    change (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] (0 : ℝ → ℝ)
    rw [Filter.EventuallyEq, hunion, ae_restrict_iff' (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
    have hall : ∀ᵐ r ∂volume, ∀ k : ℕ, r ∈ Ioc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 2) → f r = 0 := by
      rw [ae_all_iff]
      intro k
      have hk := hae_sub k
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hk
      exact hk
    filter_upwards [hall] with r hr hr_mem
    obtain ⟨k, hk⟩ := mem_iUnion.mp hr_mem
    exact hr k hk
  exact hae_zero.trans (Lp.coeFn_zero ℝ 2 halfLineVol).symm

/-! ### Part 5: `airyEigLp` and eigenvalues of `airyResolvent` -/

lemma memLp_airyEig (k : ℕ) : MemLp (airyEig k) 2 halfLineVol := by
  have hcont : Continuous (airyEig k) :=
    (continuous_Ai.comp (continuous_id.add continuous_const)).div_const _
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
  have hshift : IntegrableOn (fun t => Ai (t + airyZero k) ^ 2) (Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have h1 : Integrable ((Ioi (airyZero k)).indicator (fun u => Ai u ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ai_sq_Ioi (airyZero k))
    refine (h1.comp_add_right (airyZero k)).congr (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : 0 < t
    · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : airyZero k < t + airyZero k))]
    · have hnt : ¬ airyZero k < t + airyZero k := by linarith
      simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        Set.indicator_of_notMem (show t + airyZero k ∉ Ioi (airyZero k) from hnt)]
  have hrew : (fun t => airyEig k t ^ 2) = fun t => (|Ai' (airyZero k)| ^ 2)⁻¹ * Ai (t + airyZero k) ^ 2 := by
    ext t; unfold airyEig; rw [div_pow, div_eq_inv_mul]
  rw [hrew]
  exact hshift.const_mul _

/-- The `k`-th normalized Dirichlet Airy eigenfunction as an element of `L2Half`. -/
noncomputable def airyEigLp (k : ℕ) : L2Half := (memLp_airyEig k).toLp (airyEig k)

theorem orthonormal_airyEigLp : Orthonormal ℝ airyEigLp := by
  rw [orthonormal_iff_ite]
  intro k m
  rw [L2.inner_def]
  have hrew : ∫ t in Ioi (0 : ℝ), ⟪(airyEigLp k : ℝ → ℝ) t, (airyEigLp m : ℝ → ℝ) t⟫_ℝ =
      ∫ t in Ioi (0 : ℝ), airyEig k t * airyEig m t := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_airyEig k).coeFn_toLp, (memLp_airyEig m).coeFn_toLp] with t hk hm
    unfold airyEigLp
    rw [hk, hm, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
  rw [hrew]
  exact integral_airyEig_mul k m

set_option maxHeartbeats 600000 in
/-- Eigenvalue equation: `airyResolvent (airyEigLp k) = (-airyZero k)⁻¹ • airyEigLp k`. -/
theorem airyResolvent_airyEigLp (k : ℕ) :
    airyResolvent (airyEigLp k) = (-airyZero k)⁻¹ • airyEigLp k := by
  have hpt : ∀ r > (0 : ℝ), airyResolventFun (airyEig k) r = (-airyZero k)⁻¹ * airyEig k r := by
    intro r hr
    have hne : -airyZero k ≠ 0 := (neg_pos.mpr (airyZero_neg k)).ne'
    -- Equivalently: `(-airyZero k) * airyResolventFun (airyEig k) r = airyEig k r`!
    suffices hmul : (-airyZero k) * airyResolventFun (airyEig k) r = airyEig k r by
      calc airyResolventFun (airyEig k) r
          = (-airyZero k)⁻¹ * ((-airyZero k) * airyResolventFun (airyEig k) r) := by
              rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = (-airyZero k)⁻¹ * airyEig k r := by rw [hmul]
    -- Write `ψ t := airyEig k t`, `ψ' t := Ai' (t + a_k) / |Ai' a_k|`. Then `-ψ'' + t ψ = (-a_k) ψ`!
    let ψ : ℝ → ℝ := airyEig k
    let ψ' : ℝ → ℝ := fun t => Ai' (t + airyZero k) / |Ai' (airyZero k)|
    have hψ_d : ∀ t, HasDerivAt ψ (ψ' t) t := fun t =>
      ((hasDerivAt_Ai (t + airyZero k)).comp_add_const t (airyZero k)).div_const _
    have hψ'_d : ∀ t, HasDerivAt ψ' ((t + airyZero k) * ψ t) t := fun t => by
      have h1 := ((hasDerivAt_Ai' (t + airyZero k)).comp_add_const t (airyZero k)).div_const |Ai' (airyZero k)|
      exact h1.congr_deriv (by unfold ψ airyEig; ring)
    have hψ0 : ψ 0 = 0 := by simp [ψ, airyEig, Ai_airyZero]
    have hψ_lim : Tendsto ψ atTop (nhds 0) := by
      have h1 := (tendsto_Ai_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := airyZero k)))).div_const |Ai' (airyZero k)|
      rw [zero_div] at h1
      exact h1
    have hψ'_lim : Tendsto ψ' atTop (nhds 0) := by
      have h1 := tendsto_Ai'_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := airyZero k)))
      simpa [ψ', zero_div] using h1.div_const |Ai' (airyZero k)|
    have hint_row : IntegrableOn (fun t => airyGreen r t * ψ t) (Ioi 0) volume := by
      have h := (abs_integral_mul_le_L2 (memLp_airyGreen_row hr.le) (airyEigLp k)).1
      refine h.congr ?_
      filter_upwards [(memLp_airyEig k).coeFn_toLp] with t ht
      change airyGreen r t * ((memLp_airyEig k).toLp (airyEig k) : ℝ → ℝ) t = airyGreen r t * ψ t
      rw [ht]
    -- Split `Ioi 0 = Ioc 0 r ∪ Ioi r`.
    have hsplit : airyResolventFun ψ r =
        (Ai r * ∫ t in (0 : ℝ)..r, airyPhi t * ψ t) +
        (airyPhi r * ∫ t in Ioi r, Ai t * ψ t) := by
      unfold airyResolventFun
      rw [show Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r from (Ioc_union_Ioi_eq_Ioi hr.le).symm,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_row.mono_set Ioc_subset_Ioi_self) (hint_row.mono_set (Ioi_subset_Ioi hr.le))]
      congr 1
      · rw [← intervalIntegral.integral_of_le hr.le, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hr.le] at ht
        unfold airyGreen; rw [min_eq_right ht.2, max_eq_left ht.2]; ring
      · rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        unfold airyGreen; rw [min_eq_left ht.le, max_eq_right ht.le]; ring
    rw [hsplit, mul_add]
    -- Part 1: `(-a_k) * ∫_0^r φ(t) ψ(t) dt = -φ(r) ψ'(r) + φ'(r) ψ(r)`!
    -- Evaluate via limit as `δ ↓ 0` of `∫_δ^r` (since `airyPhi'` is continuous on `[0, r]`!).
    have hint1 : (-airyZero k) * ∫ t in (0 : ℝ)..r, airyPhi t * ψ t =
        -airyPhi r * ψ' r + airyPhi' r * ψ r := by
      rw [← intervalIntegral.integral_const_mul]
      have hftc : ∀ δ ∈ Ioo (0 : ℝ) r,
          ∫ t in δ..r, (-airyZero k) * (airyPhi t * ψ t) =
            (-airyPhi r * ψ' r + airyPhi' r * ψ r) - (-airyPhi δ * ψ' δ + airyPhi' δ * ψ δ) := by
        intro δ hδ
        have hcont : ContinuousOn (fun t => (-airyZero k) * (airyPhi t * ψ t)) (Ici 0) :=
          continuousOn_const.mul (continuousOn_airyPhi.mul
            (continuous_iff_continuousAt.mpr fun t => (hψ_d t).continuousAt).continuousOn)
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := δ) (b := r)
          (f := fun t => -airyPhi t * ψ' t + airyPhi' t * ψ t)
          (fun t ht => by
            rw [uIcc_of_le hδ.2.le] at ht
            have ht0 : 0 < t := lt_of_lt_of_le hδ.1 ht.1
            have h1 : HasDerivAt (fun x => -airyPhi x * ψ' x + airyPhi' x * ψ x)
                (-airyPhi' t * ψ' t + -airyPhi t * ((t + airyZero k) * ψ t) + (t * airyPhi t * ψ t + airyPhi' t * ψ' t)) t :=
              ((hasDerivAt_airyPhi ht0).neg.mul (hψ'_d t)).add ((hasDerivAt_airyPhi' ht0).mul (hψ_d t))
            exact h1.congr_deriv (by ring))
          ((hcont.mono (by rw [uIcc_of_le hδ.2.le]; exact fun t ht => le_trans hδ.1.le ht.1)).intervalIntegrable)
      have hcont_int : ContinuousOn (fun t => (-airyZero k) * (airyPhi t * ψ t)) (Icc 0 r) :=
        continuousOn_const.mul ((continuousOn_airyPhi.mono Icc_subset_Ici_self).mul
          (continuous_iff_continuousAt.mpr fun t => (hψ_d t).continuousAt).continuousOn)
      have hlim_L : Tendsto (fun δ => ∫ t in δ..r, (-airyZero k) * (airyPhi t * ψ t))
          (nhdsWithin 0 (Ioi 0)) (nhds (∫ t in (0 : ℝ)..r, (-airyZero k) * (airyPhi t * ψ t))) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (a := (0 : ℝ)) (b := r)
          (by rw [uIcc_of_le hr.le]; exact hcont_int.integrableOn_Icc)
        have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) r := by rw [uIcc_of_le hr.le]; exact ⟨le_refl 0, hr.le⟩
        have hmem : Icc (0 : ℝ) r ∈ nhdsWithin (0 : ℝ) (Ioi 0) := by
          rw [mem_nhdsWithin]
          exact ⟨Iio r, isOpen_Iio, hr, fun x hx => ⟨hx.2.le, hx.1.le⟩⟩
        exact (hprim 0 h0).mono_of_mem_nhdsWithin (by rwa [uIcc_of_le hr.le])
      have hlim_R : Tendsto (fun δ => (-airyPhi r * ψ' r + airyPhi' r * ψ r) - (-airyPhi δ * ψ' δ + airyPhi' δ * ψ δ))
          (nhdsWithin 0 (Ioi 0)) (nhds (-airyPhi r * ψ' r + airyPhi' r * ψ r)) := by
        have hc1 : ContinuousWithinAt (fun δ => -airyPhi δ * ψ' δ + airyPhi' δ * ψ δ) (Ici 0) 0 :=
          ((continuousOn_airyPhi.neg.mul (continuous_iff_continuousAt.mpr fun t => (hψ'_d t).continuousAt).continuousOn).add
            (continuousOn_airyPhi'.mul (continuous_iff_continuousAt.mpr fun t => (hψ_d t).continuousAt).continuousOn)) 0 (Set.mem_Ici.mpr (le_refl 0))
        have hc2 := hc1.mono Ioi_subset_Ici_self
        have hsub := (tendsto_const_nhds (x := -airyPhi r * ψ' r + airyPhi' r * ψ r)).sub hc2.tendsto
        rw [show -airyPhi r * ψ' r + airyPhi' r * ψ r - (-airyPhi 0 * ψ' 0 + airyPhi' 0 * ψ 0) =
            -airyPhi r * ψ' r + airyPhi' r * ψ r by simp [airyPhi_zero, hψ0]] at hsub
        exact hsub
      have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
          ∫ t in δ..r, (-airyZero k) * (airyPhi t * ψ t) =
            (-airyPhi r * ψ' r + airyPhi' r * ψ r) - (-airyPhi δ * ψ' δ + airyPhi' δ * ψ δ) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with δ hδ1 hδ2
        exact hftc δ ⟨hδ1, hδ2⟩
      exact tendsto_nhds_unique (hlim_L.congr' hev) hlim_R
    -- Part 2: `(-a_k) * ∫_r^∞ Ai(t) ψ(t) dt = Ai(r) ψ'(r) - Ai'(r) ψ(r)`!
    have hint2 : (-airyZero k) * ∫ t in Ioi r, Ai t * ψ t = Ai r * ψ' r - Ai' r * ψ r := by
      have hint_Ai : IntegrableOn (fun t => Ai t * ψ t) (Ioi r) volume := by
        have h1 : IntegrableOn (fun t => Ai t ^ 2) (Ioi r) volume := integrableOn_Ai_sq_Ioi r
        have h2_full : IntegrableOn (fun t => ψ t ^ 2) (Ioi 0) volume :=
          (memLp_two_iff_integrable_sq (memLp_airyEig k).aestronglyMeasurable).mp (memLp_airyEig k)
        have h2 : IntegrableOn (fun t => ψ t ^ 2) (Ioi r) volume := h2_full.mono_set (Ioi_subset_Ioi hr.le)
        refine ((h1.add h2).const_mul (1 / 2 : ℝ)).mono'
          (continuous_Ai.mul (continuous_iff_continuousAt.mpr fun t => (hψ_d t).continuousAt)).aestronglyMeasurable ?_
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
        have hsq : 0 ≤ (|Ai t| - |ψ t|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (Ai t), sq_abs (ψ t)]
      have hlim := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi r hint_Ai tendsto_id).const_mul (-airyZero k)
      have hval : ∀ b : ℝ, (-airyZero k) * ∫ t in r..b, Ai t * ψ t =
          (-Ai b * ψ' b + Ai' b * ψ b) - (-Ai r * ψ' r + Ai' r * ψ r) := by
        intro b
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := b)
          (f := fun t => -Ai t * ψ' t + Ai' t * ψ t)
          (fun t _ => by
            have h1 : HasDerivAt (fun x => -Ai x * ψ' x + Ai' x * ψ x)
                (-Ai' t * ψ' t + -Ai t * ((t + airyZero k) * ψ t) + (t * Ai t * ψ t + Ai' t * ψ' t)) t :=
              ((hasDerivAt_Ai t).neg.mul (hψ'_d t)).add ((hasDerivAt_Ai' t).mul (hψ_d t))
            exact h1.congr_deriv (by ring))
          ((continuous_const.mul (continuous_Ai.mul (continuous_iff_continuousAt.mpr fun t => (hψ_d t).continuousAt))).intervalIntegrable r b)
      simp_rw [hval] at hlim
      have hlim2 : Tendsto (fun b => (-Ai b * ψ' b + Ai' b * ψ b) - (-Ai r * ψ' r + Ai' r * ψ r))
          atTop (nhds (Ai r * ψ' r - Ai' r * ψ r)) := by
        have htop : Tendsto (fun b => -Ai b * ψ' b + Ai' b * ψ b) atTop (nhds 0) := by
          simpa using (tendsto_Ai_atTop.neg.mul hψ'_lim).add (tendsto_Ai'_atTop.mul hψ_lim)
        have hsub := htop.sub (tendsto_const_nhds (x := -Ai r * ψ' r + Ai' r * ψ r))
        have heq_lim : 0 - (-Ai r * ψ' r + Ai' r * ψ r) = Ai r * ψ' r - Ai' r * ψ r := by ring
        rwa [heq_lim] at hsub
      exact tendsto_nhds_unique hlim hlim2
    calc (-airyZero k) * (Ai r * ∫ t in (0 : ℝ)..r, airyPhi t * ψ t) +
          (-airyZero k) * (airyPhi r * ∫ t in Ioi r, Ai t * ψ t)
        = Ai r * ((-airyZero k) * ∫ t in (0 : ℝ)..r, airyPhi t * ψ t) +
          airyPhi r * ((-airyZero k) * ∫ t in Ioi r, Ai t * ψ t) := by ring
      _ = Ai r * (-airyPhi r * ψ' r + airyPhi' r * ψ r) +
          airyPhi r * (Ai r * ψ' r - Ai' r * ψ r) := by rw [hint1, hint2]
      _ = ψ r := by linear_combination -ψ r * airy_wronskian_phi r hr.le
  apply Lp.ext
  filter_upwards [airyResolvent_ae_eq (airyEigLp k), Lp.coeFn_smul (-airyZero k)⁻¹ (airyEigLp k),
    (memLp_airyEig k).coeFn_toLp, ae_restrict_mem measurableSet_Ioi] with r hTr hsmul heig hr
  rw [hTr, hsmul, Pi.smul_apply, smul_eq_mul]
  have heig' : (airyEigLp k : ℝ → ℝ) r = airyEig k r := heig
  rw [heig']
  have hcongr : airyResolventFun (airyEigLp k) r = airyResolventFun (airyEig k) r := by
    unfold airyResolventFun
    refine integral_congr_ae ?_
    filter_upwards [(memLp_airyEig k).coeFn_toLp] with t ht
    have ht' : (airyEigLp k : ℝ → ℝ) t = airyEig k t := ht
    rw [ht']
  rw [hcongr]
  exact hpt r hr

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

