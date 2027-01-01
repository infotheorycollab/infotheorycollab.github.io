import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GaussianLaws
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GaussianProjections

/-! Gamma convolution, Beta ratio, chi-square law of `‖g‖²` for `g ~ N(0, I_n)`,
    and exact Beta law of `‖P g‖² / ‖g‖²` for any rank-`k` orthogonal projector `P`. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-- Core Beta-Gamma joint transformation: if `X ~ Gamma(a, r)` and `Y ~ Gamma(b, r)` are
    independent, then `(X + Y, X / (X + Y)) ~ Gamma(a + b, r) × Beta(a, b)`. -/
theorem gammaMeasure_add_and_ratio {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    Measure.map (fun p : ℝ × ℝ => (p.1 + p.2, p.1 / (p.1 + p.2)))
      ((gammaMeasure a r).prod (gammaMeasure b r)) =
    (gammaMeasure (a + b) r).prod (betaMeasure a b) := by
  classical
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have : IsProbabilityMeasure (gammaMeasure b r) := isProbabilityMeasure_gammaMeasure hb hr
  have : IsProbabilityMeasure (gammaMeasure (a + b) r) :=
    isProbabilityMeasure_gammaMeasure (add_pos ha hb) hr
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hmeas_beta : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  have hmeas_phi : Measurable (fun p : ℝ × ℝ => (p.1 + p.2, p.1 / (p.1 + p.2))) :=
    (measurable_fst.add measurable_snd).prodMk (measurable_fst.div (measurable_fst.add measurable_snd))
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hmeas_phi (hs.prod ht)]
  -- Express both sides as double Lebesgue integrals over (0, ∞) × (0, 1) and (0, ∞) × (0, ∞)
  have hlhs_eq : (gammaMeasure (a + b) r) s * (betaMeasure a b) t =
      ∫⁻ y in Ioo 0 1 ∩ t, betaPDF a b y * ∫⁻ x in Ioi 0 ∩ s, gammaPDF (a + b) r x := by
    have hgamma_s : (gammaMeasure (a + b) r) s = ∫⁻ x in Ioi 0 ∩ s, gammaPDF (a + b) r x := by
      rw [gammaMeasure, withDensity_apply _ hs]
      have hpart : s = (Ioi 0 ∩ s) ∪ (Iic 0 ∩ s) := by
        ext x; simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iic]
        rcases lt_or_ge 0 x with h | h <;> tauto
      have hdisj : Disjoint (Ioi 0 ∩ s) (Iic 0 ∩ s) :=
        Disjoint.mono inter_subset_left inter_subset_left (by
          rw [Set.disjoint_iff]; rintro x ⟨h1, h2⟩; linarith [mem_Ioi.mp h1, mem_Iic.mp h2])
      conv_lhs => rw [hpart]
      rw [lintegral_union (measurableSet_Iic.inter hs) hdisj]
      have h0 : ∫⁻ x in Iic 0 ∩ s, gammaPDF (a + b) r x = 0 := by
        have hle : (∫⁻ x in Iic 0 ∩ s, gammaPDF (a + b) r x) ≤ ∫⁻ x in Iic 0, gammaPDF (a + b) r x :=
          lintegral_mono_set inter_subset_left
        have hzero : ∫⁻ x in Iic 0, gammaPDF (a + b) r x = 0 := by
          rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
            setLIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) => gammaPDF_of_neg hx,
            lintegral_zero]
        exact le_antisymm (hle.trans_eq hzero) zero_le
      rw [h0, add_zero]
    have hbeta_t : (betaMeasure a b) t = ∫⁻ y in Ioo 0 1 ∩ t, betaPDF a b y := by
      rw [betaMeasure, withDensity_apply _ ht]
      have hpart : t = (Ioo 0 1 ∩ t) ∪ ((Ioo 0 1)ᶜ ∩ t) := by
        ext y; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
      have hdisj : Disjoint (Ioo 0 1 ∩ t) ((Ioo 0 1)ᶜ ∩ t) :=
        Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right
      conv_lhs => rw [hpart]
      rw [lintegral_union (measurableSet_Ioo.compl.inter ht) hdisj]
      have h0 : ∫⁻ y in (Ioo 0 1)ᶜ ∩ t, betaPDF a b y = 0 := by
        refine setLIntegral_eq_zero (measurableSet_Ioo.compl.inter ht) fun y hy => ?_
        have hy' : ¬ (0 < y ∧ y < 1) := hy.1
        rcases le_or_gt y 0 with hle | hgt
        · exact betaPDF_eq_zero_of_nonpos hle
        · have hge : 1 ≤ y := not_lt.mp fun hlt => hy' ⟨hgt, hlt⟩
          unfold betaPDF betaPDFReal
          simp [not_lt.mpr hge]
      rw [h0, add_zero]
    rw [hgamma_s, hbeta_t, mul_comm, ← lintegral_mul_const _ hmeas_beta]
  -- For each y ∈ (0, 1) ∩ t, substitute v = x * (1 - y) in the inner integral
  have hstep1 : (∫⁻ y in Ioo 0 1 ∩ t, betaPDF a b y * ∫⁻ x in Ioi 0 ∩ s, gammaPDF (a + b) r x) =
      ∫⁻ y in Ioo 0 1 ∩ t, ∫⁻ v in Ioi 0,
        (if v / (1 - y) ∈ s then
          betaPDF a b y * gammaPDF (a + b) r (v / (1 - y)) * ENNReal.ofReal (1 - y)⁻¹
        else 0) := by
    refine setLIntegral_congr_fun (measurableSet_Ioo.inter ht) fun y hy => ?_
    have hy0 : 0 < y := hy.1.1
    have hy1 : y < 1 := hy.1.2
    have h1my : 0 < 1 - y := sub_pos.mpr hy1
    let g : ℝ → ℝ := fun v => v / (1 - y)
    have hg_img : g '' (Ioi 0 ∩ g ⁻¹' s) = Ioi 0 ∩ s := by
      ext x
      simp only [mem_image, mem_inter_iff, mem_Ioi, mem_preimage, g]
      constructor
      · rintro ⟨v, ⟨hv0, hvs⟩, rfl⟩
        exact ⟨div_pos hv0 h1my, hvs⟩
      · rintro ⟨hx0, hxs⟩
        refine ⟨x * (1 - y), ⟨mul_pos hx0 h1my, ?_⟩, ?_⟩
        · rwa [mul_div_cancel_right₀ x h1my.ne']
        · exact mul_div_cancel_right₀ x h1my.ne'
    have hg_deriv : ∀ v ∈ Ioi 0 ∩ g ⁻¹' s, HasDerivWithinAt g (1 - y)⁻¹ (Ioi 0 ∩ g ⁻¹' s) v := by
      intro v _
      have h := (hasDerivAt_id v).div_const (1 - y)
      simpa [g, one_div] using h.hasDerivWithinAt
    have hg_inj : InjOn g (Ioi 0 ∩ g ⁻¹' s) := fun v₁ _ v₂ _ h => by
      dsimp [g] at h; exact (div_left_inj₀ h1my.ne').mp h
    have hmeas_dom : MeasurableSet (Ioi 0 ∩ g ⁻¹' s) :=
      measurableSet_Ioi.inter (hs.preimage (measurable_id.div_const _))
    rw [← hg_img, lintegral_image_eq_lintegral_abs_deriv_mul hmeas_dom hg_deriv hg_inj,
      ← lintegral_const_mul _ (by
        have hm1 : Measurable (gammaPDF (a + b) r) := (measurable_gammaPDFReal (a + b) r).ennreal_ofReal
        exact measurable_const.mul (hm1.comp (measurable_id.div_const _)))]
    rw [← lintegral_indicator hmeas_dom, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun v => ?_
    by_cases hv : 0 < v
    · by_cases hvs : v / (1 - y) ∈ s
      · simp only [indicator_of_mem (show v ∈ Ioi 0 ∩ g ⁻¹' s from ⟨hv, hvs⟩),
          indicator_of_mem (show v ∈ Ioi 0 from hv), ite_eq_left hvs, g,
          abs_of_pos (inv_pos.mpr h1my)]
        rw [mul_comm (ENNReal.ofReal (1 - y)⁻¹), ← mul_assoc]
      · simp only [indicator_of_notMem (show v ∉ Ioi 0 ∩ g ⁻¹' s from fun h => hvs h.2),
          indicator_of_mem (show v ∈ Ioi 0 from hv), ite_eq_right hvs]
    · simp only [indicator_of_notMem (show v ∉ Ioi 0 ∩ g ⁻¹' s from fun h => hv h.1),
        indicator_of_notMem (show v ∉ Ioi 0 from hv)]
  -- Swap y and v by Tonelli, then for fixed v > 0 substitute u = v * y / (1 - y)
  have htonelli :
      (∫⁻ y in Ioo 0 1 ∩ t, ∫⁻ v in Ioi 0,
        (if v / (1 - y) ∈ s then
          betaPDF a b y * gammaPDF (a + b) r (v / (1 - y)) * ENNReal.ofReal (1 - y)⁻¹
        else 0)) =
      ∫⁻ v in Ioi 0, ∫⁻ y in Ioo 0 1 ∩ t,
        (if v / (1 - y) ∈ s then
          betaPDF a b y * gammaPDF (a + b) r (v / (1 - y)) * ENNReal.ofReal (1 - y)⁻¹
        else 0) := by
    have hmeas_F : Measurable (fun p : ℝ × ℝ =>
        if p.2 / (1 - p.1) ∈ s then
          betaPDF a b p.1 * gammaPDF (a + b) r (p.2 / (1 - p.1)) * ENNReal.ofReal (1 - p.1)⁻¹
        else 0) := by
      have hm_div : Measurable (fun p : ℝ × ℝ => p.2 / (1 - p.1)) :=
        measurable_snd.div (measurable_const.sub measurable_fst)
      have hm_g : Measurable (gammaPDF (a + b) r) := (measurable_gammaPDFReal (a + b) r).ennreal_ofReal
      exact Measurable.ite (hs.preimage hm_div)
        (((hmeas_beta.comp measurable_fst).mul (hm_g.comp hm_div)).mul
          ((measurable_const.sub measurable_fst).inv.ennreal_ofReal))
        measurable_const
    exact lintegral_lintegral_swap hmeas_F.aemeasurable
  have hstep2 :
      (∫⁻ v in Ioi 0, ∫⁻ y in Ioo 0 1 ∩ t,
        (if v / (1 - y) ∈ s then
          betaPDF a b y * gammaPDF (a + b) r (v / (1 - y)) * ENNReal.ofReal (1 - y)⁻¹
        else 0)) =
      ∫⁻ v in Ioi 0, ∫⁻ u in Ioi 0,
        (if u + v ∈ s ∧ u / (u + v) ∈ t then gammaPDF a r u * gammaPDF b r v else 0) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 < v := hv
    -- Map ψ(u) = u / (u + v) sends {u > 0 | u + v ∈ s ∧ u / (u + v) ∈ t} bijectively onto {y ∈ (0,1) ∩ t | v / (1 - y) ∈ s}
    let ψ : ℝ → ℝ := fun u => u / (u + v)
    let D_u : Set ℝ := {u : ℝ | 0 < u ∧ u + v ∈ s ∧ u / (u + v) ∈ t}
    let D_y : Set ℝ := {y : ℝ | y ∈ Ioo 0 1 ∩ t ∧ v / (1 - y) ∈ s}
    have hDu_meas : MeasurableSet D_u := by
      have h1 : D_u = (Ioi 0 ∩ (fun u => u + v) ⁻¹' s) ∩ (fun u => u / (u + v)) ⁻¹' t := by
        ext u; simp [D_u, and_assoc]
      rw [h1]
      exact (measurableSet_Ioi.inter (hs.preimage (measurable_id.add_const v))).inter
        (ht.preimage (measurable_id.div (measurable_id.add_const v)))
    have hDy_meas : MeasurableSet D_y := by
      have h1 : D_y = (Ioo 0 1 ∩ t) ∩ (fun y => v / (1 - y)) ⁻¹' s := by
        ext y; simp [D_y]
      rw [h1]
      exact (measurableSet_Ioo.inter ht).inter
        (hs.preimage (measurable_const.div (measurable_const.sub measurable_id)))
    have hψ_img : ψ '' D_u = D_y := by
      ext y
      simp only [mem_image, D_u, D_y, mem_setOf_eq, mem_inter_iff, mem_Ioo, ψ]
      constructor
      · rintro ⟨u, ⟨hu0, huv_s, huv_t⟩, rfl⟩
        have huv : 0 < u + v := add_pos hu0 hv0
        have h1my : 1 - u / (u + v) = v / (u + v) := by field_simp [huv.ne']; ring
        refine ⟨⟨⟨div_pos hu0 huv, (div_lt_one huv).mpr (by linarith)⟩, huv_t⟩, ?_⟩
        rw [h1my, div_div_eq_mul_div, mul_div_cancel_left₀ _ hv0.ne']
        exact huv_s
      · rintro ⟨⟨⟨hy0, hy1⟩, hyt⟩, hys⟩
        have h1my : 0 < 1 - y := sub_pos.mpr hy1
        let u := v * y / (1 - y)
        have hu0 : 0 < u := by dsimp [u]; positivity
        have huv : u + v = v / (1 - y) := by dsimp [u]; field_simp [h1my.ne']; ring
        have hratio : u / (u + v) = y := by rw [huv]; dsimp [u]; field_simp [h1my.ne', hv0.ne']
        exact ⟨u, ⟨hu0, by rwa [huv], by rwa [hratio]⟩, hratio⟩
    have hψ_deriv : ∀ u ∈ D_u, HasDerivWithinAt ψ (v / (u + v) ^ 2) D_u u := by
      intro u hu
      have huv : u + v ≠ 0 := (add_pos hu.1 hv0).ne'
      have h := (hasDerivAt_id u).div ((hasDerivAt_id u).add_const v) huv
      have heq : (1 * (u + v) - u * 1) / (u + v) ^ 2 = v / (u + v) ^ 2 := by ring
      rw [← heq]
      exact h.hasDerivWithinAt
    have hψ_inj : InjOn ψ D_u := by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp [ψ] at heq
      have h1 : 0 < u₁ + v := add_pos hu₁.1 hv0
      have h2 : 0 < u₂ + v := add_pos hu₂.1 hv0
      have hmul : u₁ * (u₂ + v) = u₂ * (u₁ + v) := (div_eq_div_iff h1.ne' h2.ne').mp heq
      nlinarith
    have hrewrite_lhs :
        (∫⁻ y in Ioo 0 1 ∩ t,
          if v / (1 - y) ∈ s then
            betaPDF a b y * gammaPDF (a + b) r (v / (1 - y)) * ENNReal.ofReal (1 - y)⁻¹
          else 0) =
        ∫⁻ y in D_y, betaPDF a b y * gammaPDF (a + b) r (v / (1 - y)) * ENNReal.ofReal (1 - y)⁻¹ := by
      rw [← lintegral_indicator (measurableSet_Ioo.inter ht), ← lintegral_indicator hDy_meas]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Ioo 0 1 ∩ t
      · by_cases hys : v / (1 - y) ∈ s
        · simp only [indicator_of_mem hy, indicator_of_mem (show y ∈ D_y from ⟨hy, hys⟩), ite_eq_left hys]
        · simp only [indicator_of_mem hy, indicator_of_notMem (show y ∉ D_y from fun h => hys h.2),
            ite_eq_right hys]
      · simp only [indicator_of_notMem hy, indicator_of_notMem (show y ∉ D_y from fun h => hy h.1)]
    have hrewrite_rhs :
        (∫⁻ u in Ioi 0,
          if u + v ∈ s ∧ u / (u + v) ∈ t then gammaPDF a r u * gammaPDF b r v else 0) =
        ∫⁻ u in D_u, gammaPDF a r u * gammaPDF b r v := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hDu_meas]
      refine lintegral_congr fun u => ?_
      by_cases hu : 0 < u
      · by_cases hst : u + v ∈ s ∧ u / (u + v) ∈ t
        · simp only [indicator_of_mem (show u ∈ Ioi 0 from hu),
            indicator_of_mem (show u ∈ D_u from ⟨hu, hst.1, hst.2⟩), ite_eq_left hst]
        · simp only [indicator_of_mem (show u ∈ Ioi 0 from hu),
            indicator_of_notMem (show u ∉ D_u from fun h => hst ⟨h.2.1, h.2.2⟩), ite_eq_right hst]
      · simp only [indicator_of_notMem (show u ∉ Ioi 0 from hu),
          indicator_of_notMem (show u ∉ D_u from fun h => hu h.1)]
    rw [hrewrite_lhs, hrewrite_rhs, ← hψ_img,
      lintegral_image_eq_lintegral_abs_deriv_mul hDu_meas hψ_deriv hψ_inj]
    refine setLIntegral_congr_fun hDu_meas fun u hu => ?_
    have hu0 : 0 < u := hu.1
    have huv : 0 < u + v := add_pos hu0 hv0
    have hψ0 : 0 < ψ u := div_pos hu0 huv
    have hψ1 : ψ u < 1 := (div_lt_one huv).mpr (by linarith)
    have h1mψ : 1 - ψ u = v / (u + v) := by dsimp [ψ]; field_simp [huv.ne']; ring
    have hv_div : v / (1 - ψ u) = u + v := by
      rw [h1mψ, div_div_eq_mul_div, mul_div_cancel_left₀ _ hv0.ne']
    rw [betaPDF_of_pos_lt_one hψ0 hψ1, hv_div, gammaPDF_of_nonneg huv.le,
      gammaPDF_of_nonneg hu0.le, gammaPDF_of_nonneg hv0.le,
      abs_of_pos (div_pos hv0 (sq_pos_of_pos huv))]
    have hpos1 : 0 ≤ 1 / beta a b * ψ u ^ (a - 1) * (1 - ψ u) ^ (b - 1) := by
      have : 0 < 1 - ψ u := sub_pos.mpr hψ1
      have : 0 < beta a b := beta_pos ha hb
      positivity
    have hpos2 : 0 ≤ r ^ (a + b) / Gamma (a + b) * (u + v) ^ (a + b - 1) * Real.exp (-(r * (u + v))) := by
      have : 0 < Gamma (a + b) := Gamma_pos_of_pos (add_pos ha hb)
      positivity
    have hpos3 : 0 ≤ (1 - ψ u)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hψ1).le
    have hpos4 : 0 ≤ v / (u + v) ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul hpos1, ← ENNReal.ofReal_mul (mul_nonneg hpos1 hpos2),
      ← ENNReal.ofReal_mul hpos4, ← ENNReal.ofReal_mul (by
        have : 0 < Gamma a := Gamma_pos_of_pos ha; positivity)]
    congr 1
    rw [h1mψ, beta, Real.rpow_add hr,
      Real.div_rpow hu0.le huv.le, Real.div_rpow hv0.le huv.le]
    have hpow_uv : (u + v) ^ (a + b - 1) = (u + v) ^ (a - 1) * (u + v) ^ (b - 1) * (u + v) := by
      rw [← Real.rpow_add huv, ← Real.rpow_add_one huv.ne']
      congr 1; ring
    have hexp : Real.exp (-(r * (u + v))) = Real.exp (-(r * u)) * Real.exp (-(r * v)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hpow_uv, hexp]
    have hga : 0 < Gamma a := Gamma_pos_of_pos ha
    have hgb : 0 < Gamma b := Gamma_pos_of_pos hb
    have hgab : 0 < Gamma (a + b) := Gamma_pos_of_pos (add_pos ha hb)
    have huva : 0 < (u + v) ^ (a - 1) := Real.rpow_pos_of_pos huv _
    have huvb : 0 < (u + v) ^ (b - 1) := Real.rpow_pos_of_pos huv _
    field_simp [hga.ne', hgb.ne', hgab.ne', hv0.ne', huv.ne', huva.ne', huvb.ne']
  -- Connect RHS to ((gammaMeasure a r).prod (gammaMeasure b r)) (phi ⁻¹' (s ×ˢ t))
  have hrhs_eq :
      ((gammaMeasure a r).prod (gammaMeasure b r))
        ((fun p : ℝ × ℝ => (p.1 + p.2, p.1 / (p.1 + p.2))) ⁻¹' (s ×ˢ t)) =
      ∫⁻ v in Ioi 0, ∫⁻ u in Ioi 0,
        (if u + v ∈ s ∧ u / (u + v) ∈ t then gammaPDF a r u * gammaPDF b r v else 0) := by
    have hmeas_pre : MeasurableSet
        ((fun p : ℝ × ℝ => (p.1 + p.2, p.1 / (p.1 + p.2))) ⁻¹' (s ×ˢ t)) := hmeas_phi (hs.prod ht)
    rw [Measure.prod_apply_symm hmeas_pre]
    have hmeas_b : Measurable (gammaPDF b r) := (measurable_gammaPDFReal b r).ennreal_ofReal
    have hmeas_a : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
    have hmeas_inner : Measurable (fun v : ℝ =>
        (gammaMeasure a r) {u : ℝ | u + v ∈ s ∧ u / (u + v) ∈ t}) := by
      simpa [Set.preimage] using measurable_measure_prodMk_right hmeas_pre (μ := gammaMeasure a r)
    change ∫⁻ v, (gammaMeasure a r) {u : ℝ | u + v ∈ s ∧ u / (u + v) ∈ t} ∂(gammaMeasure b r) = _
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_b hmeas_inner]
    simp only [Pi.mul_apply]
    -- Restrict outer integral to Ioi 0
    have houter : (∫⁻ v, gammaPDF b r v * (gammaMeasure a r) {u : ℝ | u + v ∈ s ∧ u / (u + v) ∈ t}) =
        ∫⁻ v in Ioi 0, gammaPDF b r v * (gammaMeasure a r) {u : ℝ | u + v ∈ s ∧ u / (u + v) ∈ t} := by
      rw [← lintegral_add_compl _ measurableSet_Ioi]
      have h0 : ∫⁻ v in (Ioi (0 : ℝ))ᶜ,
          gammaPDF b r v * (gammaMeasure a r) {u : ℝ | u + v ∈ s ∧ u / (u + v) ∈ t} = 0 := by
        rw [compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
          setLIntegral_congr_fun measurableSet_Iio fun v (hv : v < 0) => by
            rw [gammaPDF_of_neg hv, zero_mul], lintegral_zero]
      rw [h0, add_zero]
    rw [houter]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    have hset_meas : MeasurableSet {u : ℝ | u + v ∈ s ∧ u / (u + v) ∈ t} :=
      (hs.preimage (measurable_id.add_const v)).inter
        (ht.preimage (measurable_id.div (measurable_id.add_const v)))
    rw [gammaMeasure, withDensity_apply _ hset_meas,
      ← lintegral_indicator hset_meas, ← lintegral_const_mul _ (hmeas_a.indicator hset_meas)]
    -- Restrict inner integral to Ioi 0
    rw [← lintegral_add_compl _ measurableSet_Ioi]
    have hinner0 : ∫⁻ u in (Ioi (0 : ℝ))ᶜ,
        gammaPDF b r v * Set.indicator {u : ℝ | u + v ∈ s ∧ u / (u + v) ∈ t} (gammaPDF a r) u = 0 := by
      rw [compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      refine setLIntegral_eq_zero measurableSet_Iio fun u (hu : u < 0) => ?_
      by_cases hmem : u ∈ {u : ℝ | u + v ∈ s ∧ u / (u + v) ∈ t}
      · simp [Set.indicator_of_mem hmem, gammaPDF_of_neg hu]
      · simp [Set.indicator_of_notMem hmem]
    rw [hinner0, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    by_cases hmem : u + v ∈ s ∧ u / (u + v) ∈ t
    · simp only [Set.indicator_of_mem (show u ∈ {u : ℝ | u + v ∈ s ∧ u / (u + v) ∈ t} from hmem),
        ite_eq_left hmem, mul_comm]
    · simp only [Set.indicator_of_notMem (show u ∉ {u : ℝ | u + v ∈ s ∧ u / (u + v) ∈ t} from hmem),
        ite_eq_right hmem, mul_zero]
  rw [hlhs_eq, hstep1, htonelli, hstep2, ← hrhs_eq]

/-- Corollary 1: Gamma convolution `X + Y ~ Gamma(a + b, r)`. -/
theorem gammaMeasure_add {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    Measure.map (fun p : ℝ × ℝ => p.1 + p.2)
      ((gammaMeasure a r).prod (gammaMeasure b r)) = gammaMeasure (a + b) r := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hmeas_phi : Measurable (fun p : ℝ × ℝ => (p.1 + p.2, p.1 / (p.1 + p.2))) :=
    (measurable_fst.add measurable_snd).prodMk (measurable_fst.div (measurable_fst.add measurable_snd))
  have h := congrArg (Measure.map Prod.fst) (gammaMeasure_add_and_ratio ha hb hr)
  rw [Measure.map_map measurable_fst hmeas_phi, Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

/-- Corollary 2: Beta ratio `X / (X + Y) ~ Beta(a, b)`. -/
theorem gammaMeasure_ratio {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    Measure.map (fun p : ℝ × ℝ => p.1 / (p.1 + p.2))
      ((gammaMeasure a r).prod (gammaMeasure b r)) = betaMeasure a b := by
  have : IsProbabilityMeasure (gammaMeasure (a + b) r) :=
    isProbabilityMeasure_gammaMeasure (add_pos ha hb) hr
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hmeas_phi : Measurable (fun p : ℝ × ℝ => (p.1 + p.2, p.1 / (p.1 + p.2))) :=
    (measurable_fst.add measurable_snd).prodMk (measurable_fst.div (measurable_fst.add measurable_snd))
  have h := congrArg (Measure.map Prod.snd) (gammaMeasure_add_and_ratio ha hb hr)
  rw [Measure.map_map measurable_snd hmeas_phi, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- Corollary 3: Squared Euclidean norm of `X ~ N(0, I_n)` is `χ²_n = Gamma(n / 2, 1 / 2)` for `n ≥ 1`. -/
theorem map_realEnergy_stdRealGaussianVec {n : ℕ} (hn : 1 ≤ n) :
    Measure.map realEnergy (stdRealGaussianVec n) = gammaMeasure ((n : ℝ) / 2) (1 / 2) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have hmp := MeasureTheory.measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)
      have heq : realEnergy (n := 1) = (fun t : ℝ => t ^ 2) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
        ext x; simp [realEnergy]
      rw [heq, ← Measure.map_map (by fun_prop) (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable]
      have hmap : Measure.map (MeasurableEquiv.funUnique (Fin 1) ℝ) (stdRealGaussianVec 1) =
          gaussianReal 0 1 := hmp.map_eq
      rw [hmap, map_sq_gaussianReal_zero_one]
      simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have ihk := ih hk1
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) => gaussianReal 0 1) 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hsplit : realEnergy (n := k + 1) =
          (fun p : ℝ × ℝ => p.1 + p.2) ∘
          (fun q : ℝ × (Fin k → ℝ) => (q.1 ^ 2, realEnergy q.2)) ∘ e := by
        ext x; simp [realEnergy, e, Fin.sum_univ_succ, Fin.tail]
      have hmeas_add : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
      have hmeas_sq : Measurable (fun t : ℝ => t ^ 2) := by fun_prop
      have hmeas_en : Measurable (realEnergy (n := k)) := by
        unfold realEnergy
        exact Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2
      have hmeas_pair : Measurable (fun q : ℝ × (Fin k → ℝ) => (q.1 ^ 2, realEnergy q.2)) :=
        (hmeas_sq.comp measurable_fst).prodMk (hmeas_en.comp measurable_snd)
      rw [hsplit, ← Measure.map_map hmeas_add (hmeas_pair.comp e.measurable),
        ← Measure.map_map hmeas_pair e.measurable]
      have he_map : Measure.map e (stdRealGaussianVec (k + 1)) =
          (gaussianReal 0 1).prod (stdRealGaussianVec k) := hmp.map_eq
      have hprod_map : Measure.map (fun q : ℝ × (Fin k → ℝ) => (q.1 ^ 2, realEnergy q.2))
          ((gaussianReal 0 1).prod (stdRealGaussianVec k)) =
          (Measure.map (fun t : ℝ => t ^ 2) (gaussianReal 0 1)).prod
            (Measure.map realEnergy (stdRealGaussianVec k)) :=
        (Measure.map_prod_map _ _ hmeas_sq hmeas_en).symm
      rw [he_map, hprod_map, map_sq_gaussianReal_zero_one, ihk,
        gammaMeasure_add (by norm_num) (by positivity) (by norm_num)]
      congr 1; push_cast; ring

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

section ProjectionEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The squared norm of a standard Gaussian vector has its exact chi-square law. -/
theorem stdGaussian_map_norm_sq (hn : 1 ≤ Module.finrank ℝ E) :
    (stdGaussian E).map (fun x : E => ‖x‖ ^ 2) =
      gammaMeasure ((Module.finrank ℝ E : ℝ) / 2) (1 / 2) := by
  let b := stdOrthonormalBasis ℝ E
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop) (by fun_prop)]
  have hnorm (x : Fin (Module.finrank ℝ E) → ℝ) :
      ‖∑ i, x i • b i‖ ^ 2 = realEnergy x := by
    have hx : ∑ i, x i • b i = b.repr.symm (WithLp.toLp 2 x) := b.sum_repr_symm _
    rw [hx, b.repr.symm.norm_map, EuclideanSpace.real_norm_sq_eq]
    rfl
  simp_rw [Function.comp_def, hnorm]
  exact map_realEnergy_stdRealGaussianVec hn

/-- The energy in a fixed real subspace is chi-square with degrees of freedom its dimension. -/
theorem stdGaussian_map_projection_energy (V : Submodule ℝ E) (hV : 1 ≤ Module.finrank ℝ V) :
    (stdGaussian E).map (fun x : E => ‖V.orthogonalProjectionOnto x‖ ^ 2) =
      gammaMeasure ((Module.finrank ℝ V : ℝ) / 2) (1 / 2) := by
  change (stdGaussian E).map ((fun y : V => ‖y‖ ^ 2) ∘ V.orthogonalProjectionOnto) = _
  rw [← Measure.map_map (f := V.orthogonalProjectionOnto) (g := fun y : V => ‖y‖ ^ 2)
    (by fun_prop) (by fun_prop), stdGaussian_map_orthogonalProjection]
  exact stdGaussian_map_norm_sq hV

end ProjectionEnergy

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
