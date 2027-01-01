import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionOperational
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionPiecewiseC1

/-! The printed real-integral form of the operational compression bound. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

set_option maxHeartbeats 2000000 in
/-- In Theorem 4(a) both displayed real integrals are finite, and the
inequality holds for the actual achievable region and literal subsolution
hypotheses. -/
theorem theorem4_part_a_printed {P N1 N2 b D1 D2 slope : ℝ} {u : ℝ → ℝ}
    {knots : Finset ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2)
    (hb : 0 < b) (hb₁ : b < 1) (hD1 : p2pLimit P N1 b ≤ D1) (hD1₁ : D1 ≤ 1)
    (hAch : (D1, D2) ∈ AchievableRegion2 P N1 N2 b)
    (hC1 : CompressionPiecewiseC1 u 0 (wParam P N1 N2) knots) (h0 : u 0 = 1)
    (hRange : ∀ s ∈ Icc 0 (wParam P N1 N2), u s ≤ 1)
    (hAbove : ∀ s ∈ Ioc 0 (wParam P N1 N2), dFn b (cParam P N1) s < u s)
    (hDeriv : HasDerivWithinAt u slope (Icc 0 (wParam P N1 N2)) 0)
    (hSlope : -(b * cParam P N1) < slope)
    (hSub : ∀ s ∈ Ioo 0 (wParam P N1 N2), s ∉ knots →
      deriv u s ≤ -(Psi0 b (cParam P N1) (p2pLimit P N1 b) D1 s (u s) / (1 + s)))
    (hGap : D2 < u (wParam P N1 N2))
    (T : ℝ) (hT : 0 < T) (hT_le : T ≤ Tstar (u (wParam P N1 N2)) D2) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 b
    let δ := deltaExcess D1 d1
    let L (t : ℝ) := (u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
      (δ + Real.log ((1 + t) / (1 + t * d1)))
    let W (s : ℝ) := Real.exp (∫ v in Ioc (0 : ℝ) s, lambdaPsi0 b c d1 D1 v (u v))
    let R (s : ℝ) := (W s / W w) ^ 2 * (1 / (1 + s)) * (1 - dFn b c s / (1 + T))
    u w < 1 ∧ 0 < Tstar (u w) D2 ∧ IntegrableOn L (Ioo 0 T) ∧ IntegrableOn R (Ioc 0 w) ∧
      (∫ t in Ioo 0 T, L t) ≤ ∫ s in Ioc 0 w, R s := by
  intro c w d1 δ L W R
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have hc₀ : 0 < c := cParam_pos hP hN1
  have hc₁ : c < 1 := cParam_lt_one hP hN1
  have hD₂ : 0 < D2 := hAch.1 1
  have hd₀ : 0 < d1 := p2pLimit_pos hP hN1
  have hd₁ : d1 < 1 := p2pLimit_lt_one hP hN1 hb
  have hδ : 0 ≤ δ := Real.log_nonneg ((one_le_div hd₀).mpr hD1)
  obtain ⟨sub, hPath⟩ :=
    exists_admissibleSubsolution_of_piecewiseC1 hc₁ hw hC1 h0 hRange hAbove hDeriv hSlope hSub
  have hEnd := sub.u_w_lt_one hP hN1 hN12 hb hb₁ hD1
  rw [hPath] at hEnd
  have hTstar := Tstar_pos hD₂ hGap hEnd
  have hRForm : compressionRhsIntegrand sub T = R := by
    funext s
    simp only [R, W, d1, AdmissibleSubsolution.W, AdmissibleSubsolution.lam,
      compressionRhsIntegrand, hPath]
  have hR : IntegrableOn R (Ioc 0 w) :=
    hRForm ▸ compressionRhsIntegrand_integrable hb hb₁ hc₀ hc₁ hw hT.le sub
  have hBound : (∫⁻ t in Ioo 0 T, ENNReal.ofReal (L t)) ≤ ENNReal.ofReal (∫ s in Ioc 0 w, R s) := by
    have h := theorem4_part_a_operational_cutoff_ennreal hP hN1 hN12 hb hb₁ hD1 hD1₁ hAch sub
      (show D2 < sub.u w by rw [hPath]; exact hGap) T hT (by rw [hPath]; exact hT_le)
    simpa only [L, R, W, compressionLhsIntegrand, compressionRhsIntegrand,
      AdmissibleSubsolution.W, AdmissibleSubsolution.lam, hPath] using h
  have hLnn : 0 ≤ᵐ[volume.restrict (Ioo 0 T)] L :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      div_nonneg (sq_nonneg _) (add_nonneg hδ (log_ratio_pos hd₀ hd₁ ht.1).le)
  have hLm : Measurable L := by
    unfold L
    exact (((measurable_const.div (measurable_const.add measurable_id)).sub
      (measurable_const.div (measurable_const.add (measurable_id.mul measurable_const)))).pow_const 2).div
        (measurable_const.add (Real.measurable_log.comp ((measurable_const.add measurable_id).div
          (measurable_const.add (measurable_id.mul measurable_const)))))
  have hL : IntegrableOn L (Ioo 0 T) :=
    (lintegral_ofReal_ne_top_iff_integrable hLm.aestronglyMeasurable hLnn).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound)
  refine ⟨hEnd, hTstar, hL, hR, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hL hLnn] at hBound
  have hRnn : 0 ≤ᵐ[volume.restrict (Ioc 0 w)] R := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    change 0 ≤ R s
    rw [← hRForm]
    exact (compressionRhsIntegrand_bounds hb hb₁ hc₀ hc₁ sub
      (sub.lam_integrable_actual hb hb₁ hc₀ hc₁ hw) hT.le hs).1
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hRnn)).mp hBound

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
