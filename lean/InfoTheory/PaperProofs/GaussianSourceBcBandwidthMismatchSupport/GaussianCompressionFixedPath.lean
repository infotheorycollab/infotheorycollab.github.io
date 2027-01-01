import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionIntegralContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionRhsLimit

/-! Passage from finite codes to a fixed path at the limiting bandwidth. -/

noncomputable section

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The actual two sides of the compression bound persist under limits
of the bandwidth and both distortion levels along the same path. -/
theorem compressionBound_fixedPath_limit {c w D2 : ℝ} {p : ℝ × ℝ × ℝ}
    {pSeq : ℕ → ℝ × ℝ × ℝ} {D2Seq : ℕ → ℝ}
    (hc₀ : 0 < c) (hc₁ : c < 1) (hw : 0 < w)
    (hP : Tendsto pSeq atTop (𝓝 p))
    (hDomain : insert p (range pSeq) ⊆ varianceExtremaDomain)
    (hD : Tendsto D2Seq atTop (𝓝 D2)) (hD₂ : 0 < D2) (hd₁ : p.2.2 < 1)
    (sub : AdmissibleSubsolution p.1 c p.2.2 p.2.1 w)
    (v : ∀ n, AdmissibleSubsolution (pSeq n).1 c (pSeq n).2.2 (pSeq n).2.1 w)
    (hPath : ∀ n, (v n).u = sub.u) (hEnd : sub.u w < 1)
    (hGapN : ∀ n, 0 < D2Seq n ∧ D2Seq n < sub.u w)
    (T : ℝ) (hT : 0 < T) (hT_le : T ≤ Tstar (sub.u w) D2)
    (hFinite : ∀ᶠ n in atTop,
      let Tn := min T (Tstar (sub.u w) (D2Seq n))
      (∫⁻ t in Ioo (0 : ℝ) Tn,
        compressionLhsIntegrand (sub.u w) (D2Seq n)
          (deltaExcess (pSeq n).2.1 (pSeq n).2.2) (pSeq n).2.2 t) ≤
        ENNReal.ofReal (∫ s in Ioc 0 w, compressionRhsIntegrand (v n) Tn s)) :
    (∫⁻ t in Ioo (0 : ℝ) T, compressionLhsIntegrand (sub.u w) D2
      (deltaExcess p.2.1 p.2.2) p.2.2 t) ≤
      ENNReal.ofReal (∫ s in Ioc 0 w, compressionRhsIntegrand sub T s) := by
  let TSeq (n : ℕ) := min T (Tstar (sub.u w) (D2Seq n))
  let f (n : ℕ) := compressionLhsIntegrand (sub.u w) (D2Seq n)
    (deltaExcess (pSeq n).2.1 (pSeq n).2.2) (pSeq n).2.2
  let F := compressionLhsIntegrand (sub.u w) D2 (deltaExcess p.2.1 p.2.2) p.2.2
  let g (n : ℕ) (s : ℝ) := ENNReal.ofReal (compressionRhsIntegrand (v n) (TSeq n) s)
  let G (s : ℝ) := ENNReal.ofReal (compressionRhsIntegrand sub T s)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 w)
  have hp : p ∈ varianceExtremaDomain := hDomain (mem_insert _ _)
  have hpn (n : ℕ) : pSeq n ∈ varianceExtremaDomain := hDomain (Or.inr ⟨n, rfl⟩)
  have hTLim : Tendsto TSeq atTop (𝓝 T) :=
    cutoff_converges (compressionCutoff_tendsto tendsto_const_nhds hD hD₂ hEnd) hT_le
  have hT₀ : 0 ≤ T := hT.le
  have hTn (n : ℕ) : 0 ≤ TSeq n := le_min hT.le (Tstar_pos (hGapN n).1 (hGapN n).2 hEnd).le
  have hStrong : Tendsto (fun n => (pSeq n).2.1) atTop (𝓝 p.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hP
  have hBaseline : Tendsto (fun n => (pSeq n).2.2) atTop (𝓝 p.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hP
  have hδ : Tendsto (fun n => deltaExcess (pSeq n).2.1 (pSeq n).2.2) atTop
      (𝓝 (deltaExcess p.2.1 p.2.2)) := by
    unfold deltaExcess
    exact (Real.continuousAt_log (div_pos (hp.2.2.1.trans_le hp.2.2.2) hp.2.2.1).ne').tendsto.comp
      (hStrong.div hBaseline hp.2.2.1.ne')
  have hδ₀ : 0 ≤ deltaExcess p.2.1 p.2.2 :=
    Real.log_nonneg ((one_le_div hp.2.2.1).mpr hp.2.2.2)
  have hFn (n : ℕ) : Measurable (f n) := compressionLhsIntegrand_measurable _ _ _ _
  have hF : ∀ t ∈ Ioo 0 T, Tendsto (fun n => f n t) atTop (𝓝 (F t)) := fun _ ht =>
    compressionLhsIntegrand_tendsto tendsto_const_nhds hD hδ hBaseline
      hD₂ hp.2.2.1 hd₁ hδ₀ ht.1
  have hR (n : ℕ) := compressionRhsIntegrand_integrable (hpn n).1 (hpn n).2.1 hc₀ hc₁ hw (hTn n) (v n)
  have hRbounds (n : ℕ) : ∀ᵐ s ∂ν,
      0 ≤ compressionRhsIntegrand (v n) (TSeq n) s ∧
      compressionRhsIntegrand (v n) (TSeq n) s ≤ 1 := by
    have hLam := (v n).lam_integrable_actual (hpn n).1 (hpn n).2.1 hc₀ hc₁ hw
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := w))]
      with s hs
    exact compressionRhsIntegrand_bounds (hpn n).1 (hpn n).2.1 hc₀ hc₁ (v n) hLam (hTn n) hs
  have hG : ∀ᵐ s ∂ν, limsup (fun n => g n s) atTop ≤ G s := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := w))]
      with s hs
    exact compressionRhsIntegrand_limsup_le hc₀ hc₁ hw hP hDomain hTLim hT₀ sub v hPath hs
  rw [ofReal_integral_eq_lintegral_ofReal
    (compressionRhsIntegrand_integrable hp.1 hp.2.1 hc₀ hc₁ hw hT₀ sub)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      (compressionRhsIntegrand_bounds hp.1 hp.2.1 hc₀ hc₁ sub
        (sub.lam_integrable_actual hp.1 hp.2.1 hc₀ hc₁ hw) hT₀ hs).1)]
  refine lintegral_Ioo_le_of_movingCutoff_and_limsup hTLim hFn
    (g := g) (G := G) (H := fun _ => 1)
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hR n).aemeasurable)
    hF hG (fun n => (hRbounds n).mono fun _ hs => ENNReal.ofReal_le_one.mpr hs.2)
    (by simp [ν, measure_Ioc_lt_top.ne]) ?_
  filter_upwards [hFinite] with n hn
  exact hn.trans_eq (ofReal_integral_eq_lintegral_ofReal (hR n) ((hRbounds n).mono fun _ hs => hs.1))

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
