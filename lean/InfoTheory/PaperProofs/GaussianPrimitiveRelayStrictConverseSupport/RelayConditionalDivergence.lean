import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.Model
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! A finite-label conditional information bound for independent output references. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem integral_log_le_divergence {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {r : Ω → ℝ} (hr : Measurable r) (hrPos : ∀ᵐ x ∂P, 0 < r x)
    (hrInt : Integrable (fun x => Real.log (r x)) P)
    (hrBound : ∫⁻ x, ENNReal.ofReal (r x) ∂Q ≤ 1) (hFin : klDiv P Q ≠ ⊤) :
    (∫ x, Real.log (r x) ∂P) ≤ (klDiv P Q).toReal := by
  obtain ⟨hAC, iLLR⟩ := klDiv_ne_top_iff.mp hFin
  let d (x : Ω) := (P.rnDeriv Q x).toReal
  let ratio (x : Ω) := r x / d x
  have hRatio : Measurable ratio := hr.div (P.measurable_rnDeriv Q).ennreal_toReal
  have hdPos : ∀ᵐ x ∂P, 0 < d x := by
    filter_upwards [Measure.rnDeriv_pos hAC, hAC.ae_le (Measure.rnDeriv_ne_top P Q)] with x hp ht
    exact ENNReal.toReal_pos hp.ne' ht
  have hrPos' : ∀ᵐ x ∂P, 0 < ratio x := (hrPos.and hdPos).mono fun _ ⟨hrp, hdp⟩ => div_pos hrp hdp
  have hBound : ∫⁻ x, ENNReal.ofReal (ratio x) ∂P ≤ 1 := by
    rw [← lintegral_rnDeriv_mul hAC hRatio.ennreal_ofReal.aemeasurable]
    refine (lintegral_mono_ae ?_).trans hrBound
    filter_upwards [Measure.rnDeriv_ne_top P Q] with x hx
    by_cases hz : P.rnDeriv Q x = 0
    · simp [hz]
    · have hPos := ENNReal.toReal_pos hz hx
      dsimp only [ratio, d]
      rw [ENNReal.ofReal_div_of_pos hPos, ENNReal.ofReal_toReal hx]
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm (P.rnDeriv Q x), mul_assoc,
        ENNReal.mul_inv_cancel hz hx, mul_one]
  have hlog := integral_log_nonpos hRatio.aestronglyMeasurable hrPos' hBound
  have hExpand : (fun x => Real.log (ratio x)) =ᵐ[P] fun x => Real.log (r x) - llr P Q x :=
    (hrPos.and hdPos).mono fun x ⟨hrp, hdp⟩ => Real.log_div hrp.ne' hdp.ne'
  rw [integral_congr_ae hExpand, integral_sub hrInt iLLR] at hlog
  rw [toReal_klDiv_of_measure_eq hAC (by simp)]
  exact sub_nonpos.mp hlog

/-- Conditional information of a finite label is bounded by joint divergence to a
reference preserving the label and side-information law and adding independent output. -/
theorem cmi_le_klDiv_independent_reference {Ω A B ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ι} {Z : Ω → A} {Y : Ω → B}
    (hW : Measurable W) (hZ : Measurable Z) (hY : Measurable Y)
    (γ : Measure B) [IsProbabilityMeasure γ]
    (hFin : klDiv (μ.map (fun p => ((W p, Z p), Y p))) ((μ.map (fun p => (W p, Z p))).prod γ) ≠ ⊤) :
    cmi μ W Y Z ≤
      (klDiv (μ.map (fun p => ((W p, Z p), Y p))) ((μ.map (fun p => (W p, Z p))).prod γ)).toReal := by
  let S (p : Ω) := (W p, Z p)
  let T (p : Ω) := (S p, Y p)
  let P := μ.map T
  let Q := (μ.map S).prod γ
  let p0 := post μ W Z
  let p1 := post μ W (fun p => (Y p, Z p))
  let r (p : (ι × A) × B) := p1 p.1.1 (p.2, p.1.2) / p0 p.1.1 p.1.2
  have hS : Measurable S := hW.prodMk hZ
  have hT : Measurable T := hS.prodMk hY
  have hYZ : Measurable (fun p => (Y p, Z p)) := hY.prodMk hZ
  have hp0 := isPost_post (μ := μ) hW hZ
  have hp1 := isPost_post (μ := μ) hW hYZ
  have hr : Measurable r :=
    (measurable_eval_finite hp1.meas (measurable_fst.comp measurable_fst)
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).div
      (measurable_eval_finite hp0.meas (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst))
  have hp0Pos := hp0.pos_ae hW hZ
  have hp1Pos := hp1.pos_ae hW hYZ
  have hp0Int := hp0.integrable_log hW hZ
  have hp1Int := hp1.integrable_log hW hYZ
  have hrPos : ∀ᵐ p ∂P, 0 < r p :=
    (ae_map_iff hT.aemeasurable (measurableSet_lt measurable_const hr)).2 <|
      (hp0Pos.and hp1Pos).mono fun _ ⟨h0, h1⟩ => div_pos h1 h0
  have hDiff : (fun p => Real.log (r (T p))) =ᵐ[μ]
      fun p => Real.log (p1 (W p) (Y p, Z p)) - Real.log (p0 (W p) (Z p)) :=
    (hp0Pos.and hp1Pos).mono fun _ ⟨h0, h1⟩ => Real.log_div h1.ne' h0.ne'
  have hrInt : Integrable (fun p => Real.log (r p)) P := by
    rw [integrable_map_measure hr.log.aestronglyMeasurable hT.aemeasurable]
    exact (hp1Int.sub hp0Int).congr hDiff.symm
  have hrBound : ∫⁻ p, ENNReal.ofReal (r p) ∂Q ≤ 1 := by
    rw [lintegral_prod_symm' _ hr.ennreal_ofReal]
    calc
      _ ≤ ∫⁻ _ : B, (1 : ℝ≥0∞) ∂γ := lintegral_mono fun y => by
        have hSlice : Measurable (fun p : ι × A => ENNReal.ofReal (r (p, y))) :=
          (hr.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        let rY (w : ι) (z : A) := ENNReal.ofReal (p1 w (y, z) / p0 w z)
        have hrY (w : ι) : Measurable (rY w) :=
          (((hp1.meas w).comp ((measurable_const (a := y)).prodMk measurable_id)).div
            (hp0.meas w)).ennreal_ofReal
        rw [lintegral_map hSlice hS]
        change (∫⁻ p, rY (W p) (Z p) ∂μ) ≤ 1
        rw [hp0.disint rY hrY]
        dsimp only [rY]
        calc
          _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun p => by
            calc
              _ ≤ ∑ w, ENNReal.ofReal (p1 w (y, Z p)) := by
                refine Finset.sum_le_sum fun w _ => ?_
                change ENNReal.ofReal (p0 w (Z p)) *
                  ENNReal.ofReal (p1 w (y, Z p) / p0 w (Z p)) ≤ _
                by_cases h0 : p0 w (Z p) = 0
                · simp [h0]
                · rw [← ENNReal.ofReal_mul (hp0.nonneg w _), mul_div_cancel₀ _ h0]
              _ = 1 := by
                rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hp1.nonneg w _), hp1.sum_one, ENNReal.ofReal_one]
          _ = 1 := by simp
      _ = 1 := by simp
  have hKL := integral_log_le_divergence hr hrPos hrInt hrBound hFin
  rw [integral_map hT.aemeasurable hr.log.aestronglyMeasurable, integral_congr_ae hDiff,
    integral_sub hp1Int hp0Int] at hKL
  simpa only [cmi, condEnt, neg_sub_neg] using hKL

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
