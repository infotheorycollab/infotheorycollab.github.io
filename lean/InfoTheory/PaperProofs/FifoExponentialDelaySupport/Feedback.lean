import InfoTheory.PaperProofs.FifoServiceShift
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ExponentialBlock
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# The single-letter feedback value of exponential service

The supremum of `I(W; W+S)` over all nonnegative Borel waiting laws with a mean
constraint, for exponential `S`. The upper bound compares the output with an exponential
law and holds for every waiting law, with or without a density. The bound is attained by
the positive part of the difference of two independent exponential times.
-/

open MeasureTheory Set InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.FifoExponentialDelay

open InfoTheory.Solutions.TimingChannelGeneralQueueSupport
open InfoTheory.PaperProofs.FifoServiceShift

noncomputable section

/-- The joint law of `(W, W+S)` for independent `W` and `S`. -/
def jointLaw (W S : Measure ℝ) : Measure (ℝ × ℝ) := (W.prod S).map fun p => (p.1, p.1 + p.2)

theorem waitingInformation_eq (W S : Measure ℝ) :
    waitingInformation W S = klDiv (jointLaw W S) (W.prod ((jointLaw W S).map Prod.snd)) := rfl

instance jointLaw_isProbabilityMeasure (W S : Measure ℝ) [IsProbabilityMeasure W]
    [IsProbabilityMeasure S] : IsProbabilityMeasure (jointLaw W S) := by
  unfold jointLaw; infer_instance

theorem klDiv_map_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : A ≃ᵐ B) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
  simpa only [MeasurableEquiv.map_symm_map] using klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

/-- Replacing the output law by another reference law costs the divergence between them. -/
theorem waitingInformation_add_klDiv (W S Q : Measure ℝ) [IsProbabilityMeasure W]
    [IsProbabilityMeasure S] [IsProbabilityMeasure Q] :
    klDiv ((jointLaw W S).map Prod.snd) Q + waitingInformation W S =
      klDiv (jointLaw W S) (W.prod Q) := by
  let J := (jointLaw W S).map (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
  let : IsProbabilityMeasure J := by
    unfold J; infer_instance
  have hfst : J.fst = (jointLaw W S).map Prod.snd := by
    rw [Measure.fst, Measure.map_map measurable_fst MeasurableEquiv.prodComm.measurable]
    rfl
  have hswap (R : Measure ℝ) [IsProbabilityMeasure R] :
      klDiv (jointLaw W S) (W.prod R) = klDiv J (R.prod W) := by
    rw [← klDiv_map_equiv (jointLaw W S) (W.prod R) MeasurableEquiv.prodComm]
    congr 1
    exact Measure.prod_swap
  have hchain := klDiv_compProd_eq_add J.fst Q J.condKernel (Kernel.const ℝ W)
  rw [J.disintegrate J.condKernel, Measure.compProd_const, Measure.compProd_const, hfst] at hchain
  rw [waitingInformation_eq, hswap, hswap, hchain]

/-! ## Exact comparison with an exponential output law -/

theorem lintegral_exponential (a : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x, F x ∂expMeasure a) = ∫⁻ x, exponentialDensity a x * F x :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable volume (exponentialDensity_measurable a)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F

theorem exponentialDensity_nonpos {a x : ℝ} (ha : 0 < a) (hx : x ≤ 0) :
    exponentialDensity a x = 0 := by
  rw [exponentialDensity, unitExponentialPdf, indicator_of_notMem
    (show a * x ∉ Ioi 0 from not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le hx)),
    mul_zero, ENNReal.ofReal_zero]

theorem exponentialDensity_pos_eq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    exponentialDensity a x = ENNReal.ofReal (a * Real.exp (-(a * x))) := by
  rw [exponentialDensity, unitExponentialPdf, indicator_of_mem
    (show a * x ∈ Ioi 0 from mul_pos ha hx)]

/-- Likelihood ratio of `(W, W+S)` and `W × Exp(a)` for unit exponential `S`. -/
def outputRatio (a : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if p.1 < p.2 then ENNReal.ofReal (a⁻¹ * Real.exp (a * p.2 - (p.2 - p.1))) else 0

theorem outputRatio_measurable (a : ℝ) : Measurable (outputRatio a) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const

theorem jointLaw_eq_withDensity {a : ℝ} (ha : 0 < a) (W : Measure ℝ) [IsProbabilityMeasure W]
    (hW : ∀ᵐ w ∂W, 0 ≤ w) :
    jointLaw W (expMeasure 1) = (W.prod (expMeasure a)).withDensity (outputRatio a) := by
  let h1 := expMeasure_isProbabilityMeasure 1 zero_lt_one
  let h2 := expMeasure_isProbabilityMeasure a ha
  ext A hA
  have hmap : Measurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) := by fun_prop
  let I : ℝ × ℝ → ℝ≥0∞ := A.indicator fun _ => 1
  have hI : Measurable I := measurable_const.indicator hA
  have hL : jointLaw W (expMeasure 1) A =
      ∫⁻ w, (∫⁻ y, exponentialDensity 1 (y - w) * I (w, y)) ∂W := by
    calc
      _ = ∫⁻ p, I p ∂jointLaw W (expMeasure 1) := (lintegral_indicator_one hA).symm
      _ = ∫⁻ p, I (p.1, p.1 + p.2) ∂W.prod (expMeasure 1) := lintegral_map hI hmap
      _ = ∫⁻ w, ∫⁻ s, I (w, w + s) ∂expMeasure 1 ∂W :=
        lintegral_prod _ (hI.comp hmap).aemeasurable
      _ = _ := by
        refine lintegral_congr fun w => ?_
        rw [lintegral_exponential,
          ← lintegral_add_right_eq_self (fun y => exponentialDensity 1 (y - w) * I (w, y)) w]
        exact lintegral_congr fun s => by rw [add_sub_cancel_right, add_comm w s]
  have hR : (W.prod (expMeasure a)).withDensity (outputRatio a) A =
      ∫⁻ w, (∫⁻ y, exponentialDensity a y * (outputRatio a (w, y) * I (w, y))) ∂W := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    have he : A.indicator (outputRatio a) = fun p => outputRatio a p * I p := by
      funext p
      by_cases hp : p ∈ A <;> simp [I, hp]
    rw [he, lintegral_prod (fun p => outputRatio a p * I p)
      ((outputRatio_measurable a).mul hI).aemeasurable]
    exact lintegral_congr fun w => lintegral_exponential a _
  rw [hL, hR]
  refine lintegral_congr_ae (hW.mono fun w hw => lintegral_congr fun y => ?_)
  rw [← mul_assoc]
  congr 1
  by_cases hy : w < y
  · rw [exponentialDensity_pos_eq zero_lt_one (sub_pos.mpr hy),
      exponentialDensity_pos_eq ha (hw.trans_lt hy), outputRatio, ite_eq_left hy,
      ← ENNReal.ofReal_mul (mul_pos ha (Real.exp_pos _)).le]
    congr 1
    calc
      _ = Real.exp (-(a * y) + (a * y - (y - w))) := by ring_nf
      _ = (a * a⁻¹) * (Real.exp (-(a * y)) * Real.exp (a * y - (y - w))) := by
        rw [mul_inv_cancel₀ ha.ne', one_mul, Real.exp_add]
      _ = _ := by ring
  · rw [exponentialDensity_nonpos zero_lt_one (sub_nonpos.mpr (not_lt.mp hy)), outputRatio,
      ite_eq_right hy, mul_zero]

theorem integrable_id_of_lintegral {W : Measure ℝ} (hW : ∀ᵐ w ∂W, 0 ≤ w)
    (hfin : (∫⁻ w, ENNReal.ofReal w ∂W) ≠ ⊤) : Integrable (fun w : ℝ => w) W := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hW]
  exact lt_top_iff_ne_top.mpr hfin

theorem integral_id_eq_toReal {W : Measure ℝ} (hW : ∀ᵐ w ∂W, 0 ≤ w) :
    ∫ w, w ∂W = (∫⁻ w, ENNReal.ofReal w ∂W).toReal :=
  integral_eq_lintegral_of_nonneg_ae hW (by fun_prop)

/-- Divergence between the joint law and the product of the waiting law with an
exponential output law, for every nonnegative waiting law of finite mean. -/
theorem klDiv_jointLaw_exponential {a : ℝ} (ha : 0 < a) (W : Measure ℝ) [IsProbabilityMeasure W]
    (hW : ∀ᵐ w ∂W, 0 ≤ w) (hfin : (∫⁻ w, ENNReal.ofReal w ∂W) ≠ ⊤) :
    klDiv (jointLaw W (expMeasure 1)) (W.prod (expMeasure a)) =
      ENNReal.ofReal (-Real.log a - 1 + a * ((∫⁻ w, ENNReal.ofReal w ∂W).toReal + 1)) := by
  let h1 := expMeasure_isProbabilityMeasure 1 zero_lt_one
  let h2 := expMeasure_isProbabilityMeasure a ha
  have hpos := expMeasure_ae_pos 1 zero_lt_one
  have hS0 : ∀ᵐ s ∂expMeasure 1, 0 ≤ s := hpos.mono fun _ h => h.le
  have hSm : (∫⁻ s, ENNReal.ofReal s ∂expMeasure 1) = 1 := by
    rw [expMeasure_lintegral_ofReal 1 zero_lt_one, div_one, ENNReal.ofReal_one]
  have hSi : Integrable (fun s : ℝ => s) (expMeasure 1) :=
    integrable_id_of_lintegral hS0 (by rw [hSm]; exact ENNReal.one_ne_top)
  have hWi := integrable_id_of_lintegral hW hfin
  have hdens := jointLaw_eq_withDensity ha W hW
  have hac : jointLaw W (expMeasure 1) ≪ W.prod (expMeasure a) := by
    rw [hdens]; exact withDensity_absolutelyContinuous _ _
  have hmap : Measurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) := by fun_prop
  have horder : ∀ᵐ p ∂jointLaw W (expMeasure 1), p.1 < p.2 := by
    rw [jointLaw, ae_map_iff hmap.aemeasurable (measurableSet_lt measurable_fst measurable_snd)]
    have : ∀ᵐ p ∂W.prod (expMeasure 1), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hpos
    exact this.mono fun p hp => lt_add_of_pos_right _ hp
  let ℓ (p : ℝ × ℝ) : ℝ := -Real.log a + (a * p.2 - (p.2 - p.1))
  have hllr : llr (jointLaw W (expMeasure 1)) (W.prod (expMeasure a))
      =ᵐ[jointLaw W (expMeasure 1)] ℓ := by
    have hrn : (jointLaw W (expMeasure 1)).rnDeriv (W.prod (expMeasure a))
        =ᵐ[jointLaw W (expMeasure 1)] outputRatio a := by
      refine hac.ae_le ?_
      nth_rewrite 1 [hdens]
      exact Measure.rnDeriv_withDensity _ (outputRatio_measurable a)
    filter_upwards [hrn, horder] with p hp hlt
    rw [llr, hp, outputRatio, ite_eq_left hlt, ENNReal.toReal_ofReal (by positivity),
      Real.log_mul (inv_pos.mpr ha).ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_inv]
  have hℓm : Measurable ℓ := by fun_prop
  have hfst : Integrable (fun p : ℝ × ℝ => p.1) (W.prod (expMeasure 1)) := hWi.comp_fst _
  have hsnd : Integrable (fun p : ℝ × ℝ => p.2) (W.prod (expMeasure 1)) := hSi.comp_snd _
  have hform : (fun p : ℝ × ℝ => ℓ (p.1, p.1 + p.2)) =
      fun p => -Real.log a + (a * p.1 + (a - 1) * p.2) := by
    funext p; dsimp only [ℓ]; ring
  have hsum : Integrable (fun p : ℝ × ℝ => a * p.1 + (a - 1) * p.2) (W.prod (expMeasure 1)) :=
    (hfst.const_mul a).add (hsnd.const_mul (a - 1))
  have hℓi : Integrable ℓ (jointLaw W (expMeasure 1)) := by
    rw [jointLaw, integrable_map_measure hℓm.aestronglyMeasurable hmap.aemeasurable]
    change Integrable (fun p : ℝ × ℝ => ℓ (p.1, p.1 + p.2)) _
    rw [hform]
    exact (integrable_const _).add hsum
  have hint : ∫ p, ℓ p ∂jointLaw W (expMeasure 1) =
      -Real.log a - 1 + a * ((∫⁻ w, ENNReal.ofReal w ∂W).toReal + 1) := by
    rw [jointLaw, integral_map hmap.aemeasurable hℓm.aestronglyMeasurable, hform,
      integral_add (integrable_const _) hsum,
      integral_add (hfst.const_mul a) (hsnd.const_mul (a - 1)), integral_const_mul,
      integral_const_mul, integral_fun_fst (fun w : ℝ => w), integral_fun_snd (fun s : ℝ => s),
      integral_id_eq_toReal hW, integral_id_eq_toReal hS0, hSm]
    simp
    ring
  rw [klDiv_of_ac_of_integrable hac (hℓi.congr hllr.symm), integral_congr_ae hllr, hint]
  simp

/-! ## The optimal waiting law -/

/-- The positive part of the difference of independent exponential times of rates `a` and
`1-a`: an atom at zero of mass `a` and otherwise an exponential time of rate `a`. -/
def optimalWaitingLaw (a : ℝ) : Measure ℝ :=
  ((expMeasure a).prod (expMeasure (1 - a))).map fun p => max (p.1 - p.2) 0

theorem optimalWaitingLaw_isProbabilityMeasure {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    IsProbabilityMeasure (optimalWaitingLaw a) := by
  let h1 := expMeasure_isProbabilityMeasure a ha
  let h2 := expMeasure_isProbabilityMeasure (1 - a) (sub_pos.mpr ha')
  unfold optimalWaitingLaw; infer_instance

theorem optimalWaitingLaw_nonneg (a : ℝ) : ∀ᵐ w ∂optimalWaitingLaw a, 0 ≤ w := by
  rw [optimalWaitingLaw, ae_map_iff (by fun_prop) measurableSet_Ici]
  exact Filter.Eventually.of_forall fun p => le_max_right _ _

/-- Waiting by the optimal law and then being served takes an exponential time of rate `a`. -/
theorem optimalWaitingLaw_output {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (jointLaw (optimalWaitingLaw a) (expMeasure 1)).map Prod.snd = expMeasure a := by
  have hb : 0 < 1 - a := sub_pos.mpr ha'
  let h0 := expMeasure_isProbabilityMeasure 1 zero_lt_one
  let h1 := expMeasure_isProbabilityMeasure a ha
  let h2 := expMeasure_isProbabilityMeasure (1 - a) hb
  let h3 := optimalWaitingLaw_isProbabilityMeasure ha ha'
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  have hsum : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  have hmap : Measurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) := by fun_prop
  have hin : Measurable (fun w => ∫⁻ s, G (w + s) ∂expMeasure 1) :=
    (hG.comp hsum).lintegral_prod_right'
  have hin' : Measurable (fun p : ℝ × ℝ => ∫⁻ s, G (max (p.1 - p.2) 0 + s) ∂expMeasure 1) :=
    hin.comp (by fun_prop)
  have hupdate := exponentialDeparture_update ha hb (by ring) (fun y _ => G y)
    (hG.comp measurable_fst)
  rw [lintegral_map hG measurable_snd, jointLaw, 
    lintegral_map (f := fun p : ℝ × ℝ => G p.2) (hG.comp measurable_snd) hmap,
    lintegral_prod (fun p : ℝ × ℝ => G (p.1 + p.2)) (hG.comp hsum).aemeasurable]
  change (∫⁻ w, ∫⁻ s, G (w + s) ∂expMeasure 1 ∂optimalWaitingLaw a) = _
  rw [optimalWaitingLaw, lintegral_map hin (by fun_prop), lintegral_prod _ hin'.aemeasurable]
  simp only [lintegral_exponential]
  have hform : (∫⁻ x, exponentialDensity a x * ∫⁻ t, exponentialDensity (1 - a) t *
        ∫⁻ s, exponentialDensity 1 s * G (max (x - t) 0 + s)) =
      ∫⁻ x, ∫⁻ t, exponentialDensity a x * exponentialDensity (1 - a) t *
        (∫⁻ s : ℝ, exponentialDensity 1 s * G (s + max (x - t) 0)) := by
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul' (exponentialDensity a x) _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    rw [← mul_assoc]
    congr 1
    exact lintegral_congr fun s => by rw [add_comm]
  rw [hform]
  rw [hupdate]
  refine lintegral_congr fun y => ?_
  have hm : Measurable (exponentialDensity (1 - a)) := exponentialDensity_measurable _
  calc
    _ = ∫⁻ u, (exponentialDensity a y * G y) * exponentialDensity (1 - a) u :=
      lintegral_congr fun u => by ring
    _ = _ := by rw [lintegral_const_mul _ hm, exponentialDensity_lintegral _ hb, mul_one]

theorem optimalWaitingLaw_mean {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∫⁻ w, ENNReal.ofReal w ∂optimalWaitingLaw a) = ENNReal.ofReal (1 / a - 1) := by
  let h0 := expMeasure_isProbabilityMeasure 1 zero_lt_one
  let h3 := optimalWaitingLaw_isProbabilityMeasure ha ha'
  have hmap : Measurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) := by fun_prop
  have hof : Measurable (fun x : ℝ => ENNReal.ofReal x) := by fun_prop
  have hS : (∫⁻ s, ENNReal.ofReal s ∂expMeasure 1) = 1 := by
    rw [expMeasure_lintegral_ofReal 1 zero_lt_one, div_one, ENNReal.ofReal_one]
  have hY : (∫⁻ y, ENNReal.ofReal y ∂expMeasure a) =
      (∫⁻ w, ENNReal.ofReal w ∂optimalWaitingLaw a) + 1 := by
    rw [← optimalWaitingLaw_output ha ha', lintegral_map hof measurable_snd, jointLaw,
      lintegral_map (f := fun p : ℝ × ℝ => ENNReal.ofReal p.2) (hof.comp measurable_snd) hmap,
      lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + p.2))
        ((hof.comp measurable_snd).comp hmap).aemeasurable]
    have hsplit : ∀ᵐ w ∂optimalWaitingLaw a,
        (∫⁻ s, ENNReal.ofReal (w + s) ∂expMeasure 1) = ENNReal.ofReal w + 1 := by
      filter_upwards [optimalWaitingLaw_nonneg a] with w hw
      have : (∫⁻ s, ENNReal.ofReal (w + s) ∂expMeasure 1) =
          ∫⁻ s, ENNReal.ofReal w + ENNReal.ofReal s ∂expMeasure 1 :=
        lintegral_congr_ae ((expMeasure_ae_pos 1 zero_lt_one).mono fun s hs =>
          ENNReal.ofReal_add hw hs.le)
      rw [this, lintegral_add_right _ hof, lintegral_const, measure_univ, mul_one, hS]
    change (∫⁻ w, ∫⁻ s, ENNReal.ofReal (w + s) ∂expMeasure 1 ∂optimalWaitingLaw a) = _
    rw [lintegral_congr_ae hsplit, lintegral_add_right _ measurable_const, lintegral_const,
      measure_univ, mul_one]
  rw [expMeasure_lintegral_ofReal a ha] at hY
  rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, hY,
    ENNReal.add_sub_cancel_right ENNReal.one_ne_top]

/-! ## The value for unit service rate -/

/-- For unit exponential service, the largest mutual information between a waiting time of
mean at most `1/a - 1` and the departure gap is `log (1/a)`. -/
theorem fullFeedbackPerPacket_unit {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    fullFeedbackPerPacket (expMeasure 1) (ENNReal.ofReal (1 / a - 1)) =
      ENNReal.ofReal (Real.log (1 / a)) := by
  let h1 := expMeasure_isProbabilityMeasure 1 zero_lt_one
  let h2 := expMeasure_isProbabilityMeasure a ha
  have hβ : 0 ≤ 1 / a - 1 := sub_nonneg.mpr ((one_le_div ha).mpr ha'.le)
  have hlog : Real.log (1 / a) = -Real.log a := by rw [one_div, Real.log_inv]
  have hfull : -Real.log a - 1 + a * ((1 / a - 1) + 1) = Real.log (1 / a) := by
    rw [hlog, sub_add_cancel, mul_one_div_cancel ha.ne', sub_add_cancel]
  apply le_antisymm
  · refine sSup_le ?_
    rintro v ⟨W, ⟨hWp, hW0, hWβ⟩, rfl⟩
    have hfin : (∫⁻ w, ENNReal.ofReal w ∂W) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWβ
    calc
      _ ≤ klDiv ((jointLaw W (expMeasure 1)).map Prod.snd) (expMeasure a) +
          waitingInformation W (expMeasure 1) := le_add_of_nonneg_left zero_le
      _ = _ := waitingInformation_add_klDiv W (expMeasure 1) (expMeasure a)
      _ = _ := klDiv_jointLaw_exponential ha W hW0 hfin
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hfull]
        have hm : (∫⁻ w, ENNReal.ofReal w ∂W).toReal ≤ 1 / a - 1 := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hWβ
          rwa [ENNReal.toReal_ofReal hβ] at this
        have := mul_le_mul_of_nonneg_left hm ha.le
        linarith
  · let h3 := optimalWaitingLaw_isProbabilityMeasure ha ha'
    have hmean := optimalWaitingLaw_mean ha ha'
    refine le_sSup ⟨optimalWaitingLaw a, ⟨h3, optimalWaitingLaw_nonneg a, hmean.le⟩, ?_⟩
    have h := waitingInformation_add_klDiv (optimalWaitingLaw a) (expMeasure 1) (expMeasure a)
    rw [optimalWaitingLaw_output ha ha', klDiv_self, zero_add,
      klDiv_jointLaw_exponential ha _ (optimalWaitingLaw_nonneg a)
        (by rw [hmean]; exact ENNReal.ofReal_ne_top), hmean, ENNReal.toReal_ofReal hβ, hfull] at h
    exact h

/-! ## Every service rate and every delay -/

theorem jointLaw_scale (W S : Measure ℝ) [IsProbabilityMeasure W] [IsProbabilityMeasure S]
    (c : ℝ) : jointLaw (W.map (c * ·)) (S.map (c * ·)) =
      (jointLaw W S).map (Prod.map (c * ·) (c * ·)) := by
  have hc : Measurable (fun x : ℝ => c * x) := by fun_prop
  have hsum : Measurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) := by fun_prop
  rw [jointLaw, jointLaw, Measure.map_prod_map W S hc hc, Measure.map_map hsum (hc.prodMap hc),
    Measure.map_map (hc.prodMap hc) hsum]
  congr 1
  funext p
  exact Prod.ext rfl (mul_add c p.1 p.2).symm

theorem waitingInformation_scale (W S : Measure ℝ) [IsProbabilityMeasure W]
    [IsProbabilityMeasure S] {c : ℝ} (hc : c ≠ 0) :
    waitingInformation (W.map (c * ·)) (S.map (c * ·)) = waitingInformation W S := by
  have hm : Measurable (fun x : ℝ => c * x) := by fun_prop
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.mulLeft₀ c hc).prodCongr (MeasurableEquiv.mulLeft₀ c hc)
  rw [waitingInformation_eq, waitingInformation_eq, jointLaw_scale]
  have hout : ((jointLaw W S).map (Prod.map (c * ·) (c * ·))).map Prod.snd =
      ((jointLaw W S).map Prod.snd).map (c * ·) := by
    rw [Measure.map_map measurable_snd (hm.prodMap hm), Measure.map_map hm measurable_snd]
    rfl
  rw [hout, Measure.map_prod_map W _ hm hm]
  exact klDiv_map_equiv (jointLaw W S) (W.prod ((jointLaw W S).map Prod.snd)) e

private theorem fullFeedbackPerPacket_scale_le (S : Measure ℝ) [IsProbabilityMeasure S]
    (β : ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    fullFeedbackPerPacket S β ≤
      fullFeedbackPerPacket (S.map (c * ·)) (ENNReal.ofReal c * β) := by
  have hm : Measurable (fun x : ℝ => c * x) := by fun_prop
  refine sSup_le ?_
  rintro v ⟨W, ⟨hWp, hW0, hWβ⟩, rfl⟩
  refine le_sSup ⟨W.map (c * ·), ⟨inferInstance, ?_, ?_⟩,
    waitingInformation_scale W S hc.ne'⟩
  · rw [ae_map_iff hm.aemeasurable measurableSet_Ici]
    exact hW0.mono fun w hw => mul_nonneg hc.le hw
  · rw [lintegral_map (by fun_prop) hm]
    simp_rw [ENNReal.ofReal_mul hc.le]
    rw [lintegral_const_mul _ (by fun_prop)]
    exact mul_le_mul' le_rfl hWβ

/-- The feedback value does not depend on the unit of time. -/
theorem fullFeedbackPerPacket_scale (S : Measure ℝ) [IsProbabilityMeasure S]
    (β : ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    fullFeedbackPerPacket (S.map (c * ·)) (ENNReal.ofReal c * β) = fullFeedbackPerPacket S β := by
  have hm (d : ℝ) : Measurable (fun x : ℝ => d * x) := by fun_prop
  refine le_antisymm ?_ (fullFeedbackPerPacket_scale_le S β hc)
  have h := fullFeedbackPerPacket_scale_le (S.map (c * ·)) (ENNReal.ofReal c * β)
    (inv_pos.mpr hc)
  have hS : (S.map (c * ·)).map (c⁻¹ * ·) = S := by
    rw [Measure.map_map (hm _) (hm _)]
    have : (fun x : ℝ => c⁻¹ * x) ∘ (fun x => c * x) = id := by
      funext x; simp [inv_mul_cancel_left₀ hc.ne']
    rw [this, Measure.map_id]
  have hβ : ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * β) = β := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul]
  rwa [hS, hβ] at h

theorem expMeasure_scale {μ : ℝ} (hμ : 0 < μ) :
    (expMeasure 1).map (μ⁻¹ * ·) = expMeasure μ := by
  have hm : Measurable (fun x : ℝ => μ⁻¹ * x) := by fun_prop
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  rw [lintegral_map hG hm, lintegral_exponential, lintegral_exponential]
  have h := lintegral_map_equiv (fun x => exponentialDensity μ x * G x)
    (MeasurableEquiv.mulLeft₀ μ⁻¹ (inv_ne_zero hμ.ne')) (μ := volume)
  have hv : (volume : Measure ℝ).map (MeasurableEquiv.mulLeft₀ μ⁻¹ (inv_ne_zero hμ.ne')) =
      ENNReal.ofReal μ • volume := by
    change (volume : Measure ℝ).map (μ⁻¹ * ·) = _
    rw [Real.map_volume_mul_left (inv_ne_zero hμ.ne'), inv_inv, abs_of_pos hμ]
  rw [hv, lintegral_smul_measure, smul_eq_mul] at h
  have hd (x : ℝ) : exponentialDensity μ (μ⁻¹ * x) = ENNReal.ofReal μ * exponentialDensity 1 x := by
    rw [exponentialDensity, exponentialDensity, mul_inv_cancel_left₀ hμ.ne',
      ENNReal.ofReal_mul hμ.le, one_mul, one_mul]
  change _ = ∫⁻ x, exponentialDensity μ (μ⁻¹ * x) * G (μ⁻¹ * x) at h
  simp_rw [hd, mul_assoc] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hμ).ne' ENNReal.ofReal_ne_top).mp h).symm

/-- The feedback value per packet for an exponential service time of rate `μ` preceded by
any fixed delay `c`, at the packet rate paired with `lam < μ`. -/
theorem fullFeedbackPerPacket_delayed {μ lam : ℝ} (c : ℝ) (hlam : 0 < lam) (hμ : lam < μ) :
    fullFeedbackPerPacket ((expMeasure μ).map (fun s => s + c)) (ENNReal.ofReal (1 / lam - 1 / μ)) =
      ENNReal.ofReal (Real.log (μ / lam)) := by
  have hμ0 : 0 < μ := hlam.trans hμ
  let h0 := expMeasure_isProbabilityMeasure 1 zero_lt_one
  let h1 := expMeasure_isProbabilityMeasure μ hμ0
  have hβ : ENNReal.ofReal (1 / lam - 1 / μ) =
      ENNReal.ofReal μ⁻¹ * ENNReal.ofReal (1 / (lam / μ) - 1) := by
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hμ0).le]
    congr 1
    have := hlam.ne'
    have := hμ0.ne'
    field_simp
  rw [fullFeedbackPerPacket_shift, ← expMeasure_scale hμ0, hβ,
    fullFeedbackPerPacket_scale _ _ (inv_pos.mpr hμ0),
    fullFeedbackPerPacket_unit (div_pos hlam hμ0) ((div_lt_one hμ0).mpr hμ), one_div_div]

end

end InfoTheory.PaperProofs.FifoExponentialDelay
