import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistorySufficiency
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Compression of a Gaussian history preserves mutual information exactly. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem klDiv_map_eq_of_density_comp {E O : Type*} [MeasurableSpace E] [MeasurableSpace O]
    (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q] {f : E → O} (hf : Measurable f)
    {d : O → ℝ≥0∞} (hd : Measurable d) (hP : P = Q.withDensity (d ∘ f)) :
    klDiv (P.map f) (Q.map f) = klDiv P Q := by
  have hMap : P.map f = (Q.map f).withDensity d := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hFf : Measurable (fun x => F (f x)) := hF.comp hf
    rw [lintegral_map hF hf, hP, lintegral_withDensity_eq_lintegral_mul _ (hd.comp hf) hFf,
      lintegral_withDensity_eq_lintegral_mul _ hd hF, lintegral_map (hd.mul hF) hf] <;> rfl
  have hAC : P ≪ Q := hP.symm ▸ withDensity_absolutelyContinuous _ _
  rw [klDiv_eq_lintegral_klFun_of_ac (hAC.map hf), klDiv_eq_lintegral_klFun_of_ac hAC]
  have hR : (P.rnDeriv Q) =ᵐ[Q] (d ∘ f) := by
    rw [hP]
    exact Measure.rnDeriv_withDensity Q (hd.comp hf)
  have hRM : ((P.map f).rnDeriv (Q.map f)) =ᵐ[Q.map f] d := by
    rw [hMap]
    exact Measure.rnDeriv_withDensity (Q.map f) hd
  let L (r : ℝ≥0∞) := ENNReal.ofReal (klFun r.toReal)
  have hLM : (fun x => L (((P.map f).rnDeriv (Q.map f)) x)) =ᵐ[Q.map f] fun x => L (d x) :=
    hRM.mono fun _ h => congrArg L h
  have hL : (fun x => L ((P.rnDeriv Q) x)) =ᵐ[Q] fun x => L (d (f x)) :=
    hR.mono fun _ h => congrArg L h
  change (∫⁻ x, L (((P.map f).rnDeriv (Q.map f)) x) ∂Q.map f) = ∫⁻ x, L ((P.rnDeriv Q) x) ∂Q
  rw [lintegral_congr_ae hLM, lintegral_congr_ae hL]
  have hdL : Measurable (fun x => L (d x)) := by dsimp [L]; fun_prop
  exact lintegral_map hdL hf

theorem klDiv_map_swap {E O : Type*} [MeasurableSpace E] [MeasurableSpace O]
    (P Q : Measure (E × O)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv (P.map Prod.swap) (Q.map Prod.swap) = klDiv P Q := by
  refine le_antisymm (klDiv_map_le _ _ measurable_swap) ?_
  have h := klDiv_map_le (P.map Prod.swap) (Q.map Prod.swap) measurable_swap
  rw [Measure.map_map measurable_swap measurable_swap, Measure.map_map measurable_swap measurable_swap] at h
  simpa [Function.comp_def] using h

/-- The history's mutual information with its input equals that of the single probe. -/
theorem relayProbeHistory_information_eq {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) :
    klDiv (relayProbeHistoryJoint j μ u)
      (μ.prod ((relayProbeHistoryJoint j μ u).map Prod.snd)) =
      klDiv (awgnJoint μ t) (μ.prod (awgnMarg μ t)) := by
  let H := relayProbeHistoryJoint j μ u
  let A := H.map Prod.snd
  let P := H.map Prod.swap
  let Q := A.prod μ
  let T : (Fin j → V n) → V n := relayProbeHistoryStatistic
  let f (p : (Fin j → V n) × V n) := (T p.1, p.2)
  let g := Function.uncurry (awgnPosteriorRatio μ t)
  have hT : Measurable T := measurable_relayProbeHistoryStatistic
  have hf : Measurable f := (hT.comp measurable_fst).prodMk measurable_snd
  have hg : Measurable g := measurable_awgnPosteriorRatio μ t
  haveI : IsProbabilityMeasure H :=
    (Measure.isProbabilityMeasure_map_iff (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure A :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hPost : relayProbeHistoryPosterior (j := j) μ t =
      (Kernel.const (Fin j → V n) μ).withDensity (fun a z => g (T a, z)) :=
    relayProbeHistoryPosterior_eq_withDensity μ t
  haveI : IsSFiniteKernel ((Kernel.const (Fin j → V n) μ).withDensity (fun a z => g (T a, z))) := by
    rw [← hPost]
    infer_instance
  have hgT : Measurable (Function.uncurry (fun a z => g (T a, z))) := hg.comp hf
  have hP : P = Q.withDensity (g ∘ f) := by
    change H.map Prod.swap = _
    rw [relayProbeHistoryJoint_swap_eq_posterior hj μ hu,
      ← relayProbeHistoryMarg_eq_withDensity hj μ hu, hPost,
      Measure.compProd_withDensity hgT, Measure.compProd_const]
    rfl
  have hQMap : Q.map f = (awgnMarg μ t).prod μ := by
    change (A.prod μ).map (Prod.map T id) = _
    rw [← Measure.map_prod_map A μ hT measurable_id, Measure.map_id,
      relayProbeHistoryMarg_map_statistic hj μ hu]
  have hY : Measurable (fun p : V n × (Fin j → V n) => (p.1, T p.2)) :=
    measurable_fst.prodMk (hT.comp measurable_snd)
  have hJ : P.map f = (awgnJoint μ t).map Prod.swap := by
    rw [← relayProbeHistoryJoint_map_statistic hj μ hu]
    change (H.map Prod.swap).map f = (H.map (fun p => (p.1, T p.2))).map Prod.swap
    rw [Measure.map_map hf measurable_swap, Measure.map_map measurable_swap hY]
    rfl
  have hA : Measurable (fun p : V n × V n => (p.1, Real.sqrt t • p.1 + p.2)) :=
    measurable_fst.prodMk (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  haveI : IsProbabilityMeasure (awgnJoint μ t) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (awgnMarg μ t) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hKL := klDiv_map_eq_of_density_comp P Q hf hg hP
  rw [hJ, hQMap, ← Measure.prod_swap, klDiv_map_swap] at hKL
  change klDiv H (μ.prod A) = _
  rw [← klDiv_map_swap H (μ.prod A), Measure.prod_swap]
  exact hKL.symm

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
