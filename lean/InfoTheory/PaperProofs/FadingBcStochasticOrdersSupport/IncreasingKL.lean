import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Martingale.Convergence

/-! Relative entropy from a sequence of increasingly informative observations. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- If the observations generate increasing σ-algebras exhausting the
ambient one, their relative entropies converge to the original relative
entropy. Absolute continuity suffices, including when KL is infinite. -/
theorem klDiv_tendsto_of_comap {Ω : Type*} [m : MeasurableSpace Ω]
    {Y : ℕ → Type*} [s : ∀ n, MeasurableSpace (Y n)]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hac : μ ≪ ν) (q : ∀ n, Ω → Y n) (hq : ∀ n, Measurable (q n))
    (hmono : Monotone (fun n => (s n).comap (q n)))
    (hexh : (⨆ n, (s n).comap (q n)) = m) :
    Tendsto (fun n => klDiv (μ.map (q n)) (ν.map (q n))) atTop (𝓝 (klDiv μ ν)) := by
  let ℱ : Filtration ℕ m := ⟨_, hmono, fun n => (hq n).comap_le⟩
  let d := fun x => (μ.rnDeriv ν x).toReal
  let dₙ (n : ℕ) := fun x => ((μ.map (q n)).rnDeriv (ν.map (q n)) (q n x)).toReal
  have hd : Integrable d ν := Measure.integrable_toReal_rnDeriv
  have hdm : StronglyMeasurable[⨆ n, ℱ n] d := by
    rw [show (⨆ n, ℱ n) = m from hexh]
    exact (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)).stronglyMeasurable
  have he (n : ℕ) : dₙ n =ᵐ[ν] ν[d | ℱ n] := toReal_rnDeriv_map hac (hq n)
  have hdlim : ∀ᵐ x ∂ν, Tendsto (fun n => dₙ n x) atTop (𝓝 (d x)) := by
    filter_upwards [hd.tendsto_ae_condExp (ℱ := ℱ) hdm, ae_all_iff.mpr he] with x hx hx'
    exact hx.congr' (Eventually.of_forall fun n => (hx' n).symm)
  let g (r : ℝ) := ENNReal.ofReal (klFun r)
  have hg : Continuous g := ENNReal.continuous_ofReal.comp continuous_klFun
  have hmeas (n : ℕ) : Measurable (fun y =>
      g (((μ.map (q n)).rnDeriv (ν.map (q n)) y).toReal)) :=
    hg.measurable.comp (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))
  have hint (n : ℕ) : klDiv (μ.map (q n)) (ν.map (q n)) =
      ∫⁻ x, g (dₙ n x) ∂ν := by
    rw [klDiv_eq_lintegral_klFun_of_ac (hac.map (hq n))]
    exact lintegral_map (hmeas n) (hq n)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · simp_rw [hint]
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le (μ := ν)
      (f := fun n x => g (dₙ n x)) (u := atTop) (fun n => (hmeas n).comp (hq n)))
    apply lintegral_congr_ae
    filter_upwards [hdlim] with x hx
    exact (hg.continuousAt.tendsto.comp hx).liminf_eq.symm
  · exact limsup_le_of_le (h := Eventually.of_forall fun n => klDiv_map_le μ ν (hq n))

open Lean in
run_cmd do
  let result := ``klDiv_tendsto_of_comap
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
