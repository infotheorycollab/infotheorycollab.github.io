import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.FiniteEntropyChain
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPartition

/-! Conditional relay information on the operational Gaussian code. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

private lemma lintegral_destinationNoise [NeZero M]
    {F : ((Fin M × V n) × V n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F ((p.1, p.2.1), p.2.2) ∂(codeLaw n M) =
      ∫⁻ p, ∫⁻ g, F ((p.1, p.2.1), g) ∂(gam n 1) ∂(codeLaw n M) := by
  let E : ((Fin M × V n) × V n) ≃ᵐ (Fin M × V n × V n) := MeasurableEquiv.prodAssoc
  let ρ := (unif (Fin M)).prod (gam n 1)
  have hE : MeasurePreserving E (ρ.prod (gam n 1)) (codeLaw n M) := measurePreserving_prodAssoc _ _ _
  have hProjection : MeasurePreserving (fun p : Fin M × V n × V n => (p.1, p.2.1)) (codeLaw n M) ρ :=
    (measurePreserving_fst (μ := ρ) (ν := gam n 1)).comp (MeasurePreserving.symm E hE)
  let A (p : Fin M × V n) := ∫⁻ g, F (p, g) ∂(gam n 1)
  have hA : Measurable A := hF.lintegral_prod_right'
  calc
    _ = ∫⁻ p, F p ∂(ρ.prod (gam n 1)) := by
      change ∫⁻ p, (F ∘ E.symm) p ∂(codeLaw n M) = _
      rw [← hE.map_eq, lintegral_map (hF.comp E.symm.measurable) hE.measurable]
      simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    _ = ∫⁻ p, A p ∂ρ := lintegral_prod _ hF.aemeasurable
    _ = _ := by rw [← hProjection.map_eq, lintegral_map hA hProjection.measurable]

/-- In the actual code law, the destination noise is independent of the message and
relay index. -/
theorem relayState_destinationNoise_jointLaw [NeZero M] (S : ℝ) :
    (codeLaw n M).map (fun p => ((p.1, c.J S p), p.2.2)) =
      ((codeLaw n M).map (fun p => (p.1, c.J S p))).prod (gam n 1) := by
  let T (p : Fin M × V n × V n) := (p.1, c.J S p)
  have hT : Measurable T := measurable_fst.prodMk (c.measurable_J S)
  have hU : Measurable (fun p => (T p, p.2.2)) := hT.prodMk (measurable_snd.comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hA : Measurable (fun p : (Fin M × V n) × V n =>
      F ((p.1.1, c.f (Real.sqrt S • c.x p.1.1 + p.1.2)), p.2)) := by
    have hJ : Measurable (fun p : (Fin M × V n) × V n => c.f (Real.sqrt S • c.x p.1.1 + p.1.2)) :=
      c.hf.comp (((measurable_const (a := Real.sqrt S)).smul
        ((measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst))).add
        (measurable_snd.comp measurable_fst))
    exact hF.comp (((measurable_fst.comp measurable_fst).prodMk hJ).prodMk measurable_snd)
  have hInner : Measurable (fun p : Fin M × Fin K => ∫⁻ g, F (p, g) ∂(gam n 1)) :=
    hF.lintegral_prod_right'
  change ∫⁻ z, F z ∂((codeLaw n M).map (fun p => (T p, p.2.2))) =
    ∫⁻ z, F z ∂(((codeLaw n M).map T).prod (gam n 1))
  rw [lintegral_map hF hU, lintegral_prod _ hF.aemeasurable, lintegral_map hInner hT]
  exact lintegral_destinationNoise hA

/-- Given the transmitted message, observing the destination output does not change the
relay-index posterior. -/
theorem isPost_relayIndexMass_given_destination [NeZero M] [NeZero K] (S12 S13 : ℝ) :
    IsPost (codeLaw n M) (c.J S12) (fun p => (p.1, c.Y S13 p))
      (fun j p => c.relayIndexMass S12 j p.1) := by
  let q := c.relayIndexMass S12
  have hQ := c.isPost_relayIndexMass S12
  refine ⟨fun j => (hQ.meas j).comp measurable_fst, fun j p => hQ.nonneg j p.1,
    fun p => hQ.sum_one p.1, ?_⟩
  intro F hF
  let Y (w : Fin M) (g : V n) := Real.sqrt S13 • c.x w + g
  let A (p : (Fin M × V n) × V n) :=
    F (c.f (Real.sqrt S12 • c.x p.1.1 + p.1.2)) (p.1.1, Y p.1.1 p.2)
  let B (p : (Fin M × V n) × V n) :=
    ∑ j, ENNReal.ofReal (q j p.1.1) * F j (p.1.1, Y p.1.1 p.2)
  have hY : Measurable (fun p : (Fin M × V n) × V n => Y p.1.1 p.2) :=
    ((measurable_const (a := Real.sqrt S13)).smul
      ((measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst))).add measurable_snd
  have hV : Measurable (fun p : (Fin M × V n) × V n => (p.1.1, Y p.1.1 p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk hY
  have hJ : Measurable (fun p : (Fin M × V n) × V n => c.f (Real.sqrt S12 • c.x p.1.1 + p.1.2)) :=
    c.hf.comp (((measurable_const (a := Real.sqrt S12)).smul
      ((measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst))).add
      (measurable_snd.comp measurable_fst))
  have hFprod : Measurable (fun p : Fin K × (Fin M × V n) => F p.1 p.2) :=
    measurable_from_prod_countable_right (f := fun p : Fin K × (Fin M × V n) => F p.1 p.2) hF
  have hA : Measurable A := hFprod.comp (hJ.prodMk hV)
  have hB : Measurable B := Finset.measurable_sum _ fun j _ =>
    ((hQ.meas j).comp (measurable_fst.comp measurable_fst)).ennreal_ofReal.mul ((hF j).comp hV)
  let R (j : Fin K) (w : Fin M) := ∫⁻ g, F j (w, Y w g) ∂(gam n 1)
  change ∫⁻ p, A ((p.1, p.2.1), p.2.2) ∂(codeLaw n M) =
    ∫⁻ p, B ((p.1, p.2.1), p.2.2) ∂(codeLaw n M)
  rw [lintegral_destinationNoise hA, lintegral_destinationNoise hB]
  calc
    _ = ∫⁻ p, ∑ j, ENNReal.ofReal (q j p.1) * R j p.1 ∂(codeLaw n M) :=
      hQ.disint R (fun _ => measurable_of_finite _)
    _ = _ := by
      refine lintegral_congr fun p => ?_
      have hFj (j : Fin K) : Measurable (fun g : V n => F j (p.1, Y p.1 g)) := by
        have hYp : Measurable (fun g : V n => Y p.1 g) :=
          (measurable_const (a := Real.sqrt S13 • c.x p.1)).add measurable_id
        exact (hF j).comp (measurable_const.prodMk hYp)
      change (∑ j, ENNReal.ofReal (q j p.1) * (∫⁻ g, F j (p.1, Y p.1 g) ∂(gam n 1))) =
        ∫⁻ g, (∑ j, ENNReal.ofReal (q j p.1) * F j (p.1, Y p.1 g)) ∂(gam n 1)
      rw [lintegral_finset_sum' Finset.univ
        (f := fun j g => ENNReal.ofReal (q j p.1) * F j (p.1, Y p.1 g))
        (fun j _ => measurable_const.mul (hFj j))]
      exact Finset.sum_congr rfl fun j _ => (lintegral_const_mul _ (hFj j)).symm

/-- Conditioning on the destination in addition to the message leaves the relay-index
entropy unchanged on the operational code. -/
theorem condEnt_relayIndex_given_destination [NeZero M] [NeZero K] (S12 S13 : ℝ) :
    condEnt (codeLaw n M) (c.J S12) (fun p => (p.1, c.Y S13 p)) =
      condEnt (codeLaw n M) (c.J S12) (fun p => p.1) := by
  rw [condEnt_eq_log_of_isPost (c.measurable_J S12) (measurable_fst.prodMk (c.measurable_Y S13))
    (c.isPost_relayIndexMass_given_destination S12 S13),
    condEnt_eq_log_of_isPost (c.measurable_J S12) measurable_fst (c.isPost_relayIndexMass S12)]

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
