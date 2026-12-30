import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryGaussian

/-! Information preservation and data processing for the auxiliary Gaussian destination. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

private theorem mi_congr_measure {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    {M : ℕ} [NeZero M] {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {W : Ω → Fin M} {Y : Ω → O} (h : μ = ν) : mi μ W Y = mi ν W Y := by
  subst ν
  rfl

/-- The rate comparison depends only on the relay and destination joint laws, so it
applies to any finite input prior with the same conditional Gaussian channel. -/
theorem rateMI_le_auxiliary_observations_of_jointLaws [NeZero M] [NeZero K]
    (μ : Measure (Fin M × V n × V n)) [IsProbabilityMeasure μ] (S12 S13 a b : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂(μ.map (fun p => (p.1, c.J S12 p))),
      (c.relaySliceKernel S12 f).bind (fun v => η (f, v)) = gam n 1)
    (hRelayLaw : μ.map (fun p => ((p.1, c.J S12 p), c.Z S12 p)) =
      (μ.map (fun p => (p.1, c.J S12 p))) ⊗ₘ c.relaySliceKernel S12)
    (hDestLaw : μ.map (fun p => ((p.1, c.J S12 p), p.2.2)) =
      (μ.map (fun p => (p.1, c.J S12 p))).prod (gam n 1)) :
    let ρ := μ.map (fun p => (p.1, c.J S12 p))
    let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
    let ζ := ν.prod (gam n 1)
    let D := fun p : (((Fin M × Fin K) × V n) × V n) × V n =>
      Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2)
    (1 / (n : ℝ)) * mi μ Prod.fst (fun p => (c.Y S13 p, c.J S12 p)) ≤
      (1 / (n : ℝ)) * mi ζ (fun p => p.1.1.1.1) (fun p => (p.1.1.2, D p)) := by
  let ρ := μ.map (fun p => (p.1, c.J S12 p))
  let κ := c.relaySliceKernel S12
  let ν := (ρ ⊗ₘ κ) ⊗ₘ η
  let ζ := ν.prod (gam n 1)
  let Aux := (((Fin M × Fin K) × V n) × V n) × V n
  let Q (p : Fin M × V n × V n) := ((p.1, c.J S12 p), c.Z S12 p)
  let U (p : Aux) := p.1.1
  let D (p : Aux) := Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2)
  let obs (p : Aux) := (p.1.1.2, D p)
  let A (p : Aux) := ((p.1.1.1.1, c.f p.1.1.2), D p)
  let B (p : Fin M × V n × V n) := ((p.1, c.J S12 p), c.Y S13 p)
  have hQ : Measurable Q := (measurable_fst.prodMk (c.measurable_J S12)).prodMk (c.measurable_Z S12)
  have hU : Measurable U := measurable_fst.comp measurable_fst
  have hB : Measurable B := (measurable_fst.prodMk (c.measurable_J S12)).prodMk (c.measurable_Y S13)
  have hWaux : Measurable (fun p : Aux => p.1.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp hU)
  have hD : Measurable D :=
    ((measurable_const (a := Real.sqrt S13)).smul ((measurable_of_finite c.x).comp hWaux)).add
      (((measurable_const (a := a)).smul (measurable_snd.comp measurable_fst)).add
        ((measurable_const (a := b)).smul measurable_snd))
  have hZ : Measurable (fun p : Aux => p.1.1.2) := measurable_snd.comp hU
  have hV : Measurable obs := hZ.prodMk hD
  have hA : Measurable A := (hWaux.prodMk (c.hf.comp hZ)).prodMk hD
  have hUMap : ζ.map U = μ.map Q := by
    calc
      _ = ((ζ.map Prod.fst).map Prod.fst) := (Measure.map_map measurable_fst measurable_fst).symm
      _ = ν.fst := by rw [show ζ.map Prod.fst = ν by dsimp [ζ]; rw [Measure.map_fst_prod]; simp]; rfl
      _ = ρ ⊗ₘ κ := Measure.fst_compProd _ _
      _ = _ := hRelayLaw.symm
  have hSet : MeasurableSet {p : (Fin M × Fin K) × V n | p.1.2 = c.f p.2} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) (c.hf.comp measurable_snd)
  have hJQ : ∀ᵐ p ∂μ.map Q, p.1.2 = c.f p.2 :=
    (ae_map_iff hQ.aemeasurable hSet).2 (ae_of_all _ fun _ => rfl)
  have hJ : ∀ᵐ p ∂ζ, p.1.1.1.2 = c.f p.1.1.2 :=
    ae_of_ae_map hU.aemeasurable (by rwa [hUMap])
  have hLawAB : ζ.map A = μ.map B := by
    calc
      _ = ζ.map (fun p => (p.1.1.1, D p)) := by
        apply Measure.map_congr
        filter_upwards [hJ] with p hp
        change p.1.1.1.2 = c.f p.1.1.2 at hp
        change ((p.1.1.1.1, c.f p.1.1.2), D p) = (p.1.1.1, D p)
        rw [← hp]
      _ = _ := c.relayAuxiliaryDestination_jointLaw_of_noiseLaw μ S12 S13 a b hab η hLaw hDestLaw
  let U0 (p : (Fin M × Fin K) × V n) := p.1.1
  let V0 (p : (Fin M × Fin K) × V n) := (p.2, p.1.2)
  have hU0 : Measurable U0 := measurable_fst.comp measurable_fst
  have hV0 : Measurable V0 := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hMI : mi ζ (U0 ∘ A) (V0 ∘ A) = mi μ (U0 ∘ B) (V0 ∘ B) :=
    (mi_pullback hA hU0 hV0).trans ((mi_congr_measure hLawAB).trans (mi_pullback hB hU0 hV0).symm)
  have hData := condEnt_le_comp (μ := ζ) (g := fun p : V n × V n => (p.2, c.f p.1))
    (hU0.comp hA) hV (measurable_snd.prodMk (c.hf.comp measurable_fst))
  have hMIBound : mi ζ (U0 ∘ A) (V0 ∘ A) ≤ mi ζ (U0 ∘ A) obs := by
    unfold mi
    change condEnt ζ (U0 ∘ A) obs ≤ condEnt ζ (U0 ∘ A) (V0 ∘ A) at hData
    linarith
  change (1 / (n : ℝ)) * mi μ (U0 ∘ B) (V0 ∘ B) ≤ (1 / (n : ℝ)) * mi ζ (U0 ∘ A) obs
  rw [← hMI]
  exact mul_le_mul_of_nonneg_left hMIBound (by positivity)

/-- The auxiliary Gaussian destination preserves the code information rate, which is no
larger than the information from the relay output and auxiliary destination together. -/
theorem rateMI_le_auxiliary_observations [NeZero M] [NeZero K] (S12 S13 a b : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂((codeLaw n M).map (fun p => (p.1, c.J S12 p))),
      (c.relaySliceKernel S12 f).bind (fun v => η (f, v)) = gam n 1) :
    let ρ := (codeLaw n M).map (fun p => (p.1, c.J S12 p))
    let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
    let ζ := ν.prod (gam n 1)
    let D := fun p : (((Fin M × Fin K) × V n) × V n) × V n =>
      Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2)
    c.rateMI S12 S13 ≤ (1 / (n : ℝ)) * mi ζ (fun p => p.1.1.1.1) (fun p => (p.1.1.2, D p)) :=
  c.rateMI_le_auxiliary_observations_of_jointLaws (codeLaw n M) S12 S13 a b hab η hLaw
    (c.relaySlice_jointLaw S12) (c.relayState_destinationNoise_jointLaw S12)

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
