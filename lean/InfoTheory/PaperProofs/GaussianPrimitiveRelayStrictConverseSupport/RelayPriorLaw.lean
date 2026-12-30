import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayInformation
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Relay laws and conditional probabilities under an arbitrary finite input prior. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem map_withDensity_pullback {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) (T : Ω → A) (hT : Measurable T) (g : A → ℝ≥0∞) (hg : Measurable g) :
    (μ.withDensity (g ∘ T)).map T = (μ.map T).withDensity g := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFT : Measurable (fun p => F (T p)) := hF.comp hT
  rw [lintegral_map hF hT, lintegral_withDensity_eq_lintegral_mul _ (hg.comp hT) hFT,
    lintegral_withDensity_eq_lintegral_mul _ hg hF, lintegral_map (hg.mul hF) hT]
  rfl

private theorem IsPost.reweight_observation {Ω O ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace O] [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} {W : Ω → ι} {Z : Ω → O} {P : ι → O → ℝ}
    (hP : IsPost μ W Z P) (hW : Measurable W) (hZ : Measurable Z)
    {g : O → ℝ≥0∞} (hg : Measurable g) : IsPost (μ.withDensity (g ∘ Z)) W Z P where
  meas := hP.meas
  nonneg := hP.nonneg
  sum_one := hP.sum_one
  disint F hF := by
    have hJoint : Measurable (fun p : Ω => F (W p) (Z p)) :=
      (measurable_from_prod_countable_right (f := fun p : ι × O => F p.1 p.2) hF).comp (hW.prodMk hZ)
    have hSum : Measurable (fun p : Ω => ∑ i, ENNReal.ofReal (P i (Z p)) * F i (Z p)) :=
      Finset.measurable_sum _ fun i _ => ((hP.meas i).ennreal_ofReal.mul (hF i)).comp hZ
    rw [lintegral_withDensity_eq_lintegral_mul _ (hg.comp hZ) hJoint,
      lintegral_withDensity_eq_lintegral_mul _ (hg.comp hZ) hSum]
    let G (i : ι) (z : O) := g z * F i z
    have hG (i : ι) : Measurable (G i) := hg.mul (hF i)
    change (∫⁻ p, G (W p) (Z p) ∂μ) = _
    rw [hP.disint G hG]
    refine lintegral_congr fun p => ?_
    simp only [Pi.mul_apply, Function.comp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [G]; ring

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Gaussian channel noise with an arbitrary distribution on the finite input labels. -/
noncomputable def priorLaw (n : ℕ) {M : ℕ} (π : Measure (Fin M)) : Measure (Fin M × V n × V n) :=
  π.prod ((gam n 1).prod (gam n 1))

instance (π : Measure (Fin M)) [IsProbabilityMeasure π] : IsProbabilityMeasure (priorLaw n π) := by
  unfold priorLaw
  infer_instance

private theorem prior_absolutelyContinuous_uniform [NeZero M] (π : Measure (Fin M)) :
    π ≪ unif (Fin M) := by
  intro s hs
  have hSingleton (w : Fin M) : 0 < unif (Fin M) {w} := by
    simp [unif, ENNReal.inv_pos, ENNReal.natCast_ne_top]
  have hEmpty : s = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h := measure_mono (μ := unif (Fin M)) (Set.singleton_subset_iff.mpr hw)
    rw [hs] at h
    exact (hSingleton w).not_ge h
  simp [hEmpty]

private theorem priorLaw_eq_withDensity [NeZero M] (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    priorLaw n π = (codeLaw n M).withDensity ((π.rnDeriv (unif (Fin M))) ∘ Prod.fst) := by
  let d := π.rnDeriv (unif (Fin M))
  have hπ : (unif (Fin M)).withDensity d = π :=
    Measure.withDensity_rnDeriv_eq _ _ (prior_absolutelyContinuous_uniform π)
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  change π.prod ((gam n 1).prod (gam n 1)) = _
  rw [← congrArg (fun ρ : Measure (Fin M) => ρ.prod ((gam n 1).prod (gam n 1))) hπ,
    prod_withDensity_left hd]
  rfl

/-- The Gaussian relay cell kernel stays the same when the input prior changes. -/
theorem relaySlice_jointLaw_prior [NeZero M] [NeZero K] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    (priorLaw n π).map (fun p => ((p.1, c.J S p), c.Z S p)) =
      ((priorLaw n π).map (fun p => (p.1, c.J S p))) ⊗ₘ c.relaySliceKernel S := by
  let μ := codeLaw n M
  let T (p : Fin M × V n × V n) := (p.1, c.J S p)
  let Q (p : Fin M × V n × V n) := (T p, c.Z S p)
  let d := π.rnDeriv (unif (Fin M))
  let q : Fin M × Fin K → ℝ≥0∞ := d ∘ Prod.fst
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hq : Measurable q := hd.comp measurable_fst
  have hT : Measurable T := measurable_fst.prodMk (c.measurable_J S)
  have hQ : Measurable Q := hT.prodMk (c.measurable_Z S)
  rw [priorLaw_eq_withDensity π]
  change (μ.withDensity ((q ∘ Prod.fst) ∘ Q)).map Q =
    (μ.withDensity (q ∘ T)).map T ⊗ₘ c.relaySliceKernel S
  rw [map_withDensity_pullback μ Q hQ _ (hq.comp measurable_fst),
    map_withDensity_pullback μ T hT q hq,
    show μ.map Q = μ.map T ⊗ₘ c.relaySliceKernel S from c.relaySlice_jointLaw S,
    Measure.withDensity_compProd hq]
  rfl

/-- The relay posterior given both the input label and the destination observation is
independent of the input prior and the value of the destination observation. -/
theorem isPost_relayIndexMass_given_destination_prior [NeZero M] [NeZero K] (S12 S13 : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    IsPost (priorLaw n π) (c.J S12) (fun p => (p.1, c.Y S13 p))
      (fun j p => c.relayIndexMass S12 j p.1) := by
  let Y (p : Fin M × V n × V n) := (p.1, c.Y S13 p)
  let d : Fin M × V n → ℝ≥0∞ := (π.rnDeriv (unif (Fin M))) ∘ Prod.fst
  have hY : Measurable Y := measurable_fst.prodMk (c.measurable_Y S13)
  have hd : Measurable d := (Measure.measurable_rnDeriv π (unif (Fin M))).comp measurable_fst
  rw [priorLaw_eq_withDensity π]
  change IsPost ((codeLaw n M).withDensity (d ∘ Y)) (c.J S12) Y (fun j p => c.relayIndexMass S12 j p.1)
  exact IsPost.reweight_observation (c.isPost_relayIndexMass_given_destination S12 S13)
    (c.measurable_J S12) hY hd

/-- The relay-index posterior given the finite input label under an arbitrary prior. -/
theorem isPost_relayIndexMass_prior [NeZero M] [NeZero K] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    IsPost (priorLaw n π) (c.J S) Prod.fst (c.relayIndexMass S) := by
  rw [priorLaw_eq_withDensity π]
  exact IsPost.reweight_observation (c.isPost_relayIndexMass S) (c.measurable_J S) measurable_fst
    (Measure.measurable_rnDeriv π (unif (Fin M)))

/-- Conditional on the finite input label, the destination observation does not change the
relay-index entropy under any finite prior. -/
theorem condEnt_relayIndex_given_destination_prior [NeZero M] [NeZero K] (S12 S13 : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    condEnt (priorLaw n π) (c.J S12) (fun p => (p.1, c.Y S13 p)) =
      condEnt (priorLaw n π) (c.J S12) (fun p => p.1) := by
  rw [condEnt_eq_log_of_isPost (c.measurable_J S12) (measurable_fst.prodMk (c.measurable_Y S13))
    (c.isPost_relayIndexMass_given_destination_prior S12 S13 π),
    condEnt_eq_log_of_isPost (c.measurable_J S12) measurable_fst (c.isPost_relayIndexMass_prior S12 π)]

/-- The destination Gaussian noise is independent of the relay state under any finite prior. -/
theorem relayState_destinationNoise_jointLaw_prior [NeZero M] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    (priorLaw n π).map (fun p => ((p.1, c.J S p), p.2.2)) =
      ((priorLaw n π).map (fun p => (p.1, c.J S p))).prod (gam n 1) := by
  let μ := codeLaw n M
  let T (p : Fin M × V n × V n) := (p.1, c.J S p)
  let Q (p : Fin M × V n × V n) := (T p, p.2.2)
  let d := π.rnDeriv (unif (Fin M))
  let q : Fin M × Fin K → ℝ≥0∞ := d ∘ Prod.fst
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hq : Measurable q := hd.comp measurable_fst
  have hT : Measurable T := measurable_fst.prodMk (c.measurable_J S)
  have hQ : Measurable Q := hT.prodMk (measurable_snd.comp measurable_snd)
  rw [priorLaw_eq_withDensity π]
  change (μ.withDensity ((q ∘ Prod.fst) ∘ Q)).map Q =
    ((μ.withDensity (q ∘ T)).map T).prod (gam n 1)
  rw [map_withDensity_pullback μ Q hQ _ (hq.comp measurable_fst),
    map_withDensity_pullback μ T hT q hq,
    show μ.map Q = (μ.map T).prod (gam n 1) from c.relayState_destinationNoise_jointLaw S,
    prod_withDensity_left hq]
  rfl

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
