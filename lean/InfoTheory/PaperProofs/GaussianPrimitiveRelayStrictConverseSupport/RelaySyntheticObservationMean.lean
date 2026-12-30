import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticObservation
import Mathlib.Probability.ConditionalExpectation

/-! The conditional mean of the synthetic observation with fresh Gaussian noise. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem integrable_euclidean_of_nsq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → V n}
    (hX : Measurable X) (iX : Integrable (fun p => nsq (X p)) μ) :
    Integrable (fun p => (WithLp.toLp 2 (X p) : EuclideanSpace ℝ (Fin n))) μ := by
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  have hEnc : Measurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hLp : MemLp (fun p => enc (X p)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp hX).aestronglyMeasurable).2
    change Integrable (fun p => ‖enc (X p)‖ ^ 2) μ
    simp_rw [hNorm]
    exact iX
  exact hLp.integrable (by norm_num)

/-- The Euclidean Bochner mean of the standard block Gaussian is zero. -/
theorem integral_euclidean_gam_one {n : ℕ} :
    (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(gam n 1)) = 0 := by
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  have iEnc : Integrable enc (gam n 1) :=
    integrable_euclidean_of_nsq measurable_id integrable_nsq_gam_one
  apply PiLp.ext
  intro i
  let coord := (PiLp.proj 2 (fun _ : Fin n => ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  change coord (∫ z, enc z ∂(gam n 1)) = 0
  rw [← coord.integral_comp_comm iEnc]
  change (∫ z : V n, z i ∂(gam n 1)) = 0
  have hEval : (gam n 1).map (fun z => z i) = gaussianReal 0 1 := by
    simpa only [gam, Real.toNNReal_one] using
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
  have hCoord : Measurable (fun z : V n => z i) := measurable_pi_apply i
  calc
    (∫ z : V n, z i ∂(gam n 1)) = ∫ a, id a ∂((gam n 1).map (fun z => z i)) :=
      (integral_map hCoord.aemeasurable
        (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable).symm
    _ = 0 := hEval.symm ▸ integral_id_gaussianReal

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Given the original codeword, relay index and probe, the synthetic
observation has the original conditional mean plus the known codeword shift. -/
theorem relaySynthetic_observation_condMean [NeZero M] (S t w : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let P := relaySyntheticLaw n π
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let C (p : (Fin M × V n × V n) × V n) := ((c.x p.1.1, c.J S p.1), c.relayProbe S t p.1)
    let 𝓕 := MeasurableSpace.comap C inferInstance
    Integrable (enc ∘ c.relaySyntheticB S w) P ∧
      P[enc ∘ c.relaySyntheticB S w | 𝓕] =ᵐ[P]
        fun p => P[fun q => enc (c.Z S q.1) | 𝓕] p + (w * Real.sqrt S) • enc (c.x p.1.1) := by
  let Ω₀ := Fin M × V n × V n
  let Ω := Ω₀ × V n
  let ambient : MeasurableSpace Ω := Prod.instMeasurableSpace
  let γ := gam n 1
  let μ := priorLaw n π
  let P := relaySyntheticLaw n π
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let C₀ (p : Ω₀) := ((c.x p.1, c.J S p), c.relayProbe S t p)
  let C := C₀ ∘ (Prod.fst : Ω → Ω₀)
  let 𝓕 := MeasurableSpace.comap C inferInstance
  let 𝒩 := MeasurableSpace.comap (Prod.snd : Ω → V n) inferInstance
  letI : MeasurableSpace Ω := ambient
  let Z (p : Ω) := enc (c.Z S p.1)
  let X (p : Ω) := c.x p.1.1
  let A (p : Ω) := (w * Real.sqrt S) • enc (X p)
  let G (p : Ω) := enc p.2
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (μ.prod γ))
  have hEnc : Measurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hC₀ : Measurable C₀ :=
    (((measurable_of_finite c.x).comp measurable_fst).prodMk (c.measurable_J S)).prodMk hProbe
  have hC : Measurable C := hC₀.comp measurable_fst
  have hX : Measurable X := (measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst)
  have hXℱ : @Measurable Ω (V n) 𝓕 _ X :=
    (measurable_fst.comp measurable_fst).comp
      (comap_measurable C : @Measurable Ω ((V n × Fin K) × V n) 𝓕 _ C)
  have hA : StronglyMeasurable[𝓕] A :=
    ((measurable_const (a := w * Real.sqrt S)).smul (hEnc.comp hXℱ)).stronglyMeasurable
  have hG : StronglyMeasurable[𝒩] G :=
    (hEnc.comp (comap_measurable Prod.snd : @Measurable Ω (V n) 𝒩 _ Prod.snd)).stronglyMeasurable
  have hGIndep : Indep 𝒩 𝓕 P :=
    (indepFun_prod (μ := μ) (ν := γ) (X := C₀) (Y := id) hC₀ measurable_id).symm
  have hGMap : P.map (Prod.snd : Ω → V n) = γ :=
    (relaySyntheticLaw_extension (n := n) π).2.1
  have hGZero : ∫ p, G p ∂P = 0 := by
    rw [← integral_map measurable_snd.aemeasurable hEnc.aestronglyMeasurable, hGMap]
    exact integral_euclidean_gam_one
  have hGCond : P[G | 𝓕] =ᵐ[P] fun _ => 0 := by
    have h := condExp_indep_eq (μ := P) (measurable_snd.comap_le) hC.comap_le hG hGIndep
    simpa only [hGZero] using h
  have iZ : Integrable Z P :=
    integrable_euclidean_of_nsq ((c.measurable_Z S).comp measurable_fst)
      ((c.relay_output_sq_integrable_prior S π).comp_fst γ)
  have iX : Integrable (fun p => nsq (X p)) P := by
    refine (integrable_const (n : ℝ)).mono' (measurable_nsq.comp hX).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
      exact c.hpow p.1.1
  have iA : Integrable A P := by
    change Integrable ((w * Real.sqrt S) • (fun p => enc (X p))) P
    exact (integrable_euclidean_of_nsq hX iX).smul (w * Real.sqrt S)
  have iG : Integrable G P := integrable_euclidean_of_nsq measurable_snd
    (integrable_nsq_gam_one.comp_snd μ)
  have hAdd : enc ∘ c.relaySyntheticB S w = (Z + A) + Real.sqrt w • G := by
    funext p
    rfl
  have hACond : P[A | 𝓕] = A := condExp_of_stronglyMeasurable hC.comap_le hA iA
  have iB : Integrable (enc ∘ c.relaySyntheticB S w) P :=
    hAdd.symm ▸ (iZ.add iA).add (iG.smul _)
  refine ⟨iB, ?_⟩
  change P[enc ∘ c.relaySyntheticB S w | 𝓕] =ᵐ[P] (fun p => P[Z | 𝓕] p + A p)
  rw [hAdd]
  refine (condExp_add (iZ.add iA) (iG.smul _) _).trans ?_
  have hZA := (condExp_add iZ iA 𝓕).trans (EventuallyEq.of_eq (by rw [hACond]))
  have hGN := (condExp_smul (Real.sqrt w) G 𝓕).trans (hGCond.const_smul (Real.sqrt w))
  refine (hZA.add hGN).trans (EventuallyEq.of_eq ?_)
  funext p
  change (P[Z | 𝓕] p + A p) + Real.sqrt w • (0 : EuclideanSpace ℝ (Fin n)) =
    P[Z | 𝓕] p + A p
  rw [smul_zero, add_zero]

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
