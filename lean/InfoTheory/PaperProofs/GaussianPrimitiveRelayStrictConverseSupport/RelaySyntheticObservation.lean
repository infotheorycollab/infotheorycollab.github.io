import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeKappa
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.SyntheticAndTrial
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordCompression

/-! The physical extension carrying the synthetic relay observation. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Scaling the standard Gaussian by the square root of the variance gives the
isotropic Gaussian with that variance. -/
theorem gam_map_sqrt_smul {n : ℕ} {w : ℝ} (hw : 0 ≤ w) :
    (gam n 1).map (fun g => Real.sqrt w • g) = gam n w := by
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 (Real.toNNReal 1))).map
    (fun (g : V n) i => Real.sqrt w * g i) = _
  rw [Measure.pi_map_pi (f := fun _ : Fin n => fun x : ℝ => Real.sqrt w * x)
    (fun _ => (measurable_const.mul measurable_id).aemeasurable)]
  unfold gam
  congr 1
  funext i
  rw [gaussianReal_map_const_mul, mul_zero, Real.toNNReal_one, mul_one]
  congr 1
  apply NNReal.eq
  simp [Real.sq_sqrt hw, Real.toNNReal_of_nonneg hw]

/-- Integration against a shifted, scaled standard Gaussian is integration against
the corresponding translated Gaussian density. -/
theorem lintegral_gam_shift_scale {n : ℕ} (a : V n) {w : ℝ} (hw : 0 < w)
    {g : V n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g (a + Real.sqrt w • z) ∂(gam n 1)) =
      ∫⁻ y, g y * ENNReal.ofReal (gd w (y - a)) := by
  have hS : Measurable (fun z : V n => Real.sqrt w • z) :=
    (measurable_const (a := Real.sqrt w)).smul measurable_id
  have hA : Measurable (fun z : V n => g (a + z)) := hg.comp (measurable_const.add measurable_id)
  rw [← lintegral_map hA hS, gam_map_sqrt_smul hw.le, gam_eq_withDensity hw,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gd w).ennreal_ofReal hA]
  have hTranslate := lintegral_add_left_eq_self (μ := (volume : Measure (V n)))
    (fun y : V n => g y * ENNReal.ofReal (gd w (y - a))) a
  rw [← hTranslate]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, add_sub_cancel_left, mul_comm]

/-- The original relay experiment and a fresh independent standard Gaussian draw. -/
noncomputable def relaySyntheticLaw (n : ℕ) {M : ℕ} (π : Measure (Fin M)) :
    Measure ((Fin M × V n × V n) × V n) :=
  (RelayCode.priorLaw n π).prod (gam n 1)

/-- Projection retains the precise original relay law, and the new standard
Gaussian is independent of every original sample variable. -/
theorem relaySyntheticLaw_extension {n M : ℕ} [NeZero M]
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := relaySyntheticLaw n π
    μ.map Prod.fst = RelayCode.priorLaw n π ∧ μ.map Prod.snd = gam n 1 ∧
      IndepFun (Prod.fst : (Fin M × V n × V n) × V n → Fin M × V n × V n)
        Prod.snd μ := by
  unfold relaySyntheticLaw
  refine ⟨?_, ?_, ?_⟩
  · simp [Measure.map_fst_prod]
  · simp [Measure.map_snd_prod]
  · exact indepFun_prod (μ := RelayCode.priorLaw n π) (ν := gam n 1)
      (X := id) (Y := id) measurable_id measurable_id

/-- The two fresh standard noises can be swapped without changing the extension
law. This exposes the independent probe noise after forming the synthetic output. -/
theorem relaySyntheticLaw_swapFresh {n M : ℕ}
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    MeasurePreserving
      (fun p : (Fin M × V n × V n) × V n => ((p.1.1, p.1.2.1, p.2), p.1.2.2))
      (relaySyntheticLaw n π) (relaySyntheticLaw n π) := by
  let γ := gam n 1
  let μ := RelayCode.priorLaw n π
  let A := π.prod γ
  let D := Fin M × V n
  let e₀ : D × V n ≃ᵐ Fin M × V n × V n := MeasurableEquiv.prodAssoc
  let e₁ : (D × V n) × V n ≃ᵐ D × V n × V n := MeasurableEquiv.prodAssoc
  let F := e₀.prodCongr (MeasurableEquiv.refl (V n))
  let S := Prod.map (id : D → D) (Prod.swap : V n × V n → V n × V n)
  have he₀ : MeasurePreserving e₀ (A.prod γ) μ := measurePreserving_prodAssoc π γ γ
  have he₁ : MeasurePreserving e₁ ((A.prod γ).prod γ) (A.prod (γ.prod γ)) :=
    measurePreserving_prodAssoc A γ γ
  have hF : MeasurePreserving F ((A.prod γ).prod γ) (μ.prod γ) :=
    he₀.prod (MeasurePreserving.id γ)
  have hS : MeasurePreserving S (A.prod (γ.prod γ)) (A.prod (γ.prod γ)) :=
    (MeasurePreserving.id A).prod (Measure.measurePreserving_swap (μ := γ) (ν := γ))
  have h := hF.comp ((MeasurePreserving.symm e₁ he₁).comp
    (hS.comp (he₁.comp (MeasurePreserving.symm F hF))))
  exact h

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The synthetic observation (B=Z+wsqrt S,X+sqrt w,G_B). -/
noncomputable def relaySyntheticB (S w : ℝ) (p : (Fin M × V n × V n) × V n) : V n :=
  c.Z S p.1 + (w * Real.sqrt S) • c.x p.1.1 + Real.sqrt w • p.2

theorem measurable_relaySyntheticB (S w : ℝ) : Measurable (c.relaySyntheticB S w) :=
  ((c.measurable_Z S).comp measurable_fst).add
    ((measurable_const (a := w * Real.sqrt S)).smul
      ((measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst))) |>.add
    ((measurable_const (a := Real.sqrt w)).smul measurable_snd)

/-- The standard fresh probe noise is independent of the relay output, the
synthetic observation, and the actual codeword. -/
theorem relaySynthetic_probeNoise_independent [NeZero M]
    (S w : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let P := relaySyntheticLaw n π
    let O (p : (Fin M × V n × V n) × V n) :=
      ((c.Z S p.1, c.relaySyntheticB S w p), c.codewordLabel p.1.1)
    let G (p : (Fin M × V n × V n) × V n) := p.1.2.2
    P.map (fun p => (O p, G p)) = (P.map O).prod (gam n 1) := by
  let Ω₀ := Fin M × V n × V n
  let Ω := Ω₀ × V n
  let μ := RelayCode.priorLaw n π
  let P := relaySyntheticLaw n π
  let γ := gam n 1
  let Sₘ (p : Ω) := ((p.1.1, p.1.2.1, p.2), p.1.2.2)
  let O (p : Ω) := ((c.Z S p.1, c.relaySyntheticB S w p), c.codewordLabel p.1.1)
  let O₀ (p : Ω₀) := ((c.Z S p, c.relaySyntheticB S w (p, p.2.2)), c.codewordLabel p.1)
  let G (p : Ω) := p.1.2.2
  let T (p : Ω) := (O p, G p)
  have hS : MeasurePreserving Sₘ P P := relaySyntheticLaw_swapFresh π
  have hG : Measurable G := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hO : Measurable O := (((c.measurable_Z S).comp measurable_fst).prodMk
    (c.measurable_relaySyntheticB S w)).prodMk
    ((measurable_of_finite c.codewordLabel).comp (measurable_fst.comp measurable_fst))
  have hO₀ : Measurable O₀ := ((c.measurable_Z S).prodMk
    ((c.measurable_relaySyntheticB S w).comp
      (measurable_id.prodMk (measurable_snd.comp measurable_snd)))).prodMk
    ((measurable_of_finite c.codewordLabel).comp measurable_fst)
  have hT : Measurable T := hO.prodMk hG
  have hOS : O ∘ Sₘ = O₀ ∘ Prod.fst := rfl
  have hTS : T ∘ Sₘ = Prod.map O₀ (id : V n → V n) := rfl
  have hMarg : P.map O = μ.map O₀ := by
    rw [← hS.map_eq, Measure.map_map hO hS.measurable, hOS,
      ← Measure.map_map hO₀ measurable_fst]
    change (μ.prod γ).fst.map O₀ = _
    simp [Measure.fst, Measure.map_fst_prod]
  change P.map T = _
  rw [hMarg, ← hS.map_eq, Measure.map_map hT hS.measurable, hTS]
  change (μ.prod γ).map (Prod.map O₀ id) = _
  rw [← Measure.map_prod_map _ _ hO₀ measurable_id, Measure.map_id]

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
