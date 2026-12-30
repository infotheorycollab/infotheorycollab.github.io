import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayRatePinning

/-! Gaussian noise in the auxiliary destination channel used for relay pinning. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private lemma gaussianReal_linear_combination_standard (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => a * p.1 + b * p.2) =
      gaussianReal 0 1 := by
  let μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hA : HasLaw (fun p : ℝ × ℝ => a * p.1) (gaussianReal 0 (a ^ 2).toNNReal) μ := by
    have hm : Measurable (fun x : ℝ => a * x) := measurable_const.mul measurable_id
    refine ⟨(hm.comp measurable_fst).aemeasurable, ?_⟩
    change μ.map ((fun x => a * x) ∘ Prod.fst) = _
    rw [← Measure.map_map hm measurable_fst]
    dsimp [μ]
    rw [Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
  have hB : HasLaw (fun p : ℝ × ℝ => b * p.2) (gaussianReal 0 (b ^ 2).toNNReal) μ := by
    have hm : Measurable (fun x : ℝ => b * x) := measurable_const.mul measurable_id
    refine ⟨(hm.comp measurable_snd).aemeasurable, ?_⟩
    change μ.map ((fun x => b * x) ∘ Prod.snd) = _
    rw [← Measure.map_map hm measurable_snd]
    dsimp [μ]
    rw [Measure.map_snd_prod, measure_univ, one_smul, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
  have hIndep : IndepFun (fun p : ℝ × ℝ => a * p.1) (fun p => b * p.2) μ :=
    indepFun_prod (X := (a * ·)) (Y := (b * ·)) (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)
  have hVar : (a ^ 2).toNNReal + (b ^ 2).toNNReal = 1 := by
    rw [← Real.toNNReal_add (sq_nonneg _) (sq_nonneg _), h, Real.toNNReal_one]
  change μ.map ((fun p => a * p.1) + fun p => b * p.2) = _
  simpa only [hVar, zero_add] using gaussianReal_add_gaussianReal_of_indepFun hIndep hA hB

/-- A unit-norm linear combination of independent standard Gaussian vectors is standard. -/
theorem gam_linear_combination_standard (n : ℕ) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ((gam n 1).prod (gam n 1)).map (fun p : V n × V n => a • p.1 + b • p.2) = gam n 1 := by
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let P := Measure.pi (fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
  let F (p : V n × V n) := a • p.1 + b • p.2
  let L (p : ℝ × ℝ) := a * p.1 + b * p.2
  have hE : MeasurePreserving E P ((gam n 1).prod (gam n 1)) := by
    simpa only [gam, Real.toNNReal_one] using
      measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => gaussianReal 0 1)
        (fun _ => gaussianReal 0 1)
  have hF : Measurable F := ((measurable_const (a := a)).smul measurable_fst).add
    ((measurable_const (a := b)).smul measurable_snd)
  have hL : Measurable L := ((measurable_const (a := a)).mul measurable_fst).add
    ((measurable_const (a := b)).mul measurable_snd)
  change ((gam n 1).prod (gam n 1)).map F = _
  rw [← hE.map_eq, Measure.map_map hF hE.measurable]
  change P.map (fun p i => L (p i)) = _
  unfold P
  rw [Measure.pi_map_pi (f := fun _ : Fin n => L) (fun _ => hL.aemeasurable)]
  simp only [L, gaussianReal_linear_combination_standard a b h, gam, Real.toNNReal_one]

/-- A unit-norm blend of the coupled and fresh Gaussian draws has the standard law
independent of the state under any prior. -/
theorem relayGaussianBlend_stateLaw {n : ℕ} {State : Type*} [MeasurableSpace State]
    (ρ : Measure State) [IsProbabilityMeasure ρ] (κ : Kernel State (V n)) [IsMarkovKernel κ]
    (η : Kernel (State × V n) (V n)) [IsMarkovKernel η]
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (hLaw : ∀ᵐ f ∂ρ, (κ f).bind (fun v => η (f, v)) = gam n 1) :
    let ν := (ρ ⊗ₘ κ) ⊗ₘ η
    (ν.prod (gam n 1)).map (fun p => (p.1.1.1, a • p.1.2 + b • p.2)) = ρ.prod (gam n 1) := by
  let ν := (ρ ⊗ₘ κ) ⊗ₘ η
  let T (p : (State × V n) × V n) := (p.1.1, p.2)
  let L (p : V n × V n) := a • p.1 + b • p.2
  let E : (State × V n) × V n ≃ᵐ State × (V n × V n) := MeasurableEquiv.prodAssoc
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hL : Measurable L := ((measurable_const (a := a)).smul measurable_fst).add
    ((measurable_const (a := b)).smul measurable_snd)
  have hProd : Measurable (Prod.map T (id : V n → V n)) :=
    (hT.comp measurable_fst).prodMk measurable_snd
  have hMap : (ν.prod (gam n 1)).map (Prod.map T (id : V n → V n)) =
      (ρ.prod (gam n 1)).prod (gam n 1) := by
    rw [← Measure.map_prod_map _ _ hT measurable_id, Measure.map_id,
      show ν.map T = ρ.prod (gam n 1) from coupling_stateNoise_jointLaw ρ κ η hLaw]
  have hMapAssoc : (ν.prod (gam n 1)).map (E ∘ Prod.map T (id : V n → V n)) =
      ρ.prod ((gam n 1).prod (gam n 1)) := by
    rw [← Measure.map_map E.measurable hProd, hMap]
    exact (measurePreserving_prodAssoc ρ (gam n 1) (gam n 1)).map_eq
  have hPost : Measurable (Prod.map (id : State → State) L) :=
    measurable_fst.prodMk (hL.comp measurable_snd)
  change (ν.prod (gam n 1)).map (Prod.map (id : State → State) L ∘
      (E ∘ Prod.map T (id : V n → V n))) = _
  rw [← Measure.map_map hPost (E.measurable.comp hProd), hMapAssoc,
    ← Measure.map_prod_map _ _ measurable_id hL, Measure.map_id]
  exact congrArg (ρ.prod ·) (gam_linear_combination_standard n a b hab)

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Mixing the coupled Gaussian and a fresh independent Gaussian produces a standard
Gaussian independent of the relay state. -/
theorem relayAuxiliaryNoise_stateLaw [NeZero M] (S a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂((codeLaw n M).map (fun p => (p.1, c.J S p))),
      (c.relaySliceKernel S f).bind (fun v => η (f, v)) = gam n 1) :
    let ρ := (codeLaw n M).map (fun p => (p.1, c.J S p))
    let ν := (ρ ⊗ₘ c.relaySliceKernel S) ⊗ₘ η
    (ν.prod (gam n 1)).map (fun p => (p.1.1.1, a • p.1.2 + b • p.2)) = ρ.prod (gam n 1) :=
  relayGaussianBlend_stateLaw _ (c.relaySliceKernel S) η a b hab hLaw

/-- Whenever the actual destination noise is independent of the relay state, the auxiliary
Gaussian destination has the same joint law with that state. -/
theorem relayAuxiliaryDestination_jointLaw_of_noiseLaw [NeZero M]
    (μ : Measure (Fin M × V n × V n)) [IsProbabilityMeasure μ]
    (S12 S13 a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂(μ.map (fun p => (p.1, c.J S12 p))),
      (c.relaySliceKernel S12 f).bind (fun v => η (f, v)) = gam n 1)
    (hDestLaw : μ.map (fun p => ((p.1, c.J S12 p), p.2.2)) =
      (μ.map (fun p => (p.1, c.J S12 p))).prod (gam n 1)) :
    let ρ := μ.map (fun p => (p.1, c.J S12 p))
    let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
    (ν.prod (gam n 1)).map
      (fun p => (p.1.1.1, Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2))) =
      μ.map (fun p => ((p.1, c.J S12 p), c.Y S13 p)) := by
  let ρ := μ.map (fun p => (p.1, c.J S12 p))
  let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
  let F (p : (((Fin M × Fin K) × V n) × V n) × V n) := (p.1.1.1, a • p.1.2 + b • p.2)
  let G (p : Fin M × V n × V n) := ((p.1, c.J S12 p), p.2.2)
  let shift (p : (Fin M × Fin K) × V n) := (p.1, Real.sqrt S13 • c.x p.1.1 + p.2)
  have hF : Measurable F := ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
    (((measurable_const (a := a)).smul (measurable_snd.comp measurable_fst)).add
      ((measurable_const (a := b)).smul measurable_snd))
  have hG : Measurable G := (measurable_fst.prodMk (c.measurable_J S12)).prodMk
    (measurable_snd.comp measurable_snd)
  have hShift : Measurable shift := measurable_fst.prodMk
    (((measurable_const (a := Real.sqrt S13)).smul
      ((measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst))).add measurable_snd)
  have hAux : (ν.prod (gam n 1)).map F = ρ.prod (gam n 1) :=
    relayGaussianBlend_stateLaw ρ (c.relaySliceKernel S12) η a b hab hLaw
  have hDest : μ.map G = ρ.prod (gam n 1) := hDestLaw
  change (ν.prod (gam n 1)).map (shift ∘ F) = μ.map (shift ∘ G)
  rw [← Measure.map_map hShift hF, ← Measure.map_map hShift hG, hAux, hDest]

/-- The auxiliary destination output has the same joint law with the relay state as
the actual destination output. -/
theorem relayAuxiliaryDestination_jointLaw [NeZero M] (S12 S13 a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂((codeLaw n M).map (fun p => (p.1, c.J S12 p))),
      (c.relaySliceKernel S12 f).bind (fun v => η (f, v)) = gam n 1) :
    let ρ := (codeLaw n M).map (fun p => (p.1, c.J S12 p))
    let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
    (ν.prod (gam n 1)).map
      (fun p => (p.1.1.1, Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2))) =
      (codeLaw n M).map (fun p => ((p.1, c.J S12 p), c.Y S13 p)) :=
  c.relayAuxiliaryDestination_jointLaw_of_noiseLaw (codeLaw n M) S12 S13 a b hab η hLaw
    (c.relayState_destinationNoise_jointLaw S12)

end RelayCode

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
