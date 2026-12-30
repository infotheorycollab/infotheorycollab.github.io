import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSignedMeasure
import Mathlib.Probability.ProductMeasure

/-! Independent aligned BMS observations at each genie-aided node. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The independent aligned observation law indexed by all coordinates of a node. -/
noncomputable def memorylessSigns (ν : Measure ℝ) (m : ℕ) : Measure (LikelihoodDifference m) :=
  Measure.pi fun _ : Word m => ν

private def finTwoBool : Fin 2 ≃ Bool where
  toFun i := decide (i = 1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> decide
  right_inv b := by cases b <;> decide

private def pairedIndex (m : ℕ) : Word (m + 1) ≃ Word m × Fin 2 :=
  (headWords m).symm.trans ((Equiv.prodCongr finTwoBool.symm (Equiv.refl (Word m))).trans (Equiv.prodComm _ _))

private theorem memorylessSigns_pair {ν : Measure ℝ} [IsProbabilityMeasure ν] (m : ℕ) :
    (memorylessSigns ν (m + 1)).map (fun y (i : Word m) => (y (Fin.cons false i), y (Fin.cons true i))) =
      Measure.pi fun _ : Word m => ν.prod ν := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Word m × Fin 2 => ℝ) (pairedIndex m)
  let curry := MeasurableEquiv.curry (Word m) (Fin 2) ℝ
  let pair := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hreindex : (memorylessSigns ν (m + 1)).map e = Measure.pi (fun _ : Word m × Fin 2 => ν) :=
    Measure.pi_map_piCongrLeft (pairedIndex m) (fun _ => ν)
  have hcurry : (Measure.pi fun _ : Word m × Fin 2 => ν).map curry =
      Measure.pi fun _ : Word m => Measure.pi (fun _ : Fin 2 => ν) := by
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun (_ : Word m) (_ : Fin 2) => ν)
  have hprod : (Measure.pi fun _ : Word m => Measure.pi (fun _ : Fin 2 => ν)).map (fun y i => pair (y i)) =
      Measure.pi (fun _ : Word m => ν.prod ν) :=
    (measurePreserving_pi _ _ (fun _ : Word m => measurePreserving_piFinTwo (fun _ => ν))).map_eq
  have hmeas : Measurable (fun y : Word m → Fin 2 → ℝ => fun i => pair (y i)) :=
    measurable_pi_iff.mpr fun i => pair.measurable.comp (measurable_pi_apply i)
  have heq : (fun y : LikelihoodDifference (m + 1) =>
      fun i : Word m => (y (Fin.cons false i), y (Fin.cons true i))) =
      (fun y : Word m → Fin 2 → ℝ => fun i => pair (y i)) ∘ curry ∘ e := by
    funext y i
    rfl
  rw [heq, ← Measure.map_map hmeas (curry.measurable.comp e.measurable),
    ← Measure.map_map curry.measurable e.measurable, hreindex, hcurry, hprod]

private theorem memorylessSigns_step {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (op : ℝ × ℝ → ℝ) (hop : Measurable op) (hmap : (ν.prod ν).map op = ν') (m : ℕ) :
    (memorylessSigns ν (m + 1)).map (fun y (i : Word m) => op (y (Fin.cons false i), y (Fin.cons true i))) =
      memorylessSigns ν' m := by
  let pair := fun (y : LikelihoodDifference (m + 1)) (i : Word m) => (y (Fin.cons false i), y (Fin.cons true i))
  have hm : Measurable pair := measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hpm : MeasurePreserving op (ν.prod ν) ν' := ⟨hop, hmap⟩
  have hop' := measurePreserving_pi (fun _ : Word m => ν.prod ν) (fun _ => ν') (fun _ => hpm)
  change (memorylessSigns ν (m + 1)).map ((fun y i => op (y i)) ∘ pair) = _
  rw [← Measure.map_map hop'.measurable hm, memorylessSigns_pair]
  exact hop'.map_eq

theorem memorylessSigns_minus (μ : ProbabilityMeasure OverlapLabel) (m : ℕ) :
    (memorylessSigns (signedBscMeasure μ).toMeasure (m + 1)).map likelihoodMinus =
      memorylessSigns (signedBscMeasure (minusOverlapMixture μ)).toMeasure m :=
  memorylessSigns_step _ (measurable_fst.mul measurable_snd) (signedBscMeasure_minus_map μ) m

theorem memorylessSigns_plus (μ : ProbabilityMeasure OverlapLabel) (m : ℕ) :
    (memorylessSigns (signedBscMeasure μ).toMeasure (m + 1)).map (fun y => likelihoodPlus y (fun _ => false)) =
      memorylessSigns (signedBscMeasure (plusOverlapMixture μ)).toMeasure m := by
  have hm : Measurable (fun pair : ℝ × ℝ => normalizePlus pair.1 pair.2) := by unfold normalizePlus; fun_prop
  exact memorylessSigns_step _ hm (signedBscMeasure_plus_map μ) m

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
