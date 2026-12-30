import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationContinuity
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationProductFace

/-! # Transporting the encoder law across auxiliary labels and receiver order -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-- The forward law map used to relabel finite encoder charts. -/
noncomputable def chartMap {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (p : ChartLaw A) : ChartLaw B :=
  ProbDist.toChartLaw ((ChartLaw.toProbDist p).map f)

theorem continuous_chartMap {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) : Continuous (chartMap f) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro b
  exact continuous_mapped_pmf ChartLaw.toProbDist
    (fun a => (continuous_apply a).comp continuous_subtype_val) f b

/-- Relabeling the two auxiliary alphabets by equivalences does not change
the actual tilted objective at any channel or law. -/
theorem deterministicChartValue_relabel {X Y Z U V U' V' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype U'] [Fintype V']
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (f : U → V → X)
    (eU : U ≃ U') (eV : V ≃ V') (p : ChartLaw (U × V)) :
    deterministicChartValue T α b (fun u v => f (eU.symm u) (eV.symm v)) (chartMap (eU.prodCongr eV) p) =
      deterministicChartValue T α b f p := by
  let Q := (ChartLaw.toProbDist p).map (fun uv => (uv.1, uv.2, f uv.1 uv.2))
  change _ = dualFuncG T α b Q
  rw [← dualFuncG_map_aux_injective T α b Q eU eV eU.injective eV.injective]
  unfold deterministicChartValue chartMap
  change dualFuncG T α b (((ChartLaw.toProbDist p).map (eU.prodCongr eV)).map
      (fun uv => (uv.1, uv.2, f (eU.symm uv.1) (eV.symm uv.2)))) = _
  simp only [Q, Bridge.map_comp_eq, Function.comp_def, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply]

/-- The mirrored chart uses exchanged receivers and auxiliaries, and the
complementary weight. The physical input and the tilt are untouched. -/
theorem deterministicChartValue_relabel_swap {X Y Z U V U' V' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype U'] [Fintype V']
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (f : U → V → X)
    (eU : U ≃ U') (eV : V ≃ V') (p : ChartLaw (U × V)) :
    deterministicChartValue (bcSwap T) (1 - α) b (fun v u => f (eU.symm u) (eV.symm v))
        (chartMap (fun uv => (eV uv.2, eU uv.1)) p) =
      deterministicChartValue T α b f p := by
  let g (u : U') (v : V') := f (eU.symm u) (eV.symm v)
  let Q := ((ChartLaw.toProbDist p).map (eU.prodCongr eV)).map (fun uv => (uv.1, uv.2, g uv.1 uv.2))
  rw [← deterministicChartValue_relabel T α b f eU eV p]
  change _ = dualFuncG T α b Q
  rw [← dualFuncG_swap T α b Q]
  unfold deterministicChartValue chartMap
  change dualFuncG (bcSwap T) (1 - α) b (((ChartLaw.toProbDist p).map (fun uv => (eV uv.2, eU uv.1))).map
      (fun uv => (uv.1, uv.2, f (eU.symm uv.2) (eV.symm uv.1)))) = _
  simp only [Q, g, Bridge.map_comp_eq, Function.comp_def, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.deterministicChartValue_relabel,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.deterministicChartValue_relabel_swap] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
