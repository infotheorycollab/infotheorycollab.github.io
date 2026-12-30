import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Measurable Gaussian block kernels with an affine conditional mean. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

variable {n : ℕ}
local notation "Block" => Fin n → ℝ

def gaussianAffineRows (d : ℝ) (v : ℝ≥0) : Kernel Block Block :=
  ((Kernel.id : Kernel Block Block) ×ₖ
      Kernel.const Block (Measure.pi fun _ : Fin n => gaussianReal 0 v)).map
    (fun p => d • p.1 + p.2)

instance (d : ℝ) (v : ℝ≥0) : IsMarkovKernel (gaussianAffineRows (n := n) d v) := by
  unfold gaussianAffineRows
  apply Kernel.IsMarkovKernel.map
  fun_prop

private theorem gaussianAffineRows_map (d : ℝ) (v : ℝ≥0) (x : Block) :
    gaussianAffineRows d v x =
      (Measure.pi fun _ : Fin n => gaussianReal 0 v).map (fun z => d • x + z) := by
  unfold gaussianAffineRows
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

/-- Conditional on a word, all coordinates have the printed Gaussian
means and a common conditional variance. -/
theorem gaussianAffineRows_apply (d : ℝ) (v : ℝ≥0) (x : Block) :
    gaussianAffineRows d v x = Measure.pi (fun i => gaussianReal (d * x i) v) := by
  rw [gaussianAffineRows_map]
  change (Measure.pi fun _ : Fin n => gaussianReal 0 v).map
    (fun z i => d*x i + z i) = _
  have h (i : Fin n) : Measurable (fun z : ℝ => d*x i + z) :=
    measurable_const.add measurable_id
  rw [Measure.pi_map_pi (f := fun i (z : ℝ) => d*x i + z) (fun i => (h i).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_add, zero_add]

/-- A Gaussian conditional draw has the same joint law as adding an
independent centered Gaussian innovation after the linear shift. -/
theorem gaussianAffineRows_joint (μ : Measure Block) [IsProbabilityMeasure μ]
    (d : ℝ) (v : ℝ≥0) :
    μ ⊗ₘ gaussianAffineRows d v =
      (μ.prod (Measure.pi fun _ : Fin n => gaussianReal 0 v)).map
        (fun p => (p.1, d • p.1 + p.2)) := by
  ext s hs
  have hm : Measurable (fun p : Block × Block => (p.1, d • p.1 + p.2)) := by fun_prop
  rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  apply lintegral_congr
  intro x
  rw [gaussianAffineRows_map, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

end

open Lean in
run_cmd do
  for result in #[``gaussianAffineRows_apply, ``gaussianAffineRows_joint] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
