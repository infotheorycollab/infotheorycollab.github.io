import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GammaBetaRatio
import Mathlib.Analysis.InnerProductSpace.ProdL2

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal components of a real standard Gaussian are independent standard Gaussian vectors. -/
theorem stdGaussian_map_projection_pair (V : Submodule ℝ E) :
    (stdGaussian E).map (fun x => (V.orthogonalProjectionOnto x, Vᗮ.orthogonalProjectionOnto x)) =
      (stdGaussian V).prod (stdGaussian Vᗮ) := by
  let f := fun x => (V.orthogonalProjectionOnto x, Vᗮ.orthogonalProjectionOnto x)
  have hf : Measurable f := by fun_prop
  let ξ := (stdGaussian E).map f
  have : IsProbabilityMeasure ξ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  change ξ = _
  apply charFun_eq_prod_iff.mp
  intro t
  have h : ξ.map (WithLp.toLp 2) = stdGaussian (WithLp 2 (V × Vᗮ)) := by
    dsimp only [ξ]
    rw [Measure.map_map (by fun_prop) hf,
      show WithLp.toLp 2 ∘ f = (fun x => V.orthogonalDecomposition x) by
        funext x; simp [f, Function.comp_def]]
    exact stdGaussian_map V.orthogonalDecomposition
  have ht :
      ((‖t‖ : ℝ) : ℂ) ^ 2 = ((‖t.ofLp.1‖ : ℝ) : ℂ) ^ 2 + ((‖t.ofLp.2‖ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast WithLp.prod_norm_sq_eq_of_L2 t
  rw [h, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ht, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Gaussian fraction of energy in a fixed real subspace is exactly Beta distributed. -/
theorem stdGaussian_map_projection_ratio (V : Submodule ℝ E)
    (hV : 1 ≤ Module.finrank ℝ V) (hperp : 1 ≤ Module.finrank ℝ Vᗮ) :
    (stdGaussian E).map (fun x =>
      ‖V.orthogonalProjectionOnto x‖ ^ 2 / ‖x‖ ^ 2) =
      betaMeasure ((Module.finrank ℝ V : ℝ) / 2) ((Module.finrank ℝ Vᗮ : ℝ) / 2) := by
  let f := fun x => (V.orthogonalProjectionOnto x, Vᗮ.orthogonalProjectionOnto x)
  let g := fun q : V × Vᗮ => (‖q.1‖ ^ 2, ‖q.2‖ ^ 2)
  let r := fun q : ℝ × ℝ => q.1 / (q.1 + q.2)
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hr : Measurable r := by fun_prop
  have h : (fun x : E => ‖V.orthogonalProjectionOnto x‖ ^ 2 / ‖x‖ ^ 2) = r ∘ g ∘ f := by
    funext x
    simp only [Function.comp_def, r, g, f]
    rw [V.norm_sq_eq_add_norm_sq_projection x]
  rw [h, ← Measure.map_map hr (hg.comp hf), ← Measure.map_map hg hf,
    show (stdGaussian E).map f = _ from stdGaussian_map_projection_pair V]
  change (((stdGaussian V).prod (stdGaussian Vᗮ)).map
    (Prod.map (fun x : V => ‖x‖ ^ 2) (fun x : Vᗮ => ‖x‖ ^ 2))).map r = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    stdGaussian_map_norm_sq hV, stdGaussian_map_norm_sq hperp]
  exact gammaMeasure_ratio (by positivity) (by positivity) (by norm_num)

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
