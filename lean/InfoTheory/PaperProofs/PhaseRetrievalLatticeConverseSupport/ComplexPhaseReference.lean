module

public import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GaussianProjections
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

open MeasureTheory

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Shifting uniformly distributed phases by angles chosen from the reference radii
    preserves the joint law of the radii and independent phases. -/
theorem map_prod_torus_shift {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {d : ℕ} {T : ℝ} [Fact (0 < T)]
    (shift : X → Fin d → AddCircle T) (hshift : Measurable shift) :
    let ν : Measure (Fin d → AddCircle T) := Measure.pi fun _ => AddCircle.haarAddCircle
    (μ.prod ν).map (fun q => (q.1, fun j => shift q.1 j + q.2 j)) = μ.prod ν := by
  intro ν
  let g (q : X × (Fin d → AddCircle T)) j := shift q.1 j + q.2 j
  have hg : Measurable g := Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp (hshift.comp measurable_fst)).add
      ((measurable_pi_apply j).comp measurable_snd)
  have hν (x : X) : ν.map (fun t => g (x, t)) = ν := by
    change (Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)).map
      (fun t j => shift x j + t j) = _
    rw [Measure.pi_map_pi (fun j => (measurable_const_add (shift x j)).aemeasurable)]
    simp_rw [map_add_left_eq_self AddCircle.haarAddCircle]
    rfl
  simpa only [g, id_eq, Measure.map_id] using
    map_prod_of_ae_fiber_law μ ν ν measurable_id hg (Filter.Eventually.of_forall hν)

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
