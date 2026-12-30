import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.General
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Baire.CompleteMetrizable

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Set Filter Metric
open scoped ContDiff Topology

theorem dense_nonzero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ω f) (hw : ∃ z, f z ≠ 0) :
    Dense {x | f x ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  by_contra! e
  have he : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    by_contra h
    exact (show (U ∩ {z | f z ≠ 0}).Nonempty from ⟨y,hy,h⟩).ne_empty e
  have eq := AnalyticOnNhd.eq_of_eventuallyEq hf.analyticOnNhd
    analyticOnNhd_const he
  obtain ⟨y,hy⟩ := hw
  exact hy (congrFun eq y)

/-- A finite-tuple analytic exclusion with a witness showing properness. -/
structure Exclusion where
  arity : ℕ
  test : (Fin arity → Source 3) → ℝ
  analytic : ContDiff ℝ ω test
  witness : ∃ p, test p ≠ 0

variable {ι : Type*} [Fintype ι]

def genericSet (b : PeriodBasis 3) (e : Exclusion) (ι : Type*) :=
  ⋂ i : Fin e.arity ↪ ι, ⋂ g : Fin e.arity → periodGroup b,
    {x : ι → Source 3 | e.test (fun k => x (i k)+(g k).val) ≠ 0}

theorem generic_dense (b : PeriodBasis 3) (e : Exclusion) :
    IsGδ (genericSet b e ι) ∧ Dense (genericSet b e ι) := by
  classical
  have ho (i : Fin e.arity ↪ ι) (g : Fin e.arity → periodGroup b) :
      IsOpen {x : ι → Source 3 | e.test (fun k => x (i k)+(g k).val) ≠ 0} :=
    isOpen_ne_fun (e.analytic.continuous.comp (by fun_prop)) continuous_const
  have hδ (i : Fin e.arity ↪ ι) := IsGδ.iInter_of_isOpen (ho i)
  refine ⟨IsGδ.iInter hδ,dense_iInter_of_Gδ hδ (fun i => dense_iInter_of_isOpen (ho i) ?_)⟩
  intro g
  apply dense_nonzero (f := fun x : ι → Source 3 => e.test (fun k => x (i k)+(g k).val))
  · exact e.analytic.comp (f := fun x : ι → Source 3 => fun k => x (i k)+(g k).val) (by fun_prop)
  · obtain ⟨p,hp⟩ := e.witness
    refine ⟨Function.extend i (fun k => p k - (g k).val) (fun _ => 0),?_⟩
    simpa [i.injective.extend_apply] using hp

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
