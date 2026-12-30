import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open MeasureTheory Metric Real

abbrev Source (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d N : ℕ}

noncomputable def cube (d : ℕ) : Set (Source d) :=
  WithLp.toLp 2 '' Set.Icc (0 : Fin d → ℝ) (fun _ => 1)

theorem cube_compact (d : ℕ) : IsCompact (cube d) :=
  isCompact_Icc.image (PiLp.continuous_toLp _ _)

noncomputable def distortion (S : Set (Source d)) :=
  ∫ x in cube d, (infDist x S)^2

/-- Unrestricted codewords including repetitions and exterior sites. -/
noncomputable def minimumMSE (d N : ℕ) :=
  ⨅ C : Fin N → Source d, distortion (Set.range C)

def periodicLift (C : Fin N → Source d) : Set (Source d) :=
  {p | ∃ (i : Fin N) (z : Fin d → ℤ), p = C i + WithLp.toLp 2 (fun k => (z k : ℝ))}

theorem code_subset (C : Fin N → Source d) : Set.range C ⊆ periodicLift C := by
  rintro _ ⟨i,rfl⟩
  refine ⟨i,0,?_⟩
  ext k
  simp

theorem periodize (C : Fin N → Source d) (hN : 0 < N) :
    distortion (periodicLift C) ≤ distortion (Set.range C) := by
  have hi (S : Set (Source d)) :
      IntegrableOn (fun x => (infDist x S)^2) (cube d) volume :=
    ((continuous_infDist_pt S).pow 2).continuousOn.integrableOn_compact (cube_compact d)
  apply setIntegral_mono_on (hi _) (hi _) (cube_compact d).measurableSet
  intro x _
  have h : (Set.range C).Nonempty := ⟨_, ⟨⟨0,hN⟩,rfl⟩⟩
  exact pow_le_pow_left₀ infDist_nonneg (infDist_le_infDist_of_subset (code_subset C) h) _

theorem dist_scale (S : Set (Source d)) (hS : S.Nonempty) (t : ℝ) (ht : 0 < t)
    (x : Source d) :
    infDist (t • x) ((fun y => t • y) '' S) = t * infDist x S := by
  have eq (y : Source d) : dist (t • x) (t • y) = t * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  apply le_antisymm
  · rw [← div_le_iff₀' ht, le_infDist hS]
    intro y hy
    rw [div_le_iff₀' ht, ← eq]
    exact infDist_le_dist_of_mem (Set.mem_image_of_mem _ hy)
  · rw [le_infDist (hS.image _)]
    rintro _ ⟨y,hy,rfl⟩
    rw [eq]
    exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hy) ht.le

/-- Unit-cube coordinates parameterize the period cube of side t. -/
noncomputable def periodicMean (C : Fin N → Source d) (t : ℝ) :=
  ∫ x in cube d, infDist (t • x) ((fun y => t • y) '' periodicLift C)^2

theorem periodicMean_scale (C : Fin N → Source d) (hN : 0 < N) (t : ℝ) (ht : 0 < t) :
    periodicMean C t = t^2 * distortion (periodicLift C) := by
  have h : (periodicLift C).Nonempty := ⟨_,code_subset C ⟨⟨0,hN⟩,rfl⟩⟩
  unfold periodicMean distortion
  simp_rw [dist_scale _ h _ ht, mul_pow]
  rw [integral_const_mul]

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
