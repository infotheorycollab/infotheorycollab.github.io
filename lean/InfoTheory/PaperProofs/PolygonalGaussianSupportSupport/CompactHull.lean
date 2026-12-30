import Mathlib

/-!
# The convex hull of a compact set in finite dimension is compact
-/

open Set

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isCompact_hull {S : Set E} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  set Q : ℕ → Set E := fun k => (fun p : (Fin k → ℝ) × (Fin k → E) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin k) ×ˢ Set.pi univ fun _ => S) with hQ
  have hQc : ∀ k, IsCompact (Q k) := fun k =>
    ((isCompact_stdSimplex ℝ (Fin k)).prod (isCompact_univ_pi fun _ => hS)).image (by fun_prop)
  have e : convexHull ℝ S = ⋃ k ∈ Finset.range (Module.finrank ℝ E + 2), Q k := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun k _ => ?_)
    · obtain ⟨ι, hι, z, w, hz, ha, hw, h1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hc := ha.card_le_finrank_succ
      have hf : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
        Submodule.finrank_le _
      refine mem_iUnion₂.mpr ⟨Fintype.card ι, Finset.mem_range.mpr (by omega), ?_⟩
      set f := (Fintype.equivFin ι).symm
      refine ⟨(w ∘ f, z ∘ f), ⟨⟨fun i => (hw _).le, ?_⟩, fun i _ => hz (mem_range_self _)⟩, ?_⟩
      · exact (Equiv.sum_comp f w).trans h1
      · exact (Equiv.sum_comp f fun i => w i • z i).trans hx
    · rintro _ ⟨⟨w, z⟩, ⟨⟨h0, h1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => h0 i) h1
        fun i _ => subset_convexHull ℝ S (hz i trivial)
  rw [e]
  exact (Finset.range _).isCompact_biUnion fun k _ => hQc k

end InfoTheory.PaperProofs.PolygonalGaussianSupport
