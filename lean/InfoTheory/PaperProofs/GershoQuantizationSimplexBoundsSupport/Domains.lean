import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.General
import Mathlib.Geometry.Euclidean.PerpBisector

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open MeasureTheory Metric Module Set
open scoped Pointwise

variable {d : ℕ}

theorem cells_disjoint {S : Set (Source d)} {p q : Source d}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    AEDisjoint volume (cell S p) (cell S q) := by
  apply measure_mono_null _ (Measure.addHaar_affineSubspace volume
    (AffineSubspace.perpBisector p q) (mt AffineSubspace.perpBisector_eq_top.mp hne))
  intro x hx
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr
    ((hx.1 q hq).antisymm (hx.2 p hp))

theorem nearest_cell (b : PeriodBasis d) {X : Set (Source d)} (hx : X.Finite)
    (hn : X.Nonempty) (x : Source d) :
    ∃ p ∈ sites b X, x ∈ cell (sites b X) p := by
  obtain ⟨a,ha⟩ := hn
  have h : a ∈ sites b X := ⟨a,ha,by simp⟩
  obtain ⟨y,hy,hmin⟩ := Set.exists_min_image _ (dist x) (finite_sites b hx x (dist a x))
    ⟨a,h,mem_closedBall.mpr le_rfl⟩
  refine ⟨y,hy.1,?_⟩
  intro z hz
  by_cases h₁ : dist z x ≤ dist a x
  · exact hmin z ⟨hz,mem_closedBall.mpr h₁⟩
  · rw [dist_comm x y, dist_comm x z]
    exact (mem_closedBall.mp hy.2).trans (le_of_not_ge h₁)

theorem cell_shift {b : PeriodBasis d} {X : Set (Source d)} {x p z : Source d}
    (hz : z ∈ periodGroup b) (h : x ∈ cell (sites b X) p) :
    z+x ∈ cell (sites b X) (z+p) := by
  intro q hq
  rw [← site_period X z hz] at hq
  obtain ⟨y,hy,rfl⟩ := hq
  simpa only [dist_add_left] using h y hy

noncomputable def patch (b : PeriodBasis d) (X : Set (Source d)) :=
  ⋃ p : X, cell (sites b X) p.val

theorem patch_fundamental (b : PeriodBasis d) {X : Set (Source d)} (hx : X.Finite)
    (hn : X.Nonempty) (hs : Separated b X) :
    IsAddFundamentalDomain (periodGroup b) (patch b X) volume := by
  let := hx.fintype
  refine IsAddFundamentalDomain.mk'' (MeasurableSet.nullMeasurableSet
    (MeasurableSet.iUnion fun i : X => (cell_closed _ _).measurableSet)) ?_ ?_ ?_
  · apply Filter.Eventually.of_forall
    intro x
    obtain ⟨p,⟨a,ha,hp⟩,h⟩ := nearest_cell b hx hn x
    have h₁ : a-p ∈ periodGroup b := by simpa using (periodGroup b).neg_mem hp
    refine ⟨⟨a-p,h₁⟩, Set.mem_iUnion.mpr ⟨⟨a,ha⟩,?_⟩⟩
    change (a-p)+x ∈ cell (sites b X) a
    simpa using cell_shift h₁ h
  · intro g hg
    let S := sites b X
    have he (p q : X) : volume (cell S (g.val+p.val) ∩ cell S q.val) = 0 := by
      have hne : g.val+p.val ≠ q.val := by
        intro e
        have eq := hs _ q.property _ p.property (by rw [← e,add_sub_cancel_right]; exact g.property)
        rw [eq] at e
        exact hg (Subtype.ext (by simpa using e))
      have hp : g.val+p.val ∈ S := ⟨p.val,p.property,by rw [add_sub_cancel_right]; exact g.property⟩
      have hq : q.val ∈ S := ⟨q.val,q.property,by simp⟩
      exact cells_disjoint hp hq hne
    apply measure_mono_null _ (measure_iUnion_null fun p => measure_iUnion_null (he p))
    rintro y ⟨⟨x,hx,rfl⟩,hy⟩
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨q,cell_shift g.property hp,hq⟩⟩
  · intro g
    exact (measurePreserving_add_left volume g.val).quasiMeasurePreserving

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
