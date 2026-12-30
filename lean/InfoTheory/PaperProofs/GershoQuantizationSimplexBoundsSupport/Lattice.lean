import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Voronoi
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Cube
import Mathlib.Algebra.Module.ZLattice.Basic

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Metric Module
variable {d : ℕ}

abbrev PeriodBasis (d : ℕ) := Basis (Fin d) ℝ (Source d)
noncomputable abbrev periodGroup (b : PeriodBasis d) := Submodule.span ℤ (Set.range b)

def sites (b : PeriodBasis d) (X : Set (Source d)) : Set (Source d) :=
  {x | ∃ a ∈ X, x-a ∈ periodGroup b}

noncomputable def coverRadius (S : Set (Source d)) := ⨆ x, infDist x S

theorem finite_sites (b : PeriodBasis d) {X : Set (Source d)} (hx : X.Finite)
    (p : Source d) (r : ℝ) : (sites b X ∩ closedBall p r).Finite := by
  let F (a : Source d) := closedBall (p-a) r ∩ (periodGroup b : Set (Source d))
  have hf (a : Source d) : (F a).Finite :=
    ZSpan.setFinite_inter b isBounded_closedBall
  apply (hx.biUnion (fun a _ => (hf a).image (fun z => z+a))).subset
  rintro y ⟨⟨a,ha,hy⟩,h⟩
  refine Set.mem_biUnion ha ⟨y-a,⟨?_,hy⟩,sub_add_cancel _ _⟩
  rw [mem_closedBall, dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
  exact h

theorem bounded_dist (b : PeriodBasis d) {X : Set (Source d)} (hne : X.Nonempty)
    (x : Source d) : infDist x (sites b X) ≤ ∑ i, ‖b i‖ := by
  obtain ⟨a,ha⟩ := hne
  let z := ZSpan.floor b (x-a)
  have h : a + (z : Source d) ∈ sites b X :=
    ⟨a,ha,by rw [add_sub_cancel_left]; exact z.property⟩
  apply (infDist_le_dist_of_mem h).trans
  rw [dist_eq_norm, ← sub_sub]
  exact ZSpan.norm_fract_le b (x-a)

theorem periodic_cover (b : PeriodBasis d) {X : Set (Source d)}
    (hx : X.Finite) (hne : X.Nonempty) (x : Source d) :
    ∃ y ∈ sites b X, dist x y ≤ coverRadius (sites b X) := by
  have hb : infDist x (sites b X) ≤ coverRadius (sites b X) :=
    le_ciSup (show BddAbove (Set.range (fun z => infDist z (sites b X))) from
      ⟨_, by rintro _ ⟨z,rfl⟩; exact bounded_dist b hne z⟩) x
  obtain ⟨a,ha⟩ := hne
  have h : a ∈ sites b X := ⟨a,ha,by simp⟩
  obtain ⟨y,hy,hmin⟩ := Set.exists_min_image _ (dist x) (finite_sites b hx x (dist a x))
    ⟨a,h,mem_closedBall.mpr le_rfl⟩
  refine ⟨y,hy.1,le_trans ?_ hb⟩
  rw [le_infDist ⟨a,h⟩]
  intro z hz
  by_cases h₁ : dist z x ≤ dist a x
  · exact hmin z ⟨hz,mem_closedBall.mpr h₁⟩
  · rw [dist_comm x y, dist_comm x z]
    exact (mem_closedBall.mp hy.2).trans (le_of_not_ge h₁)

theorem periodic_voronoi (b : PeriodBasis d) {X : Set (Source d)}
    (hx : X.Finite) (hne : X.Nonempty) (p : Source d) :
    let S := sites b X
    let R := coverRadius S
    let T := S ∩ closedBall p (2*R)
    T.Finite ∧ cell S p = ⋂ q ∈ T, {x | 0 ≤ powerGap p q x} ∧
    cell S p ⊆ closedBall p R ∧ IsCompact (cell S p) ∧ Convex ℝ (cell S p) := by
  obtain ⟨fin,eq,rest⟩ := cell_neighbors _ p _ (finite_sites b hx p) (periodic_cover b hx hne)
  exact ⟨fin,eq.trans (cell_halfspaces _ _),rest⟩

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
