import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Gluing
import Mathlib.Analysis.Convex.PathConnected

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cell (S : Set E) (p : E) : Set E :=
  {x | ∀ q ∈ S, dist x p ≤ dist x q}

omit [InnerProductSpace ℝ E] in
theorem cell_closed (S : Set E) (p : E) : IsClosed (cell S p) := by
  have eq : cell S p = ⋂ q ∈ S, {x | dist x p ≤ dist x q} := by
    ext x
    simp [cell]
  rw [eq]
  exact isClosed_biInter fun q _ => isClosed_le (by fun_prop) (by fun_prop)

theorem cell_halfspaces (S : Set E) (p : E) :
    cell S p = ⋂ q ∈ S, {x | 0 ≤ powerGap p q x} := by
  ext x
  simp only [cell, Set.mem_setOf_eq, Set.mem_iInter, powerGap, sub_nonneg, dist_eq_norm]
  exact forall_congr' fun q => forall_congr' fun _ => by
    constructor <;> intro h <;> nlinarith [norm_nonneg (x-q), norm_nonneg (x-p)]

theorem cell_convex (S : Set E) (p : E) : Convex ℝ (cell S p) := by
  rw [cell_halfspaces]
  apply convex_iInter
  intro q
  apply convex_iInter
  intro _ x hx y hy a b ha hb hab
  change 0 ≤ powerGap p q _
  rw [power_affine p q x y a b hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- It suffices to assume a covering by closed balls and finiteness in
bounded balls. Use a nearest site outside the 2R neighbor list to test
an intermediate point on the segment toward any putative escaping x. -/
theorem cell_neighbors [ProperSpace E] (S : Set E) (p : E) (R : ℝ)
    (loc : ∀ r : ℝ, (S ∩ closedBall p r).Finite)
    (cover : ∀ x, ∃ q ∈ S, dist x q ≤ R) :
    (S ∩ closedBall p (2*R)).Finite ∧
    cell S p = cell (S ∩ closedBall p (2*R)) p ∧
    cell S p ⊆ closedBall p R ∧ IsCompact (cell S p) ∧ Convex ℝ (cell S p) := by
  let T := S ∩ closedBall p (2*R)
  have small : cell T p ⊆ closedBall p R := by
    intro x hx
    by_contra hn
    have hr : R < dist x p := lt_of_not_ge hn
    let A := (S ∩ closedBall p (dist x p + R)) \ closedBall p (2*R)
    have find (y : E) (hy : y ∈ cell T p) (h₁ : R < dist y p) (h₂ : dist y p ≤ dist x p) :
        ∃ q ∈ A, dist q p ≤ dist y p + R := by
      obtain ⟨q,hq,hqr⟩ := cover y
      have h : dist q p ≤ dist y p + R := by
        linarith [dist_triangle q y p, dist_comm y q]
      exact ⟨q, ⟨⟨hq, mem_closedBall.mpr (by linarith)⟩,
        fun hq' => h₁.not_ge ((hy q ⟨hq,hq'⟩).trans hqr)⟩, h⟩
    obtain ⟨q,hq,_⟩ := find x hx hr le_rfl
    have fin : A.Finite := (loc _).subset Set.diff_subset
    obtain ⟨u,hu,hmin⟩ := Set.exists_min_image A (fun z => dist z p) fin ⟨q,hq⟩
    have hu₁ : 2*R < dist u p := lt_of_not_ge hu.2
    have hu₂ : dist u p ≤ dist x p + R := mem_closedBall.mp hu.1.2
    have hp : p ∈ cell T p := fun z _ => by rw [dist_self]; exact dist_nonneg
    have hv := (cell_convex T p).isPreconnected.intermediate_value hp hx
      (f := fun z => dist z p) (by fun_prop)
    have ha : dist u p / 2 ∈ Set.Icc (dist p p) (dist x p) :=
      ⟨by rw [dist_self]; positivity, by linarith⟩
    obtain ⟨y,hy,he⟩ := hv ha
    obtain ⟨z,hz,hz'⟩ := find y hy (by linarith) (by linarith)
    linarith [hmin z hz]
  have eq : cell S p = cell T p := by
    apply Set.Subset.antisymm
    · exact fun x hx q hq => hx q hq.1
    · intro x hx q hq
      by_cases h : q ∈ closedBall p (2*R)
      · exact hx q ⟨hq,h⟩
      · have far : 2*R < dist q p := lt_of_not_ge h
        linarith [mem_closedBall.mp (small hx), dist_triangle q x p, dist_comm q x]
  have sub := eq.subset.trans small
  exact ⟨loc _,eq,sub,(isCompact_closedBall p R).of_isClosed_subset
    (cell_closed S p) sub,cell_convex S p⟩

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
