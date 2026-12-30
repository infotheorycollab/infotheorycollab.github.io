import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Partition

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open MeasureTheory Metric Module Set
variable {d : ℕ}

noncomputable def core (S : Set (Source d)) (p : Source d) (R : ℝ) :=
  cell S p ∩ closedBall p R

noncomputable def insideDefect (S : Set (Source d)) (p : Source d) (R a : ℝ) :=
  (∫ x in core S p R, (dist x p)^2-1) + a

noncomputable def outsideDefect (S : Set (Source d)) (p : Source d) (R : ℝ) :=
  ∫ x in cell S p \ core S p R, (dist x p)^2-1

theorem core_closed (S : Set (Source d)) (p : Source d) (R : ℝ) :
    IsClosed (core S p R) := (cell_closed _ _).inter isClosed_closedBall

theorem outside_nonneg (S : Set (Source d)) (p : Source d) {R : ℝ} (hr : 1 ≤ R) :
    0 ≤ outsideDefect S p R := by
  refine setIntegral_nonneg ((cell_closed _ _).measurableSet.diff
    (core_closed _ _ _).measurableSet) ?_
  intro x hx
  have h : R < dist x p := lt_of_not_ge (fun h => hx.2 ⟨hx.1,mem_closedBall.mpr h⟩)
  nlinarith

theorem cell_split (S : Set (Source d)) (p : Source d) (R a : ℝ)
    (hc : IsCompact (cell S p)) :
    cellDefect S p a = insideDefect S p R a + outsideDefect S p R := by
  have h : IntegrableOn (fun x => (dist x p)^2-1) (cell S p) volume :=
    ContinuousOn.integrableOn_compact hc (by fun_prop)
  unfold cellDefect insideDefect outsideDefect
  rw [setIntegral_sdiff (core_closed S p R).measurableSet h inter_subset_left]
  ring

theorem clipped_partition (b : PeriodBasis d) {X : Set (Source d)}
    [Fintype X] (hn : X.Nonempty) (hs : Separated b X) (R a : ℝ) :
    detVol b * (spatialMean b (sites b X) - 1 + density b X * a) =
      (∑ p : X, insideDefect (sites b X) p.val R a) +
      ∑ p : X, outsideDefect (sites b X) p.val R := by
  rw [cell_partition b hn hs,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact cell_split _ _ _ _ (periodic_voronoi b (Set.toFinite X) hn p.val).2.2.2.1

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
