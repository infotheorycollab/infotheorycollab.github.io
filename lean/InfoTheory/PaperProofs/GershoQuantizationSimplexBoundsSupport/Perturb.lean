import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Position

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Metric MeasureTheory Module Set
variable {b : PeriodBasis 3}

/-- It suffices to prove a lower bound at fixed density on locally
nondegenerate perturbations of one set of orbit representatives. -/
theorem transfer_generic (hb : LongPeriod b) {X : Set (Source 3)} (hx : X.Finite)
    (hn : X.Nonempty) (a : ℝ)
    (lower : ∀ Y : Set (Source 3), Y.Finite → Y.Nonempty → Separated b Y →
      density b Y = density b X → LocalPosition (sites b Y) → a ≤ spatialMean b (sites b Y)) :
    a ≤ spatialMean b (sites b X) := by
  let := hx.fintype
  let := hn.to_subtype
  let D := {Y : X → Source 3 | a ≤ spatialMean b (sites b (range Y))}
  have hd : IsClosed D := isClosed_le continuous_const (moving_mean b)
  have sub : inPosition b X ⊆ D := by
    intro Y hY
    obtain ⟨hi,hs⟩ := position_sep hY
    refine lower _ (finite_range Y) (range_nonempty Y) hs ?_ (position_lift hb hY)
    unfold density
    rw [ncard_range_of_injective hi]
    rfl
  have r : (Subtype.val : X → Source 3) ∈ D :=
    hd.closure_subset (closure_mono sub ((position_dense b) Subtype.val))
  change a ≤ spatialMean b (sites b (range (Subtype.val : X → Source 3))) at r
  rwa [Subtype.range_coe] at r

theorem periodic_of_position {τ : ℝ}
    (lower : ∀ b : PeriodBasis 3, LongPeriod b → ∀ X : Set (Source 3),
      X.Finite → X.Nonempty → Separated b X → LocalPosition (sites b X) →
      0 ≤ spatialMean b (sites b X) - 1 + density b X * 3 * V 3 * (2/15) * τ) :
    PeriodicExcess 3 τ := by
  intro b X hx hn hs
  obtain ⟨k,hk,_,hsub,_,hl⟩ := enlarged_separation b 3
  let c := enlarged b k hk
  obtain ⟨r⟩ := reps_exist b c hsub
  let Y := expand r X
  have hy : Y.Finite := (hx.prod r.fin).image _
  have hne : Y.Nonempty := (hn.prod r.ne).image _
  have h : 1-density c Y*3*V 3*(2/15)*τ ≤ spatialMean c (sites c Y) := by
    apply transfer_generic hl hy hne
    intro Z hf hp sep e pos
    have hZ := lower c hl Z hf hp sep pos
    rw [e] at hZ
    linarith
  unfold Y at h
  rw [expand_sites r,expand_density r hs,mean_index r] at h
  norm_num
  linarith

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
