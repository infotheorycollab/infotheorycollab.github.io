import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Main
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.CitedInputs

/-! # Single-letter bounds, perfect graphs and disjoint row hulls -/

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.AvcDeterministicMaximalError

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y] [DecidableEq X]

/-- Single-letter bounds on the capacity through graph entropy. -/
theorem single_letter_bounds [Nonempty S] [Nonempty X] [Nonempty Y] (W : AVC S X Y) :
    (∀ P, min (rowConvexInfo W P) (shannonEntropy P - kornerGraphEntropy (hullGraph W) P) ≤
      avcDetMaxCapacity W) ∧
    ∃ P, avcDetMaxCapacity W ≤
      min (rowConvexInfo W P) (kornerGraphEntropy (hullGraph W)ᶜ P) := by
  obtain ⟨⟨P, hP⟩, hmax⟩ := capacity_isGreatest W
  refine ⟨fun P => le_trans ?_ (hmax ⟨P, rfl⟩), P, ?_⟩
  · exact min_le_min le_rfl (typeCapacity_sandwich _ P).1
  · rw [← hP]; exact min_le_min le_rfl (typeCapacity_sandwich _ P).2

/-- For perfect graphs `A(G, P)` is the graph entropy of the complement. -/
theorem typeCapacity_perfect (split : EntropySplitting X) {G : SimpleGraph X}
    (hG : IsPerfectGraph G) (P : ProbDist X) :
    typeCapacity G P = kornerGraphEntropy Gᶜ P := by
  have h := typeCapacity_sandwich G P
  have h2 := split G hG P
  exact le_antisymm h.2 (by linarith [h.1])

/-- Single-letter capacity when the row-hull graph is perfect. -/
theorem perfect_capacity (split : EntropySplitting X) [Nonempty S] [Nonempty X] [Nonempty Y]
    (W : AVC S X Y) (hG : IsPerfectGraph (hullGraph W)) :
    IsGreatest (Set.range fun P =>
      min (rowConvexInfo W P) (kornerGraphEntropy (hullGraph W)ᶜ P)) (avcDetMaxCapacity W) := by
  have h := capacity_isGreatest W
  have he : ckValue W = fun P =>
      min (rowConvexInfo W P) (kornerGraphEntropy (hullGraph W)ᶜ P) := by
    funext P; unfold ckValue; rw [typeCapacity_perfect split hG]
  rwa [he] at h

/-- Disjoint row hulls: the graph term is `H(P)` and drops out. -/
theorem disjoint_hull_capacity [Nonempty S] [Nonempty X] [Nonempty Y] (W : AVC S X Y)
    (hW : hullGraph W = ⊥) :
    IsGreatest (Set.range (rowConvexInfo W)) (avcDetMaxCapacity W) := by
  have h := capacity_isGreatest W
  have he : ckValue W = rowConvexInfo W := by
    funext P
    unfold ckValue
    refine min_eq_left ?_
    have h1 := (typeCapacity_sandwich (⊥ : SimpleGraph X) P).1
    have h4 := (korner_edgeless P).le
    rw [hW]
    have h5 : rowConvexInfo W P ≤ shannonEntropy P := by
      have hV := row_mem_rowHull W (Classical.arbitrary S)
      refine (rowConvexInfo_le P (V := W (Classical.arbitrary S)) hV).trans ?_
      have := Known.mutualInfo_le_entropy_fst ((W (Classical.arbitrary S)).joint P)
      rwa [dmc_joint_fst] at this
    linarith
  rwa [he] at h

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
