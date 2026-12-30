import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialScanState

/-! Geometric invariants of the cells reconstructed by the stopped scan. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*}

private def SpatialGeniePiece.footprint (p : SpatialGeniePiece α) : Set α :=
  p.hit ∪ p.rest

private def cellDisjoint (a b : SpatialGenieCell α) : Prop :=
  Disjoint a.region b.region

private theorem SpatialGeniePiece.before_geometry (p : SpatialGeniePiece α) :
    p.before.Pairwise cellDisjoint ∧ ∀ c ∈ p.before, c.region ⊆ p.footprint := by
  cases p with
  | mk hit rest kind =>
    cases kind <;> simp [SpatialGeniePiece.before, SpatialGeniePiece.footprint]

private theorem SpatialGeniePiece.after_geometry (p : SpatialGeniePiece α) (k : ℕ)
    (r : GenieReveal) (cs : List (SpatialGenieCell α))
    (hp : Disjoint p.hit p.rest) (hc : p.after k r = some cs) :
    cs.Pairwise cellDisjoint ∧ ∀ c ∈ cs, c.region ⊆ p.footprint := by
  classical
  unfold SpatialGeniePiece.after at hc
  split at hc
  · injection hc with hh
    subst cs
    cases p with
    | mk hit rest kind =>
      cases kind <;> cases r <;>
        simp [SpatialGeniePiece.restCells, SpatialGeniePiece.footprint, cellDisjoint,
          hp, subset_union_left, subset_union_right]
  · contradiction

private theorem append_piece_geometry {p : SpatialGeniePiece α}
    {ps : List (SpatialGeniePiece α)} {head tail : List (SpatialGenieCell α)}
    (hps : (p :: ps).Pairwise (fun q r => Disjoint q.footprint r.footprint))
    (hh : head.Pairwise cellDisjoint ∧ ∀ c ∈ head, c.region ⊆ p.footprint)
    (ht : tail.Pairwise cellDisjoint ∧ ∀ c ∈ tail, ∃ q ∈ ps, c.region ⊆ q.footprint) :
    (head ++ tail).Pairwise cellDisjoint ∧
      ∀ c ∈ head ++ tail, ∃ q ∈ p :: ps, c.region ⊆ q.footprint := by
  refine ⟨List.pairwise_append.mpr ⟨hh.1, ht.1, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain ⟨q, hq, hsub⟩ := ht.2 b hb
    exact ((List.pairwise_cons.mp hps).1 q hq).mono (hh.2 a ha) hsub
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ⟨p, List.mem_cons_self, hh.2 c hc⟩
    · obtain ⟨q, hq, hsub⟩ := ht.2 c hc
      exact ⟨q, List.mem_cons_of_mem _ hq, hsub⟩

private theorem spatialScan_before_geometry (ps : List (SpatialGeniePiece α))
    (hps : ps.Pairwise (fun p q => Disjoint p.footprint q.footprint)) :
    (ps.flatMap SpatialGeniePiece.before).Pairwise cellDisjoint ∧
      ∀ c ∈ ps.flatMap SpatialGeniePiece.before, ∃ p ∈ ps, c.region ⊆ p.footprint := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact append_piece_geometry hps p.before_geometry (ih (List.pairwise_cons.mp hps).2)

private theorem spatialScan_after_geometry (ps : List (SpatialGeniePiece α))
    (hps : ps.Pairwise (fun p q => Disjoint p.footprint q.footprint))
    (hsplit : ∀ p ∈ ps, Disjoint p.hit p.rest)
    (s : GenieScanOutcome (Set α)) (rs : List GenieReveal)
    (out : List (SpatialGenieCell α)) (ho : spatialGenieScanAfter s ps rs = some out) :
    out.Pairwise cellDisjoint ∧
      ∀ c ∈ out, ∃ p ∈ ps, c.region ⊆ p.footprint := by
  induction ps generalizing s rs out with
  | nil =>
    cases rs <;> simp [spatialGenieScanAfter] at ho
    subst out
    simp
  | cons p ps ih =>
    by_cases hstop : 2 ≤ s.counter
    · cases rs <;> simp [spatialGenieScanAfter, hstop] at ho
      subst out
      exact spatialScan_before_geometry (p :: ps) hps
    · cases rs with
      | nil => simp [spatialGenieScanAfter, hstop] at ho
      | cons r rs =>
        cases hh : p.after s.counter r with
        | none => simp [spatialGenieScanAfter, hstop, hh] at ho
        | some head =>
          cases ht : spatialGenieScanAfter (s.addCount p.hit r.lowerBound) ps rs with
          | none => simp [spatialGenieScanAfter, hstop, hh, ht] at ho
          | some tail =>
            simp [spatialGenieScanAfter, hstop, hh, ht] at ho
            subst out
            exact append_piece_geometry hps (p.after_geometry s.counter r head
              (hsplit p List.mem_cons_self) hh)
              (ih (List.pairwise_cons.mp hps).2
                (fun q hq => hsplit q (List.mem_cons_of_mem _ hq)) _ _ _ ht)

/-- Replay preserves disjointness of the geometric cells. Every resulting
cell is contained in one of the original footprints. -/
theorem spatialGenieScanAfter_disjoint (ps : List (SpatialGeniePiece α))
    (hps : ps.Pairwise (fun p q => Disjoint (p.hit ∪ p.rest) (q.hit ∪ q.rest)))
    (hsplit : ∀ p ∈ ps, Disjoint p.hit p.rest)
    (s : GenieScanOutcome (Set α)) (rs : List GenieReveal)
    (out : List (SpatialGenieCell α)) (ho : spatialGenieScanAfter s ps rs = some out) :
    out.Pairwise (fun a b => Disjoint a.region b.region) ∧
      ∀ c ∈ out, ∃ p ∈ ps, c.region ⊆ p.hit ∪ p.rest :=
  spatialScan_after_geometry ps hps hsplit s rs out ho

open Lean Elab Command in
run_cmd do
  let n := ``spatialGenieScanAfter_disjoint
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
