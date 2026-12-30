import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusShapeSoundness
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingLeafSquarePolicy
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingCyclicRuns

/-! The elementary-square events give disjoint isolated squares. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

private def squareOffset (i : Fin 4) : ℤ × ℤ := ![(0,0),(1,0),(1,1),(0,1)] i

private theorem squareLocalFacts : Function.Injective squareOffset ∧
    (∀ i, (squareOffset i).1 ∈ Set.Icc (-1) 1 ∧ (squareOffset i).2 ∈ Set.Icc (-1) 1) ∧
    (∀ i, squareOffset i ∈ fadingC4Vertices) ∧
    (∀ i j, (cycleGraph 4).Adj i j ↔ ∃ d, fadingRelativeNeighbor (squareOffset i) d = squareOffset j ∧
      fadingRelativeIncident (squareOffset i) d ∈ fadingC4Bonds) ∧
    (∀ i d, fadingRelativeIncident (squareOffset i) d ∈ fadingC4Bonds →
      ∃ j, fadingRelativeNeighbor (squareOffset i) d = squareOffset j) := by decide

variable {m : ℕ} [NeZero m]

def fadingTorusSquareOccurs (v : FadingTorusVertex m) (ω : FadingTorusBond m → Bool) : Prop :=
  fadingShapeOccurs v fadingC4Bonds (fadingShapeExcludedBonds fadingC4Vertices fadingC4Bonds) ω

private def torusSquarePosition (hm : 5 ≤ m) (v : FadingTorusVertex m) : Fin 4 ↪ FadingTorusVertex m :=
  ⟨fun i => fadingTorusVertexAt v (squareOffset i), by
    intro i j h
    have hx := add_left_cancel (congrArg Prod.fst h)
    have hy := add_left_cancel (congrArg Prod.snd h)
    have hb₁ := squareLocalFacts.2.1 i
    have hb₂ := squareLocalFacts.2.1 j
    exact squareLocalFacts.1 (Prod.ext (fadingTorus_boundedCast_injective hb₁.1 hb₂.1 (by omega) hx)
      (fadingTorus_boundedCast_injective hb₁.2 hb₂.2 (by omega) hy))⟩

private theorem torusSquarePosition_zero (hm : 5 ≤ m) (v : FadingTorusVertex m) : torusSquarePosition hm v 0 = v := by
  simp [torusSquarePosition, fadingTorusVertexAt, squareOffset]

private def torusIsolatedSquare (hm : 5 ≤ m) (v : FadingTorusVertex m) (ω : FadingTorusBond m → Bool)
    (h : fadingTorusSquareOccurs v ω) : FadingIsolatedSquare (fadingTorusGraph (by omega : 2 ≤ m) ω) := by
  obtain ⟨_, hb, hvert, ha, hc⟩ := squareLocalFacts
  obtain ⟨ha', hc'⟩ := fadingTorusShape_sound_box (by omega : 2 ≤ m) (r := 1) (by omega)
    v squareOffset fadingC4Vertices fadingC4Bonds (cycleGraph 4) ω hb hvert ha hc h
  exact ⟨torusSquarePosition hm v, ha', hc'⟩

private theorem torusSquare_projection (hm : 5 ≤ m) (v : FadingTorusVertex m) :
    Set.range (fun i => (torusSquarePosition hm v i).1) = fadingCyclicRun 2 v.1 ∧
    Set.range (fun i => (torusSquarePosition hm v i).2) = fadingCyclicRun 2 v.2 := by
  constructor <;> ext z <;> constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
    · exact ⟨1, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
    · exact ⟨1, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
    · exact ⟨0, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
    · exact ⟨1, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
    · exact ⟨0, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
    · exact ⟨1, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
    · exact ⟨1, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩
    · exact ⟨3, by simp [torusSquarePosition, squareOffset, fadingTorusVertexAt]⟩

private theorem torusSquare_range_eq_component (hm : 5 ≤ m) (ω : FadingTorusBond m → Bool)
    (v : FadingTorusVertex m) (h : fadingTorusSquareOccurs v ω) :
    ((fadingTorusGraph (by omega : 2 ≤ m) ω).connectedComponentMk v).supp =
      Set.range (torusSquarePosition hm v) := by
  let S := torusIsolatedSquare hm v ω h
  have hc := (fadingClosedShape_component (H := cycleGraph 4) S.vertex 0 preconnected_cycleGraph S.adjacent S.closed).1
  change ((fadingTorusGraph (by omega : 2 ≤ m) ω).connectedComponentMk (torusSquarePosition hm v 0)).supp =
    Set.range (torusSquarePosition hm v) at hc
  simpa only [torusSquarePosition_zero] using hc

private theorem torusSquare_same_anchor (hm : 5 ≤ m) (ω : FadingTorusBond m → Bool)
    (v w : FadingTorusVertex m) (hv : fadingTorusSquareOccurs v ω) (hw : fadingTorusSquareOccurs w ω)
    (i j : Fin 4) (he : torusSquarePosition hm v i = torusSquarePosition hm w j) : v = w := by
  let G := fadingTorusGraph (by omega : 2 ≤ m) ω
  have hv' := torusSquare_range_eq_component hm ω v hv
  have hw' := torusSquare_range_eq_component hm ω w hw
  have hi : torusSquarePosition hm v i ∈ (G.connectedComponentMk v).supp := by rw [hv']; exact Set.mem_range_self i
  have hj : torusSquarePosition hm w j ∈ (G.connectedComponentMk w).supp := by rw [hw']; exact Set.mem_range_self j
  change G.connectedComponentMk (torusSquarePosition hm v i) = G.connectedComponentMk v at hi
  change G.connectedComponentMk (torusSquarePosition hm w j) = G.connectedComponentMk w at hj
  have hc := hi.symm.trans ((congrArg G.connectedComponentMk he).trans hj)
  have hs : Set.range (torusSquarePosition hm v) = Set.range (torusSquarePosition hm w) := by rw [← hv', ← hw', hc]
  have hx := congrArg (Set.image Prod.fst) hs
  have hy := congrArg (Set.image Prod.snd) hs
  rw [← Set.range_comp', ← Set.range_comp', (torusSquare_projection hm v).1, (torusSquare_projection hm w).1] at hx
  rw [← Set.range_comp', ← Set.range_comp', (torusSquare_projection hm v).2, (torusSquare_projection hm w).2] at hy
  exact Prod.ext (fadingCyclicRun_start_eq (by decide) (by omega) hx) (fadingCyclicRun_start_eq (by decide) (by omega) hy)

open Classical in
/-- Each realized square schedules two links alongside the leaf policy. -/
theorem fadingTorusLeafSquare_pointwise [LinearOrder (FadingTorusVertex m)] (hm : 5 ≤ m) (ω : FadingTorusBond m → Bool) :
    let G := fadingTorusGraph (by omega : 2 ≤ m) ω
    (Finset.univ.filter (fadingLeafReceiver G)).card +
      2*(Finset.univ.filter (fun v => fadingTorusSquareOccurs v ω)).card ≤ collisionMatchingNumber G := by
  let live := Finset.univ.filter (fun v => fadingTorusSquareOccurs v ω)
  have h := fadingLeafSquare_card_le_matching _ live
    (fun v => torusIsolatedSquare hm v.1 ω (Finset.mem_filter.mp v.2).2)
    (fun v w h i j he => h (Subtype.ext (torusSquare_same_anchor hm ω v.1 w.1
      (Finset.mem_filter.mp v.2).2 (Finset.mem_filter.mp w.2).2 i j he)))
  have heq : (LinearOrder.toDecidableEq : DecidableEq (FadingTorusVertex m)) =
      instDecidableEqProd := Subsingleton.elim _ _
  rw [heq] at h
  dsimp only
  simpa only [live] using h

open Lean Elab Command in
run_cmd do
  let n := ``fadingTorusLeafSquare_pointwise
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
