import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusShapeSoundness
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingCyclicRuns

/-! The two anchored rectangular cycle events register distinct components. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

private def rectanglePosition (vertical : Bool) (i : Fin 6) : ℤ × ℤ :=
  let a : ℤ × ℤ := ![(0,0), (1,0), (2,0), (2,1), (1,1), (0,1)] i
  if vertical then a.swap else a

private def rectangleVertices (vertical : Bool) : Finset (ℤ × ℤ) := Finset.univ.image (rectanglePosition vertical)

private def rectangleWidth (vertical : Bool) : ℕ := if vertical then 2 else 3

private theorem rectangleChecks : ∀ vertical : Bool,
    Function.Injective (rectanglePosition vertical) ∧
    (∀ i, (rectanglePosition vertical i).1 ∈ Set.Icc (-2) 2 ∧ (rectanglePosition vertical i).2 ∈ Set.Icc (-2) 2) ∧
    fadingShapeExcludedBonds (rectangleVertices vertical) (fadingC6RectangleOrientedBonds vertical) =
      fadingC6RectangleOrientedExcluded vertical ∧
    (∀ i j, (cycleGraph 6).Adj i j ↔ ∃ d, fadingRelativeNeighbor (rectanglePosition vertical i) d =
      rectanglePosition vertical j ∧ fadingRelativeIncident (rectanglePosition vertical i) d ∈
        fadingC6RectangleOrientedBonds vertical) ∧
    (∀ i d, fadingRelativeIncident (rectanglePosition vertical i) d ∈ fadingC6RectangleOrientedBonds vertical →
      ∃ j, fadingRelativeNeighbor (rectanglePosition vertical i) d = rectanglePosition vertical j) := by
  decide

private theorem rectangleProjectionChecks : ∀ vertical : Bool,
    (∀ i, ∃ j : Fin (rectangleWidth vertical), (rectanglePosition vertical i).1 = (j.val : ℤ)) ∧
    (∀ j : Fin (rectangleWidth vertical), ∃ i, (rectanglePosition vertical i).1 = (j.val : ℤ)) ∧
    (∀ i, ∃ j : Fin (rectangleWidth (!vertical)), (rectanglePosition vertical i).2 = (j.val : ℤ)) ∧
    (∀ j : Fin (rectangleWidth (!vertical)), ∃ i, (rectanglePosition vertical i).2 = (j.val : ℤ)) := by
  decide

variable {m : ℕ} [NeZero m]

private def torusRectanglePosition (v : FadingTorusVertex m) (vertical : Bool) : Fin 6 → FadingTorusVertex m :=
  fun i => fadingTorusVertexAt v (rectanglePosition vertical i)

private theorem rectangleProjection (v : FadingTorusVertex m) (vertical : Bool) :
    Set.range (fun i => (torusRectanglePosition v vertical i).1) = fadingCyclicRun (rectangleWidth vertical) v.1 ∧
    Set.range (fun i => (torusRectanglePosition v vertical i).2) = fadingCyclicRun (rectangleWidth (!vertical)) v.2 := by
  obtain ⟨hx, hx', hy, hy'⟩ := rectangleProjectionChecks vertical
  constructor <;> ext z <;> constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hx i
    exact ⟨j, by simp [torusRectanglePosition, fadingTorusVertexAt, hj]⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hx' j
    exact ⟨i, by simp [torusRectanglePosition, fadingTorusVertexAt, hi]⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hy i
    exact ⟨j, by simp [torusRectanglePosition, fadingTorusVertexAt, hj]⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hy' j
    exact ⟨i, by simp [torusRectanglePosition, fadingTorusVertexAt, hi]⟩

def fadingTorusRectangleOccurs (v : FadingTorusVertex m) (vertical : Bool) (ω : FadingTorusBond m → Bool) : Prop :=
  fadingShapeOccurs v (fadingC6RectangleOrientedBonds vertical) (fadingC6RectangleOrientedExcluded vertical) ω

private theorem rectangleComponent (hm : 6 ≤ m) (v : FadingTorusVertex m) (vertical : Bool)
    (ω : FadingTorusBond m → Bool) (h : fadingTorusRectangleOccurs v vertical ω) :
    let G := fadingTorusGraph (by omega : 2 ≤ m) ω
    (G.connectedComponentMk v).supp = Set.range (torusRectanglePosition v vertical) ∧
      G.connectedComponentMk v ∈ shapeComponents G (cycleGraph 6) := by
  obtain ⟨hi, hb, hoff, ha, hc⟩ := rectangleChecks vertical
  let pos : Fin 6 ↪ ℤ × ℤ := ⟨rectanglePosition vertical, hi⟩
  change fadingShapeOccurs v (fadingC6RectangleOrientedBonds vertical) (fadingC6RectangleOrientedExcluded vertical) ω at h
  rw [← hoff] at h
  have hs := fadingTorusShape_component hm v pos (rectangleVertices vertical) (fadingC6RectangleOrientedBonds vertical)
    (cycleGraph 6) 0 preconnected_cycleGraph ω hb (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) ha hc h
  have hzero : fadingTorusVertexAt v (pos 0) = v := by cases vertical <;> simp [pos, rectanglePosition, fadingTorusVertexAt]
  dsimp only at hs ⊢
  rw [hzero] at hs
  exact ⟨hs.1, hs.2⟩

private theorem rectangleSameComponent (hm : 6 ≤ m) (ω : FadingTorusBond m → Bool)
    (v w : FadingTorusVertex m) (a b : Bool) (ha : fadingTorusRectangleOccurs v a ω)
    (hb : fadingTorusRectangleOccurs w b ω)
    (h : (fadingTorusGraph (by omega : 2 ≤ m) ω).connectedComponentMk v =
      (fadingTorusGraph (by omega : 2 ≤ m) ω).connectedComponentMk w) : (v,a) = (w,b) := by
  have hset : Set.range (torusRectanglePosition v a) = Set.range (torusRectanglePosition w b) := by
    rw [← (rectangleComponent hm v a ω ha).1, ← (rectangleComponent hm w b ω hb).1, h]
  have hx := congrArg (Set.image Prod.fst) hset
  have hy := congrArg (Set.image Prod.snd) hset
  rw [← Set.range_comp', ← Set.range_comp', (rectangleProjection v a).1, (rectangleProjection w b).1] at hx
  rw [← Set.range_comp', ← Set.range_comp', (rectangleProjection v a).2, (rectangleProjection w b).2] at hy
  have hA : a = b := by
    have hna : rectangleWidth a ≤ m := by cases a <;> simp [rectangleWidth] <;> omega
    have hnb : rectangleWidth b ≤ m := by cases b <;> simp [rectangleWidth] <;> omega
    have hwidth := congrArg Set.ncard hx
    rw [fadingCyclicRun_ncard hna, fadingCyclicRun_ncard hnb] at hwidth
    cases a <;> cases b <;> simp [rectangleWidth] at hwidth ⊢
  subst b
  have hx' := fadingCyclicRun_start_eq (by cases a <;> decide : 0 < rectangleWidth a)
    (by cases a <;> simp [rectangleWidth] <;> omega) hx
  have hy' := fadingCyclicRun_start_eq (by cases a <;> decide : 0 < rectangleWidth (!a))
    (by cases a <;> simp [rectangleWidth] <;> omega) hy
  exact Prod.ext (Prod.ext hx' hy') rfl

open Classical in
theorem fadingTorusRectangle_events_le_components (hm : 6 ≤ m) (ω : FadingTorusBond m → Bool) :
    (Finset.univ.filter (fun a : FadingTorusVertex m × Bool => fadingTorusRectangleOccurs a.1 a.2 ω)).card ≤
      (shapeComponents (fadingTorusGraph (by omega : 2 ≤ m) ω) (cycleGraph 6)).card := by
  let G := fadingTorusGraph (by omega : 2 ≤ m) ω
  let active := Finset.univ.filter (fun a : FadingTorusVertex m × Bool => fadingTorusRectangleOccurs a.1 a.2 ω)
  let component := fun a : FadingTorusVertex m × Bool => G.connectedComponentMk a.1
  have hinj : Set.InjOn component (↑active : Set (FadingTorusVertex m × Bool)) := by
    rintro ⟨v,a⟩ hv ⟨w,b⟩ hw h
    exact rectangleSameComponent hm ω v w a b (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2 h
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro c hc
  obtain ⟨⟨v,a⟩, ha, rfl⟩ := Finset.mem_image.mp hc
  exact (rectangleComponent hm v a ω (Finset.mem_filter.mp ha).2).2

open Lean Elab Command in
run_cmd do
  let n := ``fadingTorusRectangle_events_le_components
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
