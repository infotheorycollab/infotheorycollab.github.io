import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusShapeSoundness
import Mathlib.Data.Fintype.Perm

/-! Each realized rooted path is counted once in the ambient component count. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem p5LocalChecks : ∀ d : FadingPathLegs, fadingPathShape d →
    (∀ i, (fadingPathVertex d i).1 ∈ Set.Icc (-2) 2 ∧ (fadingPathVertex d i).2 ∈ Set.Icc (-2) 2) ∧
    (∀ i j, (pathGraph 5).Adj i j ↔ ∃ e, fadingRelativeNeighbor (fadingPathVertex d i) e = fadingPathVertex d j ∧
      fadingRelativeIncident (fadingPathVertex d i) e ∈ fadingP5Bonds d) ∧
    (∀ i e, fadingRelativeIncident (fadingPathVertex d i) e ∈ fadingP5Bonds d →
      ∃ j, fadingRelativeNeighbor (fadingPathVertex d i) e = fadingPathVertex d j) := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem p5Automorphism : ∀ f : Equiv.Perm (Fin 5),
    (∀ i j, (pathGraph 5).Adj (f i) (f j) ↔ (pathGraph 5).Adj i j) →
      f.toFun = id ∨ f.toFun = Fin.rev := by
  letI : Fintype (Equiv.Perm (Fin 5)) := fintypePerm
  decide

private theorem p5Directions_injective : Function.Injective fadingGridStep := by decide

variable {m : ℕ} [NeZero m]

def fadingTorusP5Occurs (v : FadingTorusVertex m) (d : FadingPathLegs) (ω : FadingTorusBond m → Bool) : Prop :=
  fadingPathShape d ∧ fadingShapeOccurs v (fadingP5Bonds d)
    (fadingShapeExcludedBonds (fadingP5Vertices d) (fadingP5Bonds d)) ω

private def p5Position (v : FadingTorusVertex m) (d : FadingPathLegs) : Fin 5 → FadingTorusVertex m :=
  fun i => fadingTorusVertexAt v (fadingPathVertex d i)

private theorem p5Position_center (v : FadingTorusVertex m) (d : FadingPathLegs) : p5Position v d 2 = v := by
  simp [p5Position, fadingPathVertex, fadingTorusVertexAt]

private theorem p5Positions_eq_of_same_center (hm : 6 ≤ m) (v : FadingTorusVertex m)
    (d e : FadingPathLegs) (hd : fadingPathShape d) (he : fadingPathShape e) {i j : Fin 5}
    (h : p5Position v d i = p5Position v e j) : fadingPathVertex d i = fadingPathVertex e j := by
  have hx := add_left_cancel (congrArg Prod.fst h)
  have hy := add_left_cancel (congrArg Prod.snd h)
  have hb₁ := (p5LocalChecks d hd).1 i
  have hb₂ := (p5LocalChecks e he).1 j
  exact Prod.ext (fadingTorus_boundedCast_injective hb₁.1 hb₂.1 (by omega) hx)
    (fadingTorus_boundedCast_injective hb₁.2 hb₂.2 (by omega) hy)

private theorem p5Vertices_mem (d : FadingPathLegs) (i : Fin 5) : fadingPathVertex d i ∈ fadingP5Vertices d :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem p5Realized_component (hm : 6 ≤ m) (v : FadingTorusVertex m) (d : FadingPathLegs)
    (ω : FadingTorusBond m → Bool) (h : fadingTorusP5Occurs v d ω) :
    let G := fadingTorusGraph (by omega : 2 ≤ m) ω
    (G.connectedComponentMk v).supp = Set.range (p5Position v d) ∧
      G.connectedComponentMk v ∈ shapeComponents G (pathGraph 5) := by
  obtain ⟨hbox, hadj, hclosed⟩ := p5LocalChecks d h.1
  let pos : Fin 5 ↪ ℤ × ℤ := ⟨fadingPathVertex d, h.1.2⟩
  have hs := fadingTorusShape_component hm v pos (fadingP5Vertices d) (fadingP5Bonds d) (pathGraph 5) 2
    (preconnected_pathGraph 5) ω hbox (p5Vertices_mem d) hadj hclosed h.2
  have hv : fadingTorusVertexAt v (pos 2) = v := p5Position_center v d
  dsimp only at hs ⊢
  rw [hv] at hs
  exact ⟨hs.1, hs.2⟩

private theorem p5Realized_adj (hm : 6 ≤ m) (v : FadingTorusVertex m) (d : FadingPathLegs)
    (ω : FadingTorusBond m → Bool) (h : fadingTorusP5Occurs v d ω) :
    ∀ i j, (fadingTorusGraph (by omega : 2 ≤ m) ω).Adj (p5Position v d i) (p5Position v d j) ↔
      (pathGraph 5).Adj i j :=
  (fadingTorusShape_sound hm v (fadingPathVertex d) (fadingP5Vertices d) (fadingP5Bonds d) (pathGraph 5) ω
    (p5LocalChecks d h.1).1 (p5Vertices_mem d) (p5LocalChecks d h.1).2.1 (p5LocalChecks d h.1).2.2 h.2).1

private theorem sameP5Component (hm : 6 ≤ m) (ω : FadingTorusBond m → Bool)
    (v w : FadingTorusVertex m) (d e : FadingPathLegs)
    (hd : fadingTorusP5Occurs v d ω) (he : fadingTorusP5Occurs w e ω)
    (hs : (fadingTorusGraph (by omega : 2 ≤ m) ω).connectedComponentMk v =
      (fadingTorusGraph (by omega : 2 ≤ m) ω).connectedComponentMk w) : (v,d) = (w,e) := by
  have hrange : Set.range (p5Position v d) = Set.range (p5Position w e) := by
    rw [← (p5Realized_component hm v d ω hd).1, ← (p5Realized_component hm w e ω he).1, hs]
  have hpick (i : Fin 5) : ∃ j, p5Position w e j = p5Position v d i := by
    have hin : p5Position v d i ∈ Set.range (p5Position v d) := Set.mem_range_self i
    rwa [hrange] at hin
  choose σ hσ using hpick
  have hσ_inj : Function.Injective σ := by
    intro i j h
    apply hd.1.2
    apply p5Positions_eq_of_same_center hm v d d hd.1 hd.1
    rw [← hσ i, ← hσ j, h]
  have hσ_adj (i j : Fin 5) : (pathGraph 5).Adj (σ i) (σ j) ↔ (pathGraph 5).Adj i j := by
    rw [← p5Realized_adj hm w e ω he, hσ i, hσ j, p5Realized_adj hm v d ω hd]
  have hclass : σ = id ∨ σ = Fin.rev :=
    p5Automorphism (Equiv.ofBijective σ ⟨hσ_inj, Finite.injective_iff_surjective.mp hσ_inj⟩) hσ_adj
  have hcenter : σ 2 = 2 := by
    rcases hclass with hh | hh
    · rw [hh]; rfl
    · rw [hh]; decide
  have hwv : w = v := by simpa only [hcenter, p5Position_center] using hσ 2
  subst w
  have hpos (i : Fin 5) : fadingPathVertex e (σ i) = fadingPathVertex d i :=
    p5Positions_eq_of_same_center hm v e d he.1 hd.1 (hσ i)
  refine Prod.ext rfl ?_
  rcases hclass with hh | hh
  · have hL : e.1.1 = d.1.1 := p5Directions_injective (by simpa [hh, fadingPathVertex] using hpos 1)
    have hR : e.2.1 = d.2.1 := p5Directions_injective (by simpa [hh, fadingPathVertex] using hpos 3)
    have h0 := hpos 0
    rw [hh] at h0
    change fadingGridStep e.1.1 + fadingGridStep e.1.2 = fadingGridStep d.1.1 + fadingGridStep d.1.2 at h0
    rw [hL] at h0
    have h4 := hpos 4
    rw [hh] at h4
    change fadingGridStep e.2.1 + fadingGridStep e.2.2 = fadingGridStep d.2.1 + fadingGridStep d.2.2 at h4
    rw [hR] at h4
    have hL' : e.1.2 = d.1.2 := p5Directions_injective (add_left_cancel h0)
    have hR' : e.2.2 = d.2.2 := p5Directions_injective (add_left_cancel h4)
    exact Prod.ext (Prod.ext hL hL') (Prod.ext hR hR') |>.symm
  · have hL : e.2.1 = d.1.1 := p5Directions_injective (by
      have h := hpos 1
      rw [hh, show Fin.rev (1 : Fin 5) = 3 by decide] at h
      exact h)
    have hR : e.1.1 = d.2.1 := p5Directions_injective (by
      have h := hpos 3
      rw [hh, show Fin.rev (3 : Fin 5) = 1 by decide] at h
      exact h)
    have he' := he.1.1
    rw [hL, hR] at he'
    exact (lt_asymm hd.1.1 he').elim

open Classical in
/-- Every realized centered path is a distinct isolated `P₅` component. -/
theorem fadingTorusP5_events_le_components (hm : 6 ≤ m) (ω : FadingTorusBond m → Bool) :
    (Finset.univ.filter (fun a : FadingTorusVertex m × FadingPathLegs => fadingTorusP5Occurs a.1 a.2 ω)).card ≤
      (shapeComponents (fadingTorusGraph (by omega : 2 ≤ m) ω) (pathGraph 5)).card := by
  let G := fadingTorusGraph (by omega : 2 ≤ m) ω
  let active := Finset.univ.filter (fun a : FadingTorusVertex m × FadingPathLegs => fadingTorusP5Occurs a.1 a.2 ω)
  let component := fun a : FadingTorusVertex m × FadingPathLegs => G.connectedComponentMk a.1
  have hinj : Set.InjOn component (↑active : Set (FadingTorusVertex m × FadingPathLegs)) := by
    rintro ⟨v,d⟩ hv ⟨w,e⟩ hw h
    exact sameP5Component hm ω v w d e (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2 h
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro c hc
  obtain ⟨⟨v,d⟩, ha, rfl⟩ := Finset.mem_image.mp hc
  exact (p5Realized_component hm v d ω (Finset.mem_filter.mp ha).2).2

open Lean Elab Command in
run_cmd do
  let n := ``fadingTorusP5_events_le_components
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
