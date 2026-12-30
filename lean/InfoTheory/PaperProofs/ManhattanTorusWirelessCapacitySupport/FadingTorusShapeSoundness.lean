import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusShapeLaw
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingComponentRegistration

/-! Turning the local prescribed bond events into genuine graph components. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

variable {m : ℕ} [NeZero m]

def fadingRelativeNeighbor (v : ℤ × ℤ) (i : Fin 4) : ℤ × ℤ :=
  ![(v.1+1, v.2), (v.1, v.2+1), (v.1-1, v.2), (v.1, v.2-1)] i

def fadingTorusVertexAt (v : FadingTorusVertex m) (a : ℤ × ℤ) : FadingTorusVertex m :=
  (v.1 + a.1, v.2 + a.2)

private theorem fadingTorusNeighbor_at (v : FadingTorusVertex m) (a : ℤ × ℤ) (i : Fin 4) :
    fadingTorusNeighbor (fadingTorusVertexAt v a) i = fadingTorusVertexAt v (fadingRelativeNeighbor a i) := by
  fin_cases i <;> simp [fadingTorusNeighbor, fadingTorusVertexAt, fadingRelativeNeighbor, add_assoc, sub_eq_add_neg]

private theorem fadingTorusIncident_at (v : FadingTorusVertex m) (a : ℤ × ℤ) (i : Fin 4) :
    fadingTorusIncident (fadingTorusVertexAt v a) i = fadingTorusBondAt v (fadingRelativeIncident a i) := by
  fin_cases i <;>
    simp [fadingTorusIncident, fadingTorusVertexAt, fadingTorusBondAt, fadingRelativeIncident, add_assoc, sub_eq_add_neg]

private theorem fadingTorusIntCast_eq_of_neighbor_bounds {r : ℤ} (hm : 2*r+1 < (m : ℤ)) {a b : ℤ}
    (ha : a ∈ Set.Icc (-r-1) (r+1)) (hb : b ∈ Set.Icc (-r) r) (he : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b m).mp he
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  have hn : (b-a).natAbs < (m : ℤ).natAbs := by omega
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hn)).symm

private theorem fadingRelativeNeighbor_bounds {r : ℤ} (a : ℤ × ℤ) (h₁ : a.1 ∈ Set.Icc (-r) r)
    (h₂ : a.2 ∈ Set.Icc (-r) r) (i : Fin 4) :
    (fadingRelativeNeighbor a i).1 ∈ Set.Icc (-r-1) (r+1) ∧ (fadingRelativeNeighbor a i).2 ∈ Set.Icc (-r-1) (r+1) := by
  rcases a with ⟨x,y⟩
  obtain ⟨h₁, h₁'⟩ := h₁
  obtain ⟨h₂, h₂'⟩ := h₂
  fin_cases i <;> simp [fadingRelativeNeighbor] <;> omega

/-- An isolated local shape on the integer grid gives the same neighbor
relations after translation to any sufficiently large torus. -/
theorem fadingTorusShape_sound_box {W : Type*} (hm : 2 ≤ m) {r : ℤ} (hwidth : 2*r+1 < (m : ℤ))
    (center : FadingTorusVertex m)
    (position : W → ℤ × ℤ) (vertices : Finset (ℤ × ℤ)) (used : Finset FadingRelativeBond)
    (H : SimpleGraph W) (ω : FadingTorusBond m → Bool)
    (hbox : ∀ i, (position i).1 ∈ Set.Icc (-r) r ∧ (position i).2 ∈ Set.Icc (-r) r)
    (hvertices : ∀ i, position i ∈ vertices)
    (hadj : ∀ i j, H.Adj i j ↔ ∃ d, fadingRelativeNeighbor (position i) d = position j ∧
      fadingRelativeIncident (position i) d ∈ used)
    (hclosed : ∀ i d, fadingRelativeIncident (position i) d ∈ used →
      ∃ j, fadingRelativeNeighbor (position i) d = position j)
    (hoccurs : fadingShapeOccurs center used (fadingShapeExcludedBonds vertices used) ω) :
    let G := fadingTorusGraph hm ω
    let f := fun i => fadingTorusVertexAt center (position i)
    (∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) ∧ (∀ i v, G.Adj (f i) v → v ∈ Set.range f) := by
  let G := fadingTorusGraph hm ω
  let f := fun i => fadingTorusVertexAt center (position i)
  have he (i : W) (d : Fin 4) :
      ω (fadingTorusIncident (f i) d) = true ↔ fadingRelativeIncident (position i) d ∈ used := by
    rw [fadingTorusIncident_at]
    constructor
    · intro h
      by_contra hnot
      have hinc : fadingRelativeIncident (position i) d ∈ fadingRelativeIncidentSet vertices := by
        exact Finset.mem_biUnion.mpr ⟨position i, hvertices i, Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩⟩
      have hoff := hoccurs.2 _ (Finset.mem_sdiff.mpr ⟨hinc, hnot⟩)
      rw [hoff] at h
      exact Bool.noConfusion h
    · exact hoccurs.1 _
  refine ⟨?_, ?_⟩
  · intro i j
    rw [fadingTorusGraph_adj, hadj]
    refine exists_congr fun d => and_congr ?_ (he i d)
    rw [fadingTorusNeighbor_at]
    constructor
    · intro hh
      have hx := add_left_cancel (congrArg Prod.fst hh)
      have hy := add_left_cancel (congrArg Prod.snd hh)
      have hneigh := fadingRelativeNeighbor_bounds _ (hbox i).1 (hbox i).2 d
      exact Prod.ext (fadingTorusIntCast_eq_of_neighbor_bounds hwidth hneigh.1 (hbox j).1 hx)
        (fadingTorusIntCast_eq_of_neighbor_bounds hwidth hneigh.2 (hbox j).2 hy)
    · exact fun hh => congrArg (fadingTorusVertexAt center) hh
  · intro i v h
    obtain ⟨d, hnear, hon⟩ := (fadingTorusGraph_adj _ _ _ _).mp h
    obtain ⟨j, heq⟩ := hclosed i d ((he i d).mp hon)
    rw [fadingTorusNeighbor_at, heq] at hnear
    exact ⟨j, hnear⟩

/-- The radius-two local charts fit all square tori of side at least six. -/
theorem fadingTorusShape_sound {W : Type*} (hm : 6 ≤ m) (center : FadingTorusVertex m)
    (position : W → ℤ × ℤ) (vertices : Finset (ℤ × ℤ)) (used : Finset FadingRelativeBond)
    (H : SimpleGraph W) (ω : FadingTorusBond m → Bool)
    (hbox : ∀ i, (position i).1 ∈ Set.Icc (-2) 2 ∧ (position i).2 ∈ Set.Icc (-2) 2)
    (hvertices : ∀ i, position i ∈ vertices)
    (hadj : ∀ i j, H.Adj i j ↔ ∃ d, fadingRelativeNeighbor (position i) d = position j ∧
      fadingRelativeIncident (position i) d ∈ used)
    (hclosed : ∀ i d, fadingRelativeIncident (position i) d ∈ used →
      ∃ j, fadingRelativeNeighbor (position i) d = position j)
    (hoccurs : fadingShapeOccurs center used (fadingShapeExcludedBonds vertices used) ω) :
    let G := fadingTorusGraph (by omega : 2 ≤ m) ω
    let f := fun i => fadingTorusVertexAt center (position i)
    (∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) ∧ (∀ i v, G.Adj (f i) v → v ∈ Set.range f) :=
  fadingTorusShape_sound_box (by omega) (r := 2) (by omega) center position vertices used H ω
    hbox hvertices hadj hclosed hoccurs

/-- A centered isolated local path or rectangle that passes its local
checks can be registered in the genuine connected-component enumeration. -/
theorem fadingTorusShape_component {W : Type*} (hm : 6 ≤ m) (center : FadingTorusVertex m)
    (position : W ↪ ℤ × ℤ) (vertices : Finset (ℤ × ℤ)) (used : Finset FadingRelativeBond)
    (H : SimpleGraph W) (root : W) (hconn : H.Preconnected) (ω : FadingTorusBond m → Bool)
    (hbox : ∀ i, (position i).1 ∈ Set.Icc (-2) 2 ∧ (position i).2 ∈ Set.Icc (-2) 2)
    (hvertices : ∀ i, position i ∈ vertices)
    (hadj : ∀ i j, H.Adj i j ↔ ∃ d, fadingRelativeNeighbor (position i) d = position j ∧
      fadingRelativeIncident (position i) d ∈ used)
    (hclosed : ∀ i d, fadingRelativeIncident (position i) d ∈ used →
      ∃ j, fadingRelativeNeighbor (position i) d = position j)
    (hoccurs : fadingShapeOccurs center used (fadingShapeExcludedBonds vertices used) ω) :
    let G := fadingTorusGraph (by omega : 2 ≤ m) ω
    let c := G.connectedComponentMk (fadingTorusVertexAt center (position root))
    c.supp = Set.range (fun i => fadingTorusVertexAt center (position i)) ∧ c ∈ shapeComponents G H := by
  let G := fadingTorusGraph (by omega : 2 ≤ m) ω
  let map : W ↪ FadingTorusVertex m := ⟨fun i => fadingTorusVertexAt center (position i), by
    intro i j h
    apply position.injective
    have hx := add_left_cancel (congrArg Prod.fst h)
    have hy := add_left_cancel (congrArg Prod.snd h)
    exact Prod.ext (fadingTorus_boundedCast_injective (hbox i).1 (hbox j).1 (by omega) hx)
      (fadingTorus_boundedCast_injective (hbox i).2 (hbox j).2 (by omega) hy)⟩
  obtain ⟨hA, hC⟩ := fadingTorusShape_sound hm center position vertices used H ω hbox hvertices hadj hclosed hoccurs
  exact fadingClosedShape_component (G := G) map root hconn hA hC

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingTorusShape_sound_box, ``fadingTorusShape_sound, ``fadingTorusShape_component] do
    let extra := (← Lean.collectAxioms theoremName).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
