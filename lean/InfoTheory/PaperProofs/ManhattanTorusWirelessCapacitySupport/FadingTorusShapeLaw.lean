import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusDegreeMoments
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingShapeBonds

/-! The exact laws of the local shape events before identifying components. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

def fadingTorusBondAt (v : FadingTorusVertex m) (e : FadingRelativeBond) : FadingTorusBond m :=
  (e.1, v.1 + e.2.1, v.2 + e.2.2)

def fadingShapeOccurs (v : FadingTorusVertex m) (used excluded : Finset FadingRelativeBond)
    (ω : FadingTorusBond m → Bool) : Prop :=
  (∀ e ∈ used, ω (fadingTorusBondAt v e) = true) ∧
    (∀ e ∈ excluded, ω (fadingTorusBondAt v e) = false)

def fadingRelativeBondBox (lo hi : ℤ) (e : FadingRelativeBond) : Prop :=
  e.2.1 ∈ Set.Icc lo hi ∧ e.2.2 ∈ Set.Icc lo hi

instance (lo hi : ℤ) (e : FadingRelativeBond) : Decidable (fadingRelativeBondBox lo hi e) := by
  unfold fadingRelativeBondBox
  infer_instance

private theorem fadingTorusBondAt_injOn (v : FadingTorusVertex m) {lo hi : ℤ} (hbox : hi-lo < (m : ℤ)) :
    Set.InjOn (fadingTorusBondAt v) {e | fadingRelativeBondBox lo hi e} := by
  intro e he f hf h
  have hb := congrArg Prod.fst h
  have hx := add_left_cancel (congrArg (fun b : FadingTorusBond m => b.2.1) h)
  have hy := add_left_cancel (congrArg (fun b : FadingTorusBond m => b.2.2) h)
  exact Prod.ext hb (Prod.ext (fadingTorus_boundedCast_injective he.1 hf.1 hbox hx)
    (fadingTorus_boundedCast_injective he.2 hf.2 hbox hy))

open Classical in
/-- In a coordinate box narrower than the torus, the required and excluded
relative bonds remain distinct when translated to any torus vertex. -/
theorem fadingShapeOccurs_probability (p : ℝ) (v : FadingTorusVertex m) (used excluded : Finset FadingRelativeBond)
    (hd : Disjoint used excluded) {lo hi : ℤ} (hbox : hi-lo < (m : ℤ))
    (hused : ∀ e ∈ used, fadingRelativeBondBox lo hi e)
    (hexcluded : ∀ e ∈ excluded, fadingRelativeBondBox lo hi e) :
    fadingExpectation (fadingBondMass p) (fun ω => if fadingShapeOccurs v used excluded ω then 1 else 0) =
      p^used.card * (1-p)^excluded.card := by
  let toTorus := fadingTorusBondAt v
  have hi := fadingTorusBondAt_injOn v hbox
  have hdisjoint : Disjoint (used.image toTorus) (excluded.image toTorus) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨f, hf, hef⟩ := Finset.mem_image.mp hy
    have hfe := hi (hexcluded f hf) (hused e he) hef
    exact Finset.disjoint_left.mp hd he (hfe ▸ hf)
  have hc₁ : (used.image toTorus).card = used.card := Finset.card_image_of_injOn (hi.mono (fun e he => hused e he))
  have hc₂ : (excluded.image toTorus).card = excluded.card :=
    Finset.card_image_of_injOn (hi.mono (fun e he => hexcluded e he))
  have hp := fadingBondExpectation_cylinder p (used.image toTorus) (excluded.image toTorus) hdisjoint
  rw [hc₁, hc₂] at hp
  have he (ω : FadingTorusBond m → Bool) : fadingShapeOccurs v used excluded ω ↔
      (∀ e ∈ used.image toTorus, ω e = true) ∧ (∀ e ∈ excluded.image toTorus, ω e = false) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
        exact h.1 f hf
      · intro e he
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
        exact h.2 f hf
    · intro h
      exact ⟨fun f hf => h.1 _ (Finset.mem_image.mpr ⟨f,hf,rfl⟩),
        fun f hf => h.2 _ (Finset.mem_image.mpr ⟨f,hf,rfl⟩)⟩
  convert hp using 1
  apply congrArg (fadingExpectation (fadingBondMass p))
  funext ω
  by_cases h : fadingShapeOccurs v used excluded ω
  · exact (ite_eq_left h).trans (ite_eq_left ((he ω).mp h)).symm
  · exact (ite_eq_right h).trans (ite_eq_right (fun h' => h ((he ω).mpr h'))).symm

private theorem fadingShapeExcluded_disjoint (S : Finset (ℤ × ℤ)) (used : Finset FadingRelativeBond) :
    Disjoint used (fadingShapeExcludedBonds S used) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact (Finset.mem_sdiff.mp hf).2 he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem fadingP5Box : ∀ d : FadingPathLegs,
    (∀ e ∈ fadingP5Bonds d, fadingRelativeBondBox (-3) 2 e) ∧
    (∀ e ∈ fadingShapeExcludedBonds (fadingP5Vertices d) (fadingP5Bonds d), fadingRelativeBondBox (-3) 2 e) := by
  decide

open Classical in
/-- Every centered five-vertex path has the exact probability associated
with its four ON bonds and whichever OFF count its chord requires. -/
theorem fadingTorusP5_probability (hm : 6 ≤ m) (p : ℝ) (v : FadingTorusVertex m) (d : FadingPathLegs)
    (hshape : fadingPathShape d) :
    fadingExpectation (fadingBondMass p) (fun ω => if
      fadingShapeOccurs v (fadingP5Bonds d) (fadingShapeExcludedBonds (fadingP5Vertices d) (fadingP5Bonds d)) ω
        then 1 else 0) = p^4*(1-p)^(12-fadingPathChordCount d) := by
  rw [fadingShapeOccurs_probability p v _ _ (fadingShapeExcluded_disjoint _ _)
    (show (2 : ℤ)-(-3) < (m : ℤ) by omega) (fadingP5Box d).1 (fadingP5Box d).2,
    (fadingP5Bonds_count d hshape).1, (fadingP5Bonds_count d hshape).2]

open Classical in
/-- The expected count of realized centered path events equals the
published $P_5$ contribution once for each torus vertex. -/
theorem fadingTorusP5_event_count (hm : 6 ≤ m) (p : ℝ) :
    fadingExpectation (fadingBondMass p) (fun ω => ((Finset.univ.filter
      (fun a : FadingTorusVertex m × FadingPathLegs => fadingPathShape a.2 ∧
        fadingShapeOccurs a.1 (fadingP5Bonds a.2)
          (fadingShapeExcludedBonds (fadingP5Vertices a.2) (fadingP5Bonds a.2)) ω)).card : ℝ)) =
      (Fintype.card (FadingTorusVertex m) : ℝ)*(34*p^4*(1-p)^12 + 16*p^4*(1-p)^11) := by
  rw [fadingExpectation_card_filter, Fintype.sum_prod_type]
  have hlocal (v : FadingTorusVertex m) (d : FadingPathLegs) :
      fadingExpectation (fadingBondMass p) (fun ω => if fadingPathShape d ∧ fadingShapeOccurs v
        (fadingP5Bonds d) (fadingShapeExcludedBonds (fadingP5Vertices d) (fadingP5Bonds d)) ω then 1 else 0) =
        if fadingPathShape d then p^4*(1-p)^(12-fadingPathChordCount d) else 0 := by
    by_cases h : fadingPathShape d
    · simpa only [h, true_and, ite_true] using fadingTorusP5_probability hm p v d h
    · simp [fadingExpectation, h]
  simp_rw [hlocal, ← Finset.sum_filter, fadingPathShape_weight]
  simp [nsmul_eq_mul]
  ring

private def relativeBondTranspose : Equiv.Perm FadingRelativeBond :=
  ⟨fun a => (!a.1, a.2.2, a.2.1), fun a => (!a.1, a.2.2, a.2.1),
    fun ⟨b, _, _⟩ => by cases b <;> rfl, fun ⟨b, _, _⟩ => by cases b <;> rfl⟩

def fadingC6RectangleOrientedBonds (vertical : Bool) : Finset FadingRelativeBond :=
  if vertical then fadingC6RectangleBonds.map relativeBondTranspose.toEmbedding else fadingC6RectangleBonds

def fadingC6RectangleOrientedExcluded (vertical : Bool) : Finset FadingRelativeBond :=
  let off := fadingShapeExcludedBonds fadingC6RectangleVertices fadingC6RectangleBonds
  if vertical then off.map relativeBondTranspose.toEmbedding else off

private theorem fadingC6Rectangle_box : ∀ vertical : Bool,
    Disjoint (fadingC6RectangleOrientedBonds vertical) (fadingC6RectangleOrientedExcluded vertical) ∧
    (∀ e ∈ fadingC6RectangleOrientedBonds vertical, fadingRelativeBondBox (-1) 2 e) ∧
    (∀ e ∈ fadingC6RectangleOrientedExcluded vertical, fadingRelativeBondBox (-1) 2 e) := by
  decide

open Classical in
theorem fadingTorusRectangle_probability (hm : 6 ≤ m) (p : ℝ) (v : FadingTorusVertex m) (vertical : Bool) :
    fadingExpectation (fadingBondMass p) (fun ω => if fadingShapeOccurs v
      (fadingC6RectangleOrientedBonds vertical) (fadingC6RectangleOrientedExcluded vertical) ω then 1 else 0) =
      p^6*(1-p)^11 := by
  obtain ⟨hdisjoint, hone, hoff⟩ := fadingC6Rectangle_box vertical
  rw [fadingShapeOccurs_probability p v _ _ hdisjoint (show (2 : ℤ)-(-1) < (m : ℤ) by omega) hone hoff]
  cases vertical <;> simp [fadingC6RectangleOrientedBonds, fadingC6RectangleOrientedExcluded,
    fadingShapeBond_counts.2.2.2.2.1, fadingShapeBond_counts.2.2.2.2.2]

open Classical in
/-- Both anchored orientations contribute the printed six-cycle event
density, even on the smallest torus where additional winding cycles fit. -/
theorem fadingTorusRectangle_event_count (hm : 6 ≤ m) (p : ℝ) :
    fadingExpectation (fadingBondMass p) (fun ω => ((Finset.univ.filter
      (fun a : FadingTorusVertex m × Bool => fadingShapeOccurs a.1
        (fadingC6RectangleOrientedBonds a.2) (fadingC6RectangleOrientedExcluded a.2) ω)).card : ℝ)) =
      (Fintype.card (FadingTorusVertex m) : ℝ)*(2*p^6*(1-p)^11) := by
  rw [fadingExpectation_card_filter, Fintype.sum_prod_type]
  simp_rw [fadingTorusRectangle_probability hm p]
  simp [nsmul_eq_mul]
  ring_nf <;> simp

private theorem fadingC4Box : (∀ e ∈ fadingC4Bonds, fadingRelativeBondBox (-1) 1 e) ∧
    (∀ e ∈ fadingShapeExcludedBonds fadingC4Vertices fadingC4Bonds, fadingRelativeBondBox (-1) 1 e) := by
  decide

open Classical in
theorem fadingTorusC4_probability (hm : 5 ≤ m) (p : ℝ) (v : FadingTorusVertex m) :
    fadingExpectation (fadingBondMass p) (fun ω => if fadingShapeOccurs v fadingC4Bonds
        (fadingShapeExcludedBonds fadingC4Vertices fadingC4Bonds) ω then 1 else 0) = p^4*(1-p)^8 := by
  rw [fadingShapeOccurs_probability p v _ _ (fadingShapeExcluded_disjoint _ _)
    (show (1 : ℤ)-(-1) < (m : ℤ) by omega) fadingC4Box.1 fadingC4Box.2,
    fadingShapeBond_counts.2.2.1, fadingShapeBond_counts.2.2.2.1]

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingShapeOccurs_probability, ``fadingTorusP5_probability, ``fadingTorusP5_event_count,
      ``fadingTorusRectangle_probability, ``fadingTorusRectangle_event_count, ``fadingTorusC4_probability] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
