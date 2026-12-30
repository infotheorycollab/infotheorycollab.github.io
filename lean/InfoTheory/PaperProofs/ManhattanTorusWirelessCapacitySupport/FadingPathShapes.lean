import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBondLaw

/-! Exact local census of centered five-vertex paths. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

def fadingGridStep (i : Fin 4) : ℤ × ℤ := ![(1, 0), (0, 1), (-1, 0), (0, -1)] i

abbrev FadingPathLegs := (Fin 4 × Fin 4) × (Fin 4 × Fin 4)

/-- The center of a five-vertex path is at the origin. Each leg starts
with one grid step and ends with a second grid step. -/
def fadingPathVertex (d : FadingPathLegs) (i : Fin 5) : ℤ × ℤ :=
  ![fadingGridStep d.1.1 + fadingGridStep d.1.2, fadingGridStep d.1.1, 0,
    fadingGridStep d.2.1, fadingGridStep d.2.1 + fadingGridStep d.2.2] i

def fadingGridAdjacent (u v : ℤ × ℤ) : Prop :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1

instance (u v : ℤ × ℤ) : Decidable (fadingGridAdjacent u v) := by
  unfold fadingGridAdjacent
  infer_instance

def fadingPathChordCount (d : FadingPathLegs) : ℕ :=
  (Finset.univ.filter fun uv : Fin 5 × Fin 5 =>
    uv.1.val + 1 < uv.2.val ∧ fadingGridAdjacent (fadingPathVertex d uv.1) (fadingPathVertex d uv.2)).card

/-- Sorting the two first directions removes exactly the reversal
ambiguity. Injectivity of the five vertices rules out retracing and
intersection of the legs. -/
def fadingPathShape (d : FadingPathLegs) : Prop := d.1.1 < d.2.1 ∧ Function.Injective (fadingPathVertex d)

instance (d : FadingPathLegs) : Decidable (fadingPathShape d) := by
  unfold fadingPathShape Function.Injective
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- There are 50 oriented-by-first-direction paths through a fixed center.
Exactly 34 have no unused internal bond, and 16 have one chord. -/
theorem fadingPathShape_census :
    (Finset.univ.filter fadingPathShape).card = 50 ∧
      (Finset.univ.filter fun d => fadingPathShape d ∧ fadingPathChordCount d = 0).card = 34 ∧
      (Finset.univ.filter fun d => fadingPathShape d ∧ fadingPathChordCount d = 1).card = 16 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem fadingPathShape_le_one_chord :
    ∀ d : FadingPathLegs, fadingPathShape d → fadingPathChordCount d ≤ 1 := by
  decide

/-- The exact expected contribution from all centered five-vertex shapes
whose isolated-component events require the four path bonds and the local
boundary, with one fewer OFF bond when there is an internal chord. -/
theorem fadingPathShape_weight (p : ℝ) :
    ∑ d ∈ Finset.univ.filter fadingPathShape, p^4 * (1-p)^(12 - fadingPathChordCount d) =
      34*p^4*(1-p)^12 + 16*p^4*(1-p)^11 := by
  let S := Finset.univ.filter fadingPathShape
  let c := fun d => fadingPathChordCount d = 0
  have hzero : (S.filter c).card = 34 := by
    simpa [S, c, Finset.filter_filter, and_comm] using fadingPathShape_census.2.1
  have hone : (S.filter fun d => ¬c d).card = 16 := by
    rw [show (S.filter fun d => ¬c d) =
      (Finset.univ.filter fun d => fadingPathShape d ∧ fadingPathChordCount d = 1) from ?_]
    · exact fadingPathShape_census.2.2
    · ext d
      simp only [S, c, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun h => by
        have hle := fadingPathShape_le_one_chord d h
        omega
  have hc (d : FadingPathLegs) (hd : d ∈ S.filter c) : fadingPathChordCount d = 0 := (Finset.mem_filter.mp hd).2
  have hc' (d : FadingPathLegs) (hd : d ∈ S.filter fun d => ¬c d) : fadingPathChordCount d = 1 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hd
    have hle := fadingPathShape_le_one_chord d (Finset.mem_filter.mp h₁).2
    change fadingPathChordCount d ≠ 0 at h₂
    omega
  rw [← Finset.sum_filter_add_sum_filter_not S c]
  have fzero : ∑ d ∈ S.filter c, p^4*(1-p)^(12-fadingPathChordCount d) =
      (↑(S.filter c).card : ℝ) * (p^4*(1-p)^12) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun d hd => by rw [hc d hd]
  have fone : ∑ d ∈ S.filter (fun d => ¬c d), p^4*(1-p)^(12-fadingPathChordCount d) =
      (↑(S.filter fun d => ¬c d).card : ℝ) * (p^4*(1-p)^11) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun d hd => by rw [hc' d hd]
  rw [fzero, fone, hzero, hone]
  push_cast
  ring

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingPathShape_census, ``fadingPathShape_weight] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
