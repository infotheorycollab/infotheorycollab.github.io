import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingPathShapes

/-! The exact required and excluded bonds of the small connected shapes. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

abbrev FadingRelativeBond := Bool × (ℤ × ℤ)

def fadingRelativeIncident (v : ℤ × ℤ) (i : Fin 4) : FadingRelativeBond :=
  ![(false, v), (true, v), (false, (v.1-1, v.2)), (true, (v.1, v.2-1))] i

def fadingRelativeIncidentSet (vertices : Finset (ℤ × ℤ)) : Finset FadingRelativeBond :=
  vertices.biUnion fun v => Finset.univ.image (fadingRelativeIncident v)

/-- The prescribed graph is a component when all its used bonds are ON
and every other bond incident to its vertices is OFF. -/
def fadingShapeExcludedBonds (vertices : Finset (ℤ × ℤ)) (used : Finset FadingRelativeBond) :
    Finset FadingRelativeBond := fadingRelativeIncidentSet vertices \ used

def fadingK2Vertices : Finset (ℤ × ℤ) := {(0,0), (1,0)}
def fadingK2Bonds : Finset FadingRelativeBond := {(false, (0,0))}

def fadingC4Vertices : Finset (ℤ × ℤ) := {(0,0), (1,0), (1,1), (0,1)}
def fadingC4Bonds : Finset FadingRelativeBond :=
  {(false, (0,0)), (false, (0,1)), (true, (0,0)), (true, (1,0))}

def fadingC6RectangleVertices : Finset (ℤ × ℤ) := {(0,0), (1,0), (2,0), (2,1), (1,1), (0,1)}
def fadingC6RectangleBonds : Finset FadingRelativeBond :=
  {(false, (0,0)), (false, (1,0)), (false, (0,1)), (false, (1,1)), (true, (0,0)), (true, (2,0))}

/-- The two rectangular orientations use the same numbers of ON and OFF
bonds. The OFF count includes the middle rung of each rectangle. -/
theorem fadingShapeBond_counts :
    fadingK2Bonds.card = 1 ∧ (fadingShapeExcludedBonds fadingK2Vertices fadingK2Bonds).card = 6 ∧
    fadingC4Bonds.card = 4 ∧ (fadingShapeExcludedBonds fadingC4Vertices fadingC4Bonds).card = 8 ∧
    fadingC6RectangleBonds.card = 6 ∧
      (fadingShapeExcludedBonds fadingC6RectangleVertices fadingC6RectangleBonds).card = 11 := by
  decide

def fadingP5Vertices (d : FadingPathLegs) : Finset (ℤ × ℤ) := Finset.univ.image (fadingPathVertex d)

def fadingP5Bonds (d : FadingPathLegs) : Finset FadingRelativeBond :=
  {fadingRelativeIncident (0,0) d.1.1, fadingRelativeIncident (fadingGridStep d.1.1) d.1.2,
    fadingRelativeIncident (0,0) d.2.1, fadingRelativeIncident (fadingGridStep d.2.1) d.2.2}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The exact OFF count of each simple centered path, including its
internal chord when present. -/
theorem fadingP5Bonds_count : ∀ d : FadingPathLegs, fadingPathShape d →
    (fadingP5Bonds d).card = 4 ∧
      (fadingShapeExcludedBonds (fadingP5Vertices d) (fadingP5Bonds d)).card =
        12 - fadingPathChordCount d := by
  decide

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingShapeBond_counts, ``fadingP5Bonds_count] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
