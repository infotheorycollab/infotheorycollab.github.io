import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TableCost
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WeightedGrid
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridPrecision
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.InnerPolygon
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalClipping

/-! Finite arithmetic procedure for Proposition 1. Enumerate every auxiliary
size through the simplex cardinality bound. Exclude infeasible tables by
an exact rational average energy comparison before evaluating the rates. -/

open Finset
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I J : Type} [Fintype I] [Fintype J]

def tablePoly (b : I → Fin 2 → ℚ) (τ : ℚ) (w : J → ℚ) (p : J → I → ℚ) : ℚ × ℚ :=
  let N := tableOrder (Fintype.card I) τ
  let a := rationalTableRate false (tableMix w p) b N τ
  let d := rationalTableRate true (tableMix w p) b N τ
  let c := ∑ j, w j * rationalTableRate false (p j) b N τ
  let e := ∑ j, w j * rationalTableRate true (p j) b N τ
  innerPoly a (d-e) c τ

def tableGrid (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (D : ℕ) (b : I → Fin 2 → ℚ) (P : ℚ) : Finset ((J → ℚ) × (J → I → ℚ)) :=
  (simplexGrid J D ×ˢ Fintype.piFinset (fun _ : J => simplexGrid I D)).filter
    (fun t => ∑ i, tableMix t.1 t.2 i * tableEnergy (b i) ≤ P)

def gridPolys (M : Finset (Fin 2 → ℚ)) (P L τ : ℚ) (k : ℕ) : Finset (ℚ × ℚ) :=
  let N := tableOrder M.card τ
  let D := simplexPrecision N M.card k (L^2) τ
  let b := fun i : M => i.val
  (tableGrid M (Fin k) D b P).image (fun t => tablePoly b τ t.1 t.2)

def fadingRationalPolys (P ε : ℚ) : Finset (ℚ × ℚ) :=
  let τ := ε / 28
  let L := gridRadius P τ
  let M := rationalAlphabet (gridScale τ) L
  (range (M.card + 2)).biUnion (gridPolys M P L τ)

theorem tableGrid_mem [DecidableEq I] [DecidableEq J] {D : ℕ} {b : I → Fin 2 → ℚ}
    {P : ℚ} {w : J → ℚ} {p : J → I → ℚ} :
    (w,p) ∈ tableGrid I J D b P ↔
      (w ∈ simplexGrid J D ∧ ∀ j, p j ∈ simplexGrid I D) ∧
        ∑ i, tableMix w p i * tableEnergy (b i) ≤ P := by
  simp only [tableGrid,mem_filter,mem_product,Fintype.mem_piFinset]

open Lean in
run_cmd do
  for decl in [``tablePoly,``tableGrid,``gridPolys,``fadingRationalPolys,``tableGrid_mem] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
