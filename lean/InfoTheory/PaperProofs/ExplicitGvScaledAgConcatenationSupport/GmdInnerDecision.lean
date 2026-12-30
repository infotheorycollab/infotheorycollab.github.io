import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GmdScaledDecoder
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalPrefixPotential
import Lean.Util.CollectAxioms

/-! Exhaustively decode each binary inner block before the outer GMD sweep. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Enumerate the field symbols through their binary coordinates and choose a
symbol whose encoding minimizes the received block's Hamming distance. -/
def gmdHardDecision {F : Type*} [Field F] {k m : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (received : Fin m → ZMod 2) : F :=
  let symbol := (lowRateColumnEquiv k).trans iso.toEquiv.symm
  let score := fun j : Fin (2 ^ k) => (hammingDist (innerEncode G (iso (symbol j))) received : ℚ)
  symbol (rationalBestColumn (by positivity) score)

theorem gmdHardDecision_nearest {F : Type*} [Field F] {k m : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (received : Fin m → ZMod 2) (a : F) :
    hammingDist (innerEncode G (iso (gmdHardDecision iso G received))) received ≤
      hammingDist (innerEncode G (iso a)) received := by
  let symbol := (lowRateColumnEquiv k).trans iso.toEquiv.symm
  let score := fun j : Fin (2 ^ k) => (hammingDist (innerEncode G (iso (symbol j))) received : ℚ)
  have h := rationalBestColumn_le (by positivity : 0 < 2 ^ k) score (symbol.symm a)
  simp only [score, Equiv.apply_symm_apply] at h
  exact_mod_cast h

/-- The inner scan has one candidate per field symbol. The number of possible
threshold calls to the outer decoder is bounded by the inner block length. -/
theorem scaledGmd_search_bounds {F : Type*} [Field F] [Fintype F] {k m din : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 → din ≤ hammingWt (innerEncode G a)) :
    (List.finRange (2 ^ k)).length = Fintype.card F ∧ (List.range din).length ≤ m := by
  constructor
  · rw [List.length_finRange, Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  · rw [List.length_range]
    have hSymbol : iso 1 ≠ 0 := by
      intro h
      exact one_ne_zero (iso.injective (h.trans iso.map_zero.symm))
    exact (hInner _ hSymbol).trans (hammingWt_le _)

/-- The concatenated decoder performs exhaustive inner decisions and then
uses the outer decoder at each distinct integer threshold it visits. -/
def scaledGmdDecode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F) (din radius : ℕ)
    (received : Fin n × Fin m → ZMod 2) (outerDecode : (Fin n → Option F) → Option C.code) :
    Option C.code :=
  let hard := fun i : Fin n => gmdHardDecision iso G (fun j => received (i, j))
  let distances := fun i : Fin n => hammingDist (innerEncode G (iso (hard i))) (fun j => received (i, j))
  gmdSweep din (fun threshold => outerDecode (scaledGmdOuterInput α hard distances din threshold))
    (fun f => decide (hammingDist (flatScaledEncoder iso G C α f) received ≤ radius))

/-- Given the outer errors-and-erasures guarantee, exhaustive inner decoding
and the threshold scan recover every received word within the stated radius. -/
theorem scaledGmdDecode_recovers {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g din erasures radius : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F)
    (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 → din ≤ hammingWt (innerEncode G a))
    (hZeros : n - hammingWt α ≤ erasures)
    (hRadius : 2 * radius < din * (n - (K + g - 1) - erasures))
    (received : Fin n × Fin m → ZMod 2) (sent : C.code)
    (hClose : hammingDist (flatScaledEncoder iso G C α sent) received ≤ radius)
    (outerDecode : (Fin n → Option F) → Option C.code)
    (hOuter : ∀ z : Fin n → Option F,
      (∑ i : Fin n, match z i with | none => 1 | some a => if a ≠ sent.val i then 2 else 0) <
        n - (K + g - 1) → outerDecode z = some sent) :
    scaledGmdDecode iso G C α din radius received outerDecode = some sent :=
  scaledGmdSweep_recovers iso G C α (fun i => gmdHardDecision iso G (fun j => received (i, j)))
    hInner hZeros hRadius received sent hClose
    (fun i a => gmdHardDecision_nearest iso G (fun j => received (i, j)) a) outerDecode hOuter

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``gmdHardDecision, ``gmdHardDecision_nearest, ``scaledGmd_search_bounds,
      ``scaledGmdDecode, ``scaledGmdDecode_recovers] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
