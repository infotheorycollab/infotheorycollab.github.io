import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedIncidence
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedSpectrum
import Mathlib.LinearAlgebra.Matrix.Dual

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {a m d : ℕ}

def encoder (r : Fin m → BitVector a) : BitVector a →ₗ[ZMod 2] BitVector m :=
  LinearMap.pi fun i => dotProductEquiv (ZMod 2) (Fin a) (r i)

lemma row_apply (r : Fin m → BitVector a) (x : BitVector a) (j : Fin m) :
    encoder r x j = r j ⬝ᵥ x := rfl

def accepts (x : Fin d → BitVector a) (y : BitVector d) (r : BitVector a) : Bool :=
  decide (∀ i, r ⬝ᵥ x i = y i)

lemma accepts_iff (x : Fin d → BitVector a) (y : BitVector d) (r : BitVector a) :
    accepts x y r ↔ ∀ i, r ⬝ᵥ x i = y i := by simp [accepts]

def validRows (x : Fin d → BitVector a) : ℕ :=
  ∑ r, if accepts x 0 r then 1 else 0

lemma row_count {x : Fin d → BitVector a} (hx : LinearIndependent (ZMod 2) x)
    (y : BitVector d) : (∑ r, if accepts x y r then 1 else 0) = validRows x := by
  obtain ⟨L,hL⟩ := restrict_surj (W:=ZMod 2) hx y
  obtain ⟨v,rfl⟩ := (dotProductEquiv (ZMod 2) (Fin a)).surjective L
  have hv (i : Fin d) : v ⬝ᵥ x i = y i := congrFun hL i
  rw [← Equiv.sum_comp (Equiv.addRight v)]
  apply Finset.sum_congr rfl
  intro r _
  simp [accepts,add_dotProduct,hv]

lemma row_size {x : Fin d → BitVector a} (hx : LinearIndependent (ZMod 2) x) :
    (validRows x:ℝ) * 2^d = 2^a := by
  let E := dotProductEquiv (ZMod 2) (Fin a)
  let maps : Fintype (BitVector a →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofEquiv (BitVector a) E.toEquiv
  have h := tuple_count (W:=ZMod 2) hx
  rw [← Equiv.sum_comp E.toEquiv,Fintype.card_congr E.toEquiv.symm,
    binary_card,ZMod.card] at h
  simpa [validRows,accepts,E] using h


open Lean in
run_cmd do
  for n in #[``row_apply, ``accepts_iff, ``row_count, ``row_size] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
