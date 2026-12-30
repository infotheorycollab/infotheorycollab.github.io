import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedEvents
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedVolume
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedIndependent

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {a m J : ℕ}

/-- Each pass specifies a prefix subspace and a normalized radius. -/
structure Pass (a m : ℕ) where
  V : BitSubspace a
  t : ℝ

def bits : ZMod 2 ≃ Fin 2 := Equiv.refl _

def showBits (x : BitVector m) : Fin m → Fin 2 := fun i => bits (x i)
def readBits (x : Fin m → Fin 2) : BitVector m := fun i => bits.symm (x i)

lemma output_id (x : BitVector m) : readBits (showBits x) = x := by
  ext i
  exact bits.symm_apply_apply (x i)

def targets (P : Pass a m) (y : Fin m → Fin 2) := Known.hammingBall y ⌊P.t*m⌋₊

def inputs (P : Pass a m) (J : ℕ) : Finset (Fin J → BitVector a) :=
  ((Fintype.piFinset fun _ : Fin J => (P.V : Set (BitVector a)).toFinset)).filter
    (fun x => LinearIndependent (ZMod 2) x)

lemma inputs_iff {P : Pass a m} {x : Fin J → BitVector a} :
    x ∈ inputs P J ↔ (∀ i, x i ∈ P.V) ∧ LinearIndependent (ZMod 2) x := by
  simp [inputs]

abbrev Config (P : Pass a m) (J : ℕ) :=
  (inputs P J) × (Σ y : Fin m → Fin 2, Fin J → (targets P y))

def badEvent (P : Pass a m) (z : Config P J) : Event a m where
  degree := J
  x := z.1.1
  indep := (inputs_iff.mp z.1.2).2
  y i := readBits (z.2.2 i).1

def localSet (G : BitVector a →ₗ[ZMod 2] BitVector m) (U : BitSubspace a)
    (t : ℝ) (y : Fin m → Fin 2) :=
  (U : Set (BitVector a)).toFinset.filter
    (fun x => showBits (G x) ∈ Known.hammingBall y ⌊t*m⌋₊)

lemma list_limit (P : Pass a m) (r : Fin m → BitVector a)
    (h : ∀ z : Config P J, ¬ (badEvent P z).matches r) (y : Fin m → Fin 2) :
    (localSet (encoder r) P.V P.t y).card ≤ 2^(J-1) := by
  by_contra! hh
  obtain ⟨x,hx,hi⟩ := large_independent (F:=ZMod 2) (d:=J) (localSet (encoder r) P.V P.t y) (by rw [ZMod.card]; exact hh)
  have he (i : Fin J) : x i ∈ P.V ∧ showBits (encoder r (x i)) ∈ targets P y := by
    simpa [localSet,targets] using hx i
  let z : Config P J := (⟨x,inputs_iff.mpr ⟨fun i => (he i).1,hi⟩⟩,
    ⟨y,fun i => ⟨_,(he i).2⟩⟩)
  exact h z (fun i => (output_id (encoder r (x i))).symm)


open Lean in
run_cmd do
  for n in #[``output_id, ``inputs_iff, ``list_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
