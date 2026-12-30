import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeFamily
import Mathlib.FieldTheory.Finite.GaloisField

/-! A common interface for the random outer choices and the conditional
explicit outer family. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open InfoTheory.PaperProofs.CssStabilizerGvBarriers Mesh
open scoped Classical

variable {J m N : ℕ} {p δ : ℝ} {D : Piece p}

def Available (D : Piece p) (δ : ℝ) (J m N B H : ℕ) : Prop :=
  ∃ (A C : Type) (fc : Fintype C) (E : A ≃ BitVector (span m D))
    (X : C → Fin N → A) (g : Fin D.scheme.n → ℕ),
      @Fintype.card C fc = B ∧ Function.Injective X ∧ (∀ i, g i ≤ D.g N i) ∧
      Nonempty (Recovery X (D.cap m (dim m D.e) J δ) g H)

lemma symbol_equiv {w : ℕ} {F : Type} [Fintype F] (hf : Fintype.card F = 2^w) :
    Nonempty (F ≃ BitVector w) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp [BitVector,hf,ZMod.card]

def perPass (lin : Bool) (w : ℕ) : ℕ :=
  if lin then (2^w)^(2^w-1) else 2^w-1

lemma random_available (h : Active D δ J m N) (lin : Bool) :
    Available D δ J m N (D.total (span m D) N) (perPass lin (span m D)) := by
  let w := span m D
  let F := GaloisField 2 w
  let : Fintype F := Fintype.ofFinite _
  have hf : Fintype.card F = 2^w := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 w h.large.width.ne'
  obtain ⟨E⟩ := symbol_equiv hf
  cases lin
  · obtain ⟨X,hX,ha⟩ := Mesh.Ready.nonlinear h F hf
    exact ⟨F,Fin (D.total w N),inferInstance,E,X,D.g N,Fintype.card_fin _,hX,
      fun _ => le_rfl,⟨exhaustive X _ _ ha⟩⟩
  · obtain ⟨X,hX,ha⟩ := Mesh.Ready.linear h F hf
    refine ⟨F,Messages F D.rate N,inferInstance,E,X,D.g N,?_,hX,
      fun _ => le_rfl,⟨exhaustive X _ _ ha⟩⟩
    change Fintype.card (Fin ⌊D.rate*N⌋₊ → F) = _
    rw [Fintype.card_fun,Fintype.card_fin,hf]
    rfl

open Lean in
run_cmd do
  for n in #[``Available, ``symbol_equiv, ``perPass, ``random_available] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
