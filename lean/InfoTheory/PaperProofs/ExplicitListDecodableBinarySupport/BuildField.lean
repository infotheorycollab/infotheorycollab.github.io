import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildRows
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodePackage

/-! A primitive element supplies the distinct evaluation points; the
folded symbols have exactly the required number of bits. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Decode InfoTheory.PaperProofs.CssStabilizerGvBarriers
open scoped Classical

variable {b W K n : ℕ} {F : Type} [Field F] [Fintype F]

lemma powers (h : n < Fintype.card F) :
    ∃ γ : F, γ ≠ 0 ∧ Function.Injective (fun i : Fin n => γ^i.val) := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Fˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units] at hg
  refine ⟨g,g.ne_zero,?_⟩
  intro i j e
  have he : g^i.val = g^j.val := Units.ext (by simpa using e)
  have hi : i.val < orderOf g := by rw [hg];omega
  have hj : j.val < orderOf g := by rw [hg];omega
  exact Fin.ext (pow_injOn_Iio_orderOf hi hj he)

lemma symbol_card (hf : Fintype.card F = 2^b) (W : ℕ) :
    Fintype.card (Fin W → F) = 2^(b*W) := by
  rw [Fintype.card_fun,Fintype.card_fin,hf,pow_mul]

lemma symbol (hf : Fintype.card F = 2^b) (W : ℕ) :
    Nonempty ((Fin W → F) ≃ BitVector (W*b)) :=
  symbol_equiv (by rw [symbol_card hf,Nat.mul_comm])

lemma letter_field (b : ℕ) (hb : 0 < b) :
    ∃ (F : Type) (_ : Field F) (ff : Fintype F), @Fintype.card F ff = 2^b := by
  let F := GaloisField 2 b
  let : Fintype F := Fintype.ofFinite _
  exact ⟨F,inferInstance,inferInstance,by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card 2 b hb.ne'⟩

open Lean in
run_cmd do
  for n in #[``powers, ``symbol_card, ``symbol, ``letter_field] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
