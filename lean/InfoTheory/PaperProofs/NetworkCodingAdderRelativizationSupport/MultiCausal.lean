import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.EightWire
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

variable {on : Bool} {c : ℝ}
variable (A : Fin M × Fin M → Bits t) (B : Fin M → Bits t)
variable (J : Msg 3 M → ℕ) (X Y : Msg 3 M → Bits t) (Z : Msg 3 M → Packet t)

theorem multi_causal (ha : Function.Injective A) (hb : Function.Injective B)
    (hj : on = false → ∀ x y, J x = J y)
    (hx : ∀ x y : Msg 3 M, leftPair x = leftPair y → J x = J y → X x = X y)
    (hy : ∀ x y : Msg 3 M, x 2 = y 2 → Y x = Y y) (hz : Effect X Y Z)
    (x y : Msg 3 M) (u : Fin 8) (h : view (coordinated on) (multiWire A B J X Y Z on) u x y)
    (v : Fin 8) : multiWire A B J X Y Z on x u v = multiWire A B J X Y Z on y u v := by
  fin_cases u
  · have he : leftPair x = leftPair y := Prod.ext (h.2 0 rfl) (h.2 1 rfl)
    simp [multiWire,he]
  · have he : x 2 = y 2 := h.2 2 rfl
    simp [multiWire,he,hy x y he]
  · have h₁ : pack (A (leftPair x)) = pack (A (leftPair y)) := h.1 0
    have h₂ : pack (B (x 2)) = pack (B (y 2)) := h.1 1
    have he : x = y := (tuple M).injective
      (Prod.ext (ha (pack_injective t h₁)) (hb (pack_injective t h₂)))
    rw [he]
  · have h₁ : pack (A (leftPair x)) = pack (A (leftPair y)) := h.1 0
    have h₂ : J x = J y := by
      cases on
      · exact hj rfl x y
      exact h.1 2
    simp [multiWire,hx x y (ha (pack_injective t h₁)) h₂]
  · have h₁ : pack (X x) = pack (X y) := h.1 3
    have h₂ : pack (Y x) = pack (Y y) := h.1 1
    simp [multiWire,hz x y (pack_injective t h₁) (pack_injective t h₂)]
  · have h₁ : pack (Z x).1 = pack (Z y).1 := h.1 4
    simp [multiWire,h₁]
  · have h₂ : pack (Z x).2 = pack (Z y).2 := h.1 4
    by_cases hv : v = 5
    · subst v; cases on <;> rfl
    simp [multiWire,h₂,hv]
  · have hh : ∀ j, (coordinated on).adj 7 j = false := by cases on <;> decide
    simp [multiWire,hh]

open Lean in
run_cmd do
  for n in #[``multi_causal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
