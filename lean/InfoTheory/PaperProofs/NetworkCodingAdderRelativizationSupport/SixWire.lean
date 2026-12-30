import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Transit
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Networks
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

variable (X Y : Msg 3 M → Bits t) (Z : Msg 3 M → Packet t)

def starWire (x : Msg 3 M) (u v : Fin 6) : ℕ :=
  if star.adj u v then
    if u = 0 then pack (X x) else
    if u = 1 then pack (Y x) else
    if u = 3 ∨ v = 3 then pack (Z x).1 else pack (Z x).2
  else 0

theorem star_off (x : Msg 3 M) (u v : Fin 6) (h : ¬active star u v) :
    starWire X Y Z x u v = 0 := by
  have hi : ∀ i j, star.adj i j = true → active star i j := by unfold active; decide
  exact if_neg (fun he => h (hi u v he))

theorem star_fit (x : Msg 3 M) (u v : Fin 6) :
    starWire X Y Z x u v < units 6 t u v := by
  unfold starWire units
  split_ifs <;> first | exact pack_lt _ | positivity

theorem star_causal
    (hx : ∀ x y : Msg 3 M, x 0 = y 0 → x 1 = y 1 → X x = X y)
    (hy : ∀ x y : Msg 3 M, x 2 = y 2 → Y x = Y y) (hz : Effect X Y Z)
    (x y : Msg 3 M) (u : Fin 6) (h : view star (starWire X Y Z) u x y) (v : Fin 6) :
    starWire X Y Z x u v = starWire X Y Z y u v := by
  fin_cases u
  · simp [starWire,hx x y (h.2 0 rfl) (h.2 1 rfl)]
  · simp [starWire,hy x y (h.2 2 rfl)]
  · have h₁ : pack (X x) = pack (X y) := h.1 0
    have h₂ : pack (Y x) = pack (Y y) := h.1 1
    have he := hz x y (pack_injective t h₁) (pack_injective t h₂)
    simp [starWire,he]
  · have h₁ : pack (Z x).1 = pack (Z y).1 := h.1 2
    simp [starWire,h₁]
  · have h₂ : pack (Z x).2 = pack (Z y).2 := h.1 2
    by_cases hv : v = 3
    · subst v; rfl
    simp [starWire,h₂,hv]
  · have hh : ∀ v, star.adj 5 v = false := by decide
    simp [starWire,hh]

open Lean in
run_cmd do
  for n in #[``starWire, ``star_off, ``star_fit, ``star_causal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
