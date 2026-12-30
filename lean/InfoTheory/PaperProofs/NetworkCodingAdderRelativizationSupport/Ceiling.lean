import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Outer
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Product
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {t : ℕ} {α β : Type} {u v : ℝ}

variable {P Q : ℕ}

theorem finite_ceiling [NeZero Q] (external : AKKN) (ht : 0 < t)
    {f : Fin P → Bits t} {g : Fin Q → Bits t} {S : Finset (Fin P × Fin Q)}
    (h : Resolves f g S) (hu : u ≤ 1) (hv : 0 ≤ v)
    (hp : 2*(2:ℝ)^(u*t) ≤ P) (hq : (2:ℝ)^(v*t) ≤ Q)
    (he : 4*(Sᶜ.card : ℝ)*2^(v*t) ≤ (Q:ℝ)*P) :
    v ≤ 0.4228 + √(1-u) := by
  let m := ⌈(2:ℝ)^(v*t)⌉₊
  have hm : m ≤ Q := Nat.ceil_le.mpr hq
  have hb : (m:ℝ) ≤ 2*2^(v*t) := by
    have h₁ : 1 ≤ (2:ℝ)^(v*t) := one_le_rpow (by norm_num) (by positivity)
    have h₂ : (m:ℝ) < 2^(v*t)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hc : 2*(Sᶜ.card*m) ≤ Q*P := by
    have hl := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) Sᶜ.card)
    have hh : 2*((Sᶜ.card:ℝ)*m) ≤ (Q:ℝ)*P := by linarith
    exact_mod_cast hh
  obtain ⟨A,B,ha,hB,hs⟩ := unequal S hm hc
  refine rectangle_bound external ht h hs hu ?_ ?_
  · have h₀ : (P:ℝ) ≤ 2*A.card := by exact_mod_cast (show P ≤ 2*A.card by omega)
    linarith
  rw [hB]
  exact Nat.le_ceil _

open Lean in
run_cmd do
  for n in #[``finite_ceiling] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
