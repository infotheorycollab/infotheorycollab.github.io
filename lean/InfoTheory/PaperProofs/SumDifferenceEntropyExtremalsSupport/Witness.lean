import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Rates
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Length
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open Filter
open scoped Classical

structure Witness (s : Bool) (N : ℕ) (ε V W : ℝ) where
  A : Finset ℤ
  B : Finset ℤ
  size : A.card = N
  interval : ∀ z ∈ A, 0 ≤ z ∧ (z:ℝ) ≤ exp (log N * (2+ε))
  inside : B ⊆ oppositeSet A s
  unique : Rare A (ε/log N) (ambiguous A s)
  typical : Rare A (ε/log N) (fun p => label (!s) p ∉ B)
  small : (B.card:ℝ) ≤ exp (log N * (1+V))
  full : ((oppositeSet A s).card:ℝ) ≤ exp (log N * (1+W))

def Achieves (s : Bool) (V W : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Nonempty (Witness s N ε V W)

theorem rare_increase {A : Finset ℤ} {a b : ℝ} {p : ℤ × ℤ → Prop}
    (h : Rare A a p) (he : a ≤ b) : Rare A b p :=
  fun x hx => (h x hx).trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem eventually_rows {r ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 1 < (N:ℝ) → Window r n N →
      8/((n:ℝ)+1)^2 ≤ ε/log N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*r/ε))] with n hn
  intro N hN h
  rw [div_le_div_iff₀ (by positivity) (log_pos hN)]
  have h₁ : 8*r ≤ (n:ℝ)*ε := (div_le_iff₀ he).mp hn
  have h₂ : 8*r ≤ ((n:ℝ)+1)*ε := by linarith
  linarith only [h.log_bounds.2,mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ (n:ℝ)+1)]

open Lean in
run_cmd do
  for n in #[``Achieves, ``rare_increase, ``eventually_rows] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
