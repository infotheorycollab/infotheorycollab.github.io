import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Sample
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {α β : Type} [Fintype α] [Fintype β]

abbrev Column (α β : Type) := (α → Fin 2) × (β → Fin 2)

def signBit (x y : Fin 2) : ℝ := if x = y then -1 else 1

def tailFactor (γ : ℝ) (x y : Fin 2) := exp (2*γ*signBit x y-4*γ^2)

def tilt (γ : ℝ) (x y u v : Fin 2) : ℝ :=
  if x.val + y.val = u.val + v.val then (2:ℝ)^(γ-signBit x y/2) else 0

def matchBit (x y : Fin 2) : ℝ := if x = y then 1 else 0

theorem avg_bits (f : Fin 2 → ℝ) : avg f = (f 0 + f 1)/2 := by
  simp [avg,Fin.sum_univ_two]

theorem avg_match : avg (fun i => avg (matchBit i)) = 1/2 := by
  norm_num [avg_bits,matchBit]

theorem avg_tail (γ : ℝ) :
    avg (fun i => avg (tailFactor γ i)) ≤ exp (-2*γ^2) := by
  have h : exp (-4*γ^2) * cosh (2*γ) ≤ exp (-2*γ^2) := by
    apply le_trans (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (exp_pos _).le)
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  apply le_trans _ h
  apply le_of_eq
  simp only [avg_bits,tailFactor,signBit]
  norm_num [exp_sub,cosh_eq,exp_neg]
  ring

theorem avg_tilt (γ : ℝ) :
    avg (fun x => avg (fun u => avg (fun y => avg (tilt γ x y u)))) =
      (2:ℝ)^(γ-3/2) := by
  have h₁ : (2:ℝ)^(γ-(-1)/2) = 4*2^(γ-3/2) := by
    rw [show γ-(-1)/2 = 2+(γ-3/2) by ring,rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  have h₂ : (2:ℝ)^(γ-1/2) = 2*2^(γ-3/2) := by
    rw [show γ-1/2 = 1+(γ-3/2) by ring,rpow_add (by norm_num : (0:ℝ)<2),rpow_one]
  have h₃ : (2:ℝ)^(γ+1/2) = 4*2^(γ-3/2) := by
    rw [show γ+1/2 = γ-(-1)/2 by ring,h₁]
  norm_num [avg_bits,tilt,signBit,h₁,h₂,h₃]
  ring_nf
  all_goals
    rw [show (1:ℝ)/2+γ = 2+(-3/2+γ) by ring,rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
    ring

open Lean in
run_cmd do
  for n in #[``Column, ``signBit, ``tailFactor, ``tilt, ``matchBit, ``avg_bits, ``avg_match, ``avg_tail, ``avg_tilt] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
