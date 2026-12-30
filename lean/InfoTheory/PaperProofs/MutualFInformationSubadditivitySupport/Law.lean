import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



/-- A finite input law. Zero prior masses are allowed. -/
structure Law (X : Type) [Fintype X] where
  w : X → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]


namespace Law
variable (p : Law X)

def E (f : X → ℝ) := ∑ x, p.w x * f x

theorem pos : ∃ x, 0 < p.w x := by
  by_contra! h
  have e := Finset.sum_eq_zero (s := Finset.univ) fun x _ => (h x).antisymm (p.nn x)
  rw [p.total] at e
  norm_num at e

@[simp] theorem const (u : ℝ) : p.E (fun _ => u) = u := by
  rw [E, ← Finset.sum_mul, p.total, one_mul]

theorem congr {f g : X → ℝ} (h : ∀ x, 0 < p.w x → f x = g x) : p.E f = p.E g := by
  apply Finset.sum_congr rfl
  intro x _
  rcases (p.nn x).eq_or_lt with e|e
  · simp [← e]
  · rw [h x e]

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : p.E f ≤ p.E g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nn x)

theorem nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.E f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (p.nn x) (h x)

theorem term {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (x : X) : p.w x*f x ≤ p.E f :=
  Finset.single_le_sum (f := fun i => p.w i * f i)
    (fun i _ => mul_nonneg (p.nn i) (h i)) (Finset.mem_univ x)

theorem positive {f : X → ℝ} (h : ∀ x, 0 < f x) : 0 < p.E f := by
  obtain ⟨x,hx⟩ := p.pos
  exact lt_of_lt_of_le (mul_pos hx (h x)) (p.term (fun i => (h i).le) x)

theorem add (f g : X → ℝ) : p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp [E,mul_add,Finset.sum_add_distrib]

theorem sub (f g : X → ℝ) : p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp [E,mul_sub,Finset.sum_sub_distrib]

theorem mul (a : ℝ) (f : X → ℝ) : p.E (fun x => a*f x) = a*p.E f := by
  simp only [E, Finset.mul_sum, mul_left_comm]

theorem mul' (f : X → ℝ) (a : ℝ) : p.E (fun x => f x*a) = p.E f*a := by
  simp only [E, Finset.sum_mul, mul_assoc]

theorem div (f : X → ℝ) (a : ℝ) : p.E (fun x => f x/a) = p.E f/a := by
  simp only [div_eq_mul_inv, p.mul']

theorem comm (r : Law Y) (f : X → Y → ℝ) :
    p.E (fun x => r.E (f x)) = r.E (fun y => p.E (fun x => f x y)) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

end Law

open Lean in
run_cmd do
  for n in #[``Law.E, ``Law.pos, ``Law.const, ``Law.congr, ``Law.mono, ``Law.nonneg, ``Law.term, ``Law.positive, ``Law.add, ``Law.sub, ``Law.mul, ``Law.mul', ``Law.div, ``Law.comm] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
