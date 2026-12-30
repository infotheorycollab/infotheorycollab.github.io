import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Face
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Fin
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

def H (x : Bell) : ℝ := -(x.a*log x.a + x.b*log x.b + x.c*log x.c + x.d*log x.d) / log 2
def reward (x : Bell) := max 0 (1-x.H)
def payoff (x : Bell) (n : ℕ) :=
  (∏ i ∈ Finset.range n, (step^[i] x).success / 2) * (step^[n] x).reward

def yieldRate (x : Bell) : ℝ := ⨆ n : ℕ, x.payoff n

variable {x : Bell}

theorem upper (h : x.simplex) : x.success ≤ 1 := by
  have hs := square_form h
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  nlinarith [mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd),
    show (x.a+x.b+x.c+x.d)^2 = 1 by rw [he]; norm_num]

theorem H_nonneg (h : x.simplex) : 0 ≤ x.H := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply neg_nonneg.mpr
  have aux (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) : a*log a ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha hb)
  exact add_nonpos (add_nonpos (add_nonpos (aux _ ha (by linarith)) (aux _ hb (by linarith)))
    (aux _ hc (by linarith))) (aux _ hd (by linarith))

@[simp] theorem payoff_zero (x : Bell) : x.payoff 0 = x.reward := by simp [payoff]

theorem payoff_succ (x : Bell) (n : ℕ) :
    x.payoff (n+1) = (x.success/2) * x.step.payoff n := by
  simp only [payoff,Finset.prod_range_succ',Function.iterate_succ_apply,
    Function.iterate_zero_apply]
  ring

theorem payoff_bounds (h : x.simplex) (n : ℕ) : 0 ≤ x.payoff n ∧ x.payoff n ≤ 1 := by
  induction n generalizing x with
  | zero =>
    rw [payoff_zero,reward]
    exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith [H_nonneg h])⟩
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih (step_simplex h)
    have he : 0 ≤ x.success/2 := by linarith [lower h]
    rw [payoff_succ]
    exact ⟨mul_nonneg he hp, (mul_le_mul_of_nonneg_left hq he).trans (by linarith [upper h])⟩

theorem payoff_le (h : x.simplex) (n : ℕ) : x.payoff n ≤ x.yieldRate :=
  le_ciSup (f := x.payoff) ⟨1,by rintro _ ⟨i,rfl⟩; exact (payoff_bounds h i).2⟩ n

theorem yield_bounds (h : x.simplex) : 0 ≤ x.yieldRate ∧ x.yieldRate ≤ 1 :=
  ⟨(payoff_bounds h 0).1.trans (payoff_le h 0), ciSup_le (fun n => (payoff_bounds h n).2)⟩

theorem continue_le (h : x.simplex) : x.success / 2 * x.step.yieldRate ≤ x.yieldRate := by
  have he : 0 < x.success / 2 := by linarith [lower h]
  rw [mul_comm,← le_div_iff₀ he]
  refine ciSup_le fun n => (le_div_iff₀ he).mpr ?_
  rw [mul_comm,← payoff_succ]
  exact payoff_le h _

theorem continue_eq (h : x.simplex) (hh : 1 ≤ x.H) :
    x.yieldRate = x.success / 2 * x.step.yieldRate := by
  have he : 0 ≤ x.success / 2 := by linarith [lower h]
  apply le_antisymm _ (continue_le h)
  refine ciSup_le fun n => ?_
  cases n with
  | zero =>
    rw [payoff_zero,reward,max_eq_left (by linarith : 1-x.H ≤ 0)]
    exact mul_nonneg he (yield_bounds (step_simplex h)).1
  | succ n =>
    rw [payoff_succ]
    exact mul_le_mul_of_nonneg_left (payoff_le (step_simplex h) n) he

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.upper, ``Bell.H_nonneg, ``Bell.payoff_zero, ``Bell.payoff_succ, ``Bell.payoff_bounds, ``Bell.payoff_le, ``Bell.yield_bounds, ``Bell.continue_le, ``Bell.continue_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
