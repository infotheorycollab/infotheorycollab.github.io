import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BadBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exponential absorption of the bad event. Use the unnormalized
entropy tangent inequality to avoid optimizing a partition function. -/
noncomputable section
open Finset Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

theorem tilted_atom {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (z : ℝ) :
    p - q + (z*p - exp z*q + q) ≤ p * log (p/q) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simp only [zero_mul, mul_zero]; linarith [mul_pos (exp_pos z) hq]
  have hh := log_le_sub_one_of_pos (show 0 < exp z * q / p by positivity)
  rw [log_div (by positivity) h.ne', log_mul (exp_pos z).ne' hq.ne', log_exp] at hh
  have hl := mul_le_mul_of_nonneg_right hh h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hl
  rw [log_div h.ne' hq.ne']
  linarith

theorem event_divergence {ι : Type*} [Fintype ι] (D : Finset ι)
    (P Q : ι → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (hn : ∑ x, P x = 1) (hm : ∑ x, Q x = 1) (z : ℝ) :
    z * (∑ x ∈ D, P x) - exp z * (∑ x ∈ D, Q x) ≤
      ∑ x, P x * log (P x / Q x) := by
  classical
  have h (x : ι) : P x - Q x + (if x ∈ D then z * P x - exp z * Q x else 0) ≤
      P x * log (P x / Q x) := by
    split
    · linarith [tilted_atom (hp x) (hq x) z, hq x]
    · simpa using tilted_atom (hp x) (hq x) 0
  have hh := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib, sum_sub_distrib, hn, hm, sub_self, zero_add, ← sum_filter,
      show univ.filter (fun x => x ∈ D) = D by ext; simp,
      sum_sub_distrib, ← mul_sum, ← mul_sum] at hh
  exact hh

theorem bad_reference {L : ℕ} (Q : Word L → ℝ) (hl : 4 ≤ L)
    (hb : ∀ x, Q x ≤ 2 / 2^L) :
    (∑ x ∈ badWords L, Q x) ≤ exp (-(L:ℝ)/4) := by
  have hf := bad_probability L
  have hh : 2 ≤ exp ((L:ℝ)/4) := by
    have hn : (4:ℝ) ≤ L := by exact_mod_cast hl
    linarith [add_one_le_exp ((L:ℝ)/4)]
  calc
    _ ≤ ∑ _x ∈ badWords L, (2:ℝ)/2^L := sum_le_sum (fun x _ => hb x)
    _ = 2 * ((badWords L).card / (2:ℝ)^L) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ exp ((L:ℝ)/4) * exp (-2 * (1/4:ℝ) * L) :=
      mul_le_mul hh hf (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem bad_divergence {L : ℕ} (P Q : Word L → ℝ) (hl : 4 ≤ L)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (hn : ∑ x, P x = 1) (hm : ∑ x, Q x = 1) (hb : ∀ x, Q x ≤ 2 / 2^L) :
    (L:ℝ)/8 * (∑ x ∈ badWords L, P x) - exp (-(L:ℝ)/8) ≤
      ∑ x, P x * log (P x / Q x) := by
  apply le_trans _ (event_divergence (badWords L) P Q hp hq hn hm ((L:ℝ)/8))
  apply sub_le_sub_left
  refine (mul_le_mul_of_nonneg_left (bad_reference Q hl hb) (exp_pos _).le).trans ?_
  rw [← exp_add, show (L:ℝ)/8 + -L/4 = -(L:ℝ)/8 by ring]

open Lean in
run_cmd do
  for nm in #[``tilted_atom, ``event_divergence, ``bad_reference, ``bad_divergence] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
