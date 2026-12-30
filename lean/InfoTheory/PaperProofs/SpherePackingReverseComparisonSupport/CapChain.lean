import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Volume
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.CapIntegral
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Absorption

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real

def cap (n : ℕ) (t : ℝ) := (v (n-1) / v n) * ∫ x in t..1, slice (n-1) x

def elementary (n : ℕ) (t : ℝ) :=
  if t = 0 then (1:ℝ)/2 else
    min (1/2) (v (n-1) / v n * √(1-t^2) / (((n:ℝ)+1)*t)) * (√(1-t^2))^n

theorem cancel_wallis (m : ℕ) : (v m / v (m+1)) * wallis (m+1) = 1 := by
  rw [v_ratio]
  have hp := v_pos m
  have hh := wallis_pos (m+1)
  field_simp

theorem cap_zero (m : ℕ) : cap (m+1) 0 = 1/2 := by
  rw [cap, Nat.add_sub_cancel, half_integral, ← mul_div_assoc, cancel_wallis]

theorem cap_lt_half (m : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    cap (m+1) t < half (m+1) t := by
  rw [cap, Nat.add_sub_cancel]
  apply (mul_lt_mul_of_pos_left (cap_strict ht ht' m)
    (div_pos (v_pos m) (v_pos (m+1)))).trans_eq
  unfold half
  linear_combination ((√(1-t^2))^(m+1)/2) * cancel_wallis m

theorem cap_chain (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    cap (m+1) t ≤ elementary (m+1) t ∧ elementary (m+1) t ≤ half (m+1) t := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [cap_zero, elementary, half]
  rw [elementary, if_neg ht.ne', Nat.add_sub_cancel, min_mul_of_nonneg _ _
    (by positivity : 0 ≤ (√(1-t^2))^(m+1))]
  have he : (1:ℝ)/2 * (√(1-t^2))^(m+1) = half (m+1) t := by unfold half; ring
  rw [he]
  refine ⟨le_min (cap_lt_half m ht ht').le ?_, min_le_left _ _⟩
  rw [cap, Nat.add_sub_cancel]
  apply (mul_le_mul_of_nonneg_left (cap_weight ht ht' m)
    (div_pos (v_pos m) (v_pos (m+1))).le).trans_eq
  push_cast
  rw [pow_succ (√(1-t^2)) (m+1)]
  ring

open Lean in
run_cmd do
  for result in [``cancel_wallis, ``cap_zero, ``cap_lt_half, ``cap_chain] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
