import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Rms

/-! Comparing interval slopes of a complex sequence from a uniform upper bound on second differences. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {a : ℕ} {B : ℝ} {H : ℕ → ℂ}

def increment (H : ℕ → ℂ) (j : ℕ) := H (j+1) - H j

def intervalSlope (H : ℕ → ℂ) (r : ℕ) := (H (r+r) - H r) / r

theorem compare_increment
    (h : ∀ j, a ≤ j → j+2 ≤ n → ‖H (j+2) + H j - H (j+1) - H (j+1)‖ ≤ B)
    (hb : 0 ≤ B) {j : ℕ} (hj : a ≤ j) (hu : j+1 ≤ n) :
    ‖increment H j - increment H a‖ ≤ n * B := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have ht : increment H (a+k) - increment H a =
      ∑ i ∈ range k, (increment H (a+(i+1)) - increment H (a+i)) := by
    rw [sum_range_sub (fun i => increment H (a+i)),Nat.add_zero]
  rw [ht]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => B) ?_).trans ?_)
  · intro i hi
    have := mem_range.mp hi
    convert h (a+i) (by omega) (by omega) using 2
    simp only [increment,← Nat.add_assoc]
    abel
  · rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ n by omega)) hb

theorem compare_slope
    (h : ∀ j, a ≤ j → j+2 ≤ n → ‖H (j+2) + H j - H (j+1) - H (j+1)‖ ≤ B)
    (hb : 0 ≤ B) {r : ℕ} (hr : 0 < r) (ha : a ≤ r) (hu : r+r ≤ n) :
    ‖intervalSlope H r - increment H a‖ ≤ n * B := by
  have ht : ∑ i ∈ range r, (increment H (r+i) - increment H a) =
      H (r+r) - H r - r * increment H a := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    have hh := sum_range_sub (fun i => H (r+i)) r
    simpa only [increment,← Nat.add_assoc,Nat.add_zero] using
      congrArg (fun z => z - r * increment H a) hh
  rw [intervalSlope,div_sub' (Nat.cast_ne_zero.mpr hr.ne'),← ht,norm_div,
    Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (n:ℝ)*B) ?_).trans ?_)
  · intro i hi
    have := mem_range.mp hi
    exact compare_increment h hb (by omega) (by omega)
  · rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

open Lean in
run_cmd do
  for nm in #[``compare_increment,``compare_slope] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
