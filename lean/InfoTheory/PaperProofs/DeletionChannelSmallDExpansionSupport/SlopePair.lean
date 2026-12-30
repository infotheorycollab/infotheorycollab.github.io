import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CommonSlope

/-! A single sampled increment approximates both tested scales. The two explicit errors are geometric truncation and accumulated second differences. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {L r M : ℕ} {v : Word n → ℂ} {z : ℂ}

def curveError (n L : ℕ) (a : ℝ) :=
  12 * (4*exp (n*a)*n)/2^L +
  2 * ((n:ℝ) * (3 * (4 * exp (n*a) * (n * (12*n * exp (-((3*L:ℕ):ℝ)/1000))))))

theorem near_increment (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    {a : ℝ} (ha : ∀ i, ‖v i‖ ≤ a) (hl : 1000 ≤ L) (hr : L ≤ r)
    (h : 7*r ≤ n) (hm : 6*r-1 ≤ M) (hu : M+1+L ≤ n)
    (hz : ‖z‖ * n ≤ 1/100) (hw : (‖1-tilt z‖ / (1-2*‖tilt z‖))^M ≤ 3) :
    ‖test v (lifted h z) - increment (curve v (tilt z) z M L) (3*L) / (1-z)‖ ≤
      curveError n L a := by
  have hr' : 6 ≤ r := by omega
  have hd : ‖z‖ ≤ (1/100:ℝ)/r := by
    rw [le_div_iff₀ (show 0 < (r:ℝ) by positivity)]
    exact (mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ n by
      exact_mod_cast (show r ≤ n by omega)) (norm_nonneg _)).trans hz
  have ht := (gap_factor hr' hd).1
  have hb := (disk_small hr' hd).2.2.1
  let H := curve v (tilt z) z M L
  let B := 3 * (4 * exp (n*a) * (n * (12*n * exp (-((3*L:ℕ):ℝ)/1000))))
  have h₂ (j) (hj : 3*L ≤ j) (hj' : j+2 ≤ M+1) :
      ‖H (j+2)+H j-H (j+1)-H (j+1)‖ ≤ B :=
    curve_bound hv ha ht hw (hz.trans (by norm_num)) hu (by omega) hj hj'
  have hc : ‖intervalSlope H (3*r) - increment H (3*L)‖ ≤ (n:ℝ)*B :=
    (compare_slope h₂ (by unfold B; positivity) (by omega : 0 < 3*r) (by omega)
      (by omega)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show M+1 ≤ n by omega)) (by unfold B; positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (intervalSlope H (3*r) / (1-z)) _).trans
    (add_le_add (common_slope hv ha hr' hd h hm hr hw) ?_)
  rw [← sub_div,norm_div,div_le_iff₀ (by linarith)]
  change ‖intervalSlope H (3*r) - increment H (3*L)‖ ≤ 2 * ((n:ℝ)*B) * ‖1-z‖
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (n:ℝ)*B by unfold B; positivity)]

theorem paired_error (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    {a : ℝ} (ha : ∀ i, ‖v i‖ ≤ a) (hl : 1000 ≤ L) (h : 7*(L+1) ≤ n)
    (hz : ‖z‖ * n ≤ 1/100) :
    ‖tested v (lifted h z - lifted (show 7*L ≤ n by omega) z)‖ ≤ 2 * curveError n L a := by
  let M := 6*(L+1)-1
  have hd : ‖z‖ ≤ (1/100:ℝ)/(↑(L+1:ℕ)) := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (show ((L+1:ℕ):ℝ) ≤ n by
      exact_mod_cast (show L+1 ≤ n by omega)) (norm_nonneg _)).trans hz
  have hw := (gap_factor (show 6 ≤ L+1 by omega) hd).2
  have hh : M+1+L ≤ n := by unfold M; omega
  have hs := near_increment (M := M) hv ha hl (le_refl L) (by omega : 7*L ≤ n) (by unfold M; omega) hh hz hw
  have ht := near_increment (M := M) hv ha hl (Nat.le_succ L) h le_rfl hh hz hw
  rw [tested_sub,two_mul]
  rw [norm_sub_rev] at hs
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht hs)

open Lean in
run_cmd do
  for nm in #[``near_increment,``paired_error] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
