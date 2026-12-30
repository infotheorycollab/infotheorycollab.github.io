import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Scale
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.RateLimit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
open Filter Real
open scoped Topology

theorem floor_lower (R : ℝ) : LowerRate (fun t => messages t R) R := by
  intro u hu
  filter_upwards [slack 2 hu] with t ht
  have h := rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) ht
  rw [rpow_add (by norm_num : (0:ℝ)<2),show (2:ℝ)^(2:ℝ) = 4 by norm_num,
    mul_comm R] at h
  have h₀ : (1:ℝ) ≤ messages t R := by exact_mod_cast (le_max_left 1 _ :
    1 ≤ messages t R)
  have h₁ : (2:ℝ)^(t*R) < (messages t R:ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (by gcongr; exact le_max_right _ _)
  linarith

theorem floor_square_lower (R : ℝ) :
    LowerRate (fun t => (messages t R)^2) (2*R) := by
  intro u hu
  filter_upwards [floor_lower R (u/2) (by linarith)] with t ht
  have hs := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show u/2*(t:ℝ)*((2:ℕ):ℝ) = u*t by push_cast; ring] at hs
  rw [Nat.cast_pow]
  linarith only [hs,show 0 < (2:ℝ)^(u*t) by positivity]

theorem strong_limit {R δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ t : ℕ in atTop, δ*(messages t R:ℝ)^2 ≤ 2^t) : R ≤ 1/2 := by
  by_contra! hh
  obtain ⟨u,hu,hu'⟩ := exists_between (show 1 < 2*R by linarith)
  obtain ⟨t,ht,hf,hs⟩ := (h.and ((floor_square_lower R u hu').and
    (slack (logb 2 δ⁻¹) hu))).exists
  have he := rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) hs
  rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_logb (by norm_num) (by norm_num)
    (by positivity),one_mul,rpow_natCast] at he
  rw [inv_mul_le_iff₀ hd] at he
  rw [Nat.cast_pow] at hf
  linarith only [ht,he,mul_le_mul_of_nonneg_left hf hd.le,show 0 < (2:ℝ)^t by positivity]

open Lean in
run_cmd do
  for n in #[``floor_lower, ``floor_square_lower, ``strong_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
