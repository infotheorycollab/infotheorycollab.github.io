import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Rates
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
open Filter Real
open scoped Topology

theorem msg_pos (t : ℕ) (r : ℝ) : 0 < messages t r := by unfold messages; omega

theorem msg_le (t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (messages t r : ℝ) ≤ 2^((t:ℝ)*r) := by
  rw [messages,Nat.cast_max,Nat.cast_one]
  exact max_le (one_le_rpow (by norm_num) (by positivity)) (Nat.floor_le (by positivity))

theorem unit_margin {r R : ℝ} (h : r < R) :
    ∀ᶠ t : ℕ in atTop, 1+(t:ℝ)*r ≤ (t:ℝ)*R := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(R-r)))] with t ht
  linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp ht]

theorem double_messages {r R : ℝ} (hr : 0 ≤ r) (h : r < R) :
    ∀ᶠ t : ℕ in atTop, 2*messages t r ≤ messages t R := by
  filter_upwards [unit_margin h] with t ht
  apply le_trans _ (le_max_right _ _)
  apply Nat.le_floor
  push_cast
  have hu := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) ht
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one] at hu
  exact (mul_le_mul_of_nonneg_left (msg_le t hr) (by norm_num)).trans hu

theorem exponent_budget {k : ℕ} {r E : ℝ} (hr : 0 ≤ r) (h : (k:ℝ)*r < E) :
    ∀ᶠ t : ℕ in atTop, 2*(2:ℝ)^(-((t:ℝ)*E))*(messages t r : ℝ)^k ≤ 1 := by
  filter_upwards [unit_margin h] with t ht
  have h₂ : 0 < (2:ℝ) := by norm_num
  rw [Real.rpow_neg h₂.le, mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  have hu := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) ht
  rw [Real.rpow_add h₂,Real.rpow_one,mul_left_comm (t:ℝ),mul_comm (k:ℝ),
    Real.rpow_mul_natCast h₂.le] at hu
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (msg_le t hr) k)
    h₂.le).trans hu

open Lean in
run_cmd do
  for n in #[``msg_pos, ``msg_le, ``unit_margin, ``double_messages, ``exponent_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
