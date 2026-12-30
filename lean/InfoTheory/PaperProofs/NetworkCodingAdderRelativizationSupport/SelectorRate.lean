import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Scale
import Mathlib.Analysis.SpecificLimits.Normed
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
open Filter Real
open scoped Topology

theorem linear_budget {a r R : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (h : r < R) :
    ∀ᶠ t : ℕ in atTop, a*t*(messages t r : ℝ) ≤ messages t R := by
  have hp : 1 < (2:ℝ)^(R-r) := one_lt_rpow (by norm_num) (sub_pos.mpr h)
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 1 hp).eventually
    (gt_mem_nhds (show (0:ℝ) < (2*a)⁻¹ by positivity)),
    unit_margin (show 0 < R by linarith)] with t ht hu
  simp only [pow_one] at ht
  have hk : 2*a*t ≤ ((2:ℝ)^(R-r))^t := by
    have he := (div_lt_iff₀ (by positivity : 0 < ((2:ℝ)^(R-r))^t)).mp
      (show (t:ℝ)/((2:ℝ)^(R-r))^t < (2*a)⁻¹ from ht)
    rw [← div_eq_inv_mul,lt_div_iff₀ (by positivity)] at he
    linarith
  have h₂ : (0:ℝ)<2 := by norm_num
  have hs := mul_le_mul hk (msg_le t hr) (by positivity) (by positivity)
  rw [← rpow_mul_natCast h₂.le,← rpow_add h₂,show (R-r)*(t:ℝ)+t*r = t*R by ring] at hs
  have hn : 1+(t:ℝ)*0 ≤ t*R := hu
  have hm : 2 ≤ (2:ℝ)^(t*R) := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) hn
  have hf : (2:ℝ)^(t*R) < (messages t R:ℝ)+1 :=
    (Nat.lt_floor_add_one _).trans_le (by gcongr; exact le_max_right _ _)
  linarith

open Lean in
run_cmd do
  for n in #[``linear_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
