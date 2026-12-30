import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.SelectorRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
open Filter Real
open scoped Topology

theorem link_budget {c : ℝ} (hc : 0 < c) : ∀ᶠ t : ℕ in atTop, 2*t ≤ messages t c := by
  filter_upwards [linear_budget (a := 2) (by norm_num) le_rfl hc] with t h
  have hm : (1:ℝ) ≤ messages t 0 := by exact_mod_cast (msg_pos t 0 : 1 ≤ _)
  have hu : 2*(t:ℝ) ≤ messages t c := (le_mul_of_one_le_right (by positivity) hm).trans h
  exact_mod_cast hu

theorem bin_budget {r R : ℝ} (hr : 0 ≤ r) (h : r < R) :
    ∀ᶠ t : ℕ in atTop, messages t r ^ 2 * (2*t) ≤ messages t R ^ 2 := by
  filter_upwards [linear_budget (a := 2) (by norm_num) hr h,eventually_gt_atTop 0] with t ht hp
  have hu : 2*t*messages t r ≤ messages t R := by exact_mod_cast ht
  calc
    _ ≤ messages t r ^ 2 * (2*t)^2 := by
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    _ = (2*t*messages t r)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hu _

theorem union_budget {n : ℕ} (h : n^2 ≤ 2^t) (ht : 0 < t) :
    (n:ℝ)^3*(1/2)^(2*t) < 1 := by
  have ha : (n:ℝ)^2 ≤ 2^t := by exact_mod_cast h
  have hb : (1:ℝ) < 2^t := one_lt_pow₀ (by norm_num) ht.ne'
  have hn : (n:ℝ) < 2^t := by nlinarith
  rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul,
    mul_comm 2 t,pow_mul,pow_succ,pow_two ((2:ℝ)^t)]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha hn (by positivity) (by positivity)

open Lean in
run_cmd do
  for n in #[``link_budget, ``bin_budget, ``union_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
