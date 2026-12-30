import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.RandomBook
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Scale
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
open Filter Real
open scoped Topology

def gap (r : ℝ) := 3/2 * (1/2-r)

def target (t : ℕ) (r : ℝ) :=
  (2:ℝ)^(-(1-2*r)*t) + 2^(-(1-r)*t) + 2^(-gap r*t) + exp (-2*(gap r)^2*t)

theorem estimate_bound (t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    estimate t (messages t r ^ 2) (messages t r) (gap r) ≤ target t r := by
  have hm := msg_le t hr
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hA : (messages t r:ℝ)^2 * (1/2)^t ≤ (2:ℝ)^(-(1-2*r)*t) := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2)
      (by positivity : 0 ≤ (1/2:ℝ)^t))
    rw [one_div,inv_pow,← rpow_natCast (2:ℝ) t,← rpow_neg h₂.le,← rpow_mul_natCast h₂.le,
      ← rpow_add h₂]
    exact le_of_eq (congrArg (fun z : ℝ => (2:ℝ)^z) (by push_cast; ring))
  have hB : (messages t r:ℝ) * (1/2)^t ≤ (2:ℝ)^(-(1-r)*t) := by
    apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (1/2:ℝ)^t))
    rw [one_div,inv_pow,← rpow_natCast,← rpow_neg h₂.le,← rpow_add h₂]
    exact le_of_eq (congrArg (fun z : ℝ => (2:ℝ)^z) (by ring))
  have hC : (messages t r:ℝ)^2 * (messages t r*((2:ℝ)^(gap r-3/2))^t) ≤
      (2:ℝ)^(-gap r*t) := by
    calc
      _ ≤ ((2:ℝ)^(t*r))^2 * (2^(t*r)*((2:ℝ)^(gap r-3/2))^t) := by gcongr
      _ = _ := by
        rw [← rpow_mul_natCast h₂.le,← rpow_mul_natCast h₂.le,← rpow_add h₂,← rpow_add h₂]
        exact congrArg (fun z : ℝ => (2:ℝ)^z) (by unfold gap; push_cast; ring)
  rw [estimate,Nat.cast_pow,target,← exp_nat_mul,mul_comm (t:ℝ)]
  linarith only [hA,hB,hC]

theorem target_limit {r : ℝ} (hr : r < 1/2) : Tendsto (fun t => target t r) atTop (𝓝 0) := by
  have h (c : ℝ) (hc : 0 < c) :
      Tendsto (fun t : ℕ => (2:ℝ)^(-c*t)) atTop (𝓝 0) := by
    simp_rw [rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hg : 0 < gap r := by unfold gap; linarith
  have hd : Tendsto (fun t : ℕ => exp (-2*(gap r)^2*t)) atTop (𝓝 0) := by
    simp_rw [mul_comm (-2*(gap r)^2),exp_nat_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hg]))
  simpa only [target,zero_add] using (((h (1-2*r) (by linarith)).add
    (h (1-r) (by linarith))).add (h _ hg)).add hd

open Lean in
run_cmd do
  for n in #[``gap, ``target, ``estimate_bound, ``target_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
