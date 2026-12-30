import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Scales
import Mathlib.Analysis.PSeries
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Bump
variable {j k : ℕ}


theorem zero_atom : atom 0 = 0 := by simp [atom]

theorem scale_le (hj : 0 < j) : scale j ≤ (1/2:ℝ)^j := by
  rw [scale, radius, if_neg hj.ne', div_pow, one_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^j)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow (by decide : 3 ≠ 0) j))

theorem envelope (j : ℕ) : atom j ≤ (1/4:ℝ) * (1/2:ℝ)^j := by
  rcases j.eq_zero_or_pos with h|h
  · rw [h,zero_atom]; norm_num
  have hn : 1 ≤ (j:ℝ) := by exact_mod_cast h
  have hr := large h
  have hr' : 0 < radius j := by linarith
  have ht : 0 < (j:ℝ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scale_le h) (by norm_num : (0:ℝ) ≤ 1/4))
  unfold atom scale
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (j:ℝ)^2 by nlinarith) hr'.le]

theorem atom_nn (j : ℕ) : 0 ≤ atom j := by
  rcases j.eq_zero_or_pos with h|h
  · rw [h,zero_atom]
  exact (positive h).le

theorem mass_control : Summable atom ∧ ∑' j, atom j ≤ 1/2 := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (1/4:ℝ)
  have ha := Summable.of_nonneg_of_le atom_nn envelope h
  refine ⟨ha, (ha.tsum_le_tsum envelope h).trans ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

def mass (j : ℕ) : ℝ := if j = 0 then 1 - ∑' k, atom k else atom j

theorem mass_pos (j : ℕ) : 0 < mass j := by
  unfold mass
  split
  · linarith [mass_control.2]
  · exact positive (by omega)

theorem total : HasSum mass 1 := by
  have h := (hasSum_ite_eq (0:ℕ) (1 - ∑' k, atom k)).add mass_control.1.hasSum
  rw [sub_add_cancel] at h
  convert h using 1
  ext j
  by_cases hj : j = 0
  · simp [mass,hj,zero_atom]
  · simp [mass,hj,Ne.symm hj]

theorem variance_series : Summable (fun j => mass j * radius j ^ 2) := by
  refine ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left (1/4:ℝ)).congr ?_
  intro j
  rcases j.eq_zero_or_pos with h|h
  · simp [h,radius]
  have hr : 0 < radius j := by linarith [large h]
  rw [mass,if_neg h.ne',atom]
  field_simp

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.scale_le, ``Bump.envelope, ``Bump.mass_control, ``Bump.mass_pos, ``Bump.total, ``Bump.variance_series] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
