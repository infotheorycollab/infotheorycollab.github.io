import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RareScale
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Weights
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def location (j : ℕ) := if j = 0 then (0:ℝ) else radius j
def atom (j : ℕ) := (4*(j:ℝ)^2 * radius j ^ 2)⁻¹
def mass (j : ℕ) := if j = 0 then 1 - ∑' i, atom i else atom j

theorem atom_nn (j : ℕ) : 0 ≤ atom j := by unfold atom;positivity

theorem atom_bound (j : ℕ) : atom j ≤ (1/4:ℝ) * (1/2:ℝ)^j := by
  rcases j.eq_zero_or_pos with h|h
  · simp [h,atom]
  have hn : 1 ≤ (j:ℝ) := by exact_mod_cast h
  have hr : (2:ℝ)^j ≤ radius j := by unfold radius; linarith [Real.add_one_le_exp ((2:ℝ)^j)]
  have ht := one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)
  have hp : 0 < radius j := exp_pos _
  have hj : 0 < (j:ℝ) := by positivity
  rw [atom,div_pow,one_pow]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (j:ℝ)^2 by nlinarith) (sq_nonneg (radius j))]

theorem normalized : (∀ j, 0 ≤ mass j) ∧ HasSum mass 1 := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (1/4:ℝ)
  have hs := Summable.of_nonneg_of_le atom_nn atom_bound h
  have ht := hs.tsum_le_tsum atom_bound h
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
  constructor
  · intro j
    unfold mass
    split
    · linarith
    exact atom_nn _
  have hu := (hasSum_ite_eq (0:ℕ) (1 - ∑' k, atom k)).add hs.hasSum
  rw [sub_add_cancel] at hu
  convert hu using 1
  ext j
  by_cases hj : j = 0
  · simp [mass,hj,atom]
  · simp [mass,hj,Ne.symm hj]

theorem second_series : Summable (fun j => mass j * location j ^ 2) := by
  refine ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left (1/4:ℝ)).congr ?_
  intro j
  rcases j.eq_zero_or_pos with h|h
  · simp [h,location]
  have hr : 0 < radius j := exp_pos _
  rw [mass,if_neg h.ne',location,if_neg h.ne',atom]
  field_simp

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.atom_nn, ``Rare.atom_bound, ``Rare.normalized, ``Rare.second_series] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
