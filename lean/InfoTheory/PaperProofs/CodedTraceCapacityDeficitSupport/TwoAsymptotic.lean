import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoPair
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoGap

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge Filter Topology

theorem pair_slope :
    Tendsto (fun x : ℝ => (1 - pairUpper x) / x) (𝓝[>] 0) (𝓝 (1/4)) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hd := (hasDerivAt_id' (0:ℝ)).neg.const_rpow (by norm_num : (0:ℝ)<2)
  have hd' := (((hd.const_sub 1).div_const 2).const_sub 1).log (by norm_num)
  have he : HasDerivAt (fun x => 1 - pairUpper x) (1/4) 0 := by
    convert (((hd'.div_const (Real.log 2)).div_const 2).const_add 1).const_sub 1 using 1
    · funext x; simp only [pairUpper,log2,Pi.neg_apply]
    · norm_num [Pi.neg_apply]
      field_simp
      ring
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp he).2
  refine h.congr' (Eventually.of_forall fun x => ?_)
  rw [slope_def_field]
  have h0 : pairUpper 0 = 1 := by norm_num [pairUpper,log2]
  rw [h0,sub_self,sub_zero,sub_zero]

variable (q : ℝ) (hq : 0 < q) (hq' : q < 1)
include hq hq'

theorem pair_asymptotic :
    Tendsto (fun T : ℕ => (1 - pairUpper ((2*q-q^2)^T)) / (2*q-q^2)^T)
      atTop (𝓝 (1/4)) := by
  have hp : 0 < 2*q-q^2 := by nlinarith
  have hl : 2*q-q^2 < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hq')]
  have ht : Tendsto (fun T : ℕ => (2*q-q^2)^T) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl,
      Eventually.of_forall fun _ => pow_pos hp _⟩
  exact pair_slope.comp ht

theorem erasure_scale :
    Tendsto (fun T : ℕ => q^T / (2*q-q^2)^T) atTop (𝓝 0) := by
  have hp : 0 < 2*q-q^2 := by nlinarith
  simp_rw [← div_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one hp).mpr (by nlinarith))

theorem uniform_deficit_upper (T : ℕ) :
    1 - (traceDMC q hq.le hq'.le T 2).capacity / 2 ≤
      (2*q-q^2)^T / 4 + (T+2:ℝ)*q^T := by
  have ha : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have he : binaryEntropy (1/2) = 1 := by
    rw [Known.binaryEntropy_eq_binEntropy_div ha.1 ha.2, one_div, Real.binEntropy_two_inv]
    exact div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hm := (two_capacity q hq.le hq'.le T).2.2 (Set.mem_image_of_mem _ ha)
  have hs := (singleton_bounds hq.le hq'.le T ha).2
  rw [twoFormula_expand q T ha, he] at hm
  rw [he] at hs
  linarith [show 0 ≤ (q^2)^T by positivity,show 0 ≤ q^T by positivity,
    show 0 ≤ (T:ℝ)*q^T by positivity,show 0 ≤ (T:ℝ)*(q^2)^T by positivity]

theorem two_asymptotic :
    Tendsto (fun T : ℕ => (1 - (traceDMC q hq.le hq'.le T 2).capacity / 2) /
      (2*q-q^2)^T) atTop (𝓝 (1/4)) := by
  have hp : 0 < 2*q-q^2 := by nlinarith
  have hm := tendsto_self_mul_const_pow_of_lt_one (by positivity : 0 ≤ q / (2*q-q^2))
    ((div_lt_one hp).mpr (by nlinarith))
  have hu := ((hm.add ((erasure_scale q hq hq').const_mul 2)).const_add (1/4))
  simp only [mul_zero,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (pair_asymptotic q hq hq') hu
  · intro T
    exact div_le_div_of_nonneg_right (sub_le_sub_left (two_pair_bound q hq.le hq'.le T).2 _)
      (pow_nonneg hp.le _)
  · intro T
    apply (div_le_div_of_nonneg_right (uniform_deficit_upper q hq hq' T)
      (pow_nonneg hp.le T)).trans_eq
    simp only [div_pow]
    have hpos := pow_pos hp T
    generalize (2*q-q^2)^T = y at hpos ⊢
    field_simp

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``pair_slope,``pair_asymptotic,``erasure_scale,
      ``uniform_deficit_upper,``two_asymptotic] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
