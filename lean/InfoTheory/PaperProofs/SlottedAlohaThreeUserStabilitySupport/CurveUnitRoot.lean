import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveGeom
import Mathlib.Topology.MetricSpace.Contracting

/-! A direct unit-disk fixed-point criterion for the cleared quadratic. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Set Function
open scoped NNReal

/-- A complex quadratic whose coefficient norms sum to less than one
has exactly one fixed point in the open unit disk. -/
theorem quadratic_unique_unit_fixed_point (a b c : ℂ) (h : ‖a‖ + ‖b‖ + ‖c‖ < 1) :
    ∃! z : ℂ, ‖z‖ < 1 ∧ a * z ^ 2 + b * z + c = z := by
  let T : ℂ → ℂ := fun z => a * z ^ 2 + b * z + c
  have hnorm (z : ℂ) : ‖T z‖ ≤ ‖a‖ * ‖z‖ ^ 2 + ‖b‖ * ‖z‖ + ‖c‖ := by
    calc
      ‖T z‖ ≤ ‖a * z ^ 2 + b * z‖ + ‖c‖ := norm_add_le _ _
      _ ≤ (‖a * z ^ 2‖ + ‖b * z‖) + ‖c‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by rw [norm_mul, norm_mul, norm_pow]
  by_cases hc : c = 0
  · refine ⟨0, ⟨by simp, by simp [hc]⟩, ?_⟩
    intro z ⟨hz, he⟩
    by_contra hzne
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hlt : ‖a‖ * ‖z‖ + ‖b‖ < 1 := by
      have ha := mul_le_mul_of_nonneg_left hz.le (norm_nonneg a)
      linarith [norm_nonneg c]
    have hb := hnorm z
    change T z = z at he
    rw [he, hc, norm_zero, add_zero] at hb
    exact (show ‖a‖ * ‖z‖ ^ 2 + ‖b‖ * ‖z‖ < ‖z‖ by
      nlinarith [mul_lt_mul_of_pos_right hlt hpos]).not_ge hb
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let q : ℝ → ℝ := fun r => ‖a‖ * r ^ 2 + ‖b‖ * r + ‖c‖ - r
  have hqcont : Continuous q := by dsimp [q]; fun_prop
  have hq0 : 0 < q 0 := by simpa [q] using hcp
  have hq1 : q 1 < 0 := by simpa [q, sub_neg] using h
  obtain ⟨r, hr, hqr⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    hqcont.continuousOn (show (0 : ℝ) ∈ Icc (q 1) (q 0) from ⟨hq1.le, hq0.le⟩)
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  have hr1 : r < 1 := lt_of_le_of_ne hr.2 (by rintro rfl; linarith)
  have hfactor (s : ℝ) : q s = (s - r) * (‖a‖ * (s + r) + ‖b‖ - 1) := by
    dsimp only [q] at hqr ⊢
    linear_combination hqr
  have hslope : ‖a‖ * (1 + r) + ‖b‖ < 1 := by
    rw [hfactor] at hq1
    linarith [neg_of_mul_neg_right hq1 (sub_pos.mpr hr1).le]
  let S := Metric.closedBall (0 : ℂ) r
  have hS (z : ℂ) : z ∈ S ↔ ‖z‖ ≤ r := by simp [S, Metric.mem_closedBall, dist_zero_right]
  have hmaps : MapsTo T S S := by
    intro z hz
    have hle := (hS z).1 hz
    apply (hS (T z)).2
    have ha := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hle 2) (norm_nonneg a)
    have hb := mul_le_mul_of_nonneg_left hle (norm_nonneg b)
    dsimp only [q] at hqr
    linarith [hnorm z]
  let K : ℝ≥0 := ⟨2 * ‖a‖ * r + ‖b‖, by positivity⟩
  have hK : (K : ℝ) < 1 := by
    change 2 * ‖a‖ * r + ‖b‖ < 1
    nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hr1.le)]
  have hdist {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) :
      dist (T z) (T w) ≤ (K : ℝ) * dist z w := by
    rw [dist_eq_norm, dist_eq_norm]
    have hre : T z - T w = (a * (z + w) + b) * (z - w) := by dsimp [T]; ring
    rw [hre, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have ha := mul_le_mul_of_nonneg_left (norm_add_le z w) (norm_nonneg a)
    have hb : ‖a * (z + w) + b‖ ≤ ‖a‖ * ‖z + w‖ + ‖b‖ := by
      simpa only [norm_mul] using norm_add_le (a * (z + w)) b
    change _ ≤ 2 * ‖a‖ * r + ‖b‖
    nlinarith [mul_le_mul_of_nonneg_left ((hS z).1 hz) (norm_nonneg a),
      mul_le_mul_of_nonneg_left ((hS w).1 hw) (norm_nonneg a)]
  have hcon : ContractingWith K (hmaps.restrict T S S) := by
    refine ⟨by exact_mod_cast hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    exact hdist z.2 w.2
  obtain ⟨z, hz, hfz, -⟩ := hcon.exists_fixedPoint'
    ((show IsClosed S from Metric.isClosed_closedBall).isComplete) hmaps
    ((hS 0).2 (by simpa using hr0.le)) (edist_ne_top _ _)
  refine ⟨z, ⟨((hS z).1 hz).trans_lt hr1, hfz⟩, ?_⟩
  intro w ⟨hw, hfw⟩
  change T w = w at hfw
  have hwS : w ∈ S := by
    apply (hS w).2
    by_contra! hwr
    have hsub : ‖a‖ * (‖w‖ + r) + ‖b‖ - 1 < 0 := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add_right hw.le r) (norm_nonneg a)]
    have hn : q ‖w‖ < 0 := by
      rw [hfactor]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hwr) hsub
    have hbound := hnorm w
    rw [hfw] at hbound
    dsimp only [q] at hn
    linarith
  have hd := hdist hwS hz
  rw [hfw, show T z = z from hfz] at hd
  by_contra hne
  exact (mul_lt_of_lt_one_left (dist_pos.mpr hne) hK).not_ge hd

end

open Lean Elab Command in
run_cmd do
  let n := ``quadratic_unique_unit_fixed_point
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
