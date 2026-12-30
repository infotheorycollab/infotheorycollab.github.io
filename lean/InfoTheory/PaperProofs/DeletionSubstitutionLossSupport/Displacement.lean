import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Disjoint

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory Real Set
open scoped ENNReal

noncomputable abbrev Line := Lp ℝ 2 (volume : Measure ℝ)

noncomputable def piece (a b : ℝ) : Line :=
  indicatorConstLp 2 (measurableSet_Ico (a := a) (b := b)) (by simp [volume_Ico]) (1:ℝ)

theorem piece_sq {a b : ℝ} (h : a ≤ b) : ‖piece a b‖^2 = b-a := by
  rw [piece,norm_indicatorConstLp (by norm_num) (by norm_num),volume_real_Ico_of_le h]
  simp only [norm_one,one_mul,ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow,
    Real.sq_sqrt (sub_nonneg.mpr h)]

theorem piece_add {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    piece a c = piece a b + piece b c := by
  unfold piece
  ext1
  grw [Lp.coeFn_add,indicatorConstLp_coeFn,indicatorConstLp_coeFn,indicatorConstLp_coeFn]
  rw [← Ico_union_Ico_eq_Ico h k,Set.indicator_union_of_disjoint Ico_disjoint_Ico_same,Pi.add_def]

noncomputable def segment (a : ℝ) : Line :=
  if 0 ≤ a then piece 0 a else -(piece a 0)

theorem segment_sub {a b : ℝ} (h : a ≤ b) : segment b - segment a = piece a b := by
  unfold segment
  by_cases ha : 0 ≤ a
  · rw [if_pos (ha.trans h),if_pos ha,piece_add ha h,add_sub_cancel_left]
  by_cases hb : 0 ≤ b
  · rw [if_pos hb,if_neg ha,sub_neg_eq_add,add_comm,← piece_add (le_of_not_ge ha) hb]
  rw [if_neg hb,if_neg ha,piece_add h (le_of_not_ge hb)]
  abel

theorem segment_distance (a b : ℝ) : ‖segment a - segment b‖^2 = |a-b| := by
  rcases le_total a b with h|h
  · rw [norm_sub_rev,segment_sub h,piece_sq h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  rw [segment_sub h,piece_sq h,abs_of_nonneg (sub_nonneg.mpr h)]

theorem segment_sq (a : ℝ) : ‖segment a‖^2 = |a| := by
  have h : segment 0 = 0 := by
    rw [segment,if_pos le_rfl]
    exact norm_eq_zero.mp (by nlinarith [piece_sq (a := 0) le_rfl])
  simpa [h] using segment_distance a 0

theorem segment_continuous : Continuous segment := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε^2,by positivity,?_⟩
  intro b hb
  rw [Real.dist_eq,← segment_distance] at hb
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (segment b - segment a)]

run_cmd do
  for result in #[``piece_sq, ``piece_add, ``segment_sub, ``segment_distance, ``segment_sq, ``segment_continuous] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
