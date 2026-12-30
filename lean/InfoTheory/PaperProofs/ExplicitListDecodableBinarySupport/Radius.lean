import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Curve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Clamping the denominator implements the indicator with no singularities.
The constant-width choice recovers the single-outer radius. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

def gain (R x : ℝ) := 1 - R / max R x
def level (b e R t : ℝ) := gain R (min (c t) e - b)
def Q (R b e : ℝ) := ∫ t in (0:ℝ)..(1/2), level b e R t
def P (R : ℝ) := ∫ t in (0:ℝ)..u R, 1-R/c t
def BZ (p : ℝ) := ∫ x in (0:ℝ)..c p, f p x

variable {b e R S t x y : ℝ}

theorem gain_nonneg (hR : 0 < R) (x : ℝ) : 0 ≤ gain R x := by
  have hp := hR.trans_le (le_max_left R x)
  exact sub_nonneg.mpr ((div_le_one hp).mpr (le_max_left _ _))

theorem gain_inactive (hR : 0 < R) (hx : x ≤ R) : gain R x = 0 := by
  rw [gain,max_eq_left hx,div_self hR.ne',sub_self]

theorem gain_active (hx : R ≤ x) : gain R x = 1-R/x := by rw [gain,max_eq_right hx]

theorem gain_mono (hR : 0 < R) : Monotone (gain R) :=
  fun x y hxy => sub_le_sub_left (div_le_div_of_nonneg_left hR.le
    (hR.trans_le (le_max_left R x)) (max_le_max le_rfl hxy)) _

theorem gain_anti (hR : 0 < R) (hrs : R ≤ S) (x : ℝ) : gain S x ≤ gain R x := by
  rcases le_total x S with h|h
  · rw [gain_inactive (hR.trans_le hrs) h]
    exact gain_nonneg hR x
  rw [gain_active h,gain_active (hrs.trans h)]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hrs (hR.le.trans (hrs.trans h))) _

theorem level_cont (hR : 0 < R) (b e : ℝ) : Continuous (level b e R) := by
  unfold level gain
  exact continuous_const.sub (continuous_const.div
    (continuous_const.max ((c_cont.min continuous_const).sub continuous_const))
    (fun _ => (hR.trans_le (le_max_left _ _)).ne'))

theorem level_eq (hR : 0 < R) (hS : R < e-b) (t : ℝ) :
    level b e R t = if b+R < c t then 1-R/(min (c t) e-b) else 0 := by
  unfold level
  split
  · apply gain_active
    rw [le_sub_iff_add_le]
    exact le_min (by linarith) (by linarith)
  · exact gain_inactive hR (by linarith [min_le_left (c t) e])

lemma level_int (hR : 0 < R) (b e x y : ℝ) :
    IntervalIntegrable (level b e R) volume x y := (level_cont hR b e).intervalIntegrable _ _

theorem Q_strict (b : ℝ) (he : e ≤ 1) : StrictAntiOn (fun r => Q r b e) (Ioo 0 (e-b)) := by
  intro R hR S hS hrs
  have h₁ := level_cont hS.1 b e
  have h₂ := level_cont hR.1 b e
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) h₁.continuousOn h₂.continuousOn (fun _ _ => gain_anti hR.1 hrs.le _)
  refine ⟨0,by constructor <;> norm_num,?_⟩
  simp only [level,c_zero]
  rw [min_eq_right he,gain_active hS.2.le,gain_active hR.2.le]
  exact sub_lt_sub_left (div_lt_div_of_pos_right hrs (hR.1.trans hR.2)) _

theorem Q_mono_end (hR : 0 < R) (b : ℝ) : Monotone (Q R b) := by
  intro e e' he
  exact intervalIntegral.integral_mono_on (by norm_num) (level_int hR _ _ _ _)
    (level_int hR _ _ _ _) fun t _ =>
      gain_mono hR (sub_le_sub_right (min_le_min le_rfl he) _)

lemma Q_stop (h : 0 ≤ b) (he : e ≤ 1) (hR : 0 < R) (hs : R < e-b) :
    Q R b e = ∫ t in (0:ℝ)..u (b+R), level b e R t := by
  have hb : b+R ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hu := u_maps hb
  have hz : (∫ t in u (b+R)..(1/2), level b e R t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)),intervalIntegral.integral_zero]
    rw [uIcc_of_le hu.2.le]
    intro t ht
    have hh := c_strict.antitoneOn (u_mem (Ioo_subset_Icc_self hb)) ⟨hu.1.le.trans ht.1,ht.2⟩ ht.1
    rw [c_u (Ioo_subset_Icc_self hb)] at hh
    exact (level_eq hR hs t).trans (if_neg (not_lt.mpr hh))
  unfold Q
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (level_int hR b e 0 (u (b+R))) (level_int hR b e (u (b+R)) (1/2)),hz,add_zero]

theorem Q_full (hR : R ∈ Ioo (0:ℝ) 1) : Q R 0 1 = P R := by
  rw [Q_stop le_rfl le_rfl hR.1 (by simpa using hR.2),zero_add]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (u_maps hR).1.le]
  intro t ht
  have hu := u_mem (Ioo_subset_Icc_self hR)
  have ht' : t ∈ Icc (0:ℝ) (1/2) := ⟨ht.1,ht.2.trans hu.2⟩
  have hc := c_strict.antitoneOn ht' hu ht.2
  have hk := c_strict.antitoneOn (left_mem_Icc.mpr (by norm_num)) ht' ht.1
  rw [c_zero] at hk
  rw [c_u (Ioo_subset_Icc_self hR)] at hc
  change gain R (min (c t) 1-0) = 1-R/c t
  rw [min_eq_left hk,sub_zero,gain_active hc]

theorem Q_le_P (h : 0 ≤ b) (he : e ≤ 1) (hR : R ∈ Ioo (0:ℝ) 1) : Q R b e ≤ P R := by
  rw [← Q_full hR]
  exact intervalIntegral.integral_mono_on (by norm_num) (level_int hR.1 _ _ _ _)
    (level_int hR.1 _ _ _ _) fun t _ =>
      gain_mono hR.1 (sub_le_sub (min_le_min le_rfl he) h)

open Lean in
run_cmd do
  for n in #[``gain, ``level, ``Q, ``P, ``BZ,
      ``gain_nonneg, ``gain_inactive, ``gain_active, ``gain_mono, ``gain_anti,
      ``level_cont, ``level_eq, ``level_int, ``Q_strict, ``Q_mono_end,
      ``Q_stop, ``Q_full, ``Q_le_P] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
