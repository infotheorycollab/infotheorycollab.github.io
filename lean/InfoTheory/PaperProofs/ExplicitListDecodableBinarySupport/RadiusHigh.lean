import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BZ

/-! Quantitative radius sandwich and the global single-outer lower bound. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

variable {R D : ℝ}

theorem P_sandwich (hr : R ∈ Ioo (0:ℝ) 1) (hd : D ∈ Ioc (0:ℝ) (1/2))
    (he : D^2 = R*log 2/2) :
    1/2-2*D+2*D^2 ≤ P R ∧ P R ≤ 1/2-2*D+4*D^2 := by
  have ha : 0 ≤ 1/2-D := sub_nonneg.mpr hd.2
  have hb : 1/2-D ≤ 1/2 := sub_le_self _ hd.1.le
  have hk : IntervalIntegrable (parabola D) volume 0 (1/2-D) := (parabola_cont hd.1).intervalIntegrable_of_Icc ha
  have hp := level_int hr.1 0 1 0 (1/2-D)
  have ht := level_int hr.1 0 1 (1/2-D) (1/2)
  have hc {t : ℝ} := @parabola_cmp D t R hr hd he
  have hlo := intervalIntegral.integral_mono_on ha hk hp (fun t h => (hc h).1)
  have hu := intervalIntegral.integral_mono_on ha hp
    (hk.add (intervalIntegrable_const (c:=4*D^2))) (fun t h => (hc h).2)
  rw [intervalIntegral.integral_add hk intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,parabola_area hd] at hu
  rw [parabola_area hd] at hlo
  have hz : 0 ≤ ∫ t in (1/2-D)..(1/2), level 0 1 R t := intervalIntegral.integral_nonneg_of_forall (f:=level 0 1 R) hb
    (fun t => gain_nonneg hr.1 _)
  have hv : (∫ t in (1/2-D)..(1/2), level 0 1 R t) ≤ D * (4*D^2) := by
    refine (intervalIntegral.integral_mono_on hb ht
      (intervalIntegrable_const (c:=4*D^2)) ?_).trans_eq ?_
    · intro t ht'
      have h := (hc (right_mem_Icc.mpr ha)).2
      have hh : parabola D (1/2-D) = 0 := by
        rw [parabola,show 1/2-(1/2-D) = D by ring,div_self (pow_ne_zero _ hd.1.ne'),sub_self]
      rw [hh,zero_add] at h
      exact (gain_mono hr.1 (sub_le_sub_right (min_le_min
        (c_strict.antitoneOn ⟨ha,hb⟩ ⟨ha.trans ht'.1,ht'.2⟩ ht'.1) le_rfl) 0)).trans h
    · rw [intervalIntegral.integral_const,smul_eq_mul]
      ring
  rw [← Q_full hr,Q,← intervalIntegral.integral_add_adjacent_intervals hp ht]
  constructor <;> linarith only [hlo,hu,hz,hv]

lemma log_sqrt : 1 < √(2*log 2) := by
  have h := sq_sqrt (by linarith [ln2] : 0 ≤ 2*log 2)
  nlinarith [log_two_gt_d9,sqrt_nonneg (2*log 2)]

theorem P_lower (hr : R ∈ Ioo (0:ℝ) 1) :
    1/2 - √(2*log 2*R) < 1/2 - √(2*log 2*R) + (√(2*log 2)-1/2)*R ∧
    1/2 - √(2*log 2*R) + (√(2*log 2)-1/2)*R ≤ P R := by
  have h := log_sqrt
  have hs : 0 < 2*log 2 := by linarith [ln2]
  refine ⟨lt_add_of_pos_right _ (mul_pos (by linarith) hr.1),?_⟩
  let D := √(2*log 2*R)/2
  have hD : 0 < D := half_pos (sqrt_pos.mpr (mul_pos hs hr.1))
  have he : D^2 = R*log 2/2 := by
    unfold D
    rw [div_pow,sq_sqrt (mul_pos hs hr.1).le]
    ring
  rcases le_total D (1/2) with h₁|h₁
  · have hl := (P_sandwich hr ⟨hD,h₁⟩ he).1
    have hu : √(2*log 2)-1/2 ≤ log 2 := by
      nlinarith [sq_sqrt hs.le,sq_nonneg (√(2*log 2)-1)]
    have hd : 2*D = √(2*log 2*R) := by unfold D;ring
    linarith only [hl,he,hd,mul_le_mul_of_nonneg_right hu hr.1.le]
  · have hu : 0 ≤ P R := by
      rw [← Q_full hr,Q]
      exact intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => gain_nonneg hr.1 _)
    apply le_trans _ hu
    have ht : √R ≤ 1 := by nlinarith [sq_sqrt hr.1.le,hr.2,sqrt_nonneg R]
    have hs' : √(2*log 2) * √R ≥ 1 := by
      rw [← sqrt_mul hs.le]
      unfold D at h₁
      linarith
    rw [sqrt_mul hs.le]
    have ht' := mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ √(2*log 2)*√R - (1+√R)/2 by linarith)
    nlinarith only [ht',sq_sqrt hr.1.le,congrArg (fun t => √(2*log 2)*t) (sq_sqrt hr.1.le)]

open Lean in
run_cmd do
  for n in #[``P_sandwich, ``log_sqrt, ``P_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
