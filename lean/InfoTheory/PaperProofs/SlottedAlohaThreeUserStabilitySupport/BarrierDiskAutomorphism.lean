import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierDiskShift
import Mathlib.Analysis.Calculus.Deriv.Inv
import Lean.Util.CollectAxioms

/-! Inversion and the derivative at the two normalized points for the
disk shift used by the extremal conformal mapping construction. -/

open Complex Metric Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem shift_denominator_ne {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 1-(starRingEnd ℂ a)*z ≠ 0 := by
  have hn : ‖(starRingEnd ℂ a)*z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    have hl := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg a)
    exact (by simpa only [mul_one] using hl : ‖a‖*‖z‖ ≤ ‖a‖).trans_lt (mem_ball_zero_iff.mp ha)
  intro h
  rw [(sub_eq_zero.mp h).symm, norm_one] at hn
  exact lt_irrefl _ hn

theorem barrier_disk_shift_inverse {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    barrierDiskShift (-a) (barrierDiskShift a z) = z := by
  have ha' : -a ∈ ball (0 : ℂ) 1 := by simpa only [mem_ball_zero_iff,norm_neg] using ha
  have hw := (barrier_disk_shift_mapsTo ha).1 hz
  unfold barrierDiskShift
  rw [map_neg, sub_neg_eq_add, neg_mul, sub_neg_eq_add]
  have hz0 := shift_denominator_ne ha hz
  have hw0 : 1+(starRingEnd ℂ a)*((z-a)/(1-(starRingEnd ℂ a)*z)) ≠ 0 := by
    simpa only [map_neg, neg_mul, sub_neg_eq_add, barrierDiskShift] using shift_denominator_ne ha' hw
  apply (div_eq_iff hw0).2
  let d := 1-(starRingEnd ℂ a)*z
  let q := (z-a)/d
  have hq : d*q = z-a := by dsimp [q]; field_simp [show d ≠ 0 from hz0]
  change q+a = z*(1+(starRingEnd ℂ a)*q)
  dsimp only [d] at hq
  linear_combination hq

theorem barrier_disk_shift_injOn {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    InjOn (barrierDiskShift a) (ball 0 1) := by
  intro x hx y hy h
  exact (barrier_disk_shift_inverse ha hx).symm.trans
    ((congrArg (barrierDiskShift (-a)) h).trans (barrier_disk_shift_inverse ha hy))

theorem barrier_disk_shift_hasDerivAt {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (barrierDiskShift a) ((1-(starRingEnd ℂ a)*a)/(1-(starRingEnd ℂ a)*z)^2) z := by
  have hn := (hasDerivAt_id z).sub_const a
  have hd := ((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_sub 1
  convert hn.div hd (shift_denominator_ne ha hz) using 1
  · funext t
    rfl
  · simp only [id_eq,one_mul,mul_one]
    ring

open Lean Elab Command in
run_cmd do
  for n in [``barrier_disk_shift_inverse, ``barrier_disk_shift_injOn, ``barrier_disk_shift_hasDerivAt] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
