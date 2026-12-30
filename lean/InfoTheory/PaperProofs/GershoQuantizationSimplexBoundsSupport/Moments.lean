import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Real Filter MeasureTheory
open scoped Topology

noncomputable def ridgeB := √3 / 2
noncomputable def ridgeH (d : ℕ) (a : ℝ) :=
  ((d:ℝ)-1) * ∫ t in (0:ℝ)..1, t^(d-2) / √(1-(1-a^2)*t^2)

theorem ridgeB_pos : 0 < ridgeB := by unfold ridgeB; positivity
theorem ridgeB_sq : ridgeB^2 = 3/4 := by
  unfold ridgeB
  rw [div_pow, sq_sqrt (by norm_num)]
  norm_num

theorem ridge_kernel (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < √(1-(1-ridgeB^2)*t^2) ∧
    t * √(1-(1-ridgeB^2)*t^2) ≤ ridgeB ∧
    ridgeB ≤ √(1-(1-ridgeB^2)*t^2) := by
  obtain ⟨ha,hb⟩ := ht
  have h := ridgeB_sq
  have b := ridgeB_pos
  have ts : t^2 ≤ 1 := by nlinarith
  have pos : 0 < 1-(1-ridgeB^2)*t^2 := by rw [h]; linarith
  refine ⟨sqrt_pos.mpr pos, ?_, ?_⟩
  · have hs : (t * √(1-(1-ridgeB^2)*t^2))^2 ≤ ridgeB^2 := by
      rw [mul_pow, sq_sqrt pos.le, h]
      nlinarith [mul_nonneg (sub_nonneg.mpr ts) (show 0 ≤ 3-t^2 by linarith)]
    nlinarith
  · rw [le_sqrt b.le pos.le, h]
    linarith

theorem power_integral (n : ℕ) :
    (∫ t in (0:ℝ)..1, t^n/ridgeB) = (1/((n:ℝ)+1))/ridgeB := by
  rw [intervalIntegral.integral_div, integral_pow]
  simp

theorem ridgeH_bounds (n : ℕ) :
    (1 - 1/((n:ℝ)+2))/ridgeB ≤ ridgeH (n+2) ridgeB ∧
    ridgeH (n+2) ridgeB ≤ 1/ridgeB := by
  let f := fun t : ℝ => t^n / √(1-(1-ridgeB^2)*t^2)
  have hf : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (continuousOn_id.pow n).div (by fun_prop) (fun t ht => (ridge_kernel t ht).1.ne')
  have hp (j : ℕ) : IntervalIntegrable (fun t : ℝ => t^j/ridgeB) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => t^j/ridgeB)).intervalIntegrable _ _
  have lower := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) (hp (n+1)) hf
    (by
      intro t ht
      obtain ⟨pos,h,_⟩ := ridge_kernel t ht
      unfold f
      rw [div_le_div_iff₀ ridgeB_pos pos, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (pow_nonneg ht.1 _))
  have upper := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hf (hp n)
    (by
      intro t ht
      exact div_le_div_of_nonneg_left (pow_nonneg ht.1 _) ridgeB_pos (ridge_kernel t ht).2.2)
  rw [power_integral] at lower upper
  unfold ridgeH
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat,
    show (n:ℝ)+2-1 = n+1 by ring]
  have pos := ridgeB_pos
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ (n:ℝ)+1))
    rw [Nat.cast_add, Nat.cast_one]
    apply le_of_eq
    field_simp
    ring
  · apply le_trans (mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ (n:ℝ)+1))
    apply le_of_eq
    field_simp

theorem ridgeH_limit : Tendsto (fun d => ridgeH d ridgeB) atTop (𝓝 (1/ridgeB)) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 2)
  have h' : Tendsto (fun n : ℕ => (1 - 1/((n:ℝ)+2))/ridgeB) atTop (𝓝 (1/ridgeB)) := by
    simpa [Function.comp_def] using (h.const_sub 1).div_const ridgeB
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds
    (fun n => (ridgeH_bounds n).1) (fun n => (ridgeH_bounds n).2)

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
