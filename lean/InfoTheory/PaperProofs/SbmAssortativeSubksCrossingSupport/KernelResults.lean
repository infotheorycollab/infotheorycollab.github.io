import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Expansion
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

variable {q : ℕ} {c t x : ℝ}

theorem F_continuous (q : ℕ) : Continuous (F q) := by
  have ha : Continuous (fun x : ℝ ↦ 1 + ((q:ℝ)-1)*x) := by fun_prop
  have hb : Continuous (fun x : ℝ ↦ 1-x) := by fun_prop
  unfold F
  simpa only [Pi.add_apply,Function.comp_def,mul_assoc] using
    ((Real.continuous_mul_log.comp ha).add
      ((Real.continuous_mul_log.comp hb).const_mul ((q:ℝ)-1))).div_const (q:ℝ)

theorem H_continuous (hq : 2 ≤ q) : Continuous (H q) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x; exact (H_deriv hq).continuousAt
  apply ContinuousAt.congr ((F_continuous q).continuousAt.div
    (continuousAt_id.pow 2) (pow_ne_zero 2 hx))
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [H,hy]

theorem R_original (hx : x ≠ 0) :
    R q c t x = (F q (t*x) + c*(q-1)/2*t^2*x^2) / (F q x + c*(q-1)/2*x^2) := by
  rw [F_eq,F_eq,show H q (t*x)*(t*x)^2 + c*(q-1)/2*t^2*x^2 =
    (t^2 * (H q (t*x) + c*(q-1)/2))*x^2 by ring,← add_mul,
    mul_div_mul_right _ _ (pow_ne_zero 2 hx)]
  rfl

theorem R_zero (hq : 2 ≤ q) (hc : 0 ≤ c) (t : ℝ) : R q c t 0 = t^2 := by
  have hp := sub_pos.mpr (q_gt hq)
  rw [R,mul_zero,H_zero,mul_div_cancel_right₀ _ (by positivity)]

theorem R_deriv (hq : 2 ≤ q) (hc : 0 ≤ c) (t : ℝ) :
    HasDerivAt (R q c t) (((q:ℝ)-2)/(3*(1+c))*t^2*(1-t)) 0 := by
  have h := H_deriv hq
  have h' : HasDerivAt (H q) (-((q:ℝ)-1)*((q:ℝ)-2)/6) (t*0) := by simpa using h
  let k := c*((q:ℝ)-1)/2
  have hn : H q 0 + k ≠ 0 := by
    have := sub_pos.mpr (q_gt hq)
    unfold k; rw [H_zero]; positivity
  have hd := (((h'.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul t)).add_const k).const_mul
    (t^2)).div (h.add_const k) hn
  convert hd using 1 <;> try rfl
  simp only [Function.comp_apply,mul_zero,H_zero,mul_one,k]
  have hp := sub_pos.mpr (q_gt hq)
  have hp' : 0 < 1+c := by positivity
  rw [show ((q:ℝ)-1)/2+c*((q:ℝ)-1)/2 = ((q:ℝ)-1)*(1+c)/2 by ring]
  field_simp
  <;> ring

theorem R_right (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t < 1) (ht0 : t ≠ 0) :
    HasDerivWithinAt (R q c t) (((q:ℝ)-2)/(3*(1+c))*t^2*(1-t)) (Ici 0) 0 ∧
      0 < ((q:ℝ)-2)/(3*(1+c))*t^2*(1-t) := by
  have h : 2 < (q:ℝ) := by exact_mod_cast hq
  have := sub_pos.mpr h
  have := sub_pos.mpr ht
  exact ⟨(R_deriv (by omega) hc t).hasDerivWithinAt, by positivity⟩

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
