import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Mean
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {c k x : ℝ}

def grid (h : ℝ) (j : ℕ) := (j:ℝ)*h

lemma cell_weight {h : ℝ} (j : ℕ) (y : ℝ) :
    (∫ v in grid h j..grid h (j+1), exp (-v)*y) =
      (1-exp (-h)) * (exp (-h)^j*y) := by
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_neg (f := exp),
    integral_exp]
  simp only [grid,← mul_neg,exp_nat_mul,pow_succ]
  ring

lemma cell_bounds (hq : 3 ≤ q) (hc : 0 ≤ c) (hx : x ∈ Icc (0:ℝ) 1)
    {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (j : ℕ) :
    (1-exp (-h)) * (exp (-h)^j * R q c (exp (-ε)^(j+1)) x) ≤
      (∫ v in grid h j..grid h (j+1), expPay q c (h/ε) x v) ∧
    (∫ v in grid h j..grid h (j+1), expPay q c (h/ε) x v) ≤
      (1-exp (-h)) * (exp (-h)^j * R q c (exp (-ε)^j) x) := by
  have hgrid (n : ℕ) : exp (-(grid h n/(h/ε))) = exp (-ε)^n := by
    rw [← exp_nat_mul,grid]
    congr 1
    field_simp
    <;> ring
  have hle : grid h j ≤ grid h (j+1) := by unfold grid;gcongr;omega
  have hs : AntitoneOn (fun v => R q c (exp (-(v/(h/ε)))) x) (Icc (grid h j) (grid h (j+1))) := by
    have hu (v : ℝ) (hv : v ∈ Icc (grid h j) (grid h (j+1))) :
        exp (-(v/(h/ε))) ∈ Icc (0:ℝ) 1 := by
      have hv0 : 0 ≤ v := le_trans (by unfold grid;positivity) hv.1
      exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
    intro a ha b hb hab
    exact (signal_strict hq hc hx).monotoneOn (hu b hb) (hu a ha)
      (exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hab (by positivity))))
  have hi := (expPay_cont (k := h/ε) hq hc hx).intervalIntegrable (μ := volume) (grid h j) (grid h (j+1))
  have hj (y : ℝ) : IntervalIntegrable (fun v => exp (-v)*y) volume (grid h j) (grid h (j+1)) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← cell_weight,← cell_weight]
  constructor
  · apply intervalIntegral.integral_mono_on hle (hj _) hi
    intro v hv
    rw [← hgrid]
    exact mul_le_mul_of_nonneg_left (hs hv (right_mem_Icc.mpr hle) hv.2) (exp_pos _).le
  · apply intervalIntegral.integral_mono_on hle hi (hj _)
    intro v hv
    rw [← hgrid]
    exact mul_le_mul_of_nonneg_left (hs (left_mem_Icc.mpr hle) hv hv.1) (exp_pos _).le

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
