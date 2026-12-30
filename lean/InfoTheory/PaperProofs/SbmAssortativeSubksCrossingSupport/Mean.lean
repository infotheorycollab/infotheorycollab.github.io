import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitEdge
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Derivatives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {c k x : ℝ}

theorem signal_strict (hq : 3 ≤ q) (hc : 0 ≤ c) (hx : x ∈ Icc (0:ℝ) 1) :
    StrictMonoOn (fun t => R q c t x) (Icc (0:ℝ) 1) := by
  have hq2 : 2 ≤ q := by omega
  intro a ha b hb hab
  have ha0 := ha.1
  have hb0 := hb.1
  have hs : a^2 < b^2 := by nlinarith
  by_cases hz : x = 0
  · subst x
    simpa only [R_zero hq2 hc] using hs
  have hx0 := lt_of_le_of_ne hx.1 (Ne.symm hz)
  have Hx := H_pos hq2 (unit_domain hq hx)
  have h1 := sub_pos.mpr (q_gt hq2)
  have hf := F_strict hq2 (⟨mul_nonneg ha.1 hx.1, mul_le_one₀ ha.2 hx.1 hx.2⟩)
    (⟨mul_nonneg hb.1 hx.1, mul_le_one₀ hb.2 hx.1 hx.2⟩) (mul_lt_mul_of_pos_right hab hx0)
  change R q c a x < R q c b x
  rw [R_original hz,R_original hz]
  apply div_lt_div_of_pos_right
  · apply add_lt_add_of_lt_of_le hf
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.le (by positivity)) (by positivity)
  · rw [F_eq]; positivity

def expPay (q : ℕ) (c k x v : ℝ) := exp (-v) * R q c (exp (-(v/k))) x
def meanR (q : ℕ) (c k x : ℝ) := ∫ v in Ioi (0:ℝ), expPay q c k x v
def peakR (q : ℕ) (c k : ℝ) := sSup (meanR q c k '' Icc (0:ℝ) 1)

lemma expPay_cont (hq : 3 ≤ q) (hc : 0 ≤ c) (hx : x ∈ Icc (0:ℝ) 1) :
    Continuous (expPay q c k x) := by
  refine Continuous.mul (by fun_prop : Continuous (fun v : ℝ => exp (-v))) ?_
  exact (R_joint hq hc).comp_continuous
    (f := fun v : ℝ => (exp (-(v/k)),x)) (by fun_prop) (fun v => ⟨mem_univ _,hx⟩)

lemma expPay_bound (hq : 3 ≤ q) (hc : 0 ≤ c) (hk : 0 < k) (hx : x ∈ Icc (0:ℝ) 1) :
    ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), ‖expPay q c k x v‖ ≤ exp (-v) := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with v hv
  have hv0 : 0 < v := hv
  have ht : exp (-(v/k)) ∈ Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  have h0 := R_nonnegative hq hc (unit_domain hq ht) (unit_domain hq hx)
  have h := (signal_strict hq hc hx).monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2
  have he : R q c 1 x = 1 := by
    simp [R,div_self (H_offset_pos hq hc (unit_domain hq hx)).ne']
  rw [he] at h
  rw [expPay, Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le h0)]
  exact mul_le_of_le_one_right (exp_pos _).le h

lemma expPay_int (hq : 3 ≤ q) (hc : 0 ≤ c) (hk : 0 < k) (hx : x ∈ Icc (0:ℝ) 1) :
    IntegrableOn (expPay q c k x) (Ioi (0:ℝ)) :=
  (integrableOn_exp_neg_Ioi 0).mono' (expPay_cont hq hc hx).aestronglyMeasurable
    (expPay_bound hq hc hk hx)

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
