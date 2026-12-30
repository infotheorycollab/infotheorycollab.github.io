import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.KernelResults
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} (hq : 2 ≤ q)
include hq

theorem F_deriv {x : ℝ} (hx : x ∈ Ioo (-1 / ((q:ℝ)-1)) 1) :
    HasDerivAt (F q) (((q:ℝ)-1)/q * log ((1+((q:ℝ)-1)*x)/(1-x))) x := by
  have h := sub_pos.mpr (q_gt hq)
  have hp : 0 < 1+((q:ℝ)-1)*x := by linarith [(div_lt_iff₀ h).mp hx.1]
  have hn := sub_pos.mpr hx.2
  have ha := ((hasDerivAt_id' x).const_mul ((q:ℝ)-1)).const_add 1
  have hb := (hasDerivAt_id' x).const_sub 1
  have hd := ((ha.mul (ha.log hp.ne')).add
    ((hb.const_mul ((q:ℝ)-1)).mul (hb.log hn.ne'))).div_const (q:ℝ)
  convert hd using 1 <;> try rfl
  rw [log_div hp.ne' hn.ne']
  have := (zero_lt_one.trans (q_gt hq))
  field_simp
  <;> ring

theorem F_strict : StrictMonoOn (F q) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (F_continuous q).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have h := sub_pos.mpr (q_gt hq)
  have hx' := hx.1
  have hh := sub_pos.mpr hx.2
  rw [(F_deriv hq (x := x)
    ⟨(div_neg_of_neg_of_pos (by norm_num) h).trans hx.1,hx.2⟩).deriv]
  refine mul_pos (div_pos h (zero_lt_one.trans (q_gt hq))) (log_pos ?_)
  rw [lt_div_iff₀ hh]
  nlinarith

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
