import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Ratio
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology Boundary

variable {n j : ℕ} {p R f : ℝ}

def cost (n : ℕ) : ℝ := log (2*((n:ℝ)+1))/n

theorem cost_limit : Tendsto cost atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => log 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : cost = fun n : ℕ => log 2 / n + log (n+1)/n := by
    funext n
    unfold cost
    rw [Real.log_mul (by norm_num) (by positivity),add_div]
  rw [he]
  simpa using ht.add overhead

theorem finite_rains (h : OneShot n p f (1/target n R)) (hf : 1/2 ≤ f)
    (hp : 0 < p) (hu : p < 1) (hn : 0 < n) :
    R*log 2 ≤ rains p * log 2 + √(cost n/2) * |skew p| + cost n := by
  obtain ⟨i,hi,hb,ht⟩ := detectable h hf hp hu
  have hz := mass_pos hi hp hu
  have hw := mass_pos hi (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he := Real.log_le_log (by positivity) hb
  rw [Real.log_div one_ne_zero (by positivity),Real.log_one] at he
  have hd : |i/n-p| ≤ √(cost n/2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    unfold cost
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ hn']
    linarith only [he,type_bound hi hn hp hu]
  have ha := Real.log_le_log (by positivity) ht
  rw [Real.log_mul (by positivity) hw.ne',Real.log_pow,Real.log_rpow (by norm_num),
    Real.log_mul (by positivity) hz.ne'] at ha
  have hs : R*log 2 ≤ (log (mass n i p) - log (mass n i (1/2)))/n + cost n := by
    unfold cost
    rw [← add_div,le_div_iff₀ hn']
    linarith only [ha]
  rw [ratio_log hi hn hp hu] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  have hv := mul_le_mul_of_nonneg_right hd (abs_nonneg (skew p))
  rw [← abs_mul] at hv
  linarith [(le_abs_self _).trans hv]

theorem rains_upper (hp : 0 < p) (hu : p < 1) : D p ≤ rains p := by
  refine csSup_le ⟨0,zero_rate p⟩ ?_
  intro R hR
  obtain ⟨_,f,hf,ht⟩ := (show Achievable p R from hR)
  have hl : Tendsto (fun n => rains p * log 2 + √(cost n/2) * |skew p| + cost n)
      atTop (𝓝 (rains p * log 2)) := by
    simpa using (((cost_limit.div_const 2).sqrt.mul_const |skew p|).const_add
      (rains p * log 2)).add cost_limit
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0,hf.eventually
      (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn hh
  exact finite_rains (ht n) (le_of_lt hh) hp hu hn

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.cost_limit, ``PPT.finite_rains, ``PPT.rains_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
