import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitProb
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Expansion
import Mathlib.Analysis.Convex.Continuous

/-! Near-critical scaling of the dual probability and the effective offspring mean. -/
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology Real
variable {q : ℕ} {t c x p d : ℝ}

variable {k : ℝ}

private theorem degree_limit (k : ℝ) :
    Tendsto (fun ε => 1 + k*ε) (𝓝[>] 0) (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := k)).mul (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)))

theorem poisson_prob_limit (hk : 0 < k) :
    Tendsto (fun ε => pathProb (1+k*ε)) (𝓝[>] 0) (𝓝 1) := by
  have h := pathProb_continuous 1 (show (1:ℝ) ∈ Ici 1 from self_mem_Ici)
  rw [ContinuousWithinAt,pathProb_one] at h
  refine h.comp (tendsto_nhdsWithin_iff.mpr ⟨degree_limit k,?_⟩)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact le_add_of_nonneg_right (mul_nonneg hk.le (le_of_lt hε))

private theorem branch_rem (hd : 1 < d) :
    (d - pathProb d)/(1-pathProb d) = d / remLog ((pathProb d - d)/d) := by
  let p := pathProb d
  let y := (p-d)/d
  have hp : p ∈ Ioo 0 1 := pathProb_mem hd
  have hd0 := zero_lt_one.trans hd
  have hy : 1+y = p/d := by unfold y; field_simp; ring
  have hpos := div_pos hp.1 hd0
  have he : p/d = exp (p-d) :=
    (div_eq_iff hd0.ne').mpr ((pathProb_eq hd).trans (mul_comm _ _))
  have hlog : log (1+y) = p-d := by rw [hy,he,log_exp]
  have hn : y ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hp.2.trans hd).ne) hd0.ne'
  have hs := rem_identity (show -1 ≤ y by linarith)
  rw [hlog, hy,show p/d*(p-d) = p*y by unfold y; ring] at hs
  have hr : remLog y * y = p-1 := by
    apply mul_right_cancel₀ hn
    linarith
  change (d-p)/(1-p) = d / remLog y
  rw [div_eq_div_iff (sub_pos.mpr hp.2).ne' (rem_pos (by linarith : -1 ≤ y)).ne']
  have hm : d*y = p-d := by unfold y; field_simp
  linear_combination remLog y * hm - d * hr

theorem poisson_branch_limit (hk : 0 < k) :
    Tendsto (fun ε => (1+k*ε - pathProb (1+k*ε))/(1-pathProb (1+k*ε))) (𝓝[>] 0) (𝓝 2) := by
  have hc : ContinuousAt remLog 0 := by
    apply rem_strict.convexOn.continuousOn_interior.continuousAt
    rw [interior_Ici]
    exact Ioi_mem_nhds (by norm_num)
  have h := ((poisson_prob_limit hk).sub (degree_limit k)).div (degree_limit k) one_ne_zero
  rw [sub_self,zero_div] at h
  have hl := (degree_limit k).div (hc.tendsto.comp h) (by rw [rem_zero]; norm_num)
  rw [rem_zero,show (1:ℝ)/(1/2) = 2 by norm_num] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (branch_rem (lt_add_of_pos_right (1:ℝ) (mul_pos hk hε))).symm

theorem poisson_log_limit (hk : 0 < k) :
    Tendsto (fun ε => -log (pathProb (1+k*ε)) / ε) (𝓝[>] 0) (𝓝 k) := by
  have hlog : HasDerivAt (fun ε : ℝ => log (1+k*ε)) k 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).const_mul k).const_add 1).log (by simp)
    simpa using h
  have hd := hlog.tendsto_slope_zero_right
  simp only [zero_add,mul_zero,add_zero,log_one,sub_zero,smul_eq_mul,← div_eq_inv_mul] at hd
  have hb := poisson_branch_limit hk
  have hl := (((tendsto_const_nhds (x := k)).mul hb).div
    (hb.sub (tendsto_const_nhds (x := (1:ℝ)))) (by norm_num)).sub hd
  rw [show k*2/(2-1)-k = k by ring] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  let d := 1+k*ε
  let p := pathProb d
  have h : 1 < d := lt_add_of_pos_right _ (mul_pos hk he)
  have hp : p ∈ Ioo 0 1 := pathProb_mem h
  have e : log p = log d + (p-d) := by
    have h' := congrArg log (pathProb_eq h)
    rwa [log_mul (zero_lt_one.trans h).ne' (exp_pos _).ne',log_exp] at h'
  change k*((d-p)/(1-p))/((d-p)/(1-p)-1) - log d/ε = -log p/ε
  rw [e,div_sub_one (sub_pos.mpr hp.2).ne',show d-p-(1-p) = k*ε by unfold d; ring]
  have h1 := sub_pos.mpr hp.2
  field_simp
  <;> ring
run_cmd do
  for result in #[``poisson_prob_limit, ``poisson_branch_limit, ``poisson_log_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
