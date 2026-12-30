import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Sandwich
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitAsymptotic
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitSeries
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Peak

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {c k x : ℝ}

lemma peak_sandwich (hq : 3 ≤ q) (hc : 0 ≤ c) {p ε : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hε : 0 < ε) :
    (peakR q c (-log p/ε) - (1-p))/p ≤ (1-p)*maxR q c p (exp (-ε)) ∧
    (1-p)*maxR q c p (exp (-ε)) ≤ peakR q c (-log p/ε) := by
  have hh := neg_pos.mpr (log_neg hp.1 hp.2)
  have hk := div_pos hh hε
  have ht := unit_domain hq (show exp (-ε) ∈ Icc (0:ℝ) 1 from
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩)
  constructor
  · obtain ⟨x,hx,he⟩ := peak_attained hq hc hk
    have h := (cell_sandwich hq hc hx hh hε).2
    rw [neg_neg,exp_log hp.1,he] at h
    rw [div_le_iff₀ hp.1]
    have H := mul_le_mul_of_nonneg_left (pathR_le_maxR hq hc hp.1.le hp.2 ht hx)
      (mul_nonneg (sub_nonneg.mpr hp.2.le) hp.1.le)
    linarith
  · obtain ⟨x,hx,he⟩ := maxR_attained hq hc hp.1.le hp.2 ht
    have h := (cell_sandwich hq hc hx hh hε).1
    rw [neg_neg,exp_log hp.1,he] at h
    exact h.trans (mean_le_peak hq hc hk hx)

theorem path_limit (hq : 3 ≤ q) (hc : 0 ≤ c) (hk : 0 < k) :
    Tendsto (fun ε => pathValue q c (exp (-ε)) (1+k*ε)) (𝓝[>] 0) (𝓝 (2*peakR q c k)) := by
  let p := fun ε => pathProb (1+k*ε)
  have hp : Tendsto p (𝓝[>] 0) (𝓝 1) := poisson_prob_limit hk
  have hpeak := ((peak_cont hq hc).continuousAt (Ioi_mem_nhds hk)).tendsto.comp (poisson_log_limit hk)
  have hlo := (hpeak.sub (tendsto_const_nhds (x := (1:ℝ)) |>.sub hp)).div hp one_ne_zero
  rw [sub_self,sub_zero,div_one] at hlo
  have hmem : ∀ᶠ ε in 𝓝[>] (0:ℝ), p ε ∈ Ioo (0:ℝ) 1 ∧ 0 < ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ⟨pathProb_mem (lt_add_of_pos_right _ (mul_pos hk hε)),hε⟩
  have hm : Tendsto (fun ε => (1-p ε)*maxR q c (p ε) (exp (-ε))) (𝓝[>] 0) (𝓝 (peakR q c k)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hpeak
      (hmem.mono fun ε h => (peak_sandwich hq hc h.1 h.2).1)
      (hmem.mono fun ε h => (peak_sandwich hq hc h.1 h.2).2)
  apply ((poisson_branch_limit hk).mul hm).congr'
  filter_upwards [hmem] with ε h
  change ((1+k*ε-p ε)/(1-p ε))*((1-p ε)*_) = (1+k*ε-p ε)*maxR q c (p ε) (exp (-ε))
  rw [← mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr h.1.2).ne']

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
