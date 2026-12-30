import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Peak

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {c k x : ℝ}

lemma tail_strict {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hle : ∀ v : ℝ, 0 < v → f v ≤ g v) (hlt : ∀ᶠ v in atTop, f v < g v) :
    (∫ v in Ioi 0, f v) < ∫ v in Ioi 0, g v := by
  rw [← sub_pos,← integral_sub hg hf]
  have h : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun v => g v - f v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact sub_nonneg.mpr (hle v hv)
  apply (setIntegral_pos_iff_support_of_nonneg_ae h (hg.sub hf)).mpr
  obtain ⟨a,ha⟩ := eventually_atTop.1 hlt
  have hv : 0 < volume (Ioo (max a 0) (max a 0 + 1)) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
  refine lt_of_lt_of_le hv (measure_mono ?_)
  intro v hv
  exact ⟨(sub_pos.mpr (ha v ((le_max_left _ _).trans hv.1.le))).ne',
    (le_max_right _ _).trans_lt hv.1⟩

lemma peak_strict (hq : 3 ≤ q) (hc : 0 ≤ c) :
    StrictMonoOn (peakR q c) (Ioi (0:ℝ)) := by
  intro a ha b hb hab
  obtain ⟨x,hx,he⟩ := peak_attained hq hc ha
  rw [← he]
  have hs (v : ℝ) (hv : 0 < v) : expPay q c a x v < expPay q c b x v := by
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    unfold expPay
    refine mul_lt_mul_of_pos_left (signal_strict hq hc hx
      ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
      ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩ ?_) (exp_pos _)
    exact exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_left hv ha0 hab))
  exact lt_of_lt_of_le (tail_strict (expPay_int hq hc ha hx) (expPay_int hq hc hb hx)
    (fun v hv => (hs v hv).le) (eventually_gt_atTop 0 |>.mono hs)) (mean_le_peak hq hc hb hx)

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
