import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FeedbackBounds

/-! Explicit near-complete-erasure estimates for the gain, strict
advantage, and the ratio of the two losses. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

def noFeedbackNats (t : ℝ) :=
  if h : 0 ≤ t ∧ t ≤ 1 then constrainedCapacity (erasureDmc t h.1 h.2) else 0

def gainCoefficient := profileC (Real.log 2-1/2)

def gainError (t : ℝ) :=
  (feedbackNats t-noFeedbackNats t)/(gainCoefficient*t^(5/3:ℝ))-1

def lossRatio (t : ℝ) := (t*Real.log 2-feedbackNats t)/(t*Real.log 2-noFeedbackNats t)

lemma scaled_feedback_gain {c r f d : ℝ} (hc : 3/10 ≤ c) (hr : 0 < r) (hu : r ≤ 1/6)
    (hf : 0 ≤ f) (hf' : f ≤ r^12)
    (hd : c*r^10-7*r^12 ≤ d) (hd' : d ≤ c*r^10+22*r^11) :
    f < d ∧ |(d-f)/(c*r^10)-1| ≤ 100*r ∧ 0 ≤ f/d ∧ f/d ≤ 10*r^2 := by
  have ha : 0 < c := by linarith
  have h10 : 0 < r^10 := by positivity
  have he : r^12 ≤ r^10/36 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hu 2) h10.le]
  have hp : r^10/10 ≤ d := by
    linarith only [hd,he,mul_le_mul_of_nonneg_right hc h10.le,h10]
  have hdp : 0 < d := lt_of_lt_of_le (by positivity) hp
  have hc' : 0 < c*r^10 := by positivity
  refine ⟨by linarith only [hp,hf',he,h10],?_,by positivity,?_⟩
  · have h11 : r^12 ≤ r^11 := pow_le_pow_of_le_one hr.le (by linarith) (by omega)
    have hcc := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ r^11)
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hc',div_le_iff₀ hc']
    constructor <;> linarith only [hd,hd',hf,hf',h11,hcc,show 0 ≤ r^11 by positivity]
  rw [div_le_iff₀ hdp]
  linarith only [hf',mul_le_mul_of_nonneg_right hp (sq_nonneg r)]

theorem feedback_gain_bounds (spk : SabagPermuterKashyap2016) {t : ℝ}
    (ht : 0 < t) (hu : t ≤ (1/6:ℝ)^6) :
    noFeedbackNats t < feedbackNats t ∧ |gainError t| ≤ 100*t^(1/6:ℝ) ∧
    0 ≤ lossRatio t ∧ lossRatio t ≤ 10*(t^(1/6:ℝ))^2 := by
  have ht1 : t ≤ 1 := by linarith
  have f := feedback_loss spk ht ht1
  have hf : 0 ≤ t*Real.log 2-feedbackNats t := by
    linarith only [f.1,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (sq_nonneg t),
      mul_le_mul_of_nonneg_right ht1 (sq_nonneg t),sq_nonneg t]
  have hf' : t*Real.log 2-feedbackNats t ≤ t^2 := by
    linarith only [f.2,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (sq_nonneg t),sq_nonneg t]
  let r := t^(1/6:ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have h6 : r^6 = t := by
    unfold r
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have h10 : r^10 = t^(5/3:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have h11 : r^11 = t^(11/6:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have h12 : r^12 = t^2 := by rw [← h6]; ring
  have hs : r ≤ 1/6 :=
    (pow_le_pow_iff_left₀ hr.le (by norm_num : (0:ℝ) ≤ 1/6)
      (by decide : 6 ≠ 0)).mp (h6.trans_le hu)
  have hc : 3/10 ≤ gainCoefficient := by unfold gainCoefficient; linarith [profileC_decimals.1]
  have he : noFeedbackNats t = constrainedCapacity (erasureDmc t ht.le ht1) := by
    unfold noFeedbackNats
    rw [dite_eq_left (show 0 ≤ t ∧ t ≤ 1 from ⟨ht.le,ht1⟩)]
  have hd : gainCoefficient*r^10-7*r^12 ≤ t*Real.log 2-noFeedbackNats t := by
    rw [he,h10,h12]
    exact bec_capacity_converse t ht.le (by linarith)
  have hd' : t*Real.log 2-noFeedbackNats t ≤ gainCoefficient*r^10+22*r^11 := by
    rw [he,h10,h11]
    exact bec_capacity_upper t ht hu
  obtain ⟨h1,h2,h3⟩ := scaled_feedback_gain hc hr hs hf (hf'.trans_eq h12.symm) hd hd'
  rw [sub_sub_sub_cancel_left,h10] at h2
  exact ⟨by linarith only [h1],h2,h3⟩

end
run_cmd do
  for result in #[``scaled_feedback_gain, ``feedback_gain_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
