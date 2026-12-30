import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SpkFeedback

/-! Corollary 1, the finite feedback loss. Multiplication by the
positive denominator and completion of a square suffice for the
uniform cubic remainder, including t = 1. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Set
noncomputable section

lemma half_entropy_upper {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) :
    Real.binEntropy p ≤ Real.log 2 - 2*(1/2-p)^2 := by
  have hu : 0 ≤ 1-2*p := by linarith [hp.2]
  have h := stable_bec.separation (b := 0) (r := 1-2*p) le_rfl
    (by rw [abs_of_nonneg hu]; linarith [hp.1]) (Or.inr rfl)
  rw [profile_bec.zero] at h
  unfold deficit at h
  rw [show (1-(1-2*p))/2 = p by ring] at h
  linarith

lemma spk_quadratic {p t : ℝ} (ht : 0 < t) (hp : p ∈ Icc (0:ℝ) (1/2)) :
    spkObjective t p ≤ t*Real.log 2-Real.log 2/2*t^2+0.2935*t^3 := by
  have hp0 := hp.1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : ((Real.log 2)^2 + Real.log 2)/4 ≤ 0.2935 := by
    linarith only [Real.log_two_lt_d9,pow_le_pow_left₀ hL.le Real.log_two_lt_d9.le 2]
  have h : Real.binEntropy p ≤ (Real.log 2-t*Real.log 2/2+0.2935*t^2)*(1+t*p) := by
    linarith only [half_entropy_upper hp,sq_nonneg (1/2-p-t*Real.log 2/2),
      sq_nonneg (1/2-p),mul_le_mul_of_nonneg_right hC (sq_nonneg t),
      mul_le_mul_of_nonneg_right hp.2 (by positivity : 0 ≤ t^2*Real.log 2),
      show 0 ≤ t^3*p by positivity]
  unfold spkObjective
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h ht.le]

theorem feedback_loss_of_max {t C : ℝ} (ht : 0 < t) (hC : IsGreatest
    (spkObjective t '' Icc 0 (1/2)) C) :
    Real.log 2/2*t^2-0.2935*t^3 ≤ t*Real.log 2-C ∧
    t*Real.log 2-C ≤ Real.log 2/2*t^2 := by
  constructor
  · obtain ⟨p,hp,he⟩ := hC.1
    rw [← he]
    linarith only [spk_quadratic ht hp]
  have h := hC.2 (show spkObjective t (2:ℝ)⁻¹ ∈ spkObjective t '' Icc 0 (1/2)
    from ⟨_,by norm_num,rfl⟩)
  rw [sub_le_comm]
  refine le_trans ?_ h
  unfold spkObjective
  rw [Real.binEntropy_two_inv,le_div_iff₀ (by positivity)]
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith only [show 0 ≤ t^3*Real.log 2 by positivity]

theorem feedback_loss (spk : SabagPermuterKashyap2016) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    Real.log 2/2*t^2-0.2935*t^3 ≤ t*Real.log 2-feedbackNats t ∧
    t*Real.log 2-feedbackNats t ≤ Real.log 2/2*t^2 :=
  feedback_loss_of_max ht (spk_nats spk ht hu)

end
run_cmd do
  for result in #[``half_entropy_upper, ``spk_quadratic, ``feedback_loss_of_max, ``feedback_loss] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
