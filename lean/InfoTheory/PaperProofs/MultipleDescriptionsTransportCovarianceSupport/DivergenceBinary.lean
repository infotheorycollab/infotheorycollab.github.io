import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Divergence

/-! Bernoulli KL and the central rate deficit, including both endpoints. -/
noncomputable section
open Real InfoTheory.Bridge
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Divergence

def binaryKL (d e : ℝ) :=
  (d+e)*log2 ((d+e)/d) + (1-d-e)*log2 ((1-d-e)/(1-d))

theorem binary_eq {d e : ℝ} (hd : 0 < d) (hd' : d < 1)
    (he : -d ≤ e) (he' : e ≤ 1-d) :
    klDivergence (ProbDist.bernoulli (d+e) (by linarith) (by linarith))
      (ProbDist.bernoulli d hd.le hd'.le) = binaryKL d e := by
  rw [kl_sum, Fintype.sum_bool]
  simp [ProbDist.bernoulli, binaryKL, sub_add_eq_sub_sub]

theorem binary_lower {d e : ℝ} (hd : 0 < d) (hd' : d < 1)
    (he : -d ≤ e) (he' : e ≤ 1-d) : 2 / log 2 * e^2 ≤ binaryKL d e := by
  have h := pinsker_bool (ProbDist.bernoulli (d+e) (by linarith) (by linarith))
    (ProbDist.bernoulli d hd.le hd'.le)
    (fun a ha => by cases a <;> simp [ProbDist.bernoulli] at ha <;> linarith)
  rw [binary_eq hd hd' he he'] at h
  change 2 * (d + e - d)^2 ≤ _ at h
  rw [add_sub_cancel_left] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ logtwo, mul_comm (binaryKL _ _)]
  exact h

theorem binary_shape {d : ℝ} (hd : 0 < d) (hd' : d < 1) (e : ℝ) :
    binaryKL d e = (coeff d e + coeff (1-d) (-e)) * e^2 := by
  rw [binaryKL, sub_eq_add_neg (1-d) e, coeff_identity hd, coeff_identity (sub_pos.mpr hd')]
  ring

theorem binary_local {d ε : ℝ} (hd : 0 < d) (hd' : d < 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ →
      |binaryKL d e - 1/(2*log 2*d*(1-d))*e^2| ≤ ε*e^2 := by
  let F (x : ℝ) := coeff d x + coeff (1-d) (-x)
  have hc : ContinuousAt F 0 :=
    (coeff_cont (q := fun _ => d) (e := fun x => x) continuousAt_const continuousAt_id hd rfl).add
      (coeff_cont (q := fun _ => 1-d) (e := fun x => -x) continuousAt_const
        continuousAt_id.neg (sub_pos.mpr hd') (neg_zero))
  have hz : F 0 = 1/(2*log 2*d*(1-d)) := by
    simp only [F, coeff, neg_zero, zero_div, shape_zero]
    have := logtwo
    have := sub_pos.mpr hd'
    field_simp
    ring
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ,hδ,fun e he => ?_⟩
  have hh := h (x := e) (by simpa [Real.dist_eq] using he)
  rw [Real.dist_eq, hz] at hh
  rw [binary_shape hd hd', ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg e)]
  exact mul_le_mul_of_nonneg_right hh.le (sq_nonneg _)

private theorem half_entropy {a : ℝ} (ha : 0 ≤ a) :
    a * log2 (a / (1/2)) = a - negPLogP a := by
  rcases ha.eq_or_lt with h|h
  · simp [← h, negPLogP]
  rw [negPLogP, if_neg (not_le.mpr h), log2, log2, Real.log_div h.ne' (by norm_num),
    Real.log_div one_ne_zero (by norm_num), log_one]
  have := logtwo
  field_simp
  ring

theorem central_eq {t : ℝ} (h : -1/2 ≤ t) (h' : t ≤ 1/2) :
    1 - binaryEntropy (1/2+t) = binaryKL (1/2) t := by
  rw [binaryEntropy, binaryKL, show 1-(1:ℝ)/2 = 1/2 by norm_num,
    half_entropy (by linarith : 0 ≤ 1/2+t), half_entropy (by linarith : 0 ≤ 1/2-t),
    show 1-(1/2+t) = 1/2-t by ring]
  ring

theorem central_lower {t : ℝ} (h : -1/2 ≤ t) (h' : t ≤ 1/2) :
    2 / log 2 * t^2 ≤ 1 - binaryEntropy (1/2+t) := by
  rw [central_eq h h']
  exact binary_lower (by norm_num) (by norm_num) (by linarith) (by linarith)

theorem central_local {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      |1 - binaryEntropy (1/2+t) - 2/log 2*t^2| ≤ ε*t^2 := by
  obtain ⟨δ,hδ,h⟩ := binary_local (d := 1/2) (by norm_num) (by norm_num) hε
  refine ⟨min δ (1/2), by positivity, fun t ht => ?_⟩
  rw [lt_min_iff, abs_lt] at ht
  rw [central_eq (by linarith [(abs_lt.mp ht.2).1] : -1/2 ≤ t) (by linarith [(abs_lt.mp ht.2).2]),
    show 2/log 2 = 1/(2*log 2*(1/2)*(1-1/2)) by have := logtwo; field_simp; ring]
  exact h t (abs_lt.mpr ht.1)

run_cmd do
  for result in [``binary_eq, ``binary_lower, ``binary_local, ``central_eq, ``central_lower, ``central_local] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Divergence
