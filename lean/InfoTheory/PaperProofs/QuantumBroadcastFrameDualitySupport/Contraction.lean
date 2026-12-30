import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.TwoBasisMax

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace TwoBasis

lemma lower_binary {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    -(p*log p) ≤ binEntropy p := by
  have hu := log_nonpos (sub_nonneg.mpr hp.2) (sub_le_self 1 hp.1)
  simp only [binEntropy,log_inv]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) hu]

lemma upper_binary {p x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) x) : binEntropy p ≤ x*(1-log x) := by
  have a : -(p * log p) ≤ -p*log x+x-p := by
    rcases hp.1.eq_or_lt with e|e
    · simp [← e,hx.1.le]
    have h := log_le_sub_one_of_pos (div_pos hx.1 e)
    rw [log_div hx.1.ne' e.ne',le_sub_iff_add_le,le_div_iff₀ e] at h
    linarith only [h]
  have b : -((1-p)*log (1-p)) ≤ p := by
    have h := self_sub_one_le_mul_log (sub_nonneg.mpr (hp.2.trans hx.2))
    linarith only [h]
  simp only [binEntropy,log_inv]
  linarith only [a,b,mul_le_mul_of_nonpos_right hp.2 (log_nonpos hx.1.le hx.2)]

lemma small_root {c p : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    (1 - sqrt (1-4*c*p*(1-p)))/2 ∈ Icc (0:ℝ) (c*p) := by
  let x := 1-4*c*p*(1-p)
  have he : (1-2*c*p)^2 ≤ x := by
    unfold x
    linarith only [mul_nonneg (mul_nonneg hc.1 (sub_nonneg.mpr hc.2)) (sq_nonneg p)]
  have hx := (sq_nonneg _).trans he
  have hu : x ≤ 1 := sub_le_self _
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.1) hp.1) (sub_nonneg.mpr hp.2))
  have hv := sqrt_le_sqrt he
  rw [sqrt_sq_eq_abs] at hv
  change (1-sqrt x)/2 ∈ _
  exact ⟨by nlinarith [sq_sqrt hx,sqrt_nonneg x],by linarith [(le_abs_self _).trans hv]⟩

/-- Tightness follows from an explicit rare-input distribution, including
the endpoint at which the two vectors coincide. -/
theorem sharp {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) {b : ℝ}
    (h : ∀ p ∈ Ioo (0:ℝ) 1, b * binEntropy p ≤ g (1-4*c*p*(1-p))) : b ≤ c := by
  by_contra! hb
  have hbp := hc.1.trans_lt hb
  rcases hc.1.eq_or_lt with e|e
  · have hu := h (1/2) (by constructor <;> norm_num)
    simp only [← e,mul_zero,zero_mul,sub_zero,g_one,one_div,binEntropy_two_inv] at hu
    exact (mul_pos hbp (log_pos one_lt_two)).not_ge hu
  let u := c*(1-log c)/(b-c) + 1
  have hu : c*(1-log c)/(b-c) < u := by unfold u;linarith
  have hu₀ : 0 < u := lt_of_le_of_lt (div_nonneg (mul_nonneg hc.1
    (by linarith [log_nonpos e.le hc.2])) (sub_nonneg.mpr hb.le)) hu
  let p := exp (-u)
  have hp : p ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hu₀)⟩
  have ht := (mul_le_mul_of_nonneg_left (lower_binary (Ioo_subset_Icc_self hp)) hbp.le).trans (h p hp)
  rw [g,← binEntropy_one_sub,show 1-(1+sqrt (1-4*c*p*(1-p)))/2 =
    (1-sqrt (1-4*c*p*(1-p)))/2 by ring] at ht
  have hx : c*p ∈ Ioc (0:ℝ) 1 := ⟨mul_pos e hp.1,mul_le_one₀ hc.2 hp.1.le hp.2.le⟩
  have hv := ht.trans (upper_binary hx (small_root hc (Ioo_subset_Icc_self hp)))
  rw [log_mul e.ne' hp.1.ne',show log p = -u from log_exp _] at hv
  rw [div_lt_iff₀ (sub_pos.mpr hb)] at hu
  linarith only [hv,mul_lt_mul_of_pos_left hu hp.1]

end TwoBasis

open Lean in
run_cmd do
  for n in #[``TwoBasis.sharp] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
