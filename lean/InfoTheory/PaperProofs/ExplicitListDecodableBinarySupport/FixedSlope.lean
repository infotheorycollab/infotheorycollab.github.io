import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedWalsh

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


/-- Natural log odds. Divide by log 2 for the slope in bits. -/
def odds (x : ℝ) := log (1-x) - log x
def threshold (x : ℝ) := 1 + log (1-x) / log 2
def tangent (p x : ℝ) := threshold x - p * odds x / log 2
def logistic (θ : ℝ) := tilt θ / (1+tilt θ)

variable {p x : ℝ}

lemma one_sub_pos (hp : p ∈ Ioc (0:ℝ) (1/2)) : 0 < 1-p := by linarith [hp.2]

lemma odds_pos (hp : p ∈ Ioo (0:ℝ) (1/2)) : 0 < odds p :=
  sub_pos.mpr (log_lt_log hp.1 (by linarith [hp.2]))

lemma odds_nonneg (hp : p ∈ Ioc (0:ℝ) (1/2)) : 0 ≤ odds p :=
  sub_nonneg.mpr (log_le_log hp.1 (by linarith [hp.2]))

lemma tilt_odds (hp : p ∈ Ioc (0:ℝ) (1/2)) : tilt (odds p) = p/(1-p) := by
  rw [tilt,odds,neg_sub,exp_sub,exp_log hp.1,exp_log (one_sub_pos hp)]

lemma logistic_mem {θ : ℝ} (ht : 0 ≤ θ) : logistic θ ∈ Ioc (0:ℝ) (1/2) := by
  have hz := tilt_pos θ
  exact ⟨div_pos hz (by linarith), (div_le_iff₀ (by linarith : 0 < 1 + tilt θ)).mpr
    (by linarith [tilt_le ht])⟩

lemma logistic_odds (hp : p ∈ Ioc (0:ℝ) (1/2)) : logistic (odds p) = p := by
  have h := one_sub_pos hp
  rw [logistic,tilt_odds hp]
  field_simp
  <;> ring

lemma log_logistic (θ : ℝ) : log (1-logistic θ) = -log (1+tilt θ) := by
  have h := tilt_pos θ
  rw [show 1-logistic θ = (1+tilt θ)⁻¹ by unfold logistic; field_simp; ring,log_inv]

lemma odds_logistic (θ : ℝ) : odds (logistic θ) = θ := by
  have h := tilt_pos θ
  rw [odds,log_logistic,logistic,log_div h.ne' (by linarith),tilt,log_exp]
  ring

lemma tangent_self (p : ℝ) : tangent p p = c p := by
  simp only [tangent,threshold,odds,c,h,binEntropy,log_inv]
  ring

lemma tangent_gap (hp : p ∈ Ioc (0:ℝ) (1/2)) (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    tangent p x - c p =
      (p*log (x/p) + (1-p)*log ((1-x)/(1-p))) / log 2 := by
  rw [← tangent_self p,log_div hx.1.ne' hp.1.ne',
    log_div (one_sub_pos hx).ne' (one_sub_pos hp).ne']
  unfold tangent threshold odds
  ring

lemma tangent_strict (hp : p ∈ Ioc (0:ℝ) (1/2)) (hx : x ∈ Ioc (0:ℝ) (1/2))
    (hne : x ≠ p) : tangent p x < c p := by
  rw [← sub_neg,tangent_gap hp hx]
  have hp' := one_sub_pos hp
  have h₁ := mul_lt_mul_of_pos_left
    (log_lt_sub_one_of_pos (div_pos hx.1 hp.1) (by
      rw [Ne,div_eq_one_iff_eq hp.1.ne']; exact hne)) hp.1
  have h₂ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (one_sub_pos hx) hp')) hp'.le
  rw [mul_sub,mul_div_cancel₀ _ hp.1.ne'] at h₁
  rw [mul_sub,mul_div_cancel₀ _ hp'.ne'] at h₂
  exact div_neg_of_neg_of_pos (by linarith) ln2

lemma tangent_le (hp : p ∈ Ioc (0:ℝ) (1/2)) (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    tangent p x ≤ c p := by
  by_cases h : x=p
  · rw [h,tangent_self]
  exact (tangent_strict hp hx h).le

lemma tangent_early (hp : p ≤ x) (hx : x ∈ Ioc (0:ℝ) (1/2))
    {θ : ℝ} (ht : 0 ≤ θ) (he : θ ≤ odds x) :
    tangent p (logistic θ) ≤ tangent p x := by
  have h := tangent_le hx (logistic_mem ht)
  rw [← tangent_self x] at h
  unfold tangent at *
  rw [odds_logistic] at h ⊢
  have hi := div_nonneg (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr he)) ln2.le
  simp only [sub_mul,mul_sub,sub_div] at hi
  linarith

lemma threshold_gap (hp : p ∈ Ioo (0:ℝ) (1/2)) : c p < threshold p := by
  rw [← tangent_self p,tangent]
  exact sub_lt_self _ (div_pos (mul_pos hp.1 (odds_pos hp)) ln2)

open Lean in
run_cmd do
  for n in #[``odds_pos, ``odds_nonneg, ``tilt_odds, ``logistic_mem, ``logistic_odds, ``log_logistic, ``odds_logistic, ``tangent_self, ``tangent_gap, ``tangent_strict, ``tangent_le, ``tangent_early, ``threshold_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
