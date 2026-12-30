import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonMainTerm
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonOverhead

/-! Separate the exponential margins from the rounded finite losses. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real
variable {n k w t M : ℕ} {a u z R H D : ℝ}

theorem main_log (hz : 0 < z) (D : ℝ) (n : ℕ) :
    log (mainTerm n z D) =
      n*log (1+z)+log z-2-n*D-3*log ((n:ℝ)+1) := by
  rw [mainTerm,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp]
  push_cast
  ring

theorem diagonal_margin (hn : 0 < n) (hw : w ≤ n) (hk : k ≤ n)
    (hz : 0 < z) (ha : 0 < a ∧ a < 1) (hu : 0 < u ∧ u < 1)
    (hwa : n*a = (w:ℝ)) (hku : n*u = (k:ℝ))
    (hM : 0 < (M:ℝ)) (hm : n*R-log 4 ≤ log M)
    (ht : log ((t:ℝ)+1) ≤ log (3-2*log z)+2*log ((n:ℝ)+1))
    (h : log 2-binEntropy a+binEntropy u+D+overhead z n/n ≤ R) :
    2*(2:ℝ)^n*(((t:ℝ)+1)*(n.choose k:ℝ)*(1+z)^n) ≤ M*(n.choose w:ℝ)*mainTerm n z D := by
  have h₀ : 0 < (n:ℝ) := by positivity
  have hw' : (0:ℝ)<n.choose w := by exact_mod_cast Nat.choose_pos hw
  have hk' : (0:ℝ)<n.choose k := by exact_mod_cast Nat.choose_pos hk
  have ht' : 0 < mainTerm n z D := by unfold mainTerm; positivity
  have hw₁ := log_le_log (exp_pos _) (choose_lower ha hw hwa)
  have hk₁ := log_le_log hk' (choose_upper hu hk hku)
  rw [log_exp,log_mul (by positivity) hw'.ne'] at hw₁
  rw [log_exp] at hk₁
  rw [← le_sub_iff_add_le',div_le_iff₀ h₀,overhead] at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  repeat rw [log_mul (by positivity) (by positivity)]
  rw [main_log hz,log_pow,log_pow]
  linarith only [h,hw₁,hk₁,hm,ht]

theorem target_margin (hn : 0 < n) (hz : 0 < z ∧ z < 1) (hM : 0 < (M:ℝ))
    (hm : n*R-log 4 ≤ log M)
    (h : log 2-log (1+z)-R+D+overhead z n/n ≤ H) :
    2*(2:ℝ)^n*exp (-(n:ℝ)*H) ≤ M*mainTerm n z D := by
  have hz' := hz.1
  have ht' : 0 < mainTerm n z D := by unfold mainTerm; positivity
  have h₁ := log_nonneg (show 1 ≤ 3-2*log z by linarith [log_nonpos hz.1.le hz.2.le])
  have h₂ := log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < (n:ℝ)),overhead] at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  repeat rw [log_mul (by positivity) (by positivity)]
  rw [main_log hz.1,log_pow,log_exp]
  linarith only [h,hm,h₁,h₂]

end
open Lean Elab Command in
run_cmd do
  for result in #[``main_log,``diagonal_margin,``target_margin] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
