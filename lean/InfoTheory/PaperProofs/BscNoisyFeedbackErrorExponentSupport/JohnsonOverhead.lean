import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonTilt
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ClosedRate

/-! The half-size subcode and all polynomial losses. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Filter Topology
variable {n t : ℕ} {z c R : ℝ}

def overhead (z : ℝ) (n : ℕ) :=
  log (3-2*log z) + log 4 + log 2 - log z + 2 + 6*log (n+1:ℝ)

theorem overhead_limit (z : ℝ) :
    Tendsto (fun n : ℕ => overhead z n/n) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) hn
  have hl : Tendsto (fun n : ℕ => log (n+1:ℝ)/(n+1:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hh
  have h₁ := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hn
  have h₂ := (hl.mul (h₁.const_add 1)).const_mul 6
  have h₃ := ((tendsto_const_nhds (x:=log (3-2*log z)+log 4+log 2-log z+2)).div_atTop hn).add h₂
  simp only [zero_mul,mul_zero,zero_add] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n h
  unfold overhead
  field_simp

theorem message_log (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, 0 < ((rateMessages R n / 2:ℕ):ℝ) ∧
      n*R-log 4 ≤ log ((rateMessages R n / 2:ℕ):ℝ) := by
  filter_upwards [eventually_rate_two hR] with n hn
  have h : 0 < ((rateMessages R n / 2:ℕ):ℝ) := by
    exact_mod_cast (show 0 < rateMessages R n / 2 by omega)
  have he : exp (n*R) ≤ (rateMessages R n:ℝ) := Nat.le_ceil _
  have hh : (rateMessages R n:ℝ) ≤ 4*((rateMessages R n / 2:ℕ):ℝ) := by
    exact_mod_cast (show rateMessages R n ≤ 4*(rateMessages R n/2) by omega)
  have hl := Real.log_le_log (exp_pos _) (he.trans hh)
  rw [log_exp,log_mul (by norm_num) h.ne'] at hl
  exact ⟨h,by linarith only [hl]⟩

theorem steps_log (hz : 0 < z ∧ z < 1) (hc : z ≤ c ∧ c ≤ 1)
    (n : ℕ) :
    log (((halfSteps n c z+halfSteps n c z:ℕ):ℝ)+1) ≤
      log (3-2*log z)+2*log ((n:ℝ)+1) := by
  have h₁ := log_nonpos hz.1.le hz.2.le
  have h₂ : (halfSteps n c z:ℝ) ≤ (n:ℝ)^2*(-log z)+1 := by
    have ht := Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg (n:ℝ))
      (log_nonneg ((one_le_div hz.1).mpr hc.1)))
    refine ht.le.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) _)
    rw [log_div (hz.1.trans_le hc.1).ne' hz.1.ne']
    linarith only [log_nonpos (hz.1.le.trans hc.1) hc.2]
  have h₃ : 0 < 3-2*log z := by linarith
  rw [show (2:ℝ)*log ((n:ℝ)+1) = log (((n:ℝ)+1)^2) by rw [log_pow]; norm_num,
    ← log_mul h₃.ne' (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [Nat.cast_add]
  nlinarith only [h₂,h₁,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (neg_nonneg.mpr h₁),
    Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]

end
open Lean Elab Command in
run_cmd do
  for result in #[``overhead_limit,``message_log,``steps_log] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
