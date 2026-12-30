import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Redundancy

/-! Small-radius separation from monotonicity of squared redundancy per unit radius. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set

lemma hundredth : -4.606 < log 0.01 ∧ log 0.01 < -4.605 := by
  rw [show (0.01:ℝ) = ((2*5)^2)⁻¹ by norm_num,log_inv,log_pow,
    log_mul (by norm_num) (by norm_num)]
  norm_num
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_five_gt_d9,log_five_lt_d9]

lemma coeff_der {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t*(coeff t)^2) (coeff x*((log x)^2/2+log x-1)) x := by
  have hl := hasDerivAt_log hx.ne'
  have h := (((hl.pow 2).div_const 2).sub hl).add_const 1
  convert (hasDerivAt_id' x).mul (h.pow 2) using 1
  · rfl
  simp only [Pi.pow_apply,Pi.sub_apply]
  unfold coeff
  field_simp
  ring

lemma coeff_mono : StrictMonoOn (fun t => t*(coeff t)^2) (Ioc (0:ℝ) 0.01) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact fun x hx => (coeff_der hx.1).continuousAt.continuousWithinAt
  rw [interior_Ioc]
  intro x hx
  have hl := (log_lt_log hx.1 hx.2).trans hundredth.2
  rw [(coeff_der hx.1).deriv]
  apply mul_pos
  · unfold coeff; nlinarith [sq_nonneg (log x)]
  · nlinarith

lemma eta_sq {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 0.01) : eta p ^ 2 ≤ 5.48*p := by
  have he := coeff_mono.monotoneOn hp (right_mem_Ioc.mpr (by norm_num)) hp.2
  have hu : coeff 0.01 ≤ 16.215 := by unfold coeff; nlinarith [hundredth.1,hundredth.2]
  have hl : 0 ≤ coeff 0.01 := by unfold coeff; nlinarith [hundredth.2,sq_nonneg (log 0.01)]
  have hf : p * coeff p ^ 2 ≤ 5.48 * log 2 ^ 2 := by
    nlinarith only [he,pow_le_pow_left₀ hl hu 2,log_two_gt_d9]
  rw [eta,div_pow,div_le_iff₀ (sq_pos_of_pos ln2)]
  nlinarith only [mul_le_mul_of_nonneg_left hf hp.1.le]

theorem lower_separation {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 0.01) : RP p < BZ p := by
  have hm : p ∈ Ioo (0:ℝ) (1/2) := ⟨hp.1,by linarith [hp.2]⟩
  have hr := RP_mem hm
  by_contra! h
  have he : 1-RP p < eta p := by linarith [bz_low hm]
  have hd := sub_pos.mpr hr.2
  have hs := (pow_le_pow_left₀ hd.le he.le 2).trans (eta_sq hp)
  have hu : 0.765 < RP p := by nlinarith [hp.2]
  have hh : 8 ≤ 2/(1-RP p) := (le_div_iff₀ hd).mpr (by linarith)
  have hl := log_le_log (by norm_num) hh
  rw [show (8:ℝ) = 2^3 by norm_num,log_pow] at hl
  norm_num at hl
  have ha : 2.57 ≤ log (2/(1-RP p))+1/2 := by linarith [log_two_gt_d9]
  have hb := mul_le_mul hu.le ha (by norm_num) hr.1.le
  have hg := low_radius hr
  rw [(RP_spec hm).2] at hg
  have ht := mul_le_mul log_two_lt_d9.le hs (sq_nonneg _) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hb hp.1.le,hg,ht,hp.1]

open Lean in
run_cmd do
  for n in #[``hundredth, ``coeff_der, ``coeff_mono, ``eta_sq, ``lower_separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
