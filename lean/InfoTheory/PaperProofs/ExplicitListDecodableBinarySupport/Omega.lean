import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Small
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Noise

/-! Quantified asymptotic remainders. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set Filter Topology Asymptotics

lemma log_scale {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    p*log (1/p) ≤ 2*p*log (2/d)+d^2 := by
  have hh := log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hd) hp)
  rw [log_div (pow_ne_zero 2 hd.ne') hp.ne',log_pow] at hh
  have hz := mul_le_mul_of_nonneg_left hh hp.le
  rw [mul_sub p (d^2/p),mul_div_cancel₀ _ hp.ne'] at hz
  rw [log_div (by norm_num) hp.ne', log_one, log_div (by norm_num) hd.ne']
  norm_num at hz
  linarith only [hz,hp,mul_pos hp ln2]

lemma redundancy_sq {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    p*log (1/p) ≤ 4*(1-RP p)^2 := by
  have hr := RP_mem hp
  have hd := sub_pos.mpr hr.2
  by_cases h : 1/2 ≤ RP p
  · have hl := log_pos (show 1 < 2/(1-RP p) from (one_lt_div hd).mpr (by linarith [hr.1]))
    have hs := low_radius hr
    rw [(RP_spec hp).2] at hs
    have hb := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ log (2/(1-RP p))+1/2)) hp.1.le
    have hu := mul_le_mul_of_nonneg_right log_two_lt_d9.le (sq_nonneg (1-RP p))
    linarith only [hb,hu,hs,log_scale hp.1 hd,hp.1,sq_nonneg (1-RP p)]
  · have hl := log_le_sub_one_of_pos (div_pos one_pos hp.1)
    have hb := mul_le_mul_of_nonneg_left hl hp.1.le
    rw [mul_sub,mul_div_cancel₀ _ hp.1.ne'] at hb
    nlinarith [hp.1]

theorem low_omega :
    (fun p : ℝ => √(p*(log (1/p)/log 2))) =O[𝓝[>] 0] (fun p => 1-RP p) := by
  refine isBigO_iff.mpr ⟨3,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with p hp
  have hd := sub_pos.mpr (RP_mem hp).2
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),abs_of_pos hd]
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ ln2]
  nlinarith only [redundancy_sq hp,
    mul_le_mul_of_nonneg_right log_two_gt_d9.le (sq_nonneg (1-RP p)),sq_nonneg (1-RP p)]

theorem M_bigO :
    (fun ε : ℝ => M (1/2-ε)-RP (1/2-ε)) =O[𝓝[>] 0] (fun ε => ε^3) := by
  refine isBigO_iff.mpr ⟨16,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/4)] with ε hε
  have he : ε ∈ Ioo (0:ℝ) (1/2) := ⟨hε.1,by linarith [hε.2]⟩
  have hh := M_error he
  have hu := (near_half (Ioo_subset_Ico_self he)).2.2
  have hl : 1/4 ≤ log 2*(1-4*ε^2) :=
    le_trans (b := 0.6931471803*(3/4)) (by norm_num)
      (mul_le_mul (by linarith [log_two_gt_d9]) (by nlinarith [hε.1,hε.2]) (by norm_num) ln2.le)
  have hc := (c_maps (noise_mem he)).1
  have hb := (le_div_iff₀ (by linarith : 0 < log 2*(1-4*ε^2))).mp hu
  have hn : c (1/2-ε) ≤ 8*ε^2 := by nlinarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh.1),abs_of_pos (pow_pos he.1 3)]
  linarith only [hh.2,mul_le_mul_of_nonneg_left hn he.1.le]

open Lean in
run_cmd do
  for n in #[``log_scale, ``redundancy_sq, ``low_omega, ``M_bigO] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
