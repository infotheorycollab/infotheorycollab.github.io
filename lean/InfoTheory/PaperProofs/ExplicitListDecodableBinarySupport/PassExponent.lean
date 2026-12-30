import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Explicit exponential obstruction with only two independent size cutoffs. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Filter Topology

lemma log_term (γ : ℝ) : Tendsto (fun m : ℕ =>
    (log (m+1:ℝ)-log γ)/(m:ℝ)) atTop (𝓝 0) := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun m : ℕ => log ((m:ℝ)+1)/(m+1:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm
  have hv : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hi := (hu.mul (hv.const_add 1)).sub (hv.const_mul (log γ))
  rw [zero_mul,mul_zero,sub_zero] at hi
  refine hi.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop 0)] with m hm'
  field_simp

def expo (γ η : ℝ) := γ*log 2*η/8

lemma expo_pos {γ η : ℝ} (hg : 0 < γ) (he : 0 < η) : 0 < expo γ η := by
  have := ln2
  unfold expo;positivity

lemma delta_eventually {η : ℝ} (he : 0 < η) (γ : ℝ) :
    ∀ᶠ m : ℕ in atTop, log (delta m η)-log γ ≤ -(m:ℝ)*log 2*η/2 := by
  have h := (log_term γ).eventually (gt_mem_nhds (half_pos (mul_pos ln2 he)))
  filter_upwards [h,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop 0)] with m hm hm'
  rw [delta,log_mul (by positivity) (exp_pos _).ne',log_exp]
  linarith only [(div_lt_iff₀ hm').mp hm]

lemma exp_contradiction {γ η : ℝ} {m N d L : ℕ} (hg : 0 < γ) (he : 0 < η)
    (hn : γ*N/2 ≤ d) (hm : log 2 < expo γ η*m)
    (hs : log (delta m η)-log γ ≤ -(m:ℝ)*log 2*η/2)
    (hN : 0 < N) (hl : log L ≤ expo γ η*m*N) :
    (L:ℝ)*2^N*delta m η^d < γ^d := by
  rcases Nat.eq_zero_or_pos L with h|h
  · subst L;simp;positivity
  have hd := delta_pos m η
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  unfold expo at hl hm
  linarith only [hl,mul_lt_mul_of_pos_right hm (Nat.cast_pos.mpr hN : (0:ℝ)<N),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg d : (0:ℝ) ≤ d),
    mul_le_mul_of_nonneg_right hn
      (show 0 ≤ (m:ℝ)*log 2*η from mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ln2.le) he.le)]

open Lean in
run_cmd do
  for n in #[``log_term, ``expo, ``expo_pos, ``delta_eventually, ``exp_contradiction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
