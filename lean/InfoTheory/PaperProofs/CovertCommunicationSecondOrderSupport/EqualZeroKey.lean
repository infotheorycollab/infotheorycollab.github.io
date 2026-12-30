import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellSizes
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroUnion

/-! Theorem 3(2). The least integer key size putting the whole rectangular book
above the constant log density by 20 log w. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalZero_key {D : ℝ} (hD : 0 < D) (V ε : ℝ) {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    let b := √V * gaussQinv (1-ε)
    ∀ᶠ w : ℕ in atTop, ∀ M : ℕ, 0 < M → |log M - binaryRate D V ε w| ≤ L →
      ∃ K : ℕ, 0 < K ∧ (0 < b → K = 1) ∧
        |log K - max (-b) 0 * √w| ≤ 24*log w ∧
        K * (A / √M) ≤ 1/2 ∧ 1 / √M ≤ 1 / (w:ℝ)^10 ∧
        √(exp (D*w) / (K*M : ℕ)) ≤ 1 / (w:ℝ)^10 := by
  intro b
  let j := if 0 < V then (1:ℝ)/2 else 0
  have hj : 0 ≤ j ∧ j ≤ 1 := by unfold j; split <;> norm_num
  have ht : Tendsto (fun w : ℕ => √(w:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun w : ℕ => 22 * log w / √w) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 22
    simpa only [Function.comp_def,mul_zero,← sqrt_eq_rpow,← mul_div_assoc] using h
  have hk : ∀ᶠ w : ℕ in atTop, 0 < b → 22*log w ≤ b*√w := by
    by_cases h : 0 < b
    · filter_upwards [hl.eventually (gt_mem_nhds h),eventually_gt_atTop 0] with w hw hp _
      exact ((div_lt_iff₀ (by positivity)).mp hw).le
    exact Eventually.of_forall fun _ hp => (h hp).elim
  have hg := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hk,hg.eventually (eventually_ge_atTop (max L (max (log 2) (log (2*A))))),
    ht.eventually (eventually_ge_atTop ((4*|b|+300)/D)),eventually_ge_atTop 1]
      with w hb hw ht' hw' M hM hr
  change max L (max (log 2) (log (2*A))) ≤ log w at hw
  obtain ⟨hL',h2,hA'⟩ := (show L ≤ log w ∧ log 2 ≤ log w ∧ log (2*A) ≤ log w by
    simpa only [max_le_iff] using hw)
  have hw0 : 0 < (w:ℝ) := by positivity
  have hm : 0 < (M:ℝ) := by positivity
  have hlog := hL.trans_le hL'
  have hlg := log_le_sub_one_of_pos (sqrt_pos.mpr hw0)
  rw [log_sqrt hw0.le] at hlg
  have hlin : 4*|b| * √w + 150*log w ≤ D*w := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mp ht') (sqrt_nonneg (w:ℝ))
    nlinarith only [hh,hlg,congrArg (fun t => t*D) (sq_sqrt hw0.le)]
  change |log M - (D*w + b*√w + j*log w)| ≤ L at hr
  have hlo : -|b| * √w ≤ b*√w := mul_le_mul_of_nonneg_right (neg_abs_le _) (sqrt_nonneg _)
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hr
  have hj₁ := mul_nonneg hj.1 hlog.le
  have hj₂ := mul_le_mul_of_nonneg_right hj.2 hlog.le
  let H := D*w + 20*log w
  let K := multiLeastKey M H
  obtain ⟨hK,hKM,_,he,hkl,hku⟩ := multiLeastKey_spec hM H
  change 0 < K at hK
  have hkc : 0 < (K:ℝ) := by positivity
  have h0 : 0 ≤ log K := log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr hK)
  have hl : H - log M ≤ log K := (le_max_left _ _).trans hkl
  have hu : log K ≤ max (H-log M) 0 + log 2 := hku
  have hku' : log K ≤ |b| * √w + 22*log w := by
    unfold H at hu
    rcases le_total 0 (D*w + 20*log w - log M) with h|h
    · rw [max_eq_left h] at hu
      linarith only [hu,hlo,hL',hl₁,hj₁,h2]
    rw [max_eq_right h] at hu
    linarith only [hu,hlog,h2,mul_nonneg (abs_nonneg b) (sqrt_nonneg (w:ℝ))]
  refine ⟨K,hK,fun h => he.mpr ?_,?_,?_,?_,?_⟩
  · unfold H
    linarith only [hb h,hL',hl₁,hj₁,hlog]
  · unfold H at hl
    rcases le_total b 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h),abs_le]
      rw [abs_of_nonpos h] at hku'
      constructor <;> linarith only [hl,hku',hl₂,hj₂,hL',hlog]
    rw [max_eq_right (neg_nonpos.mpr h),zero_mul,sub_zero,abs_of_nonneg h0]
    rcases h.eq_or_lt with hh|hh
    · rw [← hh,abs_zero,zero_mul,zero_add] at hku'
      linarith only [hku',hlog]
    rw [show K = 1 from he.mpr (show H ≤ log M by unfold H; linarith only [hb hh,hL',hl₁,hj₁,hlog]),Nat.cast_one,log_one]
    positivity
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,
      show (K:ℝ)*A*2 = K*(2*A) by ring,← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul hkc.ne' (by positivity),Real.log_sqrt hm.le]
    linarith only [hku',hlin,hA',hl₁,hL',hlog,hj₁,hlo,mul_nonneg (abs_nonneg b) (sqrt_nonneg (w:ℝ))]
  · apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_sqrt hm.le]
    norm_num
    linarith only [hlin,hl₁,hL',hlog,hj₁,hlo,mul_nonneg (abs_nonneg b) (sqrt_nonneg (w:ℝ))]
  · apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [one_div,inv_pow,le_inv_comm₀ (by positivity) (by positivity),inv_div,
      le_div_iff₀ (by positivity),← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),log_exp,log_pow,log_pow]
    change H ≤ log ((K*M:ℕ):ℝ) at hKM
    unfold H at hKM
    rw [Nat.cast_mul] at hKM
    norm_num
    linarith

end
open Lean in
run_cmd do
  for decl in [``equalZero_key] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
