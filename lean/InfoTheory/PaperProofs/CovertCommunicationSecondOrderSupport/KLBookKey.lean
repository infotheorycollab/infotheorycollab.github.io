import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookThreshold
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellSizes

/-! Subcapacity key rounding. A uniform square-root remainder survives
the integer roundings of the message and key sizes. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem klBook_key {D V C L A : ℝ} (hD : 0 < D) (hv : 0 < V)
    (hC : 0 < C) (hL : 0 < L) (hA : 0 < A) (U ε : ℝ) :
    ∃ H > 0, ∀ᶠ w : ℕ in atTop, ∀ M : ℕ, 0 < M →
      |log M - binaryRate D U ε w| ≤ L →
      ∃ K : ℕ, 0 < K ∧ w*D + √(V*w*log w) + C*log w ≤ log ((K*M:ℕ):ℝ) ∧
        |log K - √(V*w*log w)| ≤ H*√w ∧
        K*(A/√M) ≤ 1/(w:ℝ)^10 ∧ 1/√M ≤ 1/(w:ℝ)^10 := by
  let b := √U*gaussQinv (1-ε)
  let P := L+|b|+1
  let H := P+2*C+log 2
  have hP : 0 < P := by unfold P; positivity
  have hH : 0 < H := by unfold H; positivity
  let G := P + H + |log (A+1)| + 20
  have hG : 0 < G := by unfold G; positivity
  refine ⟨H,hH,?_⟩
  have ht : Tendsto (fun w : ℕ => √(w:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (8*G/D)),
    ht.eventually (eventually_ge_atTop (32*V/D^2)),eventually_gt_atTop 1]
      with w hg hv' hw M hM hr
  have hw' : (1:ℝ) < w := by exact_mod_cast hw
  have hw0 := zero_lt_one.trans hw'
  have hs : 1 ≤ √(w:ℝ) := by simpa using sqrt_le_sqrt hw'.le
  have hlog := log_pos hw'
  have hl := log_le_sub_one_of_pos (sqrt_pos.mpr hw0)
  rw [log_sqrt hw0.le] at hl
  have hM' := (Nat.cast_pos.mpr hM : 0 < (M:ℝ))
  have hm : |log M - D*w| ≤ P*√w := by
    have hb := abs_le.mp (show |b*√w| ≤ |b| * √w by rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)])
    change |log M - (D*w + b*√w + (if 0 < U then (1:ℝ)/2 else 0)*log w)| ≤ L at hr
    unfold P
    split at hr <;> rw [abs_le] at hr ⊢ <;> constructor <;>
      linarith only [hr,hb,hl,hlog,hs,mul_le_mul_of_nonneg_left hs hL.le]
  let T := √(V*w*log w)
  have ht' : 0 ≤ T := sqrt_nonneg _
  have htu : T ≤ D*w/4 := by
    have hlin : V*log w ≤ D^2*w/16 := by
      have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hD)).mp hv') (sqrt_nonneg (w:ℝ))
      rw [mul_right_comm (√(w:ℝ)),← pow_two,sq_sqrt hw0.le] at hh
      linarith only [hh,mul_le_mul_of_nonneg_left hl hv.le,hv]
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hlin hw0.le]
  let a := w*D+T+C*log w
  let K := multiLeastKey M a
  obtain ⟨hK,hKM,_,_,hk',hk''⟩ := multiLeastKey_spec hM a
  change 0 < K at hK
  have hk : |log K-T| ≤ H*√w := by
    have hl' : w*D+T+C*log w-log M ≤ log K := (le_max_left _ _).trans hk'
    have hu : log K ≤ max (w*D+T+C*log w-log M) 0+log 2 := hk''
    rw [abs_le] at hm ⊢
    have h2 := mul_le_mul_of_nonneg_left hs (log_nonneg one_le_two)
    unfold H
    constructor
    · linarith only [hl',hm,mul_pos hC hlog,mul_pos hC (zero_lt_one.trans_le hs),h2,log_pos (by norm_num : (1:ℝ)<2)]
    rcases le_total 0 (w*D+T+C*log w-log M) with h|h
    · rw [max_eq_left h] at hu
      linarith only [hu,hm,h2,mul_le_mul_of_nonneg_left hl hC.le,hC]
    rw [max_eq_right h] at hu
    linarith only [hu,ht',h2,mul_pos hC (zero_lt_one.trans_le hs),mul_pos hP (zero_lt_one.trans_le hs)]
  refine ⟨K,hK,hKM,hk,?_⟩
  have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hK
  have hK0 := zero_lt_one.trans_le hK'
  have hbig : (K:ℝ)*(A+1)/√M ≤ 1/(w:ℝ)^10 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← Real.log_le_log_iff
      (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_sqrt hM'.le]
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mp hg) (sqrt_nonneg (w:ℝ))
    rw [mul_right_comm (√(w:ℝ)),← pow_two,sq_sqrt hw0.le] at hh
    unfold G at hh
    have ha := (le_abs_self (log (A+1))).trans
      (le_mul_of_one_le_right (abs_nonneg _) hs)
    norm_num
    linarith only [hh,ha,hl,htu,(abs_le.mp hk).2,(abs_le.mp hm).1,
      mul_pos hP (zero_lt_one.trans_le hs),mul_pos hD hw0]
  constructor
  · rw [← mul_div_assoc]
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK0.le) (sqrt_nonneg _)) hbig
  exact le_trans (div_le_div_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le hK' (by linarith)) (sqrt_nonneg _)) hbig

end
open Lean in
run_cmd do
  for decl in [``klBook_key] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
