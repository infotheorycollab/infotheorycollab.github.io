import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroConverse

/-! Theorem 3(2). Uniform transfer from rounded weights to the printed
message and key normalizations. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def fixedKeyTarget (A D V ε : ℝ) (n : ℕ) :=
  A*D*√n + gaussQinv (1-ε) * √(A*V) * (n:ℝ)^(1/4:ℝ)

theorem equalZero_backoff {a H : ℝ} (ha : 0 < a) :
    ∀ᶠ w : ℕ in atTop, ∀ n : ℕ, 0 < n → a * √n ≤ (w:ℝ)+H →
      3 / (w:ℝ)^10 ≤ 4 / (n:ℝ)^4 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max H ((2/a)^4))),eventually_gt_atTop 0] with w hw hp n hn he
  obtain ⟨hh,hc⟩ := max_le_iff.mp hw
  have hb : √n ≤ 2/a * (w:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith
  have hs := pow_le_pow_left₀ (sqrt_nonneg _) hb 8
  rw [mul_pow,show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  have hh' := pow_le_pow_left₀ (by positivity) hc 2
  rw [← pow_mul] at hh'
  have hh'' : (n:ℝ)^4 ≤ (w:ℝ)^10 := by
    rw [show (10:ℕ) = 2+8 by decide,pow_add]
    exact hs.trans (mul_le_mul_of_nonneg_right hh' (by positivity))
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hh'').trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem equalZero_transfer {A D V ε H L : ℝ}
    (ha : 0 < A) (hd : 0 < D) (hh : 0 < H) (hL : 0 < L)
    (hε : 0 < ε) (hε' : ε < 1) :
    let b := √V * gaussQinv (1-ε)
    ∃ R > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, 0 < w → w ≤ n →
      (w:ℝ) ≤ A*√n → A*√n ≤ (w:ℝ)+H → ∀ m k : ℝ,
      |m - binaryRate D V ε w| ≤ L → |k - max (-b) 0 * √w| ≤ 24*log w →
      |m - fixedKeyTarget A D V ε n| ≤ R*log n ∧
      |k - (√(A*V)*max (gaussQinv ε) 0)*(n:ℝ)^(1/4:ℝ)| ≤ R*log n := by
  intro b
  let T := L + D*H + |b| * H
  have ht : 0 < T := by unfold T; positivity
  refine ⟨T+24,by positivity,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with n hlog w hw hwn hwa hgap m k hm hk
  change 1 ≤ log n at hlog
  have hw1 : 1 ≤ (w:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hw
  have hs1 := sqrt_le_sqrt hw1
  rw [sqrt_one] at hs1
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hw.trans_le hwn)
  have hq : √(√n) = (n:ℝ)^(1/4:ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul hn.le]; norm_num
  have hs := sqrt_le_sqrt hwa
  have hsg : √(A*√n) ≤ √w + H := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [hgap,sq_sqrt (Nat.cast_nonneg w : 0 ≤ (w:ℝ)),sq_nonneg H,
      mul_le_mul_of_nonneg_right hs1 hh.le,hh]
  have hb : |b*√w-b*√(A*√n)| ≤ |b| * H := by
    rw [← mul_sub,abs_mul,abs_of_nonpos (sub_nonpos.mpr hs)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hd' := mul_le_mul_of_nonneg_left hwa hd.le
  have hd'' := mul_le_mul_of_nonneg_left hgap hd.le
  have ht' := mul_le_mul_of_nonneg_left hlog ht.le
  rw [mul_one] at ht'
  unfold T at ht'
  have hl := log_le_log (Nat.cast_pos.mpr hw) (Nat.cast_le.mpr hwn)
  have hl' := log_nonneg hw1
  have hm' : fixedKeyTarget A D V ε n = D*(A*√n) + b*√(A*√n) := by
    unfold fixedKeyTarget b
    rw [sqrt_mul ha.le,sqrt_mul ha.le,hq]
    ring
  have hk' : (√(A*V)*max (gaussQinv ε) 0)*(n:ℝ)^(1/4:ℝ) =
      max (-b) 0 * √(A*√n) := by
    rw [equalZero_coeff hε hε' ha,sqrt_mul ha.le,hq]
    change max (-b*√A) 0 * _ = _
    rcases le_total 0 (-b) with h|h
    · rw [max_eq_left (mul_nonneg h (sqrt_nonneg _)),max_eq_left h,mul_assoc]
    rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg h (sqrt_nonneg _)),max_eq_right h,zero_mul,zero_mul]
  rw [hm',hk']
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  constructor
  · change |m - (D*w+b*√w+(if 0 < V then (1:ℝ)/2 else 0)*log w)| ≤ L at hm
    split at hm <;> rw [abs_le] at hm ⊢ <;> constructor <;>
      linarith only [hm,hb₁,hb₂,ht',hd',hd'',hl,hl',hlog]
  · rcases le_total 0 (-b) with h|h
    · rw [max_eq_left h,abs_le] at hk ⊢
      constructor <;> linarith only [hk,hb₁,hb₂,ht',hl,hL,mul_pos hd hh]
    rw [max_eq_right h,zero_mul] at hk ⊢
    exact hk.trans (by linarith only [ht',ht,hl])

end
open Lean in
run_cmd do
  for decl in [``fixedKeyTarget,
      ``equalZero_backoff,
      ``equalZero_transfer] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
