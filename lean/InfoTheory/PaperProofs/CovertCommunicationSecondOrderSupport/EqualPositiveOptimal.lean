import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveLimit
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FixedKeyOptimal

/-! The rounded shell has both forms of the printed one-sided optimality property. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_optimal {A D V ε H P a : ℝ} {w M : ℕ → ℕ}
    (ha : a ≤ 1/4) (hA : 0 < A) (hD : 0 < D) (hH : 0 < H) (hP : 0 < P)
    (hw : Tendsto w atTop atTop)
    (hh : ∀ᶠ n : ℕ in atTop, (w n:ℝ) ≤ A*√n ∧
      A*√n ≤ (w n:ℝ)+H*equalPositiveGap a n ∧
      |log (M n) - binaryRate D V ε (w n)| ≤ P) :
    fixedKeyOptimal A D V ε a M := by
  let b := √V * gaussQinv (1-ε)
  let C := P + D*H + |b| * H
  have hC : 0 < C := by unfold C; positivity
  have h : ∀ᶠ n : ℕ in atTop, fixedKeyTarget A D V ε n - C*equalPositiveGap a n ≤ log (M n) := by
    filter_upwards [hh,hw.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with n hn hp h0
    obtain ⟨hwa,hgap,hm⟩ := hn
    have hw1 : 1 ≤ (w n:ℝ) := by exact_mod_cast hp
    have hs1 := sqrt_le_sqrt hw1
    rw [sqrt_one] at hs1
    have hq : √(√n) = (n:ℝ)^(1/4:ℝ) := by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hs := sqrt_le_sqrt hwa
    let T := H*equalPositiveGap a n
    have hg : 1 ≤ equalPositiveGap a n := by unfold equalPositiveGap; exact le_add_of_nonneg_right (by positivity)
    have ht : 0 < T := mul_pos hH (zero_lt_one.trans_le hg)
    have hsg : √(A*√n) ≤ √(w n) + T := by
      apply (sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      change A*√n ≤ (w n:ℝ)+T at hgap
      nlinarith only [hgap,sq_sqrt (Nat.cast_nonneg (w n) : 0 ≤ (w n:ℝ)),sq_nonneg T,
        mul_le_mul_of_nonneg_right hs1 ht.le,ht]
    have hb : |b*√(w n)-b*√(A*√n)| ≤ |b| * T := by
      rw [← mul_sub,abs_mul,abs_of_nonpos (sub_nonpos.mpr hs)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hm' : fixedKeyTarget A D V ε n = D*(A*√n) + b*√(A*√n) := by
      unfold fixedKeyTarget b
      rw [sqrt_mul hA.le,sqrt_mul hA.le,hq]
      ring
    rw [hm']
    unfold C
    unfold T at hb
    change |log (M n) - (D*w n+b*√(w n)+(if 0 < V then (1:ℝ)/2 else 0)*log (w n))| ≤ P at hm
    split at hm <;> linarith only [(abs_le.mp hm).1,(abs_le.mp hb).1,
      mul_le_mul_of_nonneg_left hgap hD.le,log_nonneg hw1,mul_le_mul_of_nonneg_left hg hP.le]
  unfold fixedKeyOptimal
  split
  · refine ⟨C,hC,?_⟩
    filter_upwards [h,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with n hn hl
    change 1 ≤ log n at hl
    have hs : 1 ≤ √(log n) := by simpa using sqrt_le_sqrt hl
    have hu := div_le_self (show 0 ≤ (n:ℝ)^a by positivity) hs
    unfold equalPositiveGap at hn
    linarith only [hn,mul_le_mul_of_nonneg_left hl hC.le,mul_le_mul_of_nonneg_left hu hC.le]
  intro η hη
  filter_upwards [h,(equalPositive_gap ha).eventually (gt_mem_nhds
    (show 0 < η/C by positivity)),eventually_gt_atTop 0] with n hn hg hp
  have hl := (lt_div_iff₀ hC).mp hg
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hl
  linarith only [hn,hl]

end
open Lean in
run_cmd do
  for decl in [``equalPositive_optimal] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
