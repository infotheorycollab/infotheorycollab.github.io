import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTrueWord

/-! Theorem 1, Step 1. The exact least integer key count, including its
boundary case, and the two integer roundings of the message count. -/

open Real Filter
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

/-- Threshold H is the warden mean plus twice the truncation slack. -/
def multiLeastKey (M : ℕ) (H : ℝ) := ⌈exp (H - log M)⌉₊

theorem multiLeastKey_spec {M : ℕ} (hM : 0 < M) (H : ℝ) :
    let K := multiLeastKey M H
    0 < K ∧ H ≤ log ((K * M : ℕ) : ℝ) ∧
    (∀ J : ℕ, 0 < J → H ≤ log ((J * M : ℕ) : ℝ) → K ≤ J) ∧
    (K = 1 ↔ H ≤ log M) ∧
    max (H - log M) 0 ≤ log K ∧ log K ≤ max (H - log M) 0 + log 2 := by
  intro K
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hk : 1 ≤ K := Nat.one_le_ceil_iff.mpr (exp_pos _)
  have hiff (J : ℕ) (hj : 0 < J) : K ≤ J ↔ H ≤ log ((J * M : ℕ) : ℝ) := by
    have hj' : (0:ℝ) < J := by exact_mod_cast hj
    unfold K multiLeastKey
    rw [Nat.ceil_le, ← Real.le_log_iff_exp_le hj', Nat.cast_mul, Real.log_mul hj'.ne' hm.ne']
    exact sub_le_iff_le_add
  have h₁ : H ≤ log ((K * M : ℕ) : ℝ) := (hiff K hk).mp le_rfl
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  refine ⟨hk,h₁,fun J hj => (hiff J hj).mpr,?_,?_,?_⟩
  · simpa only [le_antisymm_iff, hk, and_true, one_mul] using (hiff 1 (by decide))
  · apply max_le _ (Real.log_nonneg hk')
    rw [Nat.cast_mul, Real.log_mul (by positivity) hm.ne'] at h₁
    exact sub_le_iff_le_add.mpr h₁
  · rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    have ha := Real.exp_le_exp.mpr (le_max_left (H-log M) 0)
    have hb := Real.exp_le_exp.mpr (le_max_right (H-log M) 0)
    rw [Real.exp_zero] at hb
    have h : (K:ℝ) < exp (H-log M) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    linarith

private theorem floorLog {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => log (⌊f n⌋₊ : ℝ) - log (f n)) atTop (𝓝 0) := by
  have h := (tendsto_nat_floor_div_atTop.comp hf).log (by norm_num : (1:ℝ) ≠ 0)
  rw [Real.log_one] at h
  apply h.congr'
  filter_upwards [hf.eventually (eventually_ge_atTop 1)] with n hn
  have hp : 0 < (⌊f n⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hn)
  exact Real.log_div hp.ne' (by linarith : f n ≠ 0)

private theorem firstOrderRate {g : ℕ → ℝ} {D B : ℝ}
    (hg : Tendsto (fun n : ℕ => (g n - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => g n / √n) atTop (𝓝 D) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hh := (hg.div_atTop ht).add_const D
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_div, ← Real.rpow_add hp, show (1/4:ℝ)+1/4 = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow, sub_div, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hp).ne',
    sub_add_cancel]

/-- The polynomial backoff and both message floors preserve the
second-order coefficient. The input is the scalar decoder threshold. -/
theorem multiMessage_sizes {γ : ℕ → ℝ} {D B : ℝ} (hd : 0 < D)
    (hg : Tendsto (fun n : ℕ => (γ n - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B)) :
    let M := fun n : ℕ => ⌊exp (γ n) / (n:ℝ)^13⌋₊
    let m := fun n : ℕ => ⌊(1-1/(n:ℝ)^4)*(M n:ℝ)⌋₊
    Tendsto M atTop atTop ∧
    Tendsto (fun n : ℕ => (log (M n) - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B) ∧
    Tendsto (fun n : ℕ => (log (m n) - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B) := by
  intro M m
  let a := fun n : ℕ => exp (γ n) / (n:ℝ)^13
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log n / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n : ℕ => (log (a n) - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B) := by
    have h := hg.sub (hlog.const_mul 13)
    rw [mul_zero,sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    dsimp only [a]
    rw [Real.log_div (exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
    push_cast
    ring
  have ha : Tendsto a atTop atTop := by
    have h := (firstOrderRate hA).pos_mul_atTop hd hs
    apply (Real.tendsto_exp_atTop.comp h).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    dsimp only [Function.comp_apply]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne', Real.exp_log (by unfold a; positivity)]
  have hM : Tendsto M atTop atTop := tendsto_nat_floor_atTop.comp ha
  have hM₂ : Tendsto (fun n : ℕ => (log (M n) - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B) := by
    have h := ((floorLog ha).div_atTop ht).add hA
    rw [zero_add] at h
    apply h.congr
    intro n
    change (log (M n) - log (a n)) / _ + (log (a n) - D * √n) / _ = _
    ring
  refine ⟨hM,hM₂,?_⟩
  let q := fun n : ℕ => 1 - 1/(n:ℝ)^4
  have hq : Tendsto q atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)^4) atTop atTop :=
      (tendsto_pow_atTop (by decide : 4 ≠ (0:ℕ))).comp tendsto_natCast_atTop_atTop
    simpa only [q, sub_zero] using
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h).const_sub (1:ℝ)
  have hqM := hq.pos_mul_atTop zero_lt_one (tendsto_natCast_atTop_atTop.comp hM)
  have hl := hq.log (by norm_num : (1:ℝ) ≠ 0)
  rw [Real.log_one] at hl
  have h := (((floorLog hqM).add hl).div_atTop ht).add hM₂
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hq.eventually (lt_mem_nhds zero_lt_one),
    hM.eventually (eventually_gt_atTop 0)] with n hqn hn
  have hp : (0:ℝ) < M n := by exact_mod_cast hn
  change (log (m n) - log (q n * M n) + log (q n)) / _ + (log (M n) - D * √n) / _ = _
  rw [Real.log_mul (ne_of_gt hqn) hp.ne']
  ring

/-- The least-key choice gives equality in the first-order key budget.
The strict keyless regime follows from the sign before taking the
positive part. -/
theorem multiKey_sizes {μ : ℕ → ℝ} {M : ℕ → ℕ} {E D B : ℝ}
    (hμ : Tendsto (fun n : ℕ => μ n / √n) atTop (𝓝 E))
    (hm : Tendsto M atTop atTop)
    (hM : Tendsto (fun n : ℕ => (log (M n) - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B)) :
    let H := fun n : ℕ => μ n + 2 * (n:ℝ)^(3/8:ℝ)
    let K := fun n => multiLeastKey (M n) (H n)
    (∀ᶠ n : ℕ in atTop, 0 < K n ∧ H n ≤ log ((K n * M n : ℕ) : ℝ) ∧
      ∀ J : ℕ, 0 < J → H n ≤ log ((J * M n : ℕ) : ℝ) → K n ≤ J) ∧
    Tendsto (fun n : ℕ => log (K n) / √n) atTop (𝓝 (max (E-D) 0)) ∧
    (E < D → ∀ᶠ n : ℕ in atTop, K n = 1) := by
  intro H K
  have hpos := hm.eventually (eventually_gt_atTop 0)
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hslow : Tendsto (fun n : ℕ => (n:ℝ)^(3/8:ℝ) / √n) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hp]
    norm_num
  have hd : Tendsto (fun n : ℕ => (H n - log (M n)) / √n) atTop (𝓝 (E-D)) := by
    have h := (hμ.add (hslow.const_mul 2)).sub (firstOrderRate hM)
    rw [mul_zero, add_zero] at h
    apply h.congr
    intro n
    dsimp only [H]
    ring
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hpos] with n hn
    have h := multiLeastKey_spec hn (H n)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hlow := hd.max (tendsto_const_nhds (x := (0:ℝ)))
    have hup := hlow.add ((tendsto_const_nhds (x := log 2)).div_atTop hs)
    rw [add_zero] at hup
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
    · filter_upwards [hpos] with n hn
      have h := (multiLeastKey_spec hn (H n)).2.2.2.2.1
      simpa only [← max_div_div_right (sqrt_nonneg _), zero_div] using
        div_le_div_of_nonneg_right h (sqrt_nonneg (n:ℝ))
    · filter_upwards [hpos] with n hn
      have h := (multiLeastKey_spec hn (H n)).2.2.2.2.2
      simpa only [add_div, ← max_div_div_right (sqrt_nonneg _), zero_div] using
        div_le_div_of_nonneg_right h (sqrt_nonneg (n:ℝ))
  · intro hED
    filter_upwards [hpos, eventually_gt_atTop 0,
      hd.eventually (gt_mem_nhds (sub_neg.mpr hED))] with n hm' hn h
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    apply (multiLeastKey_spec hm' (H n)).2.2.2.1.mpr
    change (H n - log (M n)) / √n < 0 at h
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hp), zero_mul] at h
    exact (sub_neg.mp h).le

end

open Lean in
run_cmd do
  for decl in [``multiLeastKey_spec, ``floorLog, ``firstOrderRate, ``multiMessage_sizes,
      ``multiKey_sizes] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
