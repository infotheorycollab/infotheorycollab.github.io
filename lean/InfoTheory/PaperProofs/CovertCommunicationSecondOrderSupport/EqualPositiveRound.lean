import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveReserve

/-! Exact integer backoff preserving the endpoint little-o condition. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_gap {a : ℝ} (ha : a ≤ 1/4) :
    Tendsto (fun n : ℕ => equalPositiveGap a n/(n:ℝ)^(1/4:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => √(log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop ht
  have h' := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hl
  have hu := h.add h'
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun n => by unfold equalPositiveGap; positivity
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hg := log_pos hn'
  rw [equalPositiveGap,add_div]
  apply add_le_add le_rfl
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
    (Real.rpow_le_rpow_of_exponent_le hn'.le ha)) (sqrt_nonneg _)

theorem equalPositive_round {A H a : ℝ} (hA : 0 < A) (hH : 0 < H) (ha : a ≤ 1/4) :
    ∃ w : ℕ → ℕ, Tendsto w atTop atTop ∧
      Tendsto (fun n => (w n:ℝ)/√n) atTop (𝓝 A) ∧
      ∀ᶠ n : ℕ in atTop, w n ≤ n ∧ A/2*√n ≤ (w n:ℝ) ∧
        (w n:ℝ)+H*equalPositiveGap a n ≤ A*√n ∧
        A*√n ≤ (w n:ℝ)+(H+1)*equalPositiveGap a n := by
  let w := fun n : ℕ => ⌊A*√n-H*equalPositiveGap a n⌋₊
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n : ℕ => (H+1)*(equalPositiveGap a n/√n)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => equalPositiveGap a n/√n) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (equalPositive_gap ha) ?_ ?_
      · exact Eventually.of_forall fun n => by unfold equalPositiveGap; positivity
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [sqrt_eq_rpow]
      exact div_le_div_of_nonneg_left (by unfold equalPositiveGap; positivity)
        (by positivity) (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
    simpa using hh.const_mul (H+1)
  have hu : ∀ᶠ n : ℕ in atTop, w n ≤ n ∧ A/2*√n ≤ (w n:ℝ) ∧
      (w n:ℝ)+H*equalPositiveGap a n ≤ A*√n ∧
      A*√n ≤ (w n:ℝ)+(H+1)*equalPositiveGap a n := by
    filter_upwards [ht.eventually (eventually_ge_atTop A),
      hg.eventually (gt_mem_nhds (half_pos hA)),eventually_gt_atTop 1] with n hs he hn
    have hg1 : 1 ≤ equalPositiveGap a n := by unfold equalPositiveGap; exact le_add_of_nonneg_right (by positivity)
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at he
    have hlt : A*√n-H*equalPositiveGap a n < (w n:ℝ)+1 := Nat.lt_floor_add_one _
    have hle : (w n:ℝ) ≤ A*√n-H*equalPositiveGap a n :=
      Nat.floor_le (by linarith only [he,hg1,mul_pos hA (by positivity : 0 < √(n:ℝ))])
    have hx := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (n:ℝ))
    rw [mul_self_sqrt (Nat.cast_nonneg _)] at hx
    have hpos := mul_pos hH (zero_lt_one.trans_le hg1)
    exact ⟨Nat.cast_le (α := ℝ) |>.mp (by linarith),by linarith,by linarith,by linarith⟩
  refine ⟨w,?_,?_,hu⟩
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [hu,(ht.const_mul_atTop (half_pos hA)).eventually
      (eventually_ge_atTop (b:ℝ))] with n h hb
    exact Nat.cast_le (α := ℝ) |>.mp (hb.trans h.2.1)
  have hl := tendsto_const_nhds (x := A) |>.sub hg
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hu,eventually_gt_atTop 0] with n h hn
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [h.2.2.2]
  filter_upwards [hu,eventually_gt_atTop 0] with n h hn
  rw [div_le_iff₀ (by positivity)]
  exact (le_add_of_nonneg_right (show 0 ≤ H*equalPositiveGap a n by
    unfold equalPositiveGap; positivity)).trans h.2.2.1

end
open Lean in
run_cmd do
  for decl in [``equalPositive_gap,
      ``equalPositive_round] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
