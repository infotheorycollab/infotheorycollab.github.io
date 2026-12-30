import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroAchievable

/-! Theorem 3. The optimization classes of Section IV and their throughput consequence. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- The last clause is the one-sided little-o requirement at a = 1/4. -/
def fixedKeyOptimal (A D V ε a : ℝ) (M : ℕ → ℕ) : Prop :=
  if a < 1/4 then ∃ C > 0, ∀ᶠ n : ℕ in atTop,
    fixedKeyTarget A D V ε n - C*((n:ℝ)^a + log n) ≤ log (M n)
  else ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    fixedKeyTarget A D V ε n - η*(n:ℝ)^(1/4:ℝ) ≤ log (M n)

private theorem keyLogLimit :
    Tendsto (fun n : ℕ => log n / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

variable {A D V ε a : ℝ} {M : ℕ → ℕ}

theorem fixedKeyOptimal.firstOrder (h : fixedKeyOptimal A D V ε a M) :
    ∀ r < A*D, ∀ᶠ n : ℕ in atTop, r * √n ≤ log (M n) := by
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      fixedKeyTarget A D V ε n - C*(n:ℝ)^(1/4:ℝ) ≤ log (M n) := by
    unfold fixedKeyOptimal at h
    split at h
    · next ha =>
      obtain ⟨L,hL,hh⟩ := h
      refine ⟨2*L,?_⟩
      filter_upwards [hh,keyLogLimit.eventually (gt_mem_nhds zero_lt_one),
        eventually_ge_atTop 1] with n hn hl hp
      have hp' : 1 ≤ (n:ℝ) := by exact_mod_cast hp
      have hu := Real.rpow_le_rpow_of_exponent_le hp' ha.le
      have hv := (div_lt_iff₀ (by positivity)).mp hl
      apply le_trans _ hn
      linarith only [mul_le_mul_of_nonneg_left hu hL.le,mul_le_mul_of_nonneg_left hv.le hL.le]
    exact ⟨1,h 1 zero_lt_one⟩
  intro r hr
  let B := C - gaussQinv (1-ε)*√(A*V)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hC,ht.eventually (eventually_ge_atTop (B/(A*D-r)))] with n hn hu
  have hB := (div_le_iff₀ (sub_pos.mpr hr)).mp hu
  have he : √n = ((n:ℝ)^(1/4:ℝ))^2 := by
    rw [sqrt_eq_rpow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  unfold fixedKeyTarget at hn
  rw [he] at hn ⊢
  unfold B at hB
  linarith only [hn,mul_le_mul_of_nonneg_right hB (show 0 ≤ (n:ℝ)^(1/4:ℝ) by positivity)]

theorem fixedKeyOptimal.of_log {L : ℝ} (hL : 0 < L)
    (h : ∀ᶠ n : ℕ in atTop, |log (M n) - fixedKeyTarget A D V ε n| ≤ L*log n) :
    fixedKeyOptimal A D V ε a M := by
  unfold fixedKeyOptimal
  split
  · refine ⟨L,hL,?_⟩
    filter_upwards [h] with n hn
    linarith only [(abs_le.mp hn).1,mul_nonneg hL.le (show 0 ≤ (n:ℝ)^a by positivity)]
  intro η hη
  have ht := keyLogLimit.const_mul L
  rw [mul_zero] at ht
  filter_upwards [h,ht.eventually (gt_mem_nhds hη),eventually_gt_atTop 0] with n hn he hp
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at he
  linarith only [(abs_le.mp hn).1,he]

theorem fixedKey_limit {K : ℕ → ℕ} {L c : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, |log (K n) - c*(n:ℝ)^(1/4:ℝ)| ≤ L*log n) :
    Tendsto (fun n : ℕ => log (K n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 c) := by
  have ht := keyLogLimit.const_mul L
  rw [mul_zero] at ht
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  filter_upwards [h,ht.eventually (gt_mem_nhds hη),eventually_gt_atTop 0] with n hn he hp
  have hq : 0 < (n:ℝ)^(1/4:ℝ) := by positivity
  rw [Real.dist_eq,div_sub' hq.ne',mul_comm _ c,abs_div,abs_of_pos hq]
  rw [← mul_div_assoc] at he
  exact (div_le_div_of_nonneg_right hn hq.le).trans_lt he

end
open Lean in
run_cmd do
  for decl in [``fixedKeyOptimal,
      ``fixedKeyOptimal.firstOrder,
      ``fixedKeyOptimal.of_log,
      ``fixedKey_limit] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
