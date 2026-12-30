import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxCappedSpectra
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform exclusion of concentration below a hard-distance cutoff -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter
open scoped Topology

/-- A normalized hard-distance dual with no positive high shells cannot have
effective rate at most `r` when the cutoff lies below `d_r`. -/
theorem effective_dual_rate_gt_of_cutoff {dInv : ℝ → ℝ} (H : SalmonBoxConcentration dInv) {r d : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hd : d < dInv r) :
    ∀ᶠ n : ℕ in atTop, ∀ (c : Fin (n + 1) → ℝ), c 0 = 1 → (∀ j, 0 ≤ c j) →
      let g : Fin (n + 1) → ℝ := fun i => ∑ j, c j * krawtchoukNorm n j.1 i.1
      let L : ℝ := ∑ i, binomWeight n i.1 * |g i|
      (∀ i, (n : ℝ) * d ≤ (i.1 : ℝ) → g i ≤ 0) →
      r < (1 / (n : ℝ)) * log2 (g 0 / L) := by
  obtain ⟨ε, hε, hTail⟩ := low_shell_tail_of_box_concentration H hr₀ hr₁ hd
  have hSmall := (tendsto_box_concentration_prefactor hε).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hSmall] with n hn hnSmall
  intro c hc₀ hc g L hHigh
  have hMean : ∑ i, binomWeight n i.1 * g i = 1 := normalized_krawtchouk_polynomial_mean c hc₀
  have hL : 1 ≤ L := by
    rw [← hMean]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (by unfold binomWeight; positivity)
  have hG : 0 ≤ g 0 := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hc j) ?_
    have hNorm : krawtchoukNorm n j.1 0 = 1 := by simp [krawtchoukNorm_zero, Nat.le_of_lt_succ j.2]
    change 0 ≤ krawtchoukNorm n j.1 0
    rw [hNorm]
    exact zero_le_one
  by_contra! hRate
  have h := box_capped_dual_lower (M := g 0 + 1) (by linarith) hMean
    (hTail n hn c hc₀ hc (by linarith) hRate) (show ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * ε) ≤ 1 / 2 from hnSmall.le) hG
  have hZero : (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (n : ℝ) * d ≤ (i.1 : ℝ)),
      binomWeight n i.1 * max (g i) 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [max_eq_right (hHigh i (Finset.mem_filter.mp hi).2), mul_zero]
  rw [hZero, mul_zero, add_zero] at h
  linarith

private theorem dual_eval_zero_pos {n : ℕ} (c : Fin (n + 1) → ℝ)
    (hc₀ : c 0 = 1) (hc : ∀ j, 0 ≤ c j) :
    0 < ∑ j : Fin (n + 1), c j * krawtchoukNorm n j.1 0 := by
  have hNorm (j : Fin (n + 1)) : krawtchoukNorm n j.1 0 = 1 := by
    simp [krawtchoukNorm_zero, Nat.le_of_lt_succ j.2]
  simp only [hNorm, mul_one]
  have h := Finset.single_le_sum (s := Finset.univ) (f := c) (fun j _ => hc j) (Finset.mem_univ 0)
  rw [hc₀] at h
  exact zero_lt_one.trans_le h

private theorem dual_norm_ge_one {n : ℕ} (c : Fin (n + 1) → ℝ) (hc₀ : c 0 = 1) :
    1 ≤ ∑ i : Fin (n + 1), binomWeight n i.1 * |∑ j, c j * krawtchoukNorm n j.1 i.1| := by
  rw [← normalized_krawtchouk_polynomial_mean c hc₀]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (by unfold binomWeight; positivity)

/-- The distance inverse uses only the order and endpoint data of the rate function. -/
structure SalmonDistanceRates (J dInv : ℝ → ℝ) : Prop where
  strictAnti : StrictAntiOn J (Set.Icc 0 (1 / 2))
  zero : J 0 = 1
  half : J (1 / 2) = 0
  inverse_mem : ∀ r, 0 < r → r < 1 → 0 < dInv r ∧ dInv r < 1 / 2
  rate_inverse : ∀ r, 0 < r → r < 1 → J (dInv r) = r

private theorem salmon_inverse_gt_of_rate_lt {J dInv : ℝ → ℝ}
    (rates : SalmonDistanceRates J dInv) {r d : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hd₀ : 0 < d) (hd₁ : d < 1 / 2) (hrd : r < J d) :
    d < dInv r := by
  by_contra! h
  obtain ⟨hi₀, hi₁⟩ := rates.inverse_mem r hr₀ hr₁
  have hj := rates.strictAnti.antitoneOn ⟨hi₀.le, hi₁.le⟩ ⟨hd₀.le, hd₁.le⟩ h
  rw [rates.rate_inverse r hr₀ hr₁] at hj
  exact (not_le_of_gt hrd) hj

/-- A normalized sequence of hard-distance certificates with evaluation rate
`J(d)` has subexponential binomial norm under the concentration hypothesis. -/
theorem hard_dual_norm_subexponential {J dInv : ℝ → ℝ}
    (H : SalmonBoxConcentration dInv) (rates : SalmonDistanceRates J dInv) {d : ℝ}
    (hd₀ : 0 < d) (hd₁ : d < 1 / 2) (c : (n : ℕ) → Fin (n + 1) → ℝ)
    (hC : ∀ᶠ n : ℕ in atTop, c n 0 = 1 ∧ (∀ j, 0 ≤ c n j) ∧
      (∀ i : Fin (n + 1), (n : ℝ) * d ≤ (i.1 : ℝ) → ∑ j, c n j * krawtchoukNorm n j.1 i.1 ≤ 0))
    (hLimit : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * log2 (∑ j, c n j * krawtchoukNorm n j.1 0))
      atTop (𝓝 (J d))) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * log2
      (∑ i : Fin (n + 1), binomWeight n i.1 * |∑ j, c n j * krawtchoukNorm n j.1 i.1|)) atTop (𝓝 0) := by
  have hdMem : d ∈ Set.Icc 0 (1 / 2) := ⟨hd₀.le, hd₁.le⟩
  have hJ₀ : 0 < J d := by
    simpa only [rates.half] using rates.strictAnti hdMem ⟨by norm_num, le_rfl⟩ hd₁
  have hJ₁ : J d < 1 := by
    simpa only [rates.zero] using rates.strictAnti ⟨le_rfl, by norm_num⟩ hdMem hd₀
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro δ hδ
    filter_upwards [hC] with n hc
    have hL := dual_norm_ge_one (c n) hc.1
    have hLog := log2_le_log2 zero_lt_one hL
    rw [log2_one] at hLog
    exact hδ.trans_le (mul_nonneg (by positivity) hLog)
  · intro δ hδ
    let r := J d - min (J d / 2) (δ / 3)
    have hr₀ : 0 < r := by unfold r; linarith [min_le_left (J d / 2) (δ / 3)]
    have hrd : r < J d := sub_lt_self _ (lt_min (by positivity) (by positivity))
    have hr₁ := hrd.trans hJ₁
    have hDr := salmon_inverse_gt_of_rate_lt rates hr₀ hr₁ hd₀ hd₁ hrd
    have hRateEv := effective_dual_rate_gt_of_cutoff H hr₀ hr₁ hDr
    have hUp := hLimit.eventually (Iio_mem_nhds (show J d < J d + δ / 2 by linarith))
    filter_upwards [hC, hRateEv, hUp] with n hcn hRate hUpn
    let g (i : Fin (n + 1)) := ∑ j, c n j * krawtchoukNorm n j.1 i.1
    let L := ∑ i, binomWeight n i.1 * |g i|
    have hL : 0 < L := zero_lt_one.trans_le (dual_norm_ge_one (c n) hcn.1)
    have hG : 0 < g 0 := dual_eval_zero_pos (c n) hcn.1 hcn.2.1
    have hrG : r < (1 / (n : ℝ)) * log2 (g 0 / L) := hRate (c n) hcn.1 hcn.2.1 hcn.2.2
    rw [log2_div hG.ne' hL.ne'] at hrG
    change (1 / (n : ℝ)) * log2 (g 0) < J d + δ / 2 at hUpn
    change (1 / (n : ℝ)) * log2 L < δ
    have hRough : J d - r ≤ δ / 3 := by unfold r; linarith [min_le_right (J d / 2) (δ / 3)]
    nlinarith only [hrG, hUpn, hRough, hδ]

/-- The hard-distance polynomials in (H2) have subexponential binomial
`L¹` norm by the cutoff exclusion from (H1). -/
theorem salmon_hard_dual_with_subexponential_norm (H : SalmonHypothesisH1) (H₂ : SalmonHypothesisH2 H)
    {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1 / 2) :
    ∃ c : (n : ℕ) → Fin (n + 1) → ℝ,
      (∀ᶠ n : ℕ in atTop, c n 0 = 1 ∧ (∀ j, 0 ≤ c n j) ∧
        (∀ i : Fin (n + 1), (n : ℝ) * d ≤ (i.1 : ℝ) → ∑ j, c n j * krawtchoukNorm n j.1 i.1 ≤ 0)) ∧
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) * log2 (∑ j, c n j * krawtchoukNorm n j.1 0)) atTop (𝓝 (H.J d)) ∧
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) * log2
        (∑ i : Fin (n + 1), binomWeight n i.1 * |∑ j, c n j * krawtchoukNorm n j.1 i.1|)) atTop (𝓝 0) := by
  obtain ⟨c, hC, hLimit⟩ := H₂.dual_polys d hd₀ hd₁
  have rates : SalmonDistanceRates H.J H.dInv :=
    ⟨H.J_strictAnti, H.J_zero, H.J_half, H.dInv_mem, H.J_dInv⟩
  exact ⟨fun n => c n n, hC, hLimit,
    hard_dual_norm_subexponential H.boxConcentration rates hd₀ hd₁ (fun n => c n n) hC hLimit⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``effective_dual_rate_gt_of_cutoff, ``hard_dual_norm_subexponential,
      ``salmon_hard_dual_with_subexponential_norm] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
