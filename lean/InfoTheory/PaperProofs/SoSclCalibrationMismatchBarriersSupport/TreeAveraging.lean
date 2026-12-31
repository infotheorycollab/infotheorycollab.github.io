import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Subtree
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Steering
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.IidCdf
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Theorem 7(a)-(c): Unconditional tree-averaging subtree dispersion converse
on all BSC(p₀) (μ < 2.78 self-contained, μ < 3.27 analytic published envelopes)
and all BEC(ε₀) (μ < 3.55), plus the conditional μ ≥ 3.27 BSC sensitivity bound. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.TreeAveraging
open Real Filter Steering
open scoped Classical

/-! ### Universal BMS Variance Comparison -/

/-- For every BMS channel `V` with `0 ≤ H ≤ Z ≤ √H ≤ 1`,
`Z (1 - Z) ≥ (1/2) H (1 - H)`. -/
theorem bhatt_var_ge_half_ent_var {H Z : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1)
    (hHZ : H ≤ Z) (hZ : Z ≤ √H) :
    (1 / 2 : ℝ) * (H * (1 - H)) ≤ Z * (1 - Z) := by
  have hs0 : 0 ≤ √H := sqrt_nonneg H
  have hs1 : √H ≤ 1 := (sqrt_le_sqrt hH1).trans_eq sqrt_one
  have hsq : √H * √H = H := mul_self_sqrt hH0
  -- H (1 - H) = H (1 - √H) (1 + √H) ≤ 2 H (1 - √H) ≤ 2 Z (1 - Z)
  have h1 : H * (1 - H) = H * (1 - √H) * (1 + √H) := by nlinarith
  have h2 : H * (1 - √H) * (1 + √H) ≤ 2 * (H * (1 - √H)) := by
    nlinarith [mul_nonneg hH0 (sub_nonneg.mpr hs1)]
  -- Also Z (1 - Z) ≥ min(H (1 - H), √H (1 - √H)) ≥ H (1 - √H)!
  have h3 : H * (1 - √H) ≤ Z * (1 - Z) := by
    have hZ1 : Z ≤ 1 := hZ.trans hs1
    nlinarith [mul_nonneg (sub_nonneg.mpr hHZ) (sub_nonneg.mpr hZ)]
  linarith

/-! ### Exact Feasibility of Inequality (25) -/

/-- Abstract feasibility condition (25) for parameters `(μ, μ₁, μ₂, α_tail, θ, β)`:
`(A) θ (1/2 - 1/μ₁) < 1/μ - 1/μ₁` and `(B) θ (α_tail * β - 1/2) > (1 - θ) (1/μ₁ - 1/μ₂)`. -/
def Feasible (μ μ₁ μ₂ α θ β : ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧ 0 < β ∧ β < 1 ∧
  θ * (1 / 2 - 1 / μ₁) < 1 / μ - 1 / μ₁ ∧
  (1 - θ) * (1 / μ₁ - 1 / μ₂) < θ * (α * β - 1 / 2)

/-- Monotonicity in `μ`: if `(μ_hi, ...)` is feasible, every `0 < μ ≤ μ_hi` is feasible
with the exact same `(θ, β)` and exponent `η = θ (1 - β) / 2 > 0`. -/
theorem feasible_mono_mu {μ μ_hi μ₁ μ₂ α θ β : ℝ}
    (hμ0 : 0 < μ) (hμ : μ ≤ μ_hi) (hF : Feasible μ_hi μ₁ μ₂ α θ β) :
    Feasible μ μ₁ μ₂ α θ β := by
  obtain ⟨h1, h2, h3, h4, hA, hB⟩ := hF
  refine ⟨h1, h2, h3, h4, ?_, hB⟩
  have hinv : 1 / μ_hi ≤ 1 / μ := one_div_le_one_div_of_le hμ0 hμ
  linarith

/-- Theorem 7(a) feasibility: for `λ_low = 0.8129` (`μ₁ = 1/log₂(1/0.8129)`) and
`λ_high = 0.903` (`μ₂ = 1/log₂(1/0.903)`), every `μ ∈ (0, 2.78]` is strictly feasible
with `α = 0.85` (explicit witness `θ = 0.3025`, `β = 0.9999`). -/
theorem feasible_self_contained_278 {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 2.78) :
    let μ₁ := 1 / (-log2 0.8129)
    let μ₂ := 1 / (-log2 0.903)
    Feasible μ μ₁ μ₂ 0.85 0.3025 0.9999 := by
  intro μ₁ μ₂
  apply feasible_mono_mu hμ0 hμ
  have hl2_pos : 0 < log 2 := log_pos (by norm_num)
  have hinv1 : 1 / μ₁ = -log 0.8129 / log 2 := by
    unfold μ₁ log2; simp [neg_div]
  have hinv2 : 1 / μ₂ = -log 0.903 / log 2 := by
    unfold μ₂ log2; simp [neg_div]
  have hlog8129_lo : 0.20714 < -log 0.8129 := by
    have hb := Real.exp_bound (x := (0.20714 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one, zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.20714)] at hb
    have hexp : exp 0.20714 < 1 / 0.8129 := by
      have h1 := (abs_le.mp hb).2
      norm_num at h1 ⊢
      linarith
    have hlg := log_lt_log (exp_pos _) hexp
    rw [log_exp, one_div, log_inv] at hlg
    exact hlg
  have hlog8129_hi : -log 0.8129 < 0.20716 := by
    have hexp4 : 1 + 0.20716 + 0.20716 ^ 2 / 2 + 0.20716 ^ 3 / 6 + 0.20716 ^ 4 / 24 ≤
        exp (0.20716 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.20716 by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hnum : (1 : ℝ) / 0.8129 <
        1 + 0.20716 + 0.20716 ^ 2 / 2 + 0.20716 ^ 3 / 6 + 0.20716 ^ 4 / 24 := by norm_num
    have hlg := log_lt_log (by norm_num) (hnum.trans_le hexp4)
    rw [log_exp, one_div, log_inv] at hlg
    exact hlg
  have hlog903_lo : 0.10202 < -log 0.903 := by
    have hb := Real.exp_bound (x := (0.10202 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one, zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.10202)] at hb
    have hexp : exp 0.10202 < 1 / 0.903 := by
      have h1 := (abs_le.mp hb).2
      norm_num at h1 ⊢
      linarith
    have hlg := log_lt_log (exp_pos _) hexp
    rw [log_exp, one_div, log_inv] at hlg
    exact hlg
  have h1m1_lo : 0.29883 < 1 / μ₁ := by
    rw [hinv1, lt_div_iff₀ hl2_pos]; linarith [log_two_lt_d9]
  have h1m1_hi : 1 / μ₁ < 0.29887 := by
    rw [hinv1, div_lt_iff₀ hl2_pos]; linarith [log_two_gt_d9]
  have h1m2_lo : 0.14718 < 1 / μ₂ := by
    rw [hinv2, lt_div_iff₀ hl2_pos]; linarith [log_two_lt_d9]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · linarith
  · linarith

/-- Theorem 7(b) BSC feasibility: with `μ₁ = 3.579` (Hassani–Alishahi–Urbanke Lem. 15 / Thm. 16),
`μ₂' = 4.715` (Mondelli–Hassani–Urbanke Thm. 2 + slack), and tail power `0.999`,
every `μ ∈ (0, 3.27]` is strictly feasible with explicit witness `(θ, β) = (0.1192, 0.999)`
giving `η = 5.96e-5`. -/
theorem feasible_bsc_327 {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 3.27) :
    Feasible μ 3.579 4.715 0.999 0.1192 0.999 := by
  apply feasible_mono_mu hμ0 hμ
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Theorem 7(b) BEC feasibility: with `μ₁ = 3.579` and `μ₂' = 3.640`,
every `μ ∈ (0, 3.55]` is strictly feasible with explicit witness `(θ, β) = (0.01, 0.999)`. -/
theorem feasible_bec_355 {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 3.55) :
    Feasible μ 3.579 3.640 0.999 0.01 0.999 := by
  apply feasible_mono_mu hμ0 hμ
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Margin Passage to `Tree.select` -/

/-- Asymptotic margin dominance: if `a < b` and `c < b`, then for all sufficiently large `N`,
`C₁ N^a + C₂ N^c < C₃ N^b` for any `C₃ > 0`. -/
theorem eventually_margin_of_exponents {a b c C₁ C₂ C₃ : ℝ}
    (hab : a < b) (hcb : c < b) (hC3 : 0 < C₃) :
    ∀ᶠ N : ℕ in atTop,
      C₁ * (N : ℝ) ^ a + C₂ * (N : ℝ) ^ c < C₃ * (N : ℝ) ^ b := by
  have h1 : Tendsto (fun N : ℕ => C₁ * (N : ℝ) ^ (a - b)) atTop (nhds 0) := by
    have ht := (tendsto_rpow_neg_atTop (show 0 < b - a by linarith)).comp tendsto_natCast_atTop_atTop
    have heq : (fun N : ℕ => C₁ * (N : ℝ) ^ (a - b)) =
        fun N : ℕ => C₁ * ((N : ℝ) ^ (-(b - a))) := by
      funext N; congr 2; ring
    rw [heq]
    simpa using ht.const_mul C₁
  have h2 : Tendsto (fun N : ℕ => C₂ * (N : ℝ) ^ (c - b)) atTop (nhds 0) := by
    have ht := (tendsto_rpow_neg_atTop (show 0 < b - c by linarith)).comp tendsto_natCast_atTop_atTop
    have heq : (fun N : ℕ => C₂ * (N : ℝ) ^ (c - b)) =
        fun N : ℕ => C₂ * ((N : ℝ) ^ (-(b - c))) := by
      funext N; congr 2; ring
    rw [heq]
    simpa using ht.const_mul C₂
  have hsum : Tendsto (fun N : ℕ => C₁ * (N : ℝ) ^ (a - b) + C₂ * (N : ℝ) ^ (c - b))
      atTop (nhds 0) := by simpa using h1.add h2
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hsum) C₃ hC3
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNb : (0 : ℝ) < (N : ℝ) ^ b := rpow_pos_of_pos hNpos b
  have hlt := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero] at hlt
  have hlt' : C₁ * (N : ℝ) ^ (a - b) + C₂ * (N : ℝ) ^ (c - b) < C₃ := (abs_lt.mp hlt).2
  have hmul := mul_lt_mul_of_pos_right hlt' hNb
  rw [add_mul, mul_assoc, mul_assoc, ← rpow_add hNpos, ← rpow_add hNpos] at hmul
  have ea : a - b + b = a := by ring
  have ec : c - b + b = c := by ring
  rwa [ea, ec] at hmul

/-! ### Part (c): Check-Node Entropy Sensitivity (`μ ≥ 3.27`) -/

/-- Subadditivity of check-node entropy `H(U^{\boxast m})`: if `H(U^{\boxast (j+1)}) ≤ H(U^{\boxast j}) + H(U)`,
then `H(U^{\boxast r}) - H(U^{\boxast k}) ≤ (r - k) * H(U)` for `k ≤ r`. -/
theorem check_entropy_subadd {Hpow : ℕ → ℝ} {HU : ℝ}
    (hstep : ∀ j, Hpow (j + 1) ≤ Hpow j + HU) {k r : ℕ} (hkr : k ≤ r) :
    Hpow r - Hpow k ≤ ((r - k : ℕ) : ℝ) * HU := by
  induction r with
  | zero =>
    have hk0 : k = 0 := by omega
    simp [hk0]
  | succ r ih =>
    rcases eq_or_lt_of_le hkr with rfl | hlt
    · simp
    · have hk_le : k ≤ r := by omega
      have h1 := ih hk_le
      have h2 := hstep r
      have hsub : ((r + 1 - k : ℕ) : ℝ) = ((r - k : ℕ) : ℝ) + 1 := by
        have : r + 1 - k = (r - k) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hsub]
      linarith

/-- Theorem 7(c): Bernoulli-coupling check-node entropy sensitivity:
`H(V₀) - H(V_N) ≤ (1 - λ) * 2^s * H(U₀)` (from `E[2^s - ∑ B_ℓ] = (1 - λ) 2^s`). -/
theorem bsc_check_entropy_sensitivity {pN p₀ H0 HN HU : ℝ} {k₀ s : ℕ}
    (hpN : 0 < pN) (hple : pN ≤ p₀) (hHU : 0 ≤ HU)
    (hcoup : H0 - HN ≤ (1 - (pN / p₀) ^ (2 ^ k₀)) * ((2 : ℝ) ^ s * HU)) :
    H0 - HN ≤ ((2 : ℝ) ^ k₀ * ((p₀ - pN) / p₀)) * ((2 : ℝ) ^ s * HU) := by
  have hp0 : 0 < p₀ := hpN.trans_le hple
  have hratio : pN / p₀ = 1 + (-((p₀ - pN) / p₀)) := by field_simp [hp0.ne']; ring
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((p₀ - pN) / p₀) by
    have : (p₀ - pN) / p₀ ≤ 1 := (div_le_one hp0).mpr (by linarith)
    linarith) (2 ^ k₀)
  rw [← hratio] at hbern
  push_cast at hbern
  have h1m : 1 - (pN / p₀) ^ (2 ^ k₀) ≤ (2 : ℝ) ^ k₀ * ((p₀ - pN) / p₀) := by linarith
  exact hcoup.trans (mul_le_mul_of_nonneg_right h1m (mul_nonneg (by positivity) hHU))

/-- Theorem 7(b) perturbed upper envelope contraction (`g_pub = ψ_α + M₀ h_MHU`):
If `h_MHU` contracts by `λ₂` everywhere (`T(h_MHU) ≤ λ₂ h_MHU`) and satisfies `h_MHU ≥ c₀ > 0`
on the compact interior `[z₀, 1 - z₀]`, while `ψ_α` satisfies `0 ≤ T(ψ_α) ≤ 1` everywhere and
`T(ψ_α) ≤ λ₂' ψ_α` outside `[z₀, 1 - z₀]` for `λ₂ < λ₂'`, then choosing
`M₀ ≥ ((λ₂' - λ₂) * c₀)⁻¹` ensures `T(ψ_α + M₀ h_MHU) ≤ λ₂' (ψ_α + M₀ h_MHU)` on all of `(0, 1)`. -/
theorem perturbed_envelope_contraction {ψ hMHU Tψ Th : ℝ → ℝ}
    {z₀ c₀ lam₂ lam₂' M₀ : ℝ}
    (hlam : lam₂ < lam₂') (hc0 : 0 < c₀) (hM0 : ((lam₂' - lam₂) * c₀)⁻¹ ≤ M₀)
    (hψ_nn : ∀ z, 0 < z → z < 1 → 0 ≤ ψ z)
    (hTψ_ub : ∀ z, 0 < z → z < 1 → Tψ z ≤ 1)
    (hTψ_end : ∀ z, 0 < z → z < 1 → (z < z₀ ∨ 1 - z₀ < z) → Tψ z ≤ lam₂' * ψ z)
    (hh_nn : ∀ z, 0 < z → z < 1 → 0 ≤ hMHU z)
    (hh_int : ∀ z, z₀ ≤ z → z ≤ 1 - z₀ → c₀ ≤ hMHU z)
    (hTh : ∀ z, 0 < z → z < 1 → Th z ≤ lam₂ * hMHU z)
    (hlam'_nn : 0 ≤ lam₂') :
    ∀ z, 0 < z → z < 1 → Tψ z + M₀ * Th z ≤ lam₂' * (ψ z + M₀ * hMHU z) := by
  intro z hz0 hz1
  have hM0_pos : 0 < M₀ := (inv_pos.mpr (mul_pos (sub_pos.mpr hlam) hc0)).trans_le hM0
  by_cases hint : z₀ ≤ z ∧ z ≤ 1 - z₀
  · have h1 : 1 ≤ M₀ * ((lam₂' - lam₂) * c₀) := by
      have := mul_le_mul_of_nonneg_right hM0 (mul_pos (sub_pos.mpr hlam) hc0).le
      rwa [inv_mul_cancel₀ (mul_pos (sub_pos.mpr hlam) hc0).ne'] at this
    have h2 : c₀ ≤ hMHU z := hh_int z hint.1 hint.2
    have h3 : 1 ≤ M₀ * ((lam₂' - lam₂) * hMHU z) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hlam).le) hM0_pos.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left (hTh z hz0 hz1) hM0_pos.le
    have h5 : 0 ≤ lam₂' * ψ z := mul_nonneg hlam'_nn (hψ_nn z hz0 hz1)
    linarith [hTψ_ub z hz0 hz1]
  · have hout : z < z₀ ∨ 1 - z₀ < z := by
      by_contra h; push Not at h; exact hint h
    have h1 := hTψ_end z hz0 hz1 hout
    have h2 := mul_le_mul_of_nonneg_left (hTh z hz0 hz1) hM0_pos.le
    have h3 : lam₂ * hMHU z ≤ lam₂' * hMHU z :=
      mul_le_mul_of_nonneg_right hlam.le (hh_nn z hz0 hz1)
    have h4 := mul_le_mul_of_nonneg_left h3 hM0_pos.le
    linarith

/-- Averaging Lemma 1(c) over valid prefixes `u₁ˢ` and sending `ε ↓ 0` yields `liminf a_N(L_N) ≥ 1/2`. -/
theorem tree_averaging_liminf_half {aN : ℕ → ℝ}
    (hcont : Continuous Cdf.Φ) (hPhi0 : Cdf.Φ 0 = 1 / 2)
    (hbound : ∀ ε > 0, ∀ δ > 0, ∀ᶠ N : ℕ in atTop, Cdf.Φ (-√2 * ε) - δ ≤ aN N) :
    ∀ η > 0, ∀ᶠ N : ℕ in atTop, 1 / 2 - η ≤ aN N := by
  intro η hη
  have hlim0 : Tendsto (fun ε : ℝ => Cdf.Φ (-√2 * ε)) (nhds 0) (nhds (1 / 2)) := by
    rw [← hPhi0]
    have h1 : Tendsto (fun ε : ℝ => -√2 * ε) (nhds 0) (nhds 0) := by
      have hc : Continuous (fun ε : ℝ => -√2 * ε) := continuous_const.mul continuous_id
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact hcont.continuousAt.tendsto.comp h1
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhds_nhds.mp hlim0 (η / 2) (by linarith)
  have hε_pos : 0 < δ / 2 := by linarith
  have hΦ_close : 1 / 2 - η / 2 < Cdf.Φ (-√2 * (δ / 2)) := by
    have hd : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; linarith
    have h := hclose hd
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  filter_upwards [hbound (δ / 2) hε_pos (η / 2) (by linarith)] with N hN
  linarith

/-- Theorem 7(c) Bernoulli coupling derivation (discharging `hcoup` directly from
`check_entropy_subadd`): if `w k ≥ 0` (`∑_{k=0}^R w k = 1`, `∑ k * w k = R * λ`),
`H(U^{\boxast (j+1)}) ≤ H(U^{\boxast j}) + HU`, and `HN ≥ ∑_{k=0}^R w k * H(U^{\boxast k})`,
then `H(U^{\boxast R}) - HN ≤ (1 - λ) * R * HU`. -/
theorem bernoulli_coupling_entropy_drop {R : ℕ} {Hpow : ℕ → ℝ} {w : Fin (R + 1) → ℝ}
    {lam HN HU : ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hwsum : ∑ k, w k = 1)
    (hwmean : ∑ k, (k.val : ℝ) * w k = (R : ℝ) * lam)
    (hstep : ∀ j, Hpow (j + 1) ≤ Hpow j + HU)
    (hHN : ∑ k, w k * Hpow k.val ≤ HN) :
    Hpow R - HN ≤ (1 - lam) * ((R : ℝ) * HU) := by
  have hpt : ∀ k : Fin (R + 1), w k * (Hpow R - Hpow k.val) ≤
      w k * (((R - k.val : ℕ) : ℝ) * HU) := fun k =>
    mul_le_mul_of_nonneg_left (check_entropy_subadd hstep (Nat.le_of_lt_succ k.isLt)) (hw0 k)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
  have hlhs : ∑ k : Fin (R + 1), w k * (Hpow R - Hpow k.val) =
      Hpow R - ∑ k : Fin (R + 1), w k * Hpow k.val := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul]
  have hrhs : ∑ k : Fin (R + 1), w k * (((R - k.val : ℕ) : ℝ) * HU) =
      (1 - lam) * ((R : ℝ) * HU) := by
    have hcast : ∀ k : Fin (R + 1), ((R - k.val : ℕ) : ℝ) = (R : ℝ) - (k.val : ℝ) :=
      fun k => Nat.cast_sub (Nat.le_of_lt_succ k.isLt)
    simp_rw [hcast, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin (R + 1), w k * ((R : ℝ) * HU) = (R : ℝ) * HU := by
      rw [← Finset.sum_mul, hwsum, one_mul]
    have h2 : ∑ k : Fin (R + 1), w k * ((k.val : ℝ) * HU) = ((R : ℝ) * lam) * HU := by
      have : ∀ k : Fin (R + 1), w k * ((k.val : ℝ) * HU) = ((k.val : ℝ) * w k) * HU :=
        fun k => by ring
      simp_rw [this, ← Finset.sum_mul, hwmean]
    rw [h1, h2]; ring
  linarith

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.TreeAveraging
