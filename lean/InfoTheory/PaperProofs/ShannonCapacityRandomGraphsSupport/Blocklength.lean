import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.AllK
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Minimum blocklength for a polynomial effective alphabet
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

open InfoTheory InfoTheory.Known

/-- The simultaneous bound of Theorem 1 with constant `D`. -/
def AllBound (p D : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (indepNumber (strongPower G k) : ℝ) ≤
    (D * Real.logb 2 n) ^ k * k.factorial * (1 / p) ^ (((k : ℝ) * (k + 1)) / 4)

/-- Effective alphabet size at length `k`. -/
noncomputable def effAlph {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  (indepNumber (strongPower G k) : ℝ) ^ (1 / (k : ℝ))

lemma blocklength_core {p D β C : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 1 ≤ D) (hβ : 0 < β)
    (hC0 : 0 < C)
    (hC : 1 + 4 / Real.logb 2 (1 / p) * Real.logb 2 (4 * β * D / Real.logb 2 (1 / p)) < C)
    {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : AllBound p D n G) {k : ℕ} (hk : 1 ≤ k)
    (hW : (n : ℝ) ^ β ≤ effAlph G k) :
    4 * β / Real.logb 2 (1 / p) * Real.logb 2 n -
      8 / Real.logb 2 (1 / p) * Real.logb 2 (Real.logb 2 n) - C < k := by
  have hq1 : 1 < 1 / p := by rw [lt_div_iff₀ hp0]; linarith
  have hq0 : 0 < 1 / p := by linarith
  set ℓ := Real.logb 2 (1 / p) with hℓ
  have hℓ0 : 0 < ℓ := Real.logb_pos (by norm_num) hq1
  set L := Real.logb 2 (n : ℝ) with hLdef
  have hL : 1 ≤ L := one_le_lg hn
  have hL0 : 0 < L := by linarith
  have hlL : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmain : β * L ≤ (k + 1) / 4 * ℓ + Real.logb 2 D + Real.logb 2 L + Real.logb 2 k := by
    have h1 : ((n : ℝ) ^ β) ^ k ≤ indepNumber (strongPower G k) := by
      have h2 := pow_le_pow_left₀ (by positivity) hW k
      rwa [effAlph, ← Real.rpow_natCast ((indepNumber (strongPower G k) : ℝ) ^ (1 / (k : ℝ))),
        ← Real.rpow_mul (Nat.cast_nonneg _), one_div, inv_mul_cancel₀ hk0.ne',
        Real.rpow_one] at h2
    have h3 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have h4 : ((n : ℝ) ^ β) ^ k ≤ (D * L * k * (1 / p) ^ (((k : ℝ) + 1) / 4)) ^ k := by
      refine h1.trans ((hG k hk).trans ?_)
      rw [← hLdef, mul_pow (D * L * k), mul_pow (D * L) (k : ℝ), ← Real.rpow_natCast ((1 / p) ^ (((k : ℝ) + 1) / 4)),
        ← Real.rpow_mul hq0.le, show ((k : ℝ) + 1) / 4 * k = (k * (k + 1)) / 4 by ring]
      gcongr
    have h5 := le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) h4
    have h6 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h5
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn0, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos hq0] at h6
    linarith
  have hexp : ∀ x y : ℝ, x / ℓ * y = (x * y) / ℓ := fun x y => by ring
  by_cases hbig : 4 * β / ℓ * L < k
  · have : 0 ≤ 8 / ℓ * Real.logb 2 L := by positivity
    linarith
  · push Not at hbig
    have h1 : Real.logb 2 k ≤ Real.logb 2 (4 * β / ℓ * L) :=
      Real.logb_le_logb_of_le (by norm_num) hk0 hbig
    rw [Real.logb_mul (by positivity) hL0.ne'] at h1
    have h2 : Real.logb 2 (4 * β * D / ℓ) = Real.logb 2 (4 * β / ℓ) + Real.logb 2 D := by
      rw [← Real.logb_mul (by positivity) (by positivity)]; congr 1; ring
    have h3 : β * L ≤ (k + 1) / 4 * ℓ + 2 * Real.logb 2 L + Real.logb 2 (4 * β * D / ℓ) := by
      linarith
    have h4 : (4 * β * L - 8 * Real.logb 2 L - 4 * Real.logb 2 (4 * β * D / ℓ)) / ℓ ≤ k + 1 := by
      rw [div_le_iff₀ hℓ0]; linarith
    have h5 : (4 * β * L - 8 * Real.logb 2 L - 4 * Real.logb 2 (4 * β * D / ℓ)) / ℓ =
        4 * β / ℓ * L - 8 / ℓ * Real.logb 2 L - 4 / ℓ * Real.logb 2 (4 * β * D / ℓ) := by ring
    linarith

/-- **Corollary 1.** A code whose effective alphabet is at least `n^β` needs blocklength more
than `(4β / log₂ q) log₂ n - (8 / log₂ q) log₂ log₂ n - C`. -/
theorem min_blocklength (p : unitInterval) (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {D : ℝ}
    (hD : 1 ≤ D) (hbd : Whp p (fun n G => AllBound p D n G)) {β C : ℝ} (hβ : 0 < β)
    (hC : max 0 (1 + 4 / Real.logb 2 (1 / (p : ℝ)) *
      Real.logb 2 (4 * β * D / Real.logb 2 (1 / (p : ℝ)))) < C) :
    Whp p (fun n G => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ β ≤ effAlph G k →
      4 * β / Real.logb 2 (1 / (p : ℝ)) * Real.logb 2 n -
        8 / Real.logb 2 (1 / (p : ℝ)) * Real.logb 2 (Real.logb 2 n) - C < k) := by
  refine hbd.mono ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn G hG k hk hW
  exact blocklength_core hp0 hp1 hD hβ (lt_of_le_of_lt (le_max_left _ _) hC)
    (lt_of_le_of_lt (le_max_right _ _) hC) hn hG hk hW

/-- `log₂ log₂ n = o(log₂ n)`, in the form used below. -/
lemma eventually_loglog (c d e : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, d * Real.logb 2 (Real.logb 2 n) + e ≤ c * Real.logb 2 n := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.logb 2 x / x) Filter.atTop (nhds 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.div_const (Real.log 2)
    simp only [zero_div, id] at h
    refine h.congr fun x => ?_
    rw [Real.logb]; ring
  have h2 : Filter.Tendsto (fun x : ℝ => d * (Real.logb 2 x / x) + e * x⁻¹) Filter.atTop
      (nhds 0) := by
    simpa using (h1.const_mul d).add (tendsto_inv_atTop_zero.const_mul e)
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, d * Real.logb 2 x + e ≤ c * x := by
    filter_upwards [h2.eventually (gt_mem_nhds hc), Filter.eventually_gt_atTop 0] with x hx hx0
    have h4 := mul_le_mul_of_nonneg_right hx.le hx0.le
    calc _ = (d * (Real.logb 2 x / x) + e * x⁻¹) * x := by field_simp
      _ ≤ _ := h4
  exact tendsto_lg.eventually h3

/-- **Corollary 1(1).** Blocklengths `o(log n)` have effective alphabet `n^{o(1)}`. -/
theorem short_blocklength (p : unitInterval) (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    (K : ℕ → ℕ) (hK : Filter.Tendsto (fun n => (K n : ℝ) / Real.logb 2 n) Filter.atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) :
    Whp p (fun n G => ∀ k : ℕ, 1 ≤ k → k ≤ K n → effAlph G k ≤ (n : ℝ) ^ η) := by
  obtain ⟨D, hD, hbd⟩ := all_length_bound p hp0 hp1
  set ℓ := Real.logb 2 (1 / (p : ℝ)) with hℓ
  have hℓ0 : 0 < ℓ := Real.logb_pos (by norm_num) (by rw [lt_div_iff₀ hp0]; linarith)
  set C := max 0 (1 + 4 / ℓ * Real.logb 2 (4 * η * D / ℓ)) + 1 with hC
  have h := min_blocklength p hp0 hp1 hD hbd hη (C := C) (by rw [hC]; linarith)
  refine h.mono ?_
  have hc : 0 < 2 * η / ℓ := by positivity
  filter_upwards [eventually_loglog (2 * η / ℓ) (8 / ℓ) C hc,
    hK.eventually (gt_mem_nhds hc), Filter.eventually_ge_atTop 2] with n h1 h2 hn G hG k hk hkK
  by_contra! hcon
  have h3 := hG k hk hcon.le
  have hL : 0 < Real.logb 2 (n : ℝ) := by have := one_le_lg hn; unfold lg at this; linarith
  rw [div_lt_iff₀ hL] at h2
  have h4 : (k : ℝ) ≤ K n := by exact_mod_cast hkK
  have h5 : 4 * η / ℓ * Real.logb 2 n = 2 * η / ℓ * Real.logb 2 n + 2 * η / ℓ * Real.logb 2 n := by
    ring
  linarith

/-- **Corollary 1(2).** Up to blocklength `(2-ε) log_q n` the effective alphabet is `o(√n)`. -/
theorem sub_sqrt_window (p : unitInterval) (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) {η : ℝ} (hη : 0 < η) :
    Whp p (fun n G => ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (2 - ε) * Real.logb (1 / (p : ℝ)) n →
      effAlph G k ≤ η * Real.sqrt n) := by
  obtain ⟨D, hD, hbd⟩ := all_length_bound p hp0 hp1
  set ℓ := Real.logb 2 (1 / (p : ℝ)) with hℓ
  have hℓ0 : 0 < ℓ := Real.logb_pos (by norm_num) (by rw [lt_div_iff₀ hp0]; linarith)
  have hβ : 0 < 1 / 2 - ε / 8 := by linarith
  set β := 1 / 2 - ε / 8 with hβdef
  set C := max 0 (1 + 4 / ℓ * Real.logb 2 (4 * β * D / ℓ)) + 1 with hC
  have h := min_blocklength p hp0 hp1 hD hbd hβ (C := C) (by rw [hC]; linarith)
  refine h.mono ?_
  have hc : 0 < ε / 2 / ℓ := by positivity
  have hpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ε / 8))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_loglog (ε / 2 / ℓ) (8 / ℓ) C hc,
    hpow.eventually (gt_mem_nhds hη), Filter.eventually_ge_atTop 2] with n h1 h2 hn G hG k hk hkK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt : effAlph G k < (n : ℝ) ^ β := by
    by_contra! hcon
    have h3 := hG k hk hcon
    have h4 : Real.logb (1 / (p : ℝ)) n = Real.logb 2 n / ℓ := by
      rw [hℓ, Real.logb, Real.logb, Real.logb]
      have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    rw [h4] at hkK
    have h5 : 4 * β / ℓ * Real.logb 2 n =
        (2 - ε) * (Real.logb 2 n / ℓ) + ε / 2 / ℓ * Real.logb 2 n := by rw [hβdef]; ring
    linarith
  refine hlt.le.trans ?_
  have h6 : (n : ℝ) ^ β = (n : ℝ) ^ (-(ε / 8)) * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; congr 1; rw [hβdef]; ring
  rw [h6]
  exact mul_le_mul_of_nonneg_right h2.le (Real.sqrt_nonneg _)

/-- **Corollary 1(3).** At `p = 1/2`, reaching effective alphabet `√n` needs
`k > 2 log₂ n - 8 log₂ log₂ n - 59`. -/
theorem min_blocklength_half : Whp half (fun n G => ∀ k : ℕ, 1 ≤ k →
    Real.sqrt n ≤ effAlph G k →
      2 * Real.logb 2 n - 8 * Real.logb 2 (Real.logb 2 n) - 59 < k) := by
  have hq : 1 / ((half : unitInterval) : ℝ) = 2 := by norm_num [half]
  have hbd : Whp half (fun n G => AllBound half (10 ^ 4) n G) := by
    refine all_length_bound_half.mono (Filter.Eventually.of_forall fun n G hG k hk => ?_)
    rw [hq]; exact hG k hk
  have hl2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have h := min_blocklength half (by norm_num [half]) (by norm_num [half]) (by norm_num) hbd
    (β := 1 / 2) (C := 59) (by norm_num) (by
      rw [hq, hl2]
      refine max_lt (by norm_num) ?_
      have h1 : Real.logb 2 (4 * (1 / 2) * 10 ^ 4 / 1) < 29 / 2 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (29 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith)
  refine h.mono (Filter.Eventually.of_forall fun n G hG k hk hW => ?_)
  have := hG k hk (by rwa [← Real.sqrt_eq_rpow])
  rw [hq, hl2] at this
  norm_num at this ⊢
  linarith

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
