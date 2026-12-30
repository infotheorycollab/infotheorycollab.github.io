import InfoTheory.PaperProofs.IdentificationEntropySupport.Converse
import InfoTheory.PaperProofs.IdentificationEntropySupport.BudgetAllocation
import InfoTheory.PaperProofs.IdentificationEntropySupport.ClassicalAchievability
import InfoTheory.PaperProofs.IdentificationEntropySupport.QuantumAchievability

/-!
# Theorem 1: Uniform Packing Sandwich for Deterministic Identification

This module proves **Theorem 1** (`thm:sandwich` in `main.tex`) across all regimes:
- Classical probability laws on an arbitrary measurable space (achievability via ordinary
  measurable acceptance sets `ClassicalSetIdCode` / `ClassicalCostSetIdCode`).
- Fixed finite-dimensional product quantum density matrices (`DensityMatrix d`, `0 < d`).
- Both unconstrained (`F(t) = log P(t)`, zero upper remainder, `min(F(L^10/√m), B L) - O_B(log L)`
  lower bound) and cost-constrained (`F(t, Γ)` cost envelope under `HasPolyPackingGrowth`
  and a free letter `c x₀ = 0`).
- Both fixed positive tolerances `eps₁, eps₂ > 0` with `eps₁ + eps₂ < 1` (`s = 1`, `m = n`)
  and exponential tolerances `eps₁ = eps₂ = exp (-s)` with `s ≥ 1` (`m = n / s`).
-/

open scoped BigOperators ENNReal
open MeasureTheory InfoTheory

namespace InfoTheory.PaperProofs.IdentificationEntropy

section SupCodeHelpers

/-- Lifting a per-code upper bound `log M / n ≤ U` (with `0 ≤ U`) to the supremal code size
`N = ⨆ (M : ℕ) (_ : P M), (M : ENat)`. -/
lemma logENat_sup_div_le {P : ℕ → Prop} {n : ℕ} (hn : 0 < n) {U : EReal} (hU : 0 ≤ U)
    (hbound : ∀ M : ℕ, P M → ((Real.log (M : ℝ) / (n : ℝ) : ℝ) : EReal) ≤ U) :
    logENat (⨆ (M : ℕ) (_ : P M), (M : ENat)) / ((n : ℝ) : EReal) ≤ U := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  cases U with
  | bot => exact absurd hU (not_le_of_gt (EReal.bot_lt_coe 0))
  | top => exact le_top
  | coe u =>
    have hu0 : 0 ≤ u := EReal.coe_le_coe_iff.mp hU
    set Kmax : ℕ := Nat.floor (Real.exp ((n : ℝ) * u))
    have hsup_le : (⨆ (M : ℕ) (_ : P M), (M : ENat)) ≤ (Kmax : ENat) := by
      refine iSup₂_le fun M hPM => ?_
      have hM_le : Real.log (M : ℝ) / (n : ℝ) ≤ u := EReal.coe_le_coe_iff.mp (hbound M hPM)
      by_cases hM0 : M = 0
      · subst hM0; exact bot_le
      · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
        have hlog_le : Real.log (M : ℝ) ≤ (n : ℝ) * u := by
          have := (div_le_iff₀ hn_pos).mp hM_le; linarith
        have hM_exp : (M : ℝ) ≤ Real.exp ((n : ℝ) * u) := by
          calc
            (M : ℝ) = Real.exp (Real.log (M : ℝ)) := (Real.exp_log hM_pos).symm
            _ ≤ Real.exp ((n : ℝ) * u) := Real.exp_le_exp.mpr hlog_le
        exact Nat.cast_le.mpr (Nat.le_floor hM_exp)
    cases hN : (⨆ (M : ℕ) (_ : P M), (M : ENat)) with
    | top =>
      rw [hN] at hsup_le
      exact absurd hsup_le (not_le_of_gt (WithTop.coe_lt_top Kmax))
    | coe N =>
      rw [logENat_coe]
      change (((Real.log (N : ℝ) / (n : ℝ) : ℝ) : EReal)) ≤ (u : EReal)
      refine EReal.coe_le_coe_iff.mpr ?_
      by_cases hN0 : N = 0
      · subst hN0; simpa using hu0
      · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        have hN_le : (N : ℝ) ≤ Real.exp ((n : ℝ) * u) := by
          have h1 : N ≤ Kmax := Nat.cast_le.mp (hN ▸ hsup_le)
          exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (Real.exp_pos _).le)
        have hlog : Real.log (N : ℝ) ≤ (n : ℝ) * u := by
          calc
            Real.log (N : ℝ) ≤ Real.log (Real.exp ((n : ℝ) * u)) := Real.log_le_log hN_pos hN_le
            _ = (n : ℝ) * u := Real.log_exp _
        exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- Lifting a witness code of size `M > 0` to a lower bound on `logENat N / n`. -/
lemma le_logENat_sup_div {P : ℕ → Prop} {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (hPM : P M) :
    ((Real.log (M : ℝ) / (n : ℝ) : ℝ) : EReal) ≤
      logENat (⨆ (K : ℕ) (_ : P K), (K : ENat)) / ((n : ℝ) : EReal) := by
  have hle : (M : ENat) ≤ ⨆ (K : ℕ) (_ : P K), (K : ENat) := le_iSup₂_of_le M hPM le_rfl
  have hlog : logENat (M : ENat) ≤ logENat (⨆ (K : ℕ) (_ : P K), (K : ENat)) := logENat_mono hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  cases hN : (⨆ (K : ℕ) (_ : P K), (K : ENat)) with
  | top =>
    rw [logENat_top]
    have htop : (⊤ : EReal) / ((n : ℝ) : EReal) = ⊤ := by
      rw [div_eq_mul_inv]
      have hinv : (0 : EReal) < ((n : ℝ) : EReal)⁻¹ := by
        rw [← EReal.coe_inv]
        exact EReal.coe_pos.mpr (inv_pos.mpr hn_pos)
      exact EReal.top_mul_of_pos hinv
    rw [htop]; exact le_top
  | coe N =>
    rw [logENat_coe]
    change (((Real.log (M : ℝ) / (n : ℝ) : ℝ) : EReal)) ≤ (((Real.log (N : ℝ) / (n : ℝ) : ℝ) : EReal))
    refine EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right ?_ hn_pos.le)
    rw [hN] at hle
    exact Real.log_le_log (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr (Nat.cast_le.mp hle))

/-- Helper for fixed-tolerance affinity constant: for `eps₁, eps₂ > 0` with `eps₁ + eps₂ < 1`,
there exists `κ > 0` such that `√((1 - eps₁) eps₂) + √(eps₁ (1 - eps₂)) ≤ exp (-κ)`. -/
noncomputable def kappaFixed (eps₁ eps₂ : ℝ) : ℝ :=
  -Real.log (Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)))

lemma kappaFixed_pos {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) (hsum : eps₁ + eps₂ < 1) :
    0 < kappaFixed eps₁ eps₂ := by
  unfold kappaFixed
  have hlt1 : Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)) < 1 := by
    have hsq : (Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂))) ^ 2 < 1 := by
      have h1' : 0 ≤ (1 - eps₁) * eps₂ := by nlinarith
      have h2' : 0 ≤ eps₁ * (1 - eps₂) := by nlinarith
      rw [add_sq, Real.sq_sqrt h1', Real.sq_sqrt h2']
      -- Direct: `(√a + √b)² = a + b + 2 √(ab) < 1` iff `2 √(ab) < 1 - a - b = (1 - eps₁)(1 - eps₂) + eps₁ eps₂`!
      have hrem : 1 - (1 - eps₁) * eps₂ - eps₁ * (1 - eps₂) = (1 - eps₁) * (1 - eps₂) + eps₁ * eps₂ := by ring
      have hgap : ((1 - eps₁) * (1 - eps₂) - eps₁ * eps₂) ^ 2 > 0 := by
        have : (1 - eps₁) * (1 - eps₂) - eps₁ * eps₂ = 1 - eps₁ - eps₂ := by ring
        rw [this]; exact sq_pos_of_pos (by linarith)
      have h4 : 4 * (((1 - eps₁) * eps₂) * (eps₁ * (1 - eps₂))) <
          ((1 - eps₁) * (1 - eps₂) + eps₁ * eps₂) ^ 2 := by nlinarith
      have hsqrt_lt : 2 * Real.sqrt (((1 - eps₁) * eps₂) * (eps₁ * (1 - eps₂))) <
          (1 - eps₁) * (1 - eps₂) + eps₁ * eps₂ := by
        have hnn : 0 ≤ (1 - eps₁) * (1 - eps₂) + eps₁ * eps₂ := by nlinarith
        have hsq' : (2 * Real.sqrt (((1 - eps₁) * eps₂) * (eps₁ * (1 - eps₂)))) ^ 2 <
            ((1 - eps₁) * (1 - eps₂) + eps₁ * eps₂) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg h1' h2')]; linarith
        nlinarith [Real.sqrt_nonneg (((1 - eps₁) * eps₂) * (eps₁ * (1 - eps₂)))]
      rw [mul_assoc, ← Real.sqrt_mul h1']
      linarith
    have hnn : 0 ≤ Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hpos : 0 < Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)) := by
    have : 0 < Real.sqrt ((1 - eps₁) * eps₂) := Real.sqrt_pos.mpr (by nlinarith)
    linarith [Real.sqrt_nonneg (eps₁ * (1 - eps₂))]
  have hlog : Real.log (Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂))) < 0 :=
    Real.log_neg hpos hlt1
  linarith

/-- Helper: `log m ^ 10 / √m < 1` and `C * (1 + log m)^D * (log m^10 / √m)^(-D) ≤ m^(D + 2)`
for sufficiently large `m` depending only on `C, D ≥ 1`. -/
lemma budget_scale_conditions {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∃ m₀ : ℝ, Real.exp 2 ≤ m₀ ∧ ∀ m : ℝ, m₀ ≤ m →
      max (Real.exp 2) ((C * (2 : ℝ) ^ D) ^ (1 : ℝ)) ≤ m ∧
      (Real.log m) ^ 10 / Real.sqrt m < 1 ∧
      C * (1 + Real.log m) ^ D * ((Real.log m) ^ 10 / Real.sqrt m) ^ (-D) ≤ m ^ (D + 2) := by
  -- Choose `L₀` large enough that `(L / 21)^21 ≤ m` implies `L^20 < m` (so `L^10 < √m`)
  -- and `C * (2 L)^D ≤ m^(D/2 + 2)`.
  set L₀ : ℝ := max (max (21 ^ 21 : ℝ) (Real.log (C * (2 : ℝ) ^ D) + 2)) (C + 100)
  refine ⟨Real.exp L₀, Real.exp_le_exp.mpr (by
    have : (100 : ℝ) ≤ L₀ := le_trans (by linarith) (le_max_right _ _)
    linarith), fun m hm => ?_⟩
  have hL_ge : L₀ ≤ Real.log m := by
    have := Real.log_le_log (Real.exp_pos _) hm
    rwa [Real.log_exp] at this
  have hL_ge21 : (21 ^ 21 : ℝ) ≤ Real.log m :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL_ge_logC : Real.log (C * (2 : ℝ) ^ D) + 2 ≤ Real.log m :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
  have hL_ge_C : C + 100 ≤ Real.log m := le_trans (le_max_right _ _) hL_ge
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos _) hm
  have hL_pos : 0 < Real.log m := by linarith
  have h1 : max (Real.exp 2) ((C * (2 : ℝ) ^ D) ^ (1 : ℝ)) ≤ m := by
    rw [Real.rpow_one]
    refine max_le (Real.exp_le_exp.mpr (le_trans (by linarith : (2 : ℝ) ≤ C + 100) (le_max_right _ _)) |>.trans hm) ?_
    have hC2D_pos : 0 < C * (2 : ℝ) ^ D := by positivity
    calc
      C * (2 : ℝ) ^ D = Real.exp (Real.log (C * (2 : ℝ) ^ D)) := (Real.exp_log hC2D_pos).symm
      _ ≤ Real.exp (Real.log m) := Real.exp_le_exp.mpr (by linarith)
      _ = m := Real.exp_log hm_pos
  have h2 : (Real.log m) ^ 10 / Real.sqrt m < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hm_pos)]
    have hL20_lt : (Real.log m) ^ 20 < m := by
      have hstrict : (Real.log m / 21) ^ 21 < m := by
        have hlt1 : Real.log m / 21 < Real.exp (Real.log m / 21) := by
          linarith [Real.add_one_le_exp (Real.log m / 21)]
        have hpow_lt := pow_lt_pow_left₀ hlt1 (by positivity) (by norm_num : 21 ≠ 0)
        rw [← Real.exp_nat_mul] at hpow_lt
        have heq : ((21 : ℕ) : ℝ) * (Real.log m / 21) = Real.log m := by norm_num; ring
        rw [heq, Real.exp_log hm_pos] at hpow_lt
        exact hpow_lt
      have hle20 : (Real.log m) ^ 20 ≤ (Real.log m / 21) ^ 21 := by
        rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 21 ^ 21)]
        have hpow : (Real.log m) ^ 21 = (Real.log m) ^ 20 * Real.log m := by ring
        rw [hpow]
        exact mul_le_mul_of_nonneg_left hL_ge21 (pow_nonneg hL_pos.le 20)
      exact lt_of_le_of_lt hle20 hstrict
    have hsq := Real.sqrt_lt_sqrt (pow_nonneg hL_pos.le 20) hL20_lt
    rwa [show (Real.log m) ^ 20 = ((Real.log m) ^ 10) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg hL_pos.le 10)] at hsq
  have h3 : C * (1 + Real.log m) ^ D * ((Real.log m) ^ 10 / Real.sqrt m) ^ (-D) ≤ m ^ (D + 2) := by
    -- Note `((L^10 / √m)^(-D)) = (√m / L^10)^D ≤ m^(D/2)` (since `L^10 ≥ 1`).
    -- And `1 + L ≤ 2 * L ≤ m`, `C ≤ m`, so `C * (1 + L)^D * m^(D/2) ≤ m * m^D * m^(D/2)`? Wait:
    -- even better: `C ≤ m`, `1 + L ≤ √m` (since `L^10 < √m` and `1 + L ≤ L^2 ≤ L^10`),
    -- so `(1 + L)^D ≤ (√m)^D = m^(D/2)`, and `(√m / L^10)^D ≤ m^(D/2)`,
    -- so `C * (1 + L)^D * (√m / L^10)^D ≤ m * m^(D/2) * m^(D/2) = m^(D + 1) ≤ m^(D + 2)`!
    have hm_ge1 : 1 ≤ m := by linarith [Real.add_one_le_exp (Real.log m), Real.exp_log hm_pos]
    have hC_le_m : C ≤ m := by linarith [Real.add_one_le_exp (Real.log m), Real.exp_log hm_pos]
    have h1L_le_sqrtm : 1 + Real.log m ≤ Real.sqrt m := by
      have h1 : 1 + Real.log m ≤ (Real.log m) ^ 10 := by
        have hL2 : 1 + Real.log m ≤ (Real.log m) ^ 2 := by nlinarith
        have hL10 : (Real.log m) ^ 2 ≤ (Real.log m) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have h2' : (Real.log m) ^ 10 < Real.sqrt m := (div_lt_one (Real.sqrt_pos.mpr hm_pos)).mp h2
      linarith
    have hinv_le : ((Real.log m) ^ 10 / Real.sqrt m) ^ (-D) ≤ (Real.sqrt m) ^ D := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      have hL10_ge1 : 1 ≤ (Real.log m) ^ 10 := one_le_pow₀ (by linarith)
      exact div_le_self (Real.sqrt_nonneg m) hL10_ge1
    have h1L_pow : (1 + Real.log m) ^ D ≤ (Real.sqrt m) ^ D :=
      Real.rpow_le_rpow (by positivity) h1L_le_sqrtm (by linarith)
    have hsqrt_mul : (Real.sqrt m) ^ D * (Real.sqrt m) ^ D = m ^ D := by
      rw [← Real.mul_rpow (Real.sqrt_nonneg m) (Real.sqrt_nonneg m), Real.mul_self_sqrt hm_pos.le]
    calc
      C * (1 + Real.log m) ^ D * ((Real.log m) ^ 10 / Real.sqrt m) ^ (-D)
        ≤ m * (Real.sqrt m) ^ D * (Real.sqrt m) ^ D := by
            refine mul_le_mul (mul_le_mul hC_le_m h1L_pow (by positivity) hm_pos.le) hinv_le
              (by positivity) (by positivity)
      _ = m * ((Real.sqrt m) ^ D * (Real.sqrt m) ^ D) := by ring
      _ = m * m ^ D := by rw [hsqrt_mul]
      _ = m ^ (1 : ℝ) * m ^ D := by rw [Real.rpow_one]
      _ = m ^ (1 + D) := (Real.rpow_add hm_pos 1 D).symm
      _ ≤ m ^ (D + 2) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  exact ⟨h1, h2, h3⟩

end SupCodeHelpers

section Theorem1Converse

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 1 (Classical Unconstrained Upper Bound, Exponential Tolerances)**:
there exist universal constants `c₀ > 0` and `m₀` such that for all `s ≥ 1` and `n` with
`m = n / s ≥ m₀`, `n⁻¹ log N(n, e⁻ˢ, e⁻ˢ) ≤ log P(c₀ / √m)` with ZERO remainder. -/
theorem theorem1_classical_unconstrained_upper_exp (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] :
    ∃ (c₀ m₀ : ℝ), 0 < c₀ ∧ 1 ≤ m₀ ∧
      ∀ (n : ℕ) (s : ℝ), 1 ≤ s → m₀ ≤ (n : ℝ) / s →
        logENat (classicalSupCodeSize p n (Real.exp (-s)) (Real.exp (-s))) / ((n : ℝ) : EReal) ≤
          logENat (packingNumber (fun x y => classicalHellinger (p x) (p y))
            (c₀ / Real.sqrt ((n : ℝ) / s))) := by
  set c₀ : ℝ := Real.sqrt (kappaExp / 8)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos kappaExp_pos (by norm_num))
  have hκ : 4 * c₀ ^ 2 < kappaExp := by
    simp only [c₀]; rw [Real.sq_sqrt (div_nonneg kappaExp_pos.le (by norm_num))]
    linarith [kappaExp_pos]
  refine ⟨c₀, max 1 (4 * c₀ ^ 2), hc₀, le_max_left _ _, fun n s hs hm => ?_⟩
  have hs_pos : 0 < s := by linarith
  have hm_ge1 : 1 ≤ (n : ℝ) / s := le_trans (le_max_left _ _) hm
  have hm_ge4 : 4 * c₀ ^ 2 ≤ (n : ℝ) / s := le_trans (le_max_right _ _) hm
  have hn_pos : 0 < n := Nat.cast_pos.mp (by
    have : 0 < (n : ℝ) / s := by linarith
    exact (div_pos_iff_of_pos_right hs_pos).mp this)
  refine logENat_sup_div_le hn_pos (by
    cases hP : packingNumber (fun x y => classicalHellinger (p x) (p y)) (c₀ / Real.sqrt ((n : ℝ) / s)) with
    | top => exact le_top
    | coe K =>
      rw [logENat_coe]
      by_cases hK : K = 0
      · subst hK; simp
      · exact EReal.coe_nonneg.mpr (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hK))) ?_
  rintro M ⟨C⟩
  exact unconstrained_upper_bound_abstract
    (fun x y => classicalHellinger (p x) (p y)) (fun x y => classicalAffinity (p x) (p y))
    (fun x y => classicalHellinger_nonneg _ _) (fun x => classicalHellinger_self _)
    (fun x y => classicalHellinger_symm _ _) (fun x y z => classicalHellinger_triangle _ _ _)
    (fun x y => classicalHellinger_sq _ _)
    hn_pos hs_pos hc₀ hκ hm_ge4 C.code fun i j hne => by
      have haff := classical_effect_affinity_le (fun k => p (C.code i k)) (fun k => p (C.code j k))
        (C.test i) (C.test_measurable i) (C.test_nonneg i) (C.test_le_one i)
      have hbin := binary_affinity_exp_le hs
        (integral_nonneg fun ω => sub_nonneg.mpr (C.test_le_one i ω))
        (integral_nonneg fun ω => C.test_nonneg i ω)
        (C.err1 i) (C.err2 i j hne.symm)
      exact le_trans haff hbin

/-- **Theorem 1 (Classical Unconstrained Upper Bound, Fixed Tolerances)**:
for fixed `eps₁, eps₂ > 0` with `eps₁ + eps₂ < 1`, there exist `c₀ > 0` and `n₀` depending
only on `eps₁, eps₂` such that for all `n ≥ n₀`, `n⁻¹ log N(n, eps₁, eps₂) ≤ log P(c₀ / √n)`
with ZERO remainder. -/
theorem theorem1_classical_unconstrained_upper_fixed (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)]
    {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) (hsum : eps₁ + eps₂ < 1) :
    ∃ (c₀ n₀ : ℝ), 0 < c₀ ∧ 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ (n : ℝ) →
        logENat (classicalSupCodeSize p n eps₁ eps₂) / ((n : ℝ) : EReal) ≤
          logENat (packingNumber (fun x y => classicalHellinger (p x) (p y))
            (c₀ / Real.sqrt (n : ℝ))) := by
  set κ := kappaFixed eps₁ eps₂
  have hκ_pos : 0 < κ := kappaFixed_pos h1 h2 hsum
  set c₀ : ℝ := Real.sqrt (κ / 8)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos hκ_pos (by norm_num))
  have hκ_lt : 4 * c₀ ^ 2 < κ := by
    simp only [c₀]; rw [Real.sq_sqrt (div_nonneg hκ_pos.le (by norm_num))]; linarith
  refine ⟨c₀, max 1 (4 * c₀ ^ 2), hc₀, le_max_left _ _, fun n hn => ?_⟩
  have hn_ge1 : 1 ≤ (n : ℝ) := le_trans (le_max_left _ _) hn
  have hn_ge4 : 4 * c₀ ^ 2 ≤ (n : ℝ) / 1 := by simpa using le_trans (le_max_right _ _) hn
  have hn_pos : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  refine logENat_sup_div_le hn_pos (by
    cases hP : packingNumber (fun x y => classicalHellinger (p x) (p y)) (c₀ / Real.sqrt (n : ℝ)) with
    | top => exact le_top
    | coe K =>
      rw [logENat_coe]
      by_cases hK : K = 0
      · subst hK; simp
      · exact EReal.coe_nonneg.mpr (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hK))) ?_
  rintro M ⟨C⟩
  have h := unconstrained_upper_bound_abstract
    (fun x y => classicalHellinger (p x) (p y)) (fun x y => classicalAffinity (p x) (p y))
    (fun x y => classicalHellinger_nonneg _ _) (fun x => classicalHellinger_self _)
    (fun x y => classicalHellinger_symm _ _) (fun x y z => classicalHellinger_triangle _ _ _)
    (fun x y => classicalHellinger_sq _ _)
    hn_pos zero_lt_one hc₀ hκ_lt hn_ge4 C.code fun i j hne => by
      have haff := classical_effect_affinity_le (fun k => p (C.code i k)) (fun k => p (C.code j k))
        (C.test i) (C.test_measurable i) (C.test_nonneg i) (C.test_le_one i)
      have hbin := (binary_affinity_le
        (integral_nonneg fun ω => sub_nonneg.mpr (C.test_le_one i ω))
        (integral_nonneg fun ω => C.test_nonneg i ω)
        (C.err1 i) (C.err2 i j hne.symm) hsum).1
      have hexp_eq : Real.exp (-κ * 1) = Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)) := by
        simp only [κ, kappaFixed, mul_one, neg_neg]
        exact Real.exp_log (by
          have : 0 < Real.sqrt ((1 - eps₁) * eps₂) := Real.sqrt_pos.mpr (by nlinarith)
          linarith [Real.sqrt_nonneg (eps₁ * (1 - eps₂))])
      rw [hexp_eq]
      exact le_trans haff hbin
  simpa [EReal.coe_div] using h

/-- **Theorem 1 (Quantum Unconstrained Upper Bound, Exponential Tolerances)**:
universal `c₀ > 0` and `m₀`, ZERO remainder. -/
theorem theorem1_quantum_unconstrained_upper_exp {d : ℕ} (ρ : X → DensityMatrix d) :
    ∃ (c₀ m₀ : ℝ), 0 < c₀ ∧ 1 ≤ m₀ ∧
      ∀ (n : ℕ) (s : ℝ), 1 ≤ s → m₀ ≤ (n : ℝ) / s →
        logENat (quantumSupCodeSize ρ n (Real.exp (-s)) (Real.exp (-s))) / ((n : ℝ) : EReal) ≤
          logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y))
            (c₀ / Real.sqrt ((n : ℝ) / s))) := by
  set c₀ : ℝ := Real.sqrt (kappaExp / 8)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos kappaExp_pos (by norm_num))
  have hκ : 4 * c₀ ^ 2 < kappaExp := by
    simp only [c₀]; rw [Real.sq_sqrt (div_nonneg kappaExp_pos.le (by norm_num))]
    linarith [kappaExp_pos]
  refine ⟨c₀, max 1 (4 * c₀ ^ 2), hc₀, le_max_left _ _, fun n s hs hm => ?_⟩
  have hs_pos : 0 < s := by linarith
  have hm_ge1 : 1 ≤ (n : ℝ) / s := le_trans (le_max_left _ _) hm
  have hm_ge4 : 4 * c₀ ^ 2 ≤ (n : ℝ) / s := le_trans (le_max_right _ _) hm
  have hn_pos : 0 < n := Nat.cast_pos.mp (by
    have : 0 < (n : ℝ) / s := by linarith
    exact (div_pos_iff_of_pos_right hs_pos).mp this)
  refine logENat_sup_div_le hn_pos (by
    cases hP : packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) (c₀ / Real.sqrt ((n : ℝ) / s)) with
    | top => exact le_top
    | coe K =>
      rw [logENat_coe]
      by_cases hK : K = 0
      · subst hK; simp
      · exact EReal.coe_nonneg.mpr (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hK))) ?_
  rintro M ⟨C⟩
  exact unconstrained_upper_bound_abstract
    (fun x y => quantumHellinger (ρ x) (ρ y)) (fun x y => quantumAffinity (ρ x) (ρ y))
    (fun x y => quantumHellinger_nonneg _ _) (fun x => quantumHellinger_self _)
    (fun x y => quantumHellinger_symm _ _) (fun x y z => quantumHellinger_triangle _ _ _)
    (fun x y => quantumHellinger_sq _ _)
    hn_pos hs_pos hc₀ hκ hm_ge4 C.code fun i j hne => by
      have haff := quantum_effect_affinity_le (fun k => ρ (C.code i k)) (fun k => ρ (C.code j k))
        (C.test i) (C.test_pos i) (C.test_le_one i)
      have hbin := binary_affinity_exp_le hs
        (trace_mul_posSemidef_nonneg (tensorProdMat_posSemidef fun k => (ρ (C.code i k)).posSemidef) (C.test_le_one i)).1
        (trace_mul_posSemidef_nonneg (tensorProdMat_posSemidef fun k => (ρ (C.code j k)).posSemidef) (C.test_pos i)).1
        (C.err1 i) (C.err2 i j hne.symm)
      exact le_trans haff hbin

/-- **Theorem 1 (Quantum Unconstrained Upper Bound, Fixed Tolerances)**:
`c₀ > 0` and `n₀` depending only on `eps₁, eps₂`, ZERO remainder. -/
theorem theorem1_quantum_unconstrained_upper_fixed {d : ℕ} (ρ : X → DensityMatrix d)
    {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) (hsum : eps₁ + eps₂ < 1) :
    ∃ (c₀ n₀ : ℝ), 0 < c₀ ∧ 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ (n : ℝ) →
        logENat (quantumSupCodeSize ρ n eps₁ eps₂) / ((n : ℝ) : EReal) ≤
          logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y))
            (c₀ / Real.sqrt (n : ℝ))) := by
  set κ := kappaFixed eps₁ eps₂
  have hκ_pos : 0 < κ := kappaFixed_pos h1 h2 hsum
  set c₀ : ℝ := Real.sqrt (κ / 8)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos hκ_pos (by norm_num))
  have hκ_lt : 4 * c₀ ^ 2 < κ := by
    simp only [c₀]; rw [Real.sq_sqrt (div_nonneg hκ_pos.le (by norm_num))]; linarith
  refine ⟨c₀, max 1 (4 * c₀ ^ 2), hc₀, le_max_left _ _, fun n hn => ?_⟩
  have hn_ge1 : 1 ≤ (n : ℝ) := le_trans (le_max_left _ _) hn
  have hn_ge4 : 4 * c₀ ^ 2 ≤ (n : ℝ) / 1 := by simpa using le_trans (le_max_right _ _) hn
  have hn_pos : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  refine logENat_sup_div_le hn_pos (by
    cases hP : packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) (c₀ / Real.sqrt (n : ℝ)) with
    | top => exact le_top
    | coe K =>
      rw [logENat_coe]
      by_cases hK : K = 0
      · subst hK; simp
      · exact EReal.coe_nonneg.mpr (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hK))) ?_
  rintro M ⟨C⟩
  have h := unconstrained_upper_bound_abstract
    (fun x y => quantumHellinger (ρ x) (ρ y)) (fun x y => quantumAffinity (ρ x) (ρ y))
    (fun x y => quantumHellinger_nonneg _ _) (fun x => quantumHellinger_self _)
    (fun x y => quantumHellinger_symm _ _) (fun x y z => quantumHellinger_triangle _ _ _)
    (fun x y => quantumHellinger_sq _ _)
    hn_pos zero_lt_one hc₀ hκ_lt hn_ge4 C.code fun i j hne => by
      have haff := quantum_effect_affinity_le (fun k => ρ (C.code i k)) (fun k => ρ (C.code j k))
        (C.test i) (C.test_pos i) (C.test_le_one i)
      have hbin := (binary_affinity_le
        (trace_mul_posSemidef_nonneg (tensorProdMat_posSemidef fun k => (ρ (C.code i k)).posSemidef) (C.test_le_one i)).1
        (trace_mul_posSemidef_nonneg (tensorProdMat_posSemidef fun k => (ρ (C.code j k)).posSemidef) (C.test_pos i)).1
        (C.err1 i) (C.err2 i j hne.symm) hsum).1
      have hexp_eq : Real.exp (-κ * 1) = Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)) := by
        simp only [κ, kappaFixed, mul_one, neg_neg]
        exact Real.exp_log (by
          have : 0 < Real.sqrt ((1 - eps₁) * eps₂) := Real.sqrt_pos.mpr (by nlinarith)
          linarith [Real.sqrt_nonneg (eps₁ * (1 - eps₂))])
      rw [hexp_eq]
      exact le_trans haff hbin
  simpa [EReal.coe_div] using h

/-- **Theorem 1 (Classical Cost-Constrained Upper Bound, Exponential Tolerances)** (`eq:up`). -/
theorem theorem1_classical_cost_upper_exp (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] (c : X → ℝ) (hc_nn : ∀ x, 0 ≤ c x)
    {x₀ : X} (hx₀ : c x₀ = 0) {C D Γ : ℝ}
    (hG : HasPolyPackingGrowth (fun x y => classicalHellinger (p x) (p y)) c C D) (hΓ : 0 < Γ) :
    ∃ (c₀ m₀ K : ℝ), 0 < c₀ ∧ Real.exp 3 ≤ m₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ) (s : ℝ), 1 ≤ s → m₀ ≤ (n : ℝ) / s →
        logENat (classicalCostSupCodeSize p c Γ n (Real.exp (-s)) (Real.exp (-s))) / ((n : ℝ) : EReal) ≤
          ((costEnvelope (fun x y => classicalHellinger (p x) (p y)) c
              (c₀ / Real.sqrt ((n : ℝ) / s)) Γ +
            K * Real.log (Real.log ((n : ℝ) / s)) : ℝ) : EReal) := by
  set c₀ : ℝ := Real.sqrt (kappaExp / 8)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos kappaExp_pos (by norm_num))
  have hκ : 4 * c₀ ^ 2 < kappaExp := by
    simp only [c₀]; rw [Real.sq_sqrt (div_nonneg kappaExp_pos.le (by norm_num))]
    linarith [kappaExp_pos]
  set K : ℝ := Real.log (Real.exp 1 * (2 + Γ)) + 1 +
    (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ
  have hK_nn : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (Real.exp 1 * (2 + Γ)) := Real.log_nonneg (by
      have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith)
    have h2 : 0 ≤ Real.log C := Real.log_nonneg hG.1
    have h3 : 0 ≤ Real.log (1 + Γ) := Real.log_nonneg (by linarith)
    have h4 : 0 ≤ D := by linarith [hG.2.1]
    have h5 : 0 ≤ (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ := by positivity
    linarith
  set m₀ : ℝ := max (max (4 * c₀ ^ 2) (c₀ ^ 2 + 1)) (Real.exp 3)
  refine ⟨c₀, m₀, K, hc₀, le_max_right _ _, hK_nn, fun n s hs hm => ?_⟩
  have hs_pos : 0 < s := by linarith
  have hm_ge_e3 : Real.exp 3 ≤ (n : ℝ) / s := le_trans (le_max_right _ _) hm
  have hm_pos : 0 < (n : ℝ) / s := lt_of_lt_of_le (Real.exp_pos 3) hm_ge_e3
  have hn_pos : 0 < n := Nat.cast_pos.mp ((div_pos_iff_of_pos_right hs_pos).mp hm_pos)
  have hL_ge3 : 3 ≤ Real.log ((n : ℝ) / s) := by
    have := Real.log_le_log (Real.exp_pos 3) hm_ge_e3; rwa [Real.log_exp] at this
  have hr_pos : 0 < c₀ / Real.sqrt ((n : ℝ) / s) := div_pos hc₀ (Real.sqrt_pos.mpr hm_pos)
  have hr_lt1 : c₀ / Real.sqrt ((n : ℝ) / s) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hm_pos)]
    have h2 : c₀ ^ 2 + 1 ≤ (n : ℝ) / s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have := Real.sqrt_lt_sqrt (sq_nonneg c₀) (by linarith : c₀ ^ 2 < (n : ℝ) / s)
    rwa [Real.sqrt_sq hc₀.le] at this
  have hF_nn : 0 ≤ costEnvelope (fun x y => classicalHellinger (p x) (p y)) c (c₀ / Real.sqrt ((n : ℝ) / s)) Γ :=
    costEnvelope_nonneg hG hx₀ hr_pos hr_lt1 hΓ.le
  have hlogL_nn : 0 ≤ Real.log (Real.log ((n : ℝ) / s)) := Real.log_nonneg (by linarith)
  refine logENat_sup_div_le hn_pos (EReal.coe_nonneg.mpr (by nlinarith)) ?_
  rintro M ⟨codeC⟩
  refine EReal.coe_le_coe_iff.mpr ?_
  exact cost_upper_bound_abstract
    (fun x y => classicalHellinger (p x) (p y)) (fun x y => classicalAffinity (p x) (p y)) c
    (fun x y => classicalHellinger_nonneg _ _) (fun x => classicalHellinger_self _)
    (fun x y => classicalHellinger_symm _ _) (fun x y z => classicalHellinger_triangle _ _ _)
    (fun x y => classicalHellinger_sq _ _)
    hc_nn hx₀ hG hΓ hn_pos hs_pos hc₀ hκ hm codeC.code codeC.cost_le fun i j hne => by
      have haff := classical_effect_affinity_le (fun k => p (codeC.code i k)) (fun k => p (codeC.code j k))
        (codeC.test i) (codeC.test_measurable i) (codeC.test_nonneg i) (codeC.test_le_one i)
      have hbin := binary_affinity_exp_le hs
        (integral_nonneg fun ω => sub_nonneg.mpr (codeC.test_le_one i ω))
        (integral_nonneg fun ω => codeC.test_nonneg i ω)
        (codeC.err1 i) (codeC.err2 i j hne.symm)
      exact le_trans haff hbin

/-- **Theorem 1 (Classical Cost-Constrained Upper Bound, Fixed Tolerances)** (`eq:up`). -/
theorem theorem1_classical_cost_upper_fixed (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] (c : X → ℝ) (hc_nn : ∀ x, 0 ≤ c x)
    {x₀ : X} (hx₀ : c x₀ = 0) {C D Γ : ℝ}
    (hG : HasPolyPackingGrowth (fun x y => classicalHellinger (p x) (p y)) c C D) (hΓ : 0 < Γ)
    {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) (hsum : eps₁ + eps₂ < 1) :
    ∃ (c₀ n₀ K : ℝ), 0 < c₀ ∧ Real.exp 3 ≤ n₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ), n₀ ≤ (n : ℝ) →
        logENat (classicalCostSupCodeSize p c Γ n eps₁ eps₂) / ((n : ℝ) : EReal) ≤
          ((costEnvelope (fun x y => classicalHellinger (p x) (p y)) c
              (c₀ / Real.sqrt (n : ℝ)) Γ +
            K * Real.log (Real.log (n : ℝ)) : ℝ) : EReal) := by
  set κ := kappaFixed eps₁ eps₂
  have hκ_pos : 0 < κ := kappaFixed_pos h1 h2 hsum
  set c₀ : ℝ := Real.sqrt (κ / 8)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos hκ_pos (by norm_num))
  have hκ_lt : 4 * c₀ ^ 2 < κ := by
    simp only [c₀]; rw [Real.sq_sqrt (div_nonneg hκ_pos.le (by norm_num))]; linarith
  set K : ℝ := Real.log (Real.exp 1 * (2 + Γ)) + 1 +
    (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ
  have hK_nn : 0 ≤ K := by
    have h1' : 0 ≤ Real.log (Real.exp 1 * (2 + Γ)) := Real.log_nonneg (by
      have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith)
    have h2' : 0 ≤ Real.log C := Real.log_nonneg hG.1
    have h3' : 0 ≤ Real.log (1 + Γ) := Real.log_nonneg (by linarith)
    have h4' : 0 ≤ D := by linarith [hG.2.1]
    have h5' : 0 ≤ (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ := by positivity
    linarith
  set n₀ : ℝ := max (max (4 * c₀ ^ 2) (c₀ ^ 2 + 1)) (Real.exp 3)
  refine ⟨c₀, n₀, K, hc₀, le_max_right _ _, hK_nn, fun n hn => ?_⟩
  have hn_ge_e3 : Real.exp 3 ≤ (n : ℝ) := le_trans (le_max_right _ _) hn
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 3) hn_ge_e3
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_r
  have hL_ge3 : 3 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 3) hn_ge_e3; rwa [Real.log_exp] at this
  have hr_pos : 0 < c₀ / Real.sqrt (n : ℝ) := div_pos hc₀ (Real.sqrt_pos.mpr hn_pos_r)
  have hr_lt1 : c₀ / Real.sqrt (n : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hn_pos_r)]
    have h2' : c₀ ^ 2 + 1 ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have := Real.sqrt_lt_sqrt (sq_nonneg c₀) (by linarith : c₀ ^ 2 < (n : ℝ))
    rwa [Real.sqrt_sq hc₀.le] at this
  have hF_nn : 0 ≤ costEnvelope (fun x y => classicalHellinger (p x) (p y)) c (c₀ / Real.sqrt (n : ℝ)) Γ :=
    costEnvelope_nonneg hG hx₀ hr_pos hr_lt1 hΓ.le
  have hlogL_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
  refine logENat_sup_div_le hn_pos (EReal.coe_nonneg.mpr (by nlinarith)) ?_
  rintro M ⟨codeC⟩
  refine EReal.coe_le_coe_iff.mpr ?_
  have h := cost_upper_bound_abstract
    (fun x y => classicalHellinger (p x) (p y)) (fun x y => classicalAffinity (p x) (p y)) c
    (fun x y => classicalHellinger_nonneg _ _) (fun x => classicalHellinger_self _)
    (fun x y => classicalHellinger_symm _ _) (fun x y z => classicalHellinger_triangle _ _ _)
    (fun x y => classicalHellinger_sq _ _)
    hc_nn hx₀ hG hΓ hn_pos zero_lt_one hc₀ hκ_lt (by simpa only [div_one] using hn : n₀ ≤ (n : ℝ) / 1) codeC.code codeC.cost_le fun i j hne => by
      have haff := classical_effect_affinity_le (fun k => p (codeC.code i k)) (fun k => p (codeC.code j k))
        (codeC.test i) (codeC.test_measurable i) (codeC.test_nonneg i) (codeC.test_le_one i)
      have hbin := (binary_affinity_le
        (integral_nonneg fun ω => sub_nonneg.mpr (codeC.test_le_one i ω))
        (integral_nonneg fun ω => codeC.test_nonneg i ω)
        (codeC.err1 i) (codeC.err2 i j hne.symm) hsum).1
      have hexp_eq : Real.exp (-κ * 1) = Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)) := by
        simp only [κ, kappaFixed, mul_one, neg_neg]
        exact Real.exp_log (by
          have : 0 < Real.sqrt ((1 - eps₁) * eps₂) := Real.sqrt_pos.mpr (by nlinarith)
          linarith [Real.sqrt_nonneg (eps₁ * (1 - eps₂))])
      rw [hexp_eq]
      exact le_trans haff hbin
  simpa [EReal.coe_div] using h

/-- **Theorem 1 (Quantum Cost-Constrained Upper Bound, Exponential Tolerances)** (`eq:up`). -/
theorem theorem1_quantum_cost_upper_exp {d : ℕ} (ρ : X → DensityMatrix d)
    (c : X → ℝ) (hc_nn : ∀ x, 0 ≤ c x)
    {x₀ : X} (hx₀ : c x₀ = 0) {C D Γ : ℝ}
    (hG : HasPolyPackingGrowth (fun x y => quantumHellinger (ρ x) (ρ y)) c C D) (hΓ : 0 < Γ) :
    ∃ (c₀ m₀ K : ℝ), 0 < c₀ ∧ Real.exp 3 ≤ m₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ) (s : ℝ), 1 ≤ s → m₀ ≤ (n : ℝ) / s →
        logENat (quantumCostSupCodeSize ρ c Γ n (Real.exp (-s)) (Real.exp (-s))) / ((n : ℝ) : EReal) ≤
          ((costEnvelope (fun x y => quantumHellinger (ρ x) (ρ y)) c
              (c₀ / Real.sqrt ((n : ℝ) / s)) Γ +
            K * Real.log (Real.log ((n : ℝ) / s)) : ℝ) : EReal) := by
  set c₀ : ℝ := Real.sqrt (kappaExp / 8)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos kappaExp_pos (by norm_num))
  have hκ : 4 * c₀ ^ 2 < kappaExp := by
    simp only [c₀]; rw [Real.sq_sqrt (div_nonneg kappaExp_pos.le (by norm_num))]
    linarith [kappaExp_pos]
  set K : ℝ := Real.log (Real.exp 1 * (2 + Γ)) + 1 +
    (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ
  have hK_nn : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (Real.exp 1 * (2 + Γ)) := Real.log_nonneg (by
      have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith)
    have h2 : 0 ≤ Real.log C := Real.log_nonneg hG.1
    have h3 : 0 ≤ Real.log (1 + Γ) := Real.log_nonneg (by linarith)
    have h4 : 0 ≤ D := by linarith [hG.2.1]
    have h5 : 0 ≤ (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ := by positivity
    linarith
  set m₀ : ℝ := max (max (4 * c₀ ^ 2) (c₀ ^ 2 + 1)) (Real.exp 3)
  refine ⟨c₀, m₀, K, hc₀, le_max_right _ _, hK_nn, fun n s hs hm => ?_⟩
  have hs_pos : 0 < s := by linarith
  have hm_ge_e3 : Real.exp 3 ≤ (n : ℝ) / s := le_trans (le_max_right _ _) hm
  have hm_pos : 0 < (n : ℝ) / s := lt_of_lt_of_le (Real.exp_pos 3) hm_ge_e3
  have hn_pos : 0 < n := Nat.cast_pos.mp ((div_pos_iff_of_pos_right hs_pos).mp hm_pos)
  have hL_ge3 : 3 ≤ Real.log ((n : ℝ) / s) := by
    have := Real.log_le_log (Real.exp_pos 3) hm_ge_e3; rwa [Real.log_exp] at this
  have hr_pos : 0 < c₀ / Real.sqrt ((n : ℝ) / s) := div_pos hc₀ (Real.sqrt_pos.mpr hm_pos)
  have hr_lt1 : c₀ / Real.sqrt ((n : ℝ) / s) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hm_pos)]
    have h2 : c₀ ^ 2 + 1 ≤ (n : ℝ) / s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have := Real.sqrt_lt_sqrt (sq_nonneg c₀) (by linarith : c₀ ^ 2 < (n : ℝ) / s)
    rwa [Real.sqrt_sq hc₀.le] at this
  have hF_nn : 0 ≤ costEnvelope (fun x y => quantumHellinger (ρ x) (ρ y)) c (c₀ / Real.sqrt ((n : ℝ) / s)) Γ :=
    costEnvelope_nonneg hG hx₀ hr_pos hr_lt1 hΓ.le
  have hlogL_nn : 0 ≤ Real.log (Real.log ((n : ℝ) / s)) := Real.log_nonneg (by linarith)
  refine logENat_sup_div_le hn_pos (EReal.coe_nonneg.mpr (by nlinarith)) ?_
  rintro M ⟨codeC⟩
  refine EReal.coe_le_coe_iff.mpr ?_
  exact cost_upper_bound_abstract
    (fun x y => quantumHellinger (ρ x) (ρ y)) (fun x y => quantumAffinity (ρ x) (ρ y)) c
    (fun x y => quantumHellinger_nonneg _ _) (fun x => quantumHellinger_self _)
    (fun x y => quantumHellinger_symm _ _) (fun x y z => quantumHellinger_triangle _ _ _)
    (fun x y => quantumHellinger_sq _ _)
    hc_nn hx₀ hG hΓ hn_pos hs_pos hc₀ hκ hm codeC.code codeC.cost_le fun i j hne => by
      have haff := quantum_effect_affinity_le (fun k => ρ (codeC.code i k)) (fun k => ρ (codeC.code j k))
        (codeC.test i) (codeC.test_pos i) (codeC.test_le_one i)
      have hbin := binary_affinity_exp_le hs
        (trace_mul_posSemidef_nonneg (tensorProdMat_posSemidef fun k => (ρ (codeC.code i k)).posSemidef) (codeC.test_le_one i)).1
        (trace_mul_posSemidef_nonneg (tensorProdMat_posSemidef fun k => (ρ (codeC.code j k)).posSemidef) (codeC.test_pos i)).1
        (codeC.err1 i) (codeC.err2 i j hne.symm)
      exact le_trans haff hbin

/-- **Theorem 1 (Quantum Cost-Constrained Upper Bound, Fixed Tolerances)** (`eq:up`). -/
theorem theorem1_quantum_cost_upper_fixed {d : ℕ} (ρ : X → DensityMatrix d)
    (c : X → ℝ) (hc_nn : ∀ x, 0 ≤ c x)
    {x₀ : X} (hx₀ : c x₀ = 0) {C D Γ : ℝ}
    (hG : HasPolyPackingGrowth (fun x y => quantumHellinger (ρ x) (ρ y)) c C D) (hΓ : 0 < Γ)
    {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) (hsum : eps₁ + eps₂ < 1) :
    ∃ (c₀ n₀ K : ℝ), 0 < c₀ ∧ Real.exp 3 ≤ n₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ), n₀ ≤ (n : ℝ) →
        logENat (quantumCostSupCodeSize ρ c Γ n eps₁ eps₂) / ((n : ℝ) : EReal) ≤
          ((costEnvelope (fun x y => quantumHellinger (ρ x) (ρ y)) c
              (c₀ / Real.sqrt (n : ℝ)) Γ +
            K * Real.log (Real.log (n : ℝ)) : ℝ) : EReal) := by
  set κ := kappaFixed eps₁ eps₂
  have hκ_pos : 0 < κ := kappaFixed_pos h1 h2 hsum
  set c₀ : ℝ := Real.sqrt (κ / 8)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos hκ_pos (by norm_num))
  have hκ_lt : 4 * c₀ ^ 2 < κ := by
    simp only [c₀]; rw [Real.sq_sqrt (div_nonneg hκ_pos.le (by norm_num))]; linarith
  set K : ℝ := Real.log (Real.exp 1 * (2 + Γ)) + 1 +
    (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ
  have hK_nn : 0 ≤ K := by
    have h1' : 0 ≤ Real.log (Real.exp 1 * (2 + Γ)) := Real.log_nonneg (by
      have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith)
    have h2' : 0 ≤ Real.log C := Real.log_nonneg hG.1
    have h3' : 0 ≤ Real.log (1 + Γ) := Real.log_nonneg (by linarith)
    have h4' : 0 ≤ D := by linarith [hG.2.1]
    have h5' : 0 ≤ (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ := by positivity
    linarith
  set n₀ : ℝ := max (max (4 * c₀ ^ 2) (c₀ ^ 2 + 1)) (Real.exp 3)
  refine ⟨c₀, n₀, K, hc₀, le_max_right _ _, hK_nn, fun n hn => ?_⟩
  have hn_ge_e3 : Real.exp 3 ≤ (n : ℝ) := le_trans (le_max_right _ _) hn
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 3) hn_ge_e3
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_r
  have hL_ge3 : 3 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 3) hn_ge_e3; rwa [Real.log_exp] at this
  have hr_pos : 0 < c₀ / Real.sqrt (n : ℝ) := div_pos hc₀ (Real.sqrt_pos.mpr hn_pos_r)
  have hr_lt1 : c₀ / Real.sqrt (n : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hn_pos_r)]
    have h2' : c₀ ^ 2 + 1 ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have := Real.sqrt_lt_sqrt (sq_nonneg c₀) (by linarith : c₀ ^ 2 < (n : ℝ))
    rwa [Real.sqrt_sq hc₀.le] at this
  have hF_nn : 0 ≤ costEnvelope (fun x y => quantumHellinger (ρ x) (ρ y)) c (c₀ / Real.sqrt (n : ℝ)) Γ :=
    costEnvelope_nonneg hG hx₀ hr_pos hr_lt1 hΓ.le
  have hlogL_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
  refine logENat_sup_div_le hn_pos (EReal.coe_nonneg.mpr (by nlinarith)) ?_
  rintro M ⟨codeC⟩
  refine EReal.coe_le_coe_iff.mpr ?_
  have h := cost_upper_bound_abstract
    (fun x y => quantumHellinger (ρ x) (ρ y)) (fun x y => quantumAffinity (ρ x) (ρ y)) c
    (fun x y => quantumHellinger_nonneg _ _) (fun x => quantumHellinger_self _)
    (fun x y => quantumHellinger_symm _ _) (fun x y z => quantumHellinger_triangle _ _ _)
    (fun x y => quantumHellinger_sq _ _)
    hc_nn hx₀ hG hΓ hn_pos zero_lt_one hc₀ hκ_lt (by simpa only [div_one] using hn : n₀ ≤ (n : ℝ) / 1) codeC.code codeC.cost_le fun i j hne => by
      have haff := quantum_effect_affinity_le (fun k => ρ (codeC.code i k)) (fun k => ρ (codeC.code j k))
        (codeC.test i) (codeC.test_pos i) (codeC.test_le_one i)
      have hbin := (binary_affinity_le
        (trace_mul_posSemidef_nonneg (tensorProdMat_posSemidef fun k => (ρ (codeC.code i k)).posSemidef) (codeC.test_le_one i)).1
        (trace_mul_posSemidef_nonneg (tensorProdMat_posSemidef fun k => (ρ (codeC.code j k)).posSemidef) (codeC.test_pos i)).1
        (codeC.err1 i) (codeC.err2 i j hne.symm) hsum).1
      have hexp_eq : Real.exp (-κ * 1) = Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)) := by
        simp only [κ, kappaFixed, mul_one, neg_neg]
        exact Real.exp_log (by
          have : 0 < Real.sqrt ((1 - eps₁) * eps₂) := Real.sqrt_pos.mpr (by nlinarith)
          linarith [Real.sqrt_nonneg (eps₁ * (1 - eps₂))])
      rw [hexp_eq]
      exact le_trans haff hbin
  simpa [EReal.coe_div] using h

end Theorem1Converse

section Theorem1Achievability

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 1 (Classical Unconstrained Lower Bound, Exponential Tolerances)**:
for any fixed `B > 0`, uniformly for `s ≥ 1` and sufficiently large `m = n / s`,
there exists a `ClassicalSetIdCode` (ordinary measurable sets!) witnessing
`n⁻¹ log N ≥ min (log P(L^10 / √m)) (B L) - K_B * log L`. -/
theorem theorem1_classical_unconstrained_lower_exp [Nonempty X] (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] {B : ℝ} (hB : 0 < B) :
    ∃ (m₀ K : ℝ), Real.exp 10 ≤ m₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ) (s : ℝ), 1 ≤ s → m₀ ≤ (n : ℝ) / s →
        let m := (n : ℝ) / s
        let L := Real.log m
        min (logENat (packingNumber (fun x y => classicalHellinger (p x) (p y))
              (L ^ 10 / Real.sqrt m))) ((B * L : ℝ) : EReal) -
            ((K * Real.log L : ℝ) : EReal) ≤
          logENat (classicalSupCodeSize p n (Real.exp (-s)) (Real.exp (-s))) / ((n : ℝ) : EReal) := by
  set B' : ℝ := max 1 B
  have hB' : 1 ≤ B' := le_max_left _ _
  set K : ℝ := 4 * (B' + 6) + 1
  set m₀ : ℝ := max (Real.exp (classicalLogThreshold B' 0)) ((2 : ℝ) ^ (1 / B))
  refine ⟨m₀, K, le_trans (Real.exp_le_exp.mpr (by
    have h1 : 100 ≤ classicalLogThreshold B' 0 :=
      le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith)) (le_max_left _ _), by positivity, fun n s hs hm => ?_⟩
  set m := (n : ℝ) / s
  set L := Real.log m
  have hm_cl : Real.exp (classicalLogThreshold B' 0) ≤ m := le_trans (le_max_left _ _) hm
  have hm_ge2B : (2 : ℝ) ^ (1 / B) ≤ m := le_trans (le_max_right _ _) hm
  have hm_gt1 : 1 < m := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (100 : ℝ)] : (1 : ℝ) < Real.exp 100)
    (le_trans (Real.exp_le_exp.mpr (by
      have : 100 ≤ classicalLogThreshold B' 0 :=
        le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith)) hm_cl)
  have hmB_ge2 : 2 ≤ m ^ B := by
    have h1 := Real.rpow_le_rpow (by positivity) hm_ge2B hB.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hB.ne', Real.rpow_one] at h1
    exact h1
  obtain ⟨S₀, hS₀_ne, hS₀_pack, hS₀_card, hS₀_log⟩ :=
    unconstrained_packing_truncation (fun x y => classicalHellinger (p x) (p y)) hB hm_gt1 hmB_ge2
  have hS₀_card' : (S₀.card : ℝ) ≤ m ^ B' :=
    le_trans hS₀_card (Real.rpow_le_rpow_of_exponent_le hm_gt1.le (le_max_right _ _))
  obtain ⟨M, C, hM_pos, _, hlog_ret⟩ :=
    classical_multiscale_code p hs hB' le_rfl hm_cl (fun _ => S₀) (fun _ => hS₀_ne)
      (fun _ => hS₀_card') (fun _ => hS₀_pack)
  have hn_pos : 0 < n := Nat.cast_pos.mp (by
    have hs_pos : 0 < s := by linarith
    exact (div_pos_iff_of_pos_right hs_pos).mp (by linarith : 0 < (n : ℝ) / s))
  have hC_code : Nonempty (ClassicalIdCode p n M (Real.exp (-s)) (Real.exp (-s))) := by
    have C' := C.toClassicalIdCode
    simpa [sub_zero] using Nonempty.intro C'
  have hN_ge := le_logENat_sup_div (P := fun K => Nonempty (ClassicalIdCode p n K (Real.exp (-s)) (Real.exp (-s))))
    hn_pos hM_pos hC_code
  have hL_ge100 : 100 ≤ L := by
    have h1 : 100 ≤ classicalLogThreshold B' 0 :=
      le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : classicalLogThreshold B' 0 ≤ L := by
      have := Real.log_le_log (Real.exp_pos _) hm_cl; rwa [Real.log_exp] at this
    linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hL_ge100)
    rwa [Real.log_exp] at this
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2e; rwa [Real.log_exp] at this
  have hsum_S : (1 / (n : ℝ)) * (∑ _i : Fin n, Real.log (S₀.card : ℝ)) = Real.log (S₀.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
    field_simp [hn_ne]
  rw [hsum_S] at hlog_ret
  have hret_div : Real.log (S₀.card : ℝ) - 4 * (B' + 6) * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by
    linarith [show (1 / (n : ℝ)) * Real.log (M : ℝ) = Real.log (M : ℝ) / (n : ℝ) by ring]
  -- Combine `hS₀_log`, `hret_div`, and `hN_ge` in `EReal`.
  have hmin_coe : ∃ r : ℝ,
      min (logENat (packingNumber (fun x y => classicalHellinger (p x) (p y))
            (L ^ 10 / Real.sqrt m))) ((B * L : ℝ) : EReal) = (r : EReal) := by
    cases hP : packingNumber (fun x y => classicalHellinger (p x) (p y)) (L ^ 10 / Real.sqrt m) with
    | top =>
      rw [logENat_top, min_eq_right le_top]
      exact ⟨B * L, rfl⟩
    | coe P0 =>
      rw [logENat_coe]
      exact ⟨min (Real.log (P0 : ℝ)) (B * L), by
        rcases le_total (Real.log (P0 : ℝ)) (B * L) with h | h
        · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
        · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]⟩
  rcases hmin_coe with ⟨r, hr⟩
  dsimp only
  rw [hr] at hS₀_log ⊢
  have h1 : r - Real.log 2 ≤ Real.log (S₀.card : ℝ) := by
    rw [← EReal.coe_sub] at hS₀_log
    exact EReal.coe_le_coe_iff.mp hS₀_log
  have h2 : r - K * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by
    simp only [K]; nlinarith
  have h3 : ((r : EReal) - ((K * Real.log L : ℝ) : EReal)) ≤ ((Real.log (M : ℝ) / (n : ℝ) : ℝ) : EReal) := by
    rw [← EReal.coe_sub]; exact EReal.coe_le_coe_iff.mpr h2
  exact le_trans h3 hN_ge

/-- **Theorem 1 (Classical Unconstrained Lower Bound, Fixed Tolerances)**:
for any fixed `B > 0` and fixed `eps₁, eps₂ > 0`, for sufficiently large `n`,
`n⁻¹ log N(n, eps₁, eps₂) ≥ min (log P(L^10 / √n)) (B L) - K_B * log L`. -/
theorem theorem1_classical_unconstrained_lower_fixed [Nonempty X] (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] {B eps₁ eps₂ : ℝ} (hB : 0 < B) (h1 : 0 < eps₁) (h2 : 0 < eps₂) :
    ∃ (n₀ K : ℝ), Real.exp 10 ≤ n₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ), n₀ ≤ (n : ℝ) →
        let L := Real.log (n : ℝ)
        min (logENat (packingNumber (fun x y => classicalHellinger (p x) (p y))
              (L ^ 10 / Real.sqrt (n : ℝ)))) ((B * L : ℝ) : EReal) -
            ((K * Real.log L : ℝ) : EReal) ≤
          logENat (classicalSupCodeSize p n eps₁ eps₂) / ((n : ℝ) : EReal) := by
  set B' : ℝ := max 1 B
  have hB' : 1 ≤ B' := le_max_left _ _
  set η : ℝ := max 0 (-Real.log (min eps₁ eps₂))
  have hη : 0 ≤ η := le_max_left _ _
  set K : ℝ := 4 * (B' + 6) + 1
  set n₀ : ℝ := max (Real.exp (classicalLogThreshold B' η)) ((2 : ℝ) ^ (1 / B))
  refine ⟨n₀, K, le_trans (Real.exp_le_exp.mpr (by
    have h1' : 100 ≤ classicalLogThreshold B' η :=
      le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith)) (le_max_left _ _), by positivity, fun n hn => ?_⟩
  set L := Real.log (n : ℝ)
  have hm_cl : Real.exp (classicalLogThreshold B' η) ≤ (n : ℝ) / 1 := by
    simpa using le_trans (le_max_left _ _) hn
  have hm_ge2B : (2 : ℝ) ^ (1 / B) ≤ (n : ℝ) := le_trans (le_max_right _ _) hn
  have hn_gt1 : 1 < (n : ℝ) := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (100 : ℝ)] : (1 : ℝ) < Real.exp 100)
    (le_trans (Real.exp_le_exp.mpr (by
      have : 100 ≤ classicalLogThreshold B' η :=
        le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith)) (by simpa using hm_cl))
  have hnB_ge2 : 2 ≤ (n : ℝ) ^ B := by
    have h1' := Real.rpow_le_rpow (by positivity) hm_ge2B hB.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hB.ne', Real.rpow_one] at h1'
    exact h1'
  obtain ⟨S₀, hS₀_ne, hS₀_pack, hS₀_card, hS₀_log⟩ :=
    unconstrained_packing_truncation (fun x y => classicalHellinger (p x) (p y)) hB hn_gt1 hnB_ge2
  have hS₀_card' : (S₀.card : ℝ) ≤ ((n : ℝ) / 1) ^ B' := by
    simpa using le_trans hS₀_card (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (le_max_right _ _))
  obtain ⟨M, C, hM_pos, _, hlog_ret⟩ :=
    classical_multiscale_code p (le_rfl : (1 : ℝ) ≤ 1) hB' hη hm_cl (fun _ => S₀) (fun _ => hS₀_ne)
      (fun _ => hS₀_card') (fun _ => by simpa using hS₀_pack)
  have herr_le : Real.exp (-1 - η) ≤ min eps₁ eps₂ := by
    have hmin_pos : 0 < min eps₁ eps₂ := lt_min h1 h2
    calc
      Real.exp (-1 - η) ≤ Real.exp (Real.log (min eps₁ eps₂)) :=
        Real.exp_le_exp.mpr (by linarith [le_max_right 0 (-Real.log (min eps₁ eps₂))])
      _ = min eps₁ eps₂ := Real.exp_log hmin_pos
  have hC_code : Nonempty (ClassicalIdCode p n M eps₁ eps₂) := by
    let C' := C.toClassicalIdCode
    exact ⟨{
      code := C'.code, test := C'.test, test_measurable := C'.test_measurable,
      test_nonneg := C'.test_nonneg, test_le_one := C'.test_le_one,
      err1 := fun i => le_trans (C'.err1 i) (le_trans herr_le (min_le_left _ _)),
      err2 := fun i j hne => le_trans (C'.err2 i j hne) (le_trans herr_le (min_le_right _ _)) }⟩
  have hn_pos : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have hN_ge := le_logENat_sup_div (P := fun K => Nonempty (ClassicalIdCode p n K eps₁ eps₂))
    hn_pos hM_pos hC_code
  have hL_ge100 : 100 ≤ L := by
    have h1' : 100 ≤ classicalLogThreshold B' η :=
      le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2' : classicalLogThreshold B' η ≤ L := by
      have := Real.log_le_log (Real.exp_pos _) (by simpa using hm_cl : Real.exp (classicalLogThreshold B' η) ≤ (n : ℝ))
      rwa [Real.log_exp] at this
    linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hL_ge100); rwa [Real.log_exp] at this
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2e; rwa [Real.log_exp] at this
  have hsum_S : (1 / (n : ℝ)) * (∑ _i : Fin n, Real.log (S₀.card : ℝ)) = Real.log (S₀.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_pos.mpr hn_pos).ne']
  rw [div_one] at hlog_ret
  rw [hsum_S] at hlog_ret
  have hret_div : Real.log (S₀.card : ℝ) - 4 * (B' + 6) * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by
    linarith [show (1 / (n : ℝ)) * Real.log (M : ℝ) = Real.log (M : ℝ) / (n : ℝ) by ring]
  have hmin_coe : ∃ r : ℝ,
      min (logENat (packingNumber (fun x y => classicalHellinger (p x) (p y))
            (L ^ 10 / Real.sqrt (n : ℝ)))) ((B * L : ℝ) : EReal) = (r : EReal) := by
    cases hP : packingNumber (fun x y => classicalHellinger (p x) (p y)) (L ^ 10 / Real.sqrt (n : ℝ)) with
    | top => rw [logENat_top, min_eq_right le_top]; exact ⟨B * L, rfl⟩
    | coe P0 => rw [logENat_coe]; exact ⟨min (Real.log (P0 : ℝ)) (B * L), by
        rcases le_total (Real.log (P0 : ℝ)) (B * L) with h | h
        · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
        · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]⟩
  rcases hmin_coe with ⟨r, hr⟩
  dsimp only
  rw [hr] at hS₀_log ⊢
  have h1' : r - Real.log 2 ≤ Real.log (S₀.card : ℝ) := by
    rw [← EReal.coe_sub] at hS₀_log; exact EReal.coe_le_coe_iff.mp hS₀_log
  have h2' : r - K * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by simp only [K]; nlinarith
  have h3' : ((r : EReal) - ((K * Real.log L : ℝ) : EReal)) ≤ ((Real.log (M : ℝ) / (n : ℝ) : ℝ) : EReal) := by
    rw [← EReal.coe_sub]; exact EReal.coe_le_coe_iff.mpr h2'
  exact le_trans h3' hN_ge

/-- **Theorem 1 (Quantum Unconstrained Lower Bound, Exponential Tolerances)**. -/
theorem theorem1_quantum_unconstrained_lower_exp [Nonempty X] {d : ℕ} (hd : 0 < d)
    (ρ : X → DensityMatrix d) {B : ℝ} (hB : 0 < B) :
    ∃ (m₀ K : ℝ), Real.exp 10 ≤ m₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ) (s : ℝ), 1 ≤ s → m₀ ≤ (n : ℝ) / s →
        let m := (n : ℝ) / s
        let L := Real.log m
        min (logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y))
              (L ^ 10 / Real.sqrt m))) ((B * L : ℝ) : EReal) -
            ((K * Real.log L : ℝ) : EReal) ≤
          logENat (quantumSupCodeSize ρ n (Real.exp (-s)) (Real.exp (-s))) / ((n : ℝ) : EReal) := by
  set B' : ℝ := max 1 B
  have hB' : 1 ≤ B' := le_max_left _ _
  set K : ℝ := 4 * (B' + 6) + 1
  set m₀ : ℝ := max (Real.exp (quantumLogThreshold d B' 0)) ((2 : ℝ) ^ (1 / B))
  refine ⟨m₀, K, le_trans (Real.exp_le_exp.mpr (by
    have h1 : 100 ≤ quantumLogThreshold d B' 0 :=
      le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith)) (le_max_left _ _), by positivity, fun n s hs hm => ?_⟩
  set m := (n : ℝ) / s
  set L := Real.log m
  have hm_q : Real.exp (quantumLogThreshold d B' 0) ≤ m := le_trans (le_max_left _ _) hm
  have hm_ge2B : (2 : ℝ) ^ (1 / B) ≤ m := le_trans (le_max_right _ _) hm
  have hm_gt1 : 1 < m := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (100 : ℝ)] : (1 : ℝ) < Real.exp 100)
    (le_trans (Real.exp_le_exp.mpr (by
      have : 100 ≤ quantumLogThreshold d B' 0 :=
        le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith)) hm_q)
  have hmB_ge2 : 2 ≤ m ^ B := by
    have h1 := Real.rpow_le_rpow (by positivity) hm_ge2B hB.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hB.ne', Real.rpow_one] at h1
    exact h1
  obtain ⟨S₀, hS₀_ne, hS₀_pack, hS₀_card, hS₀_log⟩ :=
    unconstrained_packing_truncation (fun x y => quantumHellinger (ρ x) (ρ y)) hB hm_gt1 hmB_ge2
  have hS₀_card' : (S₀.card : ℝ) ≤ m ^ B' :=
    le_trans hS₀_card (Real.rpow_le_rpow_of_exponent_le hm_gt1.le (le_max_right _ _))
  obtain ⟨M, C, hM_pos, _, hlog_ret⟩ :=
    quantum_multiscale_code hd ρ hs hB' le_rfl hm_q (fun _ => S₀) (fun _ => hS₀_ne)
      (fun _ => hS₀_card') (fun _ => hS₀_pack)
  have hn_pos : 0 < n := Nat.cast_pos.mp (by
    have hs_pos : 0 < s := by linarith
    exact (div_pos_iff_of_pos_right hs_pos).mp (by linarith : 0 < (n : ℝ) / s))
  have hC_code : Nonempty (QuantumIdCode ρ n M (Real.exp (-s)) (Real.exp (-s))) := by
    simpa [sub_zero] using Nonempty.intro C
  have hN_ge := le_logENat_sup_div (P := fun K => Nonempty (QuantumIdCode ρ n K (Real.exp (-s)) (Real.exp (-s))))
    hn_pos hM_pos hC_code
  have hL_ge100 : 100 ≤ L := by
    have h1 : 100 ≤ quantumLogThreshold d B' 0 :=
      le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : quantumLogThreshold d B' 0 ≤ L := by
      have := Real.log_le_log (Real.exp_pos _) hm_q; rwa [Real.log_exp] at this
    linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hL_ge100); rwa [Real.log_exp] at this
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2e; rwa [Real.log_exp] at this
  have hsum_S : (1 / (n : ℝ)) * (∑ _i : Fin n, Real.log (S₀.card : ℝ)) = Real.log (S₀.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_pos.mpr hn_pos).ne']
  rw [hsum_S] at hlog_ret
  have hret_div : Real.log (S₀.card : ℝ) - 4 * (B' + 6) * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by
    linarith [show (1 / (n : ℝ)) * Real.log (M : ℝ) = Real.log (M : ℝ) / (n : ℝ) by ring]
  have hmin_coe : ∃ r : ℝ,
      min (logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y))
            (L ^ 10 / Real.sqrt m))) ((B * L : ℝ) : EReal) = (r : EReal) := by
    cases hP : packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) (L ^ 10 / Real.sqrt m) with
    | top => rw [logENat_top, min_eq_right le_top]; exact ⟨B * L, rfl⟩
    | coe P0 => rw [logENat_coe]; exact ⟨min (Real.log (P0 : ℝ)) (B * L), by
        rcases le_total (Real.log (P0 : ℝ)) (B * L) with h | h
        · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
        · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]⟩
  rcases hmin_coe with ⟨r, hr⟩
  dsimp only
  rw [hr] at hS₀_log ⊢
  have h1 : r - Real.log 2 ≤ Real.log (S₀.card : ℝ) := by
    rw [← EReal.coe_sub] at hS₀_log; exact EReal.coe_le_coe_iff.mp hS₀_log
  have h2 : r - K * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by simp only [K]; nlinarith
  have h3 : ((r : EReal) - ((K * Real.log L : ℝ) : EReal)) ≤ ((Real.log (M : ℝ) / (n : ℝ) : ℝ) : EReal) := by
    rw [← EReal.coe_sub]; exact EReal.coe_le_coe_iff.mpr h2
  exact le_trans h3 hN_ge

/-- **Theorem 1 (Quantum Unconstrained Lower Bound, Fixed Tolerances)**. -/
theorem theorem1_quantum_unconstrained_lower_fixed [Nonempty X] {d : ℕ} (hd : 0 < d)
    (ρ : X → DensityMatrix d) {B eps₁ eps₂ : ℝ} (hB : 0 < B) (h1 : 0 < eps₁) (h2 : 0 < eps₂) :
    ∃ (n₀ K : ℝ), Real.exp 10 ≤ n₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ), n₀ ≤ (n : ℝ) →
        let L := Real.log (n : ℝ)
        min (logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y))
              (L ^ 10 / Real.sqrt (n : ℝ)))) ((B * L : ℝ) : EReal) -
            ((K * Real.log L : ℝ) : EReal) ≤
          logENat (quantumSupCodeSize ρ n eps₁ eps₂) / ((n : ℝ) : EReal) := by
  set B' : ℝ := max 1 B
  have hB' : 1 ≤ B' := le_max_left _ _
  set η : ℝ := max 0 (-Real.log (min eps₁ eps₂))
  have hη : 0 ≤ η := le_max_left _ _
  set K : ℝ := 4 * (B' + 6) + 1
  set n₀ : ℝ := max (Real.exp (quantumLogThreshold d B' η)) ((2 : ℝ) ^ (1 / B))
  refine ⟨n₀, K, le_trans (Real.exp_le_exp.mpr (by
    have h1' : 100 ≤ quantumLogThreshold d B' η :=
      le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith)) (le_max_left _ _), by positivity, fun n hn => ?_⟩
  set L := Real.log (n : ℝ)
  have hm_q : Real.exp (quantumLogThreshold d B' η) ≤ (n : ℝ) / 1 := by
    simpa using le_trans (le_max_left _ _) hn
  have hm_ge2B : (2 : ℝ) ^ (1 / B) ≤ (n : ℝ) := le_trans (le_max_right _ _) hn
  have hn_gt1 : 1 < (n : ℝ) := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (100 : ℝ)] : (1 : ℝ) < Real.exp 100)
    (le_trans (Real.exp_le_exp.mpr (by
      have : 100 ≤ quantumLogThreshold d B' η :=
        le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith)) (by simpa using hm_q))
  have hnB_ge2 : 2 ≤ (n : ℝ) ^ B := by
    have h1' := Real.rpow_le_rpow (by positivity) hm_ge2B hB.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hB.ne', Real.rpow_one] at h1'
    exact h1'
  obtain ⟨S₀, hS₀_ne, hS₀_pack, hS₀_card, hS₀_log⟩ :=
    unconstrained_packing_truncation (fun x y => quantumHellinger (ρ x) (ρ y)) hB hn_gt1 hnB_ge2
  have hS₀_card' : (S₀.card : ℝ) ≤ ((n : ℝ) / 1) ^ B' := by
    simpa using le_trans hS₀_card (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (le_max_right _ _))
  obtain ⟨M, C, hM_pos, _, hlog_ret⟩ :=
    quantum_multiscale_code hd ρ (le_rfl : (1 : ℝ) ≤ 1) hB' hη hm_q (fun _ => S₀) (fun _ => hS₀_ne)
      (fun _ => hS₀_card') (fun _ => by simpa using hS₀_pack)
  have herr_le : Real.exp (-1 - η) ≤ min eps₁ eps₂ := by
    have hmin_pos : 0 < min eps₁ eps₂ := lt_min h1 h2
    calc
      Real.exp (-1 - η) ≤ Real.exp (Real.log (min eps₁ eps₂)) :=
        Real.exp_le_exp.mpr (by linarith [le_max_right 0 (-Real.log (min eps₁ eps₂))])
      _ = min eps₁ eps₂ := Real.exp_log hmin_pos
  have hC_code : Nonempty (QuantumIdCode ρ n M eps₁ eps₂) :=
    ⟨{
      code := C.code, test := C.test, test_pos := C.test_pos, test_le_one := C.test_le_one,
      err1 := fun i => le_trans (C.err1 i) (le_trans herr_le (min_le_left _ _)),
      err2 := fun i j hne => le_trans (C.err2 i j hne) (le_trans herr_le (min_le_right _ _)) }⟩
  have hn_pos : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have hN_ge := le_logENat_sup_div (P := fun K => Nonempty (QuantumIdCode ρ n K eps₁ eps₂))
    hn_pos hM_pos hC_code
  have hL_ge100 : 100 ≤ L := by
    have h1' : 100 ≤ quantumLogThreshold d B' η :=
      le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2' : quantumLogThreshold d B' η ≤ L := by
      have := Real.log_le_log (Real.exp_pos _) (by simpa using hm_q : Real.exp (quantumLogThreshold d B' η) ≤ (n : ℝ))
      rwa [Real.log_exp] at this
    linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hL_ge100); rwa [Real.log_exp] at this
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2e; rwa [Real.log_exp] at this
  have hsum_S : (1 / (n : ℝ)) * (∑ _i : Fin n, Real.log (S₀.card : ℝ)) = Real.log (S₀.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_pos.mpr hn_pos).ne']
  rw [div_one] at hlog_ret
  rw [hsum_S] at hlog_ret
  have hret_div : Real.log (S₀.card : ℝ) - 4 * (B' + 6) * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by
    linarith [show (1 / (n : ℝ)) * Real.log (M : ℝ) = Real.log (M : ℝ) / (n : ℝ) by ring]
  have hmin_coe : ∃ r : ℝ,
      min (logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y))
            (L ^ 10 / Real.sqrt (n : ℝ)))) ((B * L : ℝ) : EReal) = (r : EReal) := by
    cases hP : packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) (L ^ 10 / Real.sqrt (n : ℝ)) with
    | top => rw [logENat_top, min_eq_right le_top]; exact ⟨B * L, rfl⟩
    | coe P0 => rw [logENat_coe]; exact ⟨min (Real.log (P0 : ℝ)) (B * L), by
        rcases le_total (Real.log (P0 : ℝ)) (B * L) with h | h
        · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
        · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]⟩
  rcases hmin_coe with ⟨r, hr⟩
  dsimp only
  rw [hr] at hS₀_log ⊢
  have h1' : r - Real.log 2 ≤ Real.log (S₀.card : ℝ) := by
    rw [← EReal.coe_sub] at hS₀_log; exact EReal.coe_le_coe_iff.mp hS₀_log
  have h2' : r - K * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by simp only [K]; nlinarith
  have h3' : ((r : EReal) - ((K * Real.log L : ℝ) : EReal)) ≤ ((Real.log (M : ℝ) / (n : ℝ) : ℝ) : EReal) := by
    rw [← EReal.coe_sub]; exact EReal.coe_le_coe_iff.mpr h2'
  exact le_trans h3' hN_ge

/-- **Theorem 1 (Classical Cost-Constrained Lower Bound, Exponential Tolerances)** (`eq:lo`):
achieved using ordinary measurable sets (`ClassicalCostSetIdCode`)! -/
theorem theorem1_classical_cost_lower_exp (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] (c : X → ℝ)
    {x₀ : X} (hx₀ : c x₀ = 0) {C D Γ : ℝ}
    (hG : HasPolyPackingGrowth (fun x y => classicalHellinger (p x) (p y)) c C D) (hΓ : 0 < Γ) :
    ∃ (m₀ K : ℝ), Real.exp 10 ≤ m₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ) (s : ℝ), 1 ≤ s → m₀ ≤ (n : ℝ) / s →
        let m := (n : ℝ) / s
        let L := Real.log m
        ((costEnvelope (fun x y => classicalHellinger (p x) (p y)) c (L ^ 10 / Real.sqrt m) Γ -
            K * Real.log L : ℝ) : EReal) ≤
          logENat (classicalCostSupCodeSize p c Γ n (Real.exp (-s)) (Real.exp (-s))) / ((n : ℝ) : EReal) := by
  obtain ⟨m₀_bud, _, hbud⟩ := budget_scale_conditions hG.1 hG.2.1
  set B' : ℝ := D + 2
  have hB' : 1 ≤ B' := by linarith [hG.2.1]
  set C_alloc : ℝ := 1 + Γ * (Real.log C + 2 * D) + 2 * (D + 2)
  have hC_alloc_nn : 0 ≤ C_alloc := by
    have : 0 ≤ Real.log C := Real.log_nonneg hG.1
    have : 0 ≤ D := by linarith [hG.2.1]
    positivity
  set K : ℝ := 4 * (B' + 6) + C_alloc
  set m₀ : ℝ := max (Real.exp (classicalLogThreshold B' 0)) m₀_bud
  refine ⟨m₀, K, le_trans (Real.exp_le_exp.mpr (by
    have h1 : 100 ≤ classicalLogThreshold B' 0 :=
      le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith)) (le_max_left _ _), by positivity, fun n s hs hm => ?_⟩
  set m := (n : ℝ) / s
  set L := Real.log m
  have hm_cl : Real.exp (classicalLogThreshold B' 0) ≤ m := le_trans (le_max_left _ _) hm
  have hm_bud : m₀_bud ≤ m := le_trans (le_max_right _ _) hm
  have hm_le_n : m ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) hs
  rcases hbud m hm_bud with ⟨hb1, hb2, hb3⟩
  obtain ⟨S, hS_ne, hS_pack, hS_card, hS_cost, hS_log⟩ :=
    cost_budget_allocation (fun x y => classicalHellinger (p x) (p y)) c hx₀ hG hΓ hm_le_n hb1 hb2 hb3
  obtain ⟨M, codeS, hM_pos, hcode_in, hlog_ret⟩ :=
    classical_multiscale_code p hs hB' le_rfl hm_cl S hS_ne hS_card hS_pack
  have hC_cost : Nonempty (ClassicalCostIdCode p c Γ n M (Real.exp (-s)) (Real.exp (-s))) := by
    let CS : ClassicalCostSetIdCode p c Γ n M (Real.exp (-s - 0)) (Real.exp (-s - 0)) :=
      { toClassicalSetIdCode := codeS
        cost_le := fun k => hS_cost (codeS.code k) (hcode_in k) }
    simpa [sub_zero] using Nonempty.intro CS.toClassicalCostIdCode
  have hn_pos : 0 < n := Nat.cast_pos.mp (by
    have hs_pos : 0 < s := by linarith
    have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos _) hm_cl
    exact (div_pos_iff_of_pos_right hs_pos).mp hm_pos)
  have hN_ge := le_logENat_sup_div (P := fun K => Nonempty (ClassicalCostIdCode p c Γ n K (Real.exp (-s)) (Real.exp (-s))))
    hn_pos hM_pos hC_cost
  have hL_ge100 : 100 ≤ L := by
    have h1 : 100 ≤ classicalLogThreshold B' 0 :=
      le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : classicalLogThreshold B' 0 ≤ L := by
      have := Real.log_le_log (Real.exp_pos _) hm_cl; rwa [Real.log_exp] at this
    linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hL_ge100); rwa [Real.log_exp] at this
  have hcomb : costEnvelope (fun x y => classicalHellinger (p x) (p y)) c (L ^ 10 / Real.sqrt m) Γ -
      K * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by
    have h1 : (1 / (n : ℝ)) * Real.log (M : ℝ) = Real.log (M : ℝ) / (n : ℝ) := by ring
    simp only [K, C_alloc] at *; nlinarith
  exact le_trans (EReal.coe_le_coe_iff.mpr hcomb) hN_ge

/-- **Theorem 1 (Classical Cost-Constrained Lower Bound, Fixed Tolerances)** (`eq:lo`). -/
theorem theorem1_classical_cost_lower_fixed (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] (c : X → ℝ)
    {x₀ : X} (hx₀ : c x₀ = 0) {C D Γ : ℝ}
    (hG : HasPolyPackingGrowth (fun x y => classicalHellinger (p x) (p y)) c C D) (hΓ : 0 < Γ)
    {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) :
    ∃ (n₀ K : ℝ), Real.exp 10 ≤ n₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ), n₀ ≤ (n : ℝ) →
        let L := Real.log (n : ℝ)
        ((costEnvelope (fun x y => classicalHellinger (p x) (p y)) c (L ^ 10 / Real.sqrt (n : ℝ)) Γ -
            K * Real.log L : ℝ) : EReal) ≤
          logENat (classicalCostSupCodeSize p c Γ n eps₁ eps₂) / ((n : ℝ) : EReal) := by
  obtain ⟨m₀_bud, _, hbud⟩ := budget_scale_conditions hG.1 hG.2.1
  set B' : ℝ := D + 2
  have hB' : 1 ≤ B' := by linarith [hG.2.1]
  set η : ℝ := max 0 (-Real.log (min eps₁ eps₂))
  have hη : 0 ≤ η := le_max_left _ _
  set C_alloc : ℝ := 1 + Γ * (Real.log C + 2 * D) + 2 * (D + 2)
  have hC_alloc_nn : 0 ≤ C_alloc := by
    have : 0 ≤ Real.log C := Real.log_nonneg hG.1
    have : 0 ≤ D := by linarith [hG.2.1]
    positivity
  set K : ℝ := 4 * (B' + 6) + C_alloc
  set n₀ : ℝ := max (Real.exp (classicalLogThreshold B' η)) m₀_bud
  refine ⟨n₀, K, le_trans (Real.exp_le_exp.mpr (by
    have h1' : 100 ≤ classicalLogThreshold B' η :=
      le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith)) (le_max_left _ _), by positivity, fun n hn => ?_⟩
  set L := Real.log (n : ℝ)
  have hm_cl : Real.exp (classicalLogThreshold B' η) ≤ (n : ℝ) / 1 := by
    simpa using le_trans (le_max_left _ _) hn
  have hm_bud : m₀_bud ≤ (n : ℝ) := le_trans (le_max_right _ _) hn
  rcases hbud (n : ℝ) hm_bud with ⟨hb1, hb2, hb3⟩
  obtain ⟨S, hS_ne, hS_pack, hS_card, hS_cost, hS_log⟩ :=
    cost_budget_allocation (fun x y => classicalHellinger (p x) (p y)) c hx₀ hG hΓ le_rfl hb1 hb2 hb3
  obtain ⟨M, codeS, hM_pos, hcode_in, hlog_ret⟩ :=
    classical_multiscale_code p (le_rfl : (1 : ℝ) ≤ 1) hB' hη hm_cl S hS_ne
      (fun i => by simpa using hS_card i) (fun i => by simpa using hS_pack i)
  have herr_le : Real.exp (-1 - η) ≤ min eps₁ eps₂ := by
    have hmin_pos : 0 < min eps₁ eps₂ := lt_min h1 h2
    calc
      Real.exp (-1 - η) ≤ Real.exp (Real.log (min eps₁ eps₂)) :=
        Real.exp_le_exp.mpr (by linarith [le_max_right 0 (-Real.log (min eps₁ eps₂))])
      _ = min eps₁ eps₂ := Real.exp_log hmin_pos
  have hC_cost : Nonempty (ClassicalCostIdCode p c Γ n M eps₁ eps₂) := by
    let C' := codeS.toClassicalIdCode
    exact ⟨{
      code := C'.code, test := C'.test, test_measurable := C'.test_measurable,
      test_nonneg := C'.test_nonneg, test_le_one := C'.test_le_one,
      err1 := fun i => le_trans (C'.err1 i) (le_trans herr_le (min_le_left _ _)),
      err2 := fun i j hne => le_trans (C'.err2 i j hne) (le_trans herr_le (min_le_right _ _)),
      cost_le := fun k => hS_cost (codeS.code k) (hcode_in k) }⟩
  have hn_pos : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (Real.exp_pos _) (by simpa using hm_cl : Real.exp _ ≤ (n : ℝ)))
  have hN_ge := le_logENat_sup_div (P := fun K => Nonempty (ClassicalCostIdCode p c Γ n K eps₁ eps₂))
    hn_pos hM_pos hC_cost
  have hL_ge100 : 100 ≤ L := by
    have h1' : 100 ≤ classicalLogThreshold B' η :=
      le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2' : classicalLogThreshold B' η ≤ L := by
      have := Real.log_le_log (Real.exp_pos _) (by simpa using hm_cl : Real.exp _ ≤ (n : ℝ))
      rwa [Real.log_exp] at this
    linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hL_ge100); rwa [Real.log_exp] at this
  rw [div_one] at hlog_ret
  have hcomb : costEnvelope (fun x y => classicalHellinger (p x) (p y)) c (L ^ 10 / Real.sqrt (n : ℝ)) Γ -
      K * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by
    have h1' : (1 / (n : ℝ)) * Real.log (M : ℝ) = Real.log (M : ℝ) / (n : ℝ) := by ring
    simp only [K, C_alloc] at *; nlinarith
  exact le_trans (EReal.coe_le_coe_iff.mpr hcomb) hN_ge

/-- **Theorem 1 (Quantum Cost-Constrained Lower Bound, Exponential Tolerances)** (`eq:lo`). -/
theorem theorem1_quantum_cost_lower_exp {d : ℕ} (hd : 0 < d) (ρ : X → DensityMatrix d)
    (c : X → ℝ) {x₀ : X} (hx₀ : c x₀ = 0) {C D Γ : ℝ}
    (hG : HasPolyPackingGrowth (fun x y => quantumHellinger (ρ x) (ρ y)) c C D) (hΓ : 0 < Γ) :
    ∃ (m₀ K : ℝ), Real.exp 10 ≤ m₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ) (s : ℝ), 1 ≤ s → m₀ ≤ (n : ℝ) / s →
        let m := (n : ℝ) / s
        let L := Real.log m
        ((costEnvelope (fun x y => quantumHellinger (ρ x) (ρ y)) c (L ^ 10 / Real.sqrt m) Γ -
            K * Real.log L : ℝ) : EReal) ≤
          logENat (quantumCostSupCodeSize ρ c Γ n (Real.exp (-s)) (Real.exp (-s))) / ((n : ℝ) : EReal) := by
  obtain ⟨m₀_bud, _, hbud⟩ := budget_scale_conditions hG.1 hG.2.1
  set B' : ℝ := D + 2
  have hB' : 1 ≤ B' := by linarith [hG.2.1]
  set C_alloc : ℝ := 1 + Γ * (Real.log C + 2 * D) + 2 * (D + 2)
  have hC_alloc_nn : 0 ≤ C_alloc := by
    have : 0 ≤ Real.log C := Real.log_nonneg hG.1
    have : 0 ≤ D := by linarith [hG.2.1]
    positivity
  set K : ℝ := 4 * (B' + 6) + C_alloc
  set m₀ : ℝ := max (Real.exp (quantumLogThreshold d B' 0)) m₀_bud
  refine ⟨m₀, K, le_trans (Real.exp_le_exp.mpr (by
    have h1 : 100 ≤ quantumLogThreshold d B' 0 :=
      le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith)) (le_max_left _ _), by positivity, fun n s hs hm => ?_⟩
  set m := (n : ℝ) / s
  set L := Real.log m
  have hm_q : Real.exp (quantumLogThreshold d B' 0) ≤ m := le_trans (le_max_left _ _) hm
  have hm_bud : m₀_bud ≤ m := le_trans (le_max_right _ _) hm
  have hm_le_n : m ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) hs
  rcases hbud m hm_bud with ⟨hb1, hb2, hb3⟩
  obtain ⟨S, hS_ne, hS_pack, hS_card, hS_cost, hS_log⟩ :=
    cost_budget_allocation (fun x y => quantumHellinger (ρ x) (ρ y)) c hx₀ hG hΓ hm_le_n hb1 hb2 hb3
  obtain ⟨M, codeQ, hM_pos, hcode_in, hlog_ret⟩ :=
    quantum_multiscale_code hd ρ hs hB' le_rfl hm_q S hS_ne hS_card hS_pack
  have hC_cost : Nonempty (QuantumCostIdCode ρ c Γ n M (Real.exp (-s)) (Real.exp (-s))) := by
    let CQ : QuantumCostIdCode ρ c Γ n M (Real.exp (-s - 0)) (Real.exp (-s - 0)) :=
      { toQuantumIdCode := codeQ
        cost_le := fun k => hS_cost (codeQ.code k) (hcode_in k) }
    simpa [sub_zero] using Nonempty.intro CQ
  have hn_pos : 0 < n := Nat.cast_pos.mp (by
    have hs_pos : 0 < s := by linarith
    have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos _) hm_q
    exact (div_pos_iff_of_pos_right hs_pos).mp hm_pos)
  have hN_ge := le_logENat_sup_div (P := fun K => Nonempty (QuantumCostIdCode ρ c Γ n K (Real.exp (-s)) (Real.exp (-s))))
    hn_pos hM_pos hC_cost
  have hL_ge100 : 100 ≤ L := by
    have h1 : 100 ≤ quantumLogThreshold d B' 0 :=
      le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : quantumLogThreshold d B' 0 ≤ L := by
      have := Real.log_le_log (Real.exp_pos _) hm_q; rwa [Real.log_exp] at this
    linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hL_ge100); rwa [Real.log_exp] at this
  have hcomb : costEnvelope (fun x y => quantumHellinger (ρ x) (ρ y)) c (L ^ 10 / Real.sqrt m) Γ -
      K * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by
    have h1 : (1 / (n : ℝ)) * Real.log (M : ℝ) = Real.log (M : ℝ) / (n : ℝ) := by ring
    simp only [K, C_alloc] at *; nlinarith
  exact le_trans (EReal.coe_le_coe_iff.mpr hcomb) hN_ge

/-- **Theorem 1 (Quantum Cost-Constrained Lower Bound, Fixed Tolerances)** (`eq:lo`). -/
theorem theorem1_quantum_cost_lower_fixed {d : ℕ} (hd : 0 < d) (ρ : X → DensityMatrix d)
    (c : X → ℝ) {x₀ : X} (hx₀ : c x₀ = 0) {C D Γ : ℝ}
    (hG : HasPolyPackingGrowth (fun x y => quantumHellinger (ρ x) (ρ y)) c C D) (hΓ : 0 < Γ)
    {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) :
    ∃ (n₀ K : ℝ), Real.exp 10 ≤ n₀ ∧ 0 ≤ K ∧
      ∀ (n : ℕ), n₀ ≤ (n : ℝ) →
        let L := Real.log (n : ℝ)
        ((costEnvelope (fun x y => quantumHellinger (ρ x) (ρ y)) c (L ^ 10 / Real.sqrt (n : ℝ)) Γ -
            K * Real.log L : ℝ) : EReal) ≤
          logENat (quantumCostSupCodeSize ρ c Γ n eps₁ eps₂) / ((n : ℝ) : EReal) := by
  obtain ⟨m₀_bud, _, hbud⟩ := budget_scale_conditions hG.1 hG.2.1
  set B' : ℝ := D + 2
  have hB' : 1 ≤ B' := by linarith [hG.2.1]
  set η : ℝ := max 0 (-Real.log (min eps₁ eps₂))
  have hη : 0 ≤ η := le_max_left _ _
  set C_alloc : ℝ := 1 + Γ * (Real.log C + 2 * D) + 2 * (D + 2)
  have hC_alloc_nn : 0 ≤ C_alloc := by
    have : 0 ≤ Real.log C := Real.log_nonneg hG.1
    have : 0 ≤ D := by linarith [hG.2.1]
    positivity
  set K : ℝ := 4 * (B' + 6) + C_alloc
  set n₀ : ℝ := max (Real.exp (quantumLogThreshold d B' η)) m₀_bud
  refine ⟨n₀, K, le_trans (Real.exp_le_exp.mpr (by
    have h1' : 100 ≤ quantumLogThreshold d B' η :=
      le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith)) (le_max_left _ _), by positivity, fun n hn => ?_⟩
  set L := Real.log (n : ℝ)
  have hm_q : Real.exp (quantumLogThreshold d B' η) ≤ (n : ℝ) / 1 := by
    simpa using le_trans (le_max_left _ _) hn
  have hm_bud : m₀_bud ≤ (n : ℝ) := le_trans (le_max_right _ _) hn
  rcases hbud (n : ℝ) hm_bud with ⟨hb1, hb2, hb3⟩
  obtain ⟨S, hS_ne, hS_pack, hS_card, hS_cost, hS_log⟩ :=
    cost_budget_allocation (fun x y => quantumHellinger (ρ x) (ρ y)) c hx₀ hG hΓ le_rfl hb1 hb2 hb3
  obtain ⟨M, codeQ, hM_pos, hcode_in, hlog_ret⟩ :=
    quantum_multiscale_code hd ρ (le_rfl : (1 : ℝ) ≤ 1) hB' hη hm_q S hS_ne
      (fun i => by simpa using hS_card i) (fun i => by simpa using hS_pack i)
  have herr_le : Real.exp (-1 - η) ≤ min eps₁ eps₂ := by
    have hmin_pos : 0 < min eps₁ eps₂ := lt_min h1 h2
    calc
      Real.exp (-1 - η) ≤ Real.exp (Real.log (min eps₁ eps₂)) :=
        Real.exp_le_exp.mpr (by linarith [le_max_right 0 (-Real.log (min eps₁ eps₂))])
      _ = min eps₁ eps₂ := Real.exp_log hmin_pos
  have hC_cost : Nonempty (QuantumCostIdCode ρ c Γ n M eps₁ eps₂) :=
    ⟨{
      code := codeQ.code, test := codeQ.test, test_pos := codeQ.test_pos, test_le_one := codeQ.test_le_one,
      err1 := fun i => le_trans (codeQ.err1 i) (le_trans herr_le (min_le_left _ _)),
      err2 := fun i j hne => le_trans (codeQ.err2 i j hne) (le_trans herr_le (min_le_right _ _)),
      cost_le := fun k => hS_cost (codeQ.code k) (hcode_in k) }⟩
  have hn_pos : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (Real.exp_pos _) (by simpa using hm_q : Real.exp _ ≤ (n : ℝ)))
  have hN_ge := le_logENat_sup_div (P := fun K => Nonempty (QuantumCostIdCode ρ c Γ n K eps₁ eps₂))
    hn_pos hM_pos hC_cost
  have hL_ge100 : 100 ≤ L := by
    have h1' : 100 ≤ quantumLogThreshold d B' η :=
      le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2' : quantumLogThreshold d B' η ≤ L := by
      have := Real.log_le_log (Real.exp_pos _) (by simpa using hm_q : Real.exp _ ≤ (n : ℝ))
      rwa [Real.log_exp] at this
    linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hL_ge100); rwa [Real.log_exp] at this
  rw [div_one] at hlog_ret
  have hcomb : costEnvelope (fun x y => quantumHellinger (ρ x) (ρ y)) c (L ^ 10 / Real.sqrt (n : ℝ)) Γ -
      K * Real.log L ≤ Real.log (M : ℝ) / (n : ℝ) := by
    have h1' : (1 / (n : ℝ)) * Real.log (M : ℝ) = Real.log (M : ℝ) / (n : ℝ) := by ring
    simp only [K, C_alloc] at *; nlinarith
  exact le_trans (EReal.coe_le_coe_iff.mpr hcomb) hN_ge

end Theorem1Achievability

end InfoTheory.PaperProofs.IdentificationEntropy
