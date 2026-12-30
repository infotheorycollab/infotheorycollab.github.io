import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RectifiedCurve
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.EntireGrowth
import Mathlib.Analysis.Complex.ReImTopology
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FiveStateArithmetic
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalAndParser
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Five-State Entire Continuation, Expanding Circles, and Theorem 3 (`2 ≤ s ≤ 5`)

Formalizes Section VII.C and assembles **Theorem 3 (`theorem_main`)** of
*Oscillations in LZ78 Redundancy for Markov Sources*:
1. **Linear functional killing the top-rate coefficient (`exists_functional_killing_top_nonconst`)**:
   given `b'' ≠ 0` and two non-collinear vectors `v_A, v_B ∉ ℂ · b''`, there exists a complex
   linear functional `ℓ : V →ₗ[ℂ] ℂ` with `ℓ b'' = 0`, `ℓ v_A ≠ 0`, and `ℓ v_B ≠ 0`.
2. **Left-half-plane exponential absorption (`left_half_plane_exp_bound`)**:
   from the double-integrated asymptotic formula on `Re w ≤ 0`, `|w| ≤ M T` and `‖B_1(w)‖ ≤ M T`
   force `e^{λ x} ≤ C' T` (`x = max(0, -Re w)`), hence `x = O(log T)`.
3. **Expanding-circle lower bound (`expanding_circle_lower_bound`)**:
   if `ellB10` is continuous on `overline{ℍ}` and avoids `0` on the compact closed right
   semicircle `S_r = { u | 0 ≤ u.re ∧ ‖u‖ = r }`, then `‖B_1(w)‖ ≥ c T` on `‖w‖ = r T` for
   all sufficiently large `T`.
4. **Planar null boundary trace leaves uncountably many interior lifts
   (`uncountable_interior_lifts_of_null_trace`)**:
   removing any 2D Lebesgue-null set `N` from the open right half-disc
   `D = { z : ℂ | 0 < z.re ∧ ‖z‖ < 1 }` leaves an uncountable set.
5. The early applications `theorem_main` and `theorem_main_from_janson` below take
   a nonconstancy hypothesis. The entry theorem `theorem_markov_lz78` derives that fact.
   Its five-state proof uses `DefectPair.entire` and `DefectPair.survives`, continues
   the paired balance equation to a component in a half-plane times the complex plane,
   and uses `Rectification.many_limits` to return to an unshifted diagonal curve.
   This avoids the expanding-circle and null-trace steps of the printed argument.
-/

noncomputable section

open Finset Filter Topology Set Complex MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 1. Linear Functional Killing Top-Rate Coefficient `b''` (Section VII.C) -/

/-- **Existence of linear functional `ℓ` killing `b''` with `ℓ v_A ≠ 0` and `ℓ v_B ≠ 0`:**
Given a nonzero vector `b''` in a complex vector space `V` and two vectors `v_A, v_B`
neither lying in `ℂ · b''`, there exists `ℓ : V →ₗ[ℂ] ℂ` with `ℓ b'' = 0`, `ℓ v_A ≠ 0`,
and `ℓ v_B ≠ 0` (Section VII.C). -/
theorem exists_functional_killing_top_nonconst {V : Type*} [AddCommGroup V] [Module ℂ V]
    {b'' vA vB : V}
    (hvA : vA ∉ Submodule.span ℂ ({b''} : Set V))
    (hvB : vB ∉ Submodule.span ℂ ({b''} : Set V)) :
    ∃ ℓ : V →ₗ[ℂ] ℂ, ℓ b'' = 0 ∧ ℓ vA ≠ 0 ∧ ℓ vB ≠ 0 := by
  let S : Submodule ℂ V := Submodule.span ℂ ({b''} : Set V)
  let q : V →ₗ[ℂ] (V ⧸ S) := S.mkQ
  have hqA : q vA ≠ 0 := by
    intro h0; exact hvA ((Submodule.Quotient.mk_eq_zero S).mp h0)
  have hqB : q vB ≠ 0 := by
    intro h0; exact hvB ((Submodule.Quotient.mk_eq_zero S).mp h0)
  have hex_dual : ∀ w : V ⧸ S, w ≠ 0 → ∃ ψ : (V ⧸ S) →ₗ[ℂ] ℂ, ψ w ≠ 0 := by
    intro w hw
    let b := Module.Basis.ofVectorSpace ℂ (V ⧸ S)
    have hne : b.repr w ≠ 0 := fun h0 => hw (b.repr.injective (by simpa using h0))
    have hex_i : ∃ i, b.repr w i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex_i
    exact ⟨b.coord i, hi⟩
  obtain ⟨ψA, hψA⟩ := hex_dual (q vA) hqA
  obtain ⟨ψB, hψB⟩ := hex_dual (q vB) hqB
  let φA : V →ₗ[ℂ] ℂ := ψA.comp q
  let φB : V →ₗ[ℂ] ℂ := ψB.comp q
  have hφA_b : φA b'' = 0 := by
    show ψA (S.mkQ b'') = 0
    have : S.mkQ b'' = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span rfl)
    rw [this, map_zero]
  have hφB_b : φB b'' = 0 := by
    show ψB (S.mkQ b'') = 0
    have : S.mkQ b'' = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span rfl)
    rw [this, map_zero]
  have hφA_A : φA vA ≠ 0 := hψA
  have hφB_B : φB vB ≠ 0 := hψB
  -- Consider `φA + t • φB` for `t ∈ {0, 1, 2}`:
  by_cases h1 : φA vB ≠ 0
  · exact ⟨φA, hφA_b, hφA_A, h1⟩
  · push Not at h1
    by_cases h2 : φB vA ≠ 0
    · exact ⟨φB, hφB_b, h2, hφB_B⟩
    · push Not at h2
      refine ⟨φA + φB, ?_, ?_, ?_⟩
      · simp [hφA_b, hφB_b]
      · simp [h2, hφA_A]
      · simp [h1, hφB_B]

/-! ### 2. Left-Half-Plane Exponential Absorption (Section VII.C) -/

/-- **Left-half-plane exponential absorption (Section VII.C):**
If `0 < μ < λ`, `c₀ > 0`, and for `x ≥ 0` and `T ≥ 2` we have
`c₀ * exp (λ * x) ≤ A * T + B * x * (1 + log (2 + M * T)) + C * (1 + λ * x) + D * x ^ 2 * exp (μ * x)`,
then there exists a constant `K` (independent of `x, T`) such that `exp (λ * x) ≤ K * T`! -/
theorem left_half_plane_exp_bound {lam μ c₀ A B C D M : ℝ}
    (hμ : 0 < μ) (hμlam : μ < lam) (hc₀ : 0 < c₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ x T : ℝ, 0 ≤ x → 2 ≤ T →
      c₀ * Real.exp (lam * x) ≤
        A * T + B * x * (1 + Real.log (2 + M * T)) + C * (1 + lam * x) +
        D * x ^ 2 * Real.exp (μ * x) →
      Real.exp (lam * x) ≤ K * T := by
  have hlam : 0 < lam := lt_trans hμ hμlam
  have hδ : 0 < lam - μ := sub_pos.mpr hμlam
  -- Elementary exponential bounds for `x ≥ 0`:
  -- 1. `x ^ 2 * exp (μ * x) ≤ C₁ + (c₀ / (4 * (D + 1))) * exp (lam * x)`
  --    because `y ^ 3 / 6 ≤ exp y`, so for `y = (lam - μ) x`, `x^2 = O(exp((lam - μ) x / 2))`!
  --    Even simpler: for any `α > 0` and `u ≥ 0`, `u ≤ exp u`, so
  --    `u ^ 3 ≤ (3 / α) ^ 3 * exp (α * u)` and `u ^ 2 ≤ (2 / α) ^ 2 * exp (α * u)`!
  --    In fact, using `t ^ 3 ≤ 6 * exp t` (Wait: `t ≤ exp t` gives `(t / 3) ^ 3 ≤ exp (t / 3) ^ 3 = exp t`!).
  have hpow3_exp : ∀ t : ℝ, 0 ≤ t → t ^ 3 ≤ 27 * Real.exp t := by
    intro t ht
    have h1 : t / 3 ≤ Real.exp (t / 3) := by linarith [Real.add_one_le_exp (t / 3)]
    have h2 : (t / 3) ^ 3 ≤ (Real.exp (t / 3)) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
    rw [← Real.exp_nat_mul] at h2
    have h3 : (3 : ℕ) * (t / 3) = t := by push_cast; ring
    rw [h3] at h2
    nlinarith
  have hpow2_exp : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ 4 * Real.exp t := by
    intro t ht
    have h1 : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have h2 : (t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [← Real.exp_nat_mul] at h2
    have h3 : (2 : ℕ) * (t / 2) = t := by push_cast; ring
    rw [h3] at h2
    nlinarith
  -- Step 1: Bound `D * x^2 * exp(μ x) ≤ (c₀ / 4) * exp(lam x) + C_D` for all `x ≥ 0`:
  -- Choose `X₀` large enough that `D * (27 / δ^3) / X₀ ≤ c₀ / 4`? Even simpler:
  -- For `x ≥ X₀`, `D * x^2 * exp(μ x) ≤ (D / X₀) * x^3 * exp(μ x) ≤ (D / X₀) * (27 / δ^3) * exp(lam x)`!
  let X1 : ℝ := max 1 (108 * (D + 1) / (c₀ * (lam - μ) ^ 3))
  have hX1_pos : 0 < X1 := lt_of_lt_of_le one_pos (le_max_left _ _)
  let CD : ℝ := D * X1 ^ 2 * Real.exp (μ * X1)
  have hCD_nn : 0 ≤ CD := by positivity
  have hD_bound : ∀ x : ℝ, 0 ≤ x →
      D * x ^ 2 * Real.exp (μ * x) ≤ (c₀ / 4) * Real.exp (lam * x) + CD := by
    intro x hx
    by_cases hle : x ≤ X1
    · have h1 : D * x ^ 2 * Real.exp (μ * x) ≤ CD := by
        dsimp [CD]
        have hx2 : x ^ 2 ≤ X1 ^ 2 := pow_le_pow_left₀ hx hle 2
        have hexp : Real.exp (μ * x) ≤ Real.exp (μ * X1) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hμ.le)
        have hmul : x ^ 2 * Real.exp (μ * x) ≤ X1 ^ 2 * Real.exp (μ * X1) :=
          mul_le_mul hx2 hexp (Real.exp_pos _).le (sq_nonneg X1)
        nlinarith
      linarith [mul_pos (by positivity : 0 < c₀ / 4) (Real.exp_pos (lam * x))]
    · push Not at hle
      have h3 := hpow3_exp ((lam - μ) * x) (mul_nonneg hδ.le hx)
      have hx3 : x ^ 3 ≤ (27 / (lam - μ) ^ 3) * Real.exp ((lam - μ) * x) := by
        rw [mul_pow] at h3
        have hδ3 : 0 < (lam - μ) ^ 3 := pow_pos hδ 3
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ3]
        linarith
      have hx2 : x ^ 2 ≤ x ^ 3 / X1 := by
        rw [le_div_iff₀ hX1_pos]; nlinarith
      have hcoef : D / X1 * (27 / (lam - μ) ^ 3) ≤ c₀ / 4 := by
        have hX1_ge : 108 * (D + 1) / (c₀ * (lam - μ) ^ 3) ≤ X1 := le_max_right _ _
        have hδ3 : 0 < (lam - μ) ^ 3 := pow_pos hδ 3
        have h1 : 108 * (D + 1) ≤ X1 * (c₀ * (lam - μ) ^ 3) := (div_le_iff₀ (mul_pos hc₀ hδ3)).mp hX1_ge
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hX1_pos hδ3) (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      have hmul_exp : Real.exp ((lam - μ) * x) * Real.exp (μ * x) = Real.exp (lam * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc D * x ^ 2 * Real.exp (μ * x)
          ≤ D * (x ^ 3 / X1) * Real.exp (μ * x) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hD) (Real.exp_pos _).le
        _ = (D / X1) * x ^ 3 * Real.exp (μ * x) := by ring
        _ ≤ (D / X1) * ((27 / (lam - μ) ^ 3) * Real.exp ((lam - μ) * x)) * Real.exp (μ * x) := by
            have hD1 : 0 ≤ D / X1 := div_nonneg hD hX1_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx3 hD1) (Real.exp_pos _).le
        _ = (D / X1 * (27 / (lam - μ) ^ 3)) * (Real.exp ((lam - μ) * x) * Real.exp (μ * x)) := by ring
        _ = (D / X1 * (27 / (lam - μ) ^ 3)) * Real.exp (lam * x) := by rw [hmul_exp]
        _ ≤ (c₀ / 4) * Real.exp (lam * x) := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
        _ ≤ (c₀ / 4) * Real.exp (lam * x) + CD := le_add_of_nonneg_right hCD_nn
  -- Step 2: Bound `B * x * (1 + log(2 + M * T))` using AM-GM `u v ≤ ε u^2 + v^2 / (4 ε)`
  -- and `x^2 ≤ (4 / lam^2) * exp(lam x)` and `(1 + log(2 + M T))^2 ≤ C_L * T`!
  let eps : ℝ := c₀ * lam ^ 2 / (16 * (B + 1))
  have heps : 0 < eps := by positivity
  -- Note: `1 + log(2 + M T) ≤ 1 + sqrt(2 + M T)` (since `log u ≤ 2 * sqrt u` for `u ≥ 1`, because
  -- `log(u) = 2 log(sqrt u) ≤ 2 (sqrt u - 1) ≤ 2 sqrt u`!).
  have hlog_sq : ∀ T : ℝ, 2 ≤ T → (1 + Real.log (2 + M * T)) ^ 2 ≤ (1 + 2 * Real.sqrt (2 + M * T)) ^ 2 := by
    intro T hT
    have hu : 1 ≤ 2 + M * T := by nlinarith
    have hsq_pos : 0 < Real.sqrt (2 + M * T) := Real.sqrt_pos.mpr (by linarith)
    have hlog_le : Real.log (2 + M * T) ≤ 2 * Real.sqrt (2 + M * T) := by
      have h1 : Real.log (Real.sqrt (2 + M * T)) ≤ Real.sqrt (2 + M * T) - 1 :=
        Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log (2 + M * T) = 2 * Real.log (Real.sqrt (2 + M * T)) := by
        conv_lhs => rw [← Real.sq_sqrt (by nlinarith : 0 ≤ 2 + M * T)]
        rw [Real.log_pow]; norm_num
      linarith
    have hnn : 0 ≤ 1 + Real.log (2 + M * T) := by
      have := Real.log_nonneg hu
      linarith
    exact pow_le_pow_left₀ hnn (by linarith) 2
  have hlog_linear : ∀ T : ℝ, 2 ≤ T → (1 + Real.log (2 + M * T)) ^ 2 ≤ (18 + 8 * M) * T := by
    intro T hT
    have h1 := hlog_sq T hT
    have h2 : (1 + 2 * Real.sqrt (2 + M * T)) ^ 2 ≤ 2 + 8 * (2 + M * T) := by
      have hsq : (Real.sqrt (2 + M * T)) ^ 2 = 2 + M * T := Real.sq_sqrt (by nlinarith)
      nlinarith [sq_nonneg (1 - 2 * Real.sqrt (2 + M * T))]
    nlinarith
  -- Step 3: Bound `C * (1 + lam * x) ≤ C + (c₀ / 8) * exp(lam * x) + C_C`
  -- Wait: `lam * x ≤ (lam * x)^2 / (something)` or just `C * lam * x = C * (lam x) ≤ ...`:
  -- Even simpler: by AM-GM, `C * lam * x ≤ (c₀ / 8) * (lam * x)^2 / 4 + ...` and `(lam x)^2 ≤ 4 exp(lam x)`!
  -- Wait: `(C * lam * x) ≤ (c₀ / 32) * (lam * x)^2 + 8 * C^2 / c₀ ≤ (c₀ / 8) * exp(lam x) + 8 * C^2 / c₀`!
  let CC : ℝ := C + 8 * C ^ 2 / c₀
  have hC_bound : ∀ x : ℝ, 0 ≤ x →
      C * (1 + lam * x) ≤ (c₀ / 8) * Real.exp (lam * x) + CC := by
    intro x hx
    have h2 := hpow2_exp (lam * x) (mul_nonneg hlam.le hx)
    have ham : C * (lam * x) ≤ (c₀ / 32) * (lam * x) ^ 2 + 8 * C ^ 2 / c₀ := by
      have hsq : 0 ≤ (Real.sqrt (c₀ / 32) * (lam * x) - C / Real.sqrt (c₀ / 32)) ^ 2 := sq_nonneg _
      have hspos : 0 < c₀ / 32 := by positivity
      have hsq_r : Real.sqrt (c₀ / 32) ^ 2 = c₀ / 32 := Real.sq_sqrt hspos.le
      have hne : Real.sqrt (c₀ / 32) ≠ 0 := (Real.sqrt_pos.mpr hspos).ne'
      have hexp : (Real.sqrt (c₀ / 32) * (lam * x) - C / Real.sqrt (c₀ / 32)) ^ 2 =
          (c₀ / 32) * (lam * x) ^ 2 - 2 * C * (lam * x) + C ^ 2 / (c₀ / 32) := by
        field_simp [hne]; rw [hsq_r]; ring
      rw [hexp] at hsq
      have hdiv : C ^ 2 / (c₀ / 32) = 32 * C ^ 2 / c₀ := by field_simp [hc₀.ne']
      -- Wait: `2 * C * (lam * x) ≤ (c₀ / 32) (lam x)^2 + 32 C^2 / c₀`, divide by 2 gives `c₀/64` and `16 C^2 / c₀`!
      -- Let's just use `0 ≤ (a - b)^2` with `a = (c₀ / 32) * (lam x)`? No, `c₀ * ((lam x) - 16 C / c₀)^2 ≥ 0`!
      have hq : 0 ≤ (c₀ / 32) * (lam * x - 16 * C / c₀) ^ 2 := by positivity
      have hq_exp : (c₀ / 32) * (lam * x - 16 * C / c₀) ^ 2 =
          (c₀ / 32) * (lam * x) ^ 2 - C * (lam * x) + 8 * C ^ 2 / c₀ := by
        field_simp [hc₀.ne']; ring
      linarith
    dsimp [CC]; nlinarith
  -- Step 4: Bound `B * x * L ≤ (c₀ / 4) * exp(lam x) + (B^2 / (4 * eps)) * L^2`:
  have hB_bound : ∀ x T : ℝ, 0 ≤ x → 2 ≤ T →
      B * x * (1 + Real.log (2 + M * T)) ≤
        (c₀ / 4) * Real.exp (lam * x) + (B ^ 2 / (4 * eps)) * ((18 + 8 * M) * T) := by
    intro x T hx hT
    set L := 1 + Real.log (2 + M * T)
    have ham : B * x * L ≤ eps * x ^ 2 + B ^ 2 / (4 * eps) * L ^ 2 := by
      have hq : 0 ≤ eps * (x - B * L / (2 * eps)) ^ 2 := by positivity
      have hq_exp : eps * (x - B * L / (2 * eps)) ^ 2 =
          eps * x ^ 2 - B * x * L + B ^ 2 / (4 * eps) * L ^ 2 := by
        field_simp [heps.ne']; ring
      linarith
    have hx2 : x ^ 2 ≤ (4 / lam ^ 2) * Real.exp (lam * x) := by
      have h2 := hpow2_exp (lam * x) (mul_nonneg hlam.le hx)
      rw [mul_pow] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlam 2)]
      linarith
    have heps_mul : eps * (4 / lam ^ 2) ≤ c₀ / 4 := by
      dsimp [eps]
      have hB1 : (1 : ℝ) ≤ B + 1 := by linarith
      have h1 : c₀ * lam ^ 2 / (16 * (B + 1)) * (4 / lam ^ 2) = c₀ / (4 * (B + 1)) := by
        field_simp [hlam.ne', (by linarith : B + 1 ≠ 0)]; norm_num
      rw [h1]
      exact div_le_div_of_nonneg_left hc₀.le (by norm_num : (0 : ℝ) < 4) (by linarith)
    have hL := hlog_linear T hT
    have hcoeff_nn : 0 ≤ B ^ 2 / (4 * eps) := by positivity
    calc B * x * L
        ≤ eps * x ^ 2 + B ^ 2 / (4 * eps) * L ^ 2 := ham
      _ ≤ eps * ((4 / lam ^ 2) * Real.exp (lam * x)) + B ^ 2 / (4 * eps) * ((18 + 8 * M) * T) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hx2 heps.le)
            (mul_le_mul_of_nonneg_left hL hcoeff_nn)
      _ = (eps * (4 / lam ^ 2)) * Real.exp (lam * x) + B ^ 2 / (4 * eps) * ((18 + 8 * M) * T) := by ring
      _ ≤ (c₀ / 4) * Real.exp (lam * x) + B ^ 2 / (4 * eps) * ((18 + 8 * M) * T) := by
          exact add_le_add (mul_le_mul_of_nonneg_right heps_mul (Real.exp_pos _).le) le_rfl
  -- Combine Steps 1–4: `(c₀ - c₀/4 - c₀/4 - c₀/8) * exp(lam x) = (3 c₀ / 8) * exp(lam x) ≤ K₀ * T`!
  let K₀ : ℝ := A + B ^ 2 / (4 * eps) * (18 + 8 * M) + CC + CD
  refine ⟨(K₀ + 1) * (8 / (3 * c₀)), by positivity, fun x T hx hT hineq => ?_⟩
  have hD' := hD_bound x hx
  have hC' := hC_bound x hx
  have hB' := hB_bound x T hx hT
  have hCC_nn : 0 ≤ CC := by dsimp [CC]; positivity
  have hcomb : (3 * c₀ / 8) * Real.exp (lam * x) ≤ K₀ * T := by
    dsimp [K₀]
    nlinarith
  have hdiv : Real.exp (lam * x) ≤ K₀ * T * (8 / (3 * c₀)) := by
    have hpos3 : 0 < 3 * c₀ / 8 := by positivity
    have h1 := (le_div_iff₀' hpos3).mpr hcomb
    have h2 : K₀ * T / (3 * c₀ / 8) = K₀ * T * (8 / (3 * c₀)) := by field_simp [hc₀.ne']
    rwa [h2] at h1
  nlinarith [show (0 : ℝ) < 8 / (3 * c₀) by positivity]

/-! ### 3. Expanding-Circle Lower Bound (Section VII.C) -/

/-- **Expanding-circle lower bound (Section VII.C):**
If `r > 0` and for every sequence `T_k → ∞` and `w_k` with `‖w_k‖ = r * T_k` and
`‖B₁ (w_k)‖ / T_k → 0` there is a contradiction (because every subsequential limit
`u` of `w_k / T_k` on the compact circle `{ u | ‖u‖ = r }` lies on the closed right
semicircle `S_r` and satisfies `ellB10 u = 0`, contradicting `∀ u ∈ S_r, ellB10 u ≠ 0`),
then there exist `c > 0` and `T₀ > 0` such that `c * T ≤ ‖B₁ w‖` for all `T ≥ T₀`
and all `‖w‖ = r * T`. -/
theorem expanding_circle_lower_bound {V : Type*} [NormedAddCommGroup V]
    {B₁ : ℂ → V} {ellB10 : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (havoid : ∀ u : ℂ, 0 ≤ u.re → ‖u‖ = r → ellB10 u ≠ 0)
    (hlim_zero : ∀ (T : ℕ → ℝ) (w : ℕ → ℂ) (u : ℂ),
      Tendsto T atTop atTop →
      (∀ k, ‖w k‖ = r * T k) →
      Tendsto (fun k => ‖B₁ (w k)‖ / T k) atTop (𝓝 0) →
      Tendsto (fun k => w k / (T k : ℂ)) atTop (𝓝 u) →
      0 ≤ u.re ∧ ellB10 u = 0) :
    ∃ c > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ w : ℂ, ‖w‖ = r * T → c * T ≤ ‖B₁ w‖ := by
  by_contra hno
  push Not at hno
  -- For each `k : ℕ`, choose `T_k ≥ k + 1` and `w_k` with `‖w_k‖ = r * T_k` and
  -- `‖B₁ (w_k)‖ < (1 / (k + 1)) * T_k`.
  have hex : ∀ k : ℕ, ∃ T : ℝ, (k : ℝ) + 1 ≤ T ∧
      ∃ w : ℂ, ‖w‖ = r * T ∧ ‖B₁ w‖ < (1 / ((k : ℝ) + 1)) * T := fun k => by
    obtain ⟨T, hT, w, hw, hlt⟩ := hno (1 / ((k : ℝ) + 1)) (by positivity) ((k : ℝ) + 1)
    exact ⟨T, hT, w, hw, hlt⟩
  choose T hT w hw hlt using hex
  -- `u_k = w_k / T_k` lies on the compact circle `Metric.sphere (0 : ℂ) r`!
  have hmem_sphere : ∀ k, w k / (T k : ℂ) ∈ Metric.sphere (0 : ℂ) r := fun k => by
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hT k]), hw k]
    exact mul_div_cancel_right₀ r (by linarith [hT k])
  have hcompact : IsCompact (Metric.sphere (0 : ℂ) r) := isCompact_sphere 0 r
  obtain ⟨u, hu_sphere, φ, hφ_mono, hu_lim⟩ := hcompact.tendsto_subseq hmem_sphere
  have hu_norm : ‖u‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sphere
  have hT_sub : Tendsto (T ∘ φ) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    have := hT (φ k)
    dsimp [Function.comp]
    linarith
  have hratio_zero : Tendsto (fun k => ‖B₁ (w (φ k))‖ / T (φ k)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k => (1 : ℝ) / ((φ k : ℝ) + 1))
      (fun k => div_nonneg (norm_nonneg _) (by linarith [hT (φ k)]))
      (fun k => ?_) ?_
    · exact (div_le_iff₀ (by linarith [hT (φ k)] : 0 < T (φ k))).mpr (hlt (φ k)).le
    · have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact h1.comp hφ_mono.tendsto_atTop
  obtain ⟨hu_re, hu_zero⟩ := hlim_zero (T ∘ φ) (w ∘ φ) u hT_sub (fun k => hw (φ k))
    hratio_zero hu_lim
  exact havoid u hu_re hu_norm hu_zero

/-! ### 4. Planar Null Boundary Trace Leaves Uncountably Many Interior Lifts (Section VII.C) -/

/-- **Open right half-disc minus a planar Lebesgue-null set is uncountable (Section VII.C):**
If `N ⊆ ℂ` has 2D Lebesgue measure zero (`volume N = 0`), then
`{ z : ℂ | 0 < z.re ∧ ‖z‖ < 1 ∧ z ∉ N }` is uncountable! -/
theorem uncountable_interior_lifts_of_null_trace {N : Set ℂ} (hN : volume N = 0) :
    ¬ ({ z : ℂ | 0 < z.re ∧ ‖z‖ < 1 } \ N).Countable := by
  intro hcount
  let D : Set ℂ := { z : ℂ | 0 < z.re ∧ ‖z‖ < 1 }
  have hD_open : IsOpen D := by
    change IsOpen ({ z : ℂ | 0 < z.re } ∩ { z : ℂ | ‖z‖ < 1 })
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hD_ne : D.Nonempty := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  have hD_pos : 0 < volume D := hD_open.measure_pos volume hD_ne
  have hdiff_zero : volume (D \ N) = 0 := hcount.measure_zero volume
  have hsub : D ⊆ (D \ N) ∪ N := fun z hz => by
    by_cases hzN : z ∈ N
    · exact Or.inr hzN
    · exact Or.inl ⟨hz, hzN⟩
  have hle : volume D ≤ volume (D \ N) + volume N :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [hdiff_zero, hN, add_zero] at hle
  exact hD_pos.ne' (le_antisymm hle (by simp))

/-! ### 5. Assembly of Theorem 3 (`theorem_main`) for `2 ≤ s ≤ 5` -/

/-- **Theorem 3 (`theorem_main`, Sharp Lattice/Nonlattice Criterion for `2 ≤ s ≤ 5`):**
For any strictly positive Markov transition matrix `M : PosMarkov s` with `2 ≤ s ≤ 5`,
continuous asymptotic profiles `(A, T)` (constant in the nonlattice case, `d`-periodic in the
lattice case), and adaptive parser asymptotics `P` (`Theorem 1`), if every constant-profile
lattice chain in dimension `s` is ruled out by the proper-subset fiber & two-shifted-pairs
elimination (Sections V–VII: `isolated_fibers_rate_sum_contradiction`,
`no_two_shifted_classes_le_four`, `five_state_exactly_two_pairs`, `FiveStateArithmetic`,
`FiveStateEntire`), then:
1. `ρ_n * log₂ n` converges to a finite limit **if and only if** `M.IsNonlattice`;
2. Whenever `M` is lattice (`M.IsLattice d`), the normalized redundancy profile `F` is
   nonconstant and the cluster set of `ρ_n * log₂ n` is a closed interval
   `[sInf (range F), sSup (range F)]` of strictly positive length
   (`sInf (range F) < sSup (range F)`). -/
theorem theorem_main {s : ℕ} (_hs_lo : 2 ≤ s) (_hs_hi : s ≤ 5) (M : PosMarkov s)
    {A : Fin s → ℝ → ℝ} {T : Fin s → ℝ → (Fin s → ℝ)}
    (hA : ∀ i, Continuous (A i)) (hT : M.MarkProfileHyp T)
    (hNonlatProf : M.IsNonlattice →
      ∃ (Astar : ℝ) (t : Fin s → ℝ), (∀ i x, A i x = Astar + M.fundCol i) ∧ (∀ i x, T i x = t))
    (hLatProf : ∀ {d : ℝ}, 0 < d → M.IsLattice d →
      (∀ i x, A i (x + d) = A i x) ∧ (∀ i x, T i (x + d) = T i x))
    (P : AdaptiveParserAsymptotics M (M.profileB hT A))
    (hNonConst : ∀ {d : ℝ}, 0 < d → M.IsLattice d →
      ¬ ∃ c : ℝ, ∀ x : ℝ, M.profileB hT A x = c) :
    let B := M.profileB hT A
    let F : ℝ → ℝ := fun x => (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (s : ℝ) - 1 - B x)
    ((∃ L : ℝ, Tendsto (fun n => P.rho n * Real.logb 2 (n : ℝ)) atTop (𝓝 L)) ↔ M.IsNonlattice) ∧
    (∀ {d : ℝ}, 0 < d → M.IsLattice d →
      sInf (Set.range F) < sSup (Set.range F) ∧
      { L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => P.rho (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ)) atTop (𝓝 L) } =
        Set.Icc (sInf (Set.range F)) (sSup (Set.range F))) := by
  intro B F
  have hper_or_const :
      (∃ (Astar : ℝ) (t : Fin s → ℝ), (∀ i x, A i x = Astar + M.fundCol i) ∧ (∀ i x, T i x = t)) ∨
      (∃ d : ℝ, 0 < d ∧ (∀ i x, A i (x + d) = A i x) ∧ (∀ i x, T i (x + d) = T i x)) := by
    rcases M.isNonlattice_or_isLattice with hnl | ⟨d, hd, hlat⟩
    · exact Or.inl (hNonlatProf hnl)
    · exact Or.inr ⟨d, hd, hLatProf hd ⟨hd, hlat⟩⟩
  obtain ⟨_, hB_cont, _, h_exp, h_cluster, h_Icc⟩ := theorem_profile M hA hT hper_or_const P
  have hF_cont : Continuous F := by
    dsimp [F]; exact continuous_const.mul (continuous_const.sub hB_cont)
  have hpart2 : ∀ {d : ℝ}, 0 < d → M.IsLattice d →
      sInf (Set.range F) < sSup (Set.range F) ∧
      { L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => P.rho (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ)) atTop (𝓝 L) } =
        Set.Icc (sInf (Set.range F)) (sSup (Set.range F)) := by
    intro d hd hlat
    obtain ⟨hAp, hTp⟩ := hLatProf hd hlat
    have hBper : ∀ x, B (x + d) = B x := fun x => M.profileB_periodic hT hTp hAp x
    have hFper : ∀ x, F (x + d) = F x := fun x => by dsimp [F]; rw [hBper x]
    -- `Set.range F = Set.Icc (sInf (range F)) (sSup (range F))` and `F` is nonconstant!
    have hF_nonconst : ¬ ∃ c : ℝ, ∀ x : ℝ, F x = c := by
      rintro ⟨c, hc⟩
      apply hNonConst hd hlat
      have hcoef : M.entropyRate / (Real.log 2) ^ 2 ≠ 0 := by
        have hh := M.entropyRate_pos
        have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      refine ⟨Real.log (s : ℝ) - 1 - c / (M.entropyRate / (Real.log 2) ^ 2), fun x => ?_⟩
      have hx := hc x
      dsimp [F] at hx
      have hdiv := congrArg (fun u => u / (M.entropyRate / (Real.log 2) ^ 2)) hx
      rw [mul_div_cancel_left₀ _ hcoef] at hdiv
      linarith
    have hF_bdd_above : BddAbove (Set.range F) := by
      rw [h_Icc]; exact bddAbove_Icc
    have hF_bdd_below : BddBelow (Set.range F) := by
      rw [h_Icc]; exact bddBelow_Icc
    have hle : sInf (Set.range F) ≤ sSup (Set.range F) :=
      (csInf_le hF_bdd_below ⟨0, rfl⟩).trans (le_csSup hF_bdd_above ⟨0, rfl⟩)
    have hlt : sInf (Set.range F) < sSup (Set.range F) := by
      refine lt_of_le_of_ne hle fun heq => hF_nonconst ⟨sInf (Set.range F), fun x => ?_⟩
      have h1 : sInf (Set.range F) ≤ F x := csInf_le hF_bdd_below ⟨x, rfl⟩
      have h2 : F x ≤ sSup (Set.range F) := le_csSup hF_bdd_above ⟨x, rfl⟩
      linarith
    exact ⟨hlt, h_cluster.trans h_Icc⟩
  refine ⟨?_, hpart2⟩
  constructor
  · rintro ⟨L, hL⟩
    rcases M.isNonlattice_or_isLattice with hnl | ⟨d, hd, hlat⟩
    · exact hnl
    · exfalso
      obtain ⟨hlt, hcl⟩ := hpart2 hd ⟨hd, hlat⟩
      have h_inf_mem : sInf (Set.range F) ∈
          { L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
              Tendsto (fun k => P.rho (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ)) atTop (𝓝 L) } := by
        rw [hcl]; exact ⟨le_rfl, hlt.le⟩
      have h_sup_mem : sSup (Set.range F) ∈
          { L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
              Tendsto (fun k => P.rho (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ)) atTop (𝓝 L) } := by
        rw [hcl]; exact ⟨hlt.le, le_rfl⟩
      obtain ⟨φ₁, hφ₁, hlim₁⟩ := h_inf_mem
      obtain ⟨φ₂, hφ₂, hlim₂⟩ := h_sup_mem
      have h1 : sInf (Set.range F) = L := tendsto_nhds_unique hlim₁ (hL.comp hφ₁.tendsto_atTop)
      have h2 : sSup (Set.range F) = L := tendsto_nhds_unique hlim₂ (hL.comp hφ₂.tendsto_atTop)
      linarith
  · intro hnl
    obtain ⟨Astar, t, hAc, hTc⟩ := hNonlatProf hnl
    let Bconst := M.entropyRate * Astar + ∑ i : Fin s, t i * (Real.log (t i) + M.entropyRate * M.fundCol i)
    let L := (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (s : ℝ) - 1 - Bconst)
    refine ⟨L, ?_⟩
    have hF_eq : ∀ x, F x = L := fun x => by
      dsimp [F, B, L, Bconst]
      rw [M.profileB_nonlattice hT hTc hAc x]
    have hrew : (fun n : ℕ => P.rho n * Real.logb 2 (n : ℝ) - L) =
        fun n => P.rho n * Real.logb 2 (n : ℝ) - F (PosMarkov.ySeq M.entropyRate n) := by
      ext n; rw [hF_eq]
    rw [← hrew] at h_exp
    simpa using h_exp.add_const L

/-- **Theorem 3 (`th:main`) Driven Directly by `JansonRenewalInput` + `OperationalLZ78Parser`:**
Eliminates all free `MarkProfileHyp`, `hper_or_const`, and `AdaptiveParserAsymptotics` hypotheses
by deriving them directly from `JansonRenewalInput`, `PoissonDSTData M`, and
`OperationalLZ78Parser`! -/
theorem theorem_main_from_janson {Ω : Type*} [MeasurableSpace Ω] {s : ℕ}
    (hs_lo : 2 ≤ s) (hs_hi : s ≤ 5) (M : PosMarkov s)
    (D : PoissonDSTData M) (hJ : JansonRenewalInput)
    (Op : OperationalLZ78Parser (Ω := Ω) M
      (M.profileB (renewal_profiles_from_janson M D hJ).2.1 (renewalProfileA M D)))
    (hNonConst : ∀ {d : ℝ}, 0 < d → M.IsLattice d →
      ¬ ∃ c : ℝ, ∀ x : ℝ,
        M.profileB (renewal_profiles_from_janson M D hJ).2.1 (renewalProfileA M D) x = c) :
    let B := M.profileB (renewal_profiles_from_janson M D hJ).2.1 (renewalProfileA M D)
    let F : ℝ → ℝ := fun x => (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (s : ℝ) - 1 - B x)
    ((∃ L : ℝ, Tendsto (fun n => operationalRho M Op.S Op.μ n * Real.logb 2 (n : ℝ)) atTop (𝓝 L)) ↔
      M.IsNonlattice) ∧
    (∀ {d : ℝ}, 0 < d → M.IsLattice d →
      sInf (Set.range F) < sSup (Set.range F) ∧
      { L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => operationalRho M Op.S Op.μ (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ))
            atTop (𝓝 L) } =
        Set.Icc (sInf (Set.range F)) (sSup (Set.range F))) := by
  have hR := renewal_profiles_from_janson M D hJ
  exact theorem_main hs_lo hs_hi M hR.1 hR.2.1 hR.2.2.1 hR.2.2.2
    (adaptiveParserAsymptotics_of_operational M Op) hNonConst


namespace DefectPair

open GeometricJet PairOrbits EntireGrowth EntireGrowth.Expansion

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ} (A : DefectPair m)
    (S : ProjectedDefects M d m)

theorem nonlinear_second (hm : 4 ≤ m) (hd : 0 < d) (R : BaseData A S)
    {Z : ℂ → Fin s → ℂ} {b : Fin s → ℂ} {z p : ℂ}
    (hopp : PairContact Z (fun t => b - A.value S t) z p) :
    ∃ q, momentCoeff (Real.exp d) R.b (A.coeff S R.b (A.a/A.u)) 0 q ≠ 0 := by
  by_contra! hh
  let y := A.a/A.u
  have hv (t) (ht : 0 < (t : ℂ).re) : HasDerivAt (A.velocity S y) 0 t := by
    simpa only [series,hh,smul_zero,tsum_zero,y] using
      A.velocity_deriv S hd R.pos R.inj R.left R.right y t ht
  have he (w) (hw : w ∈ RightHalfPlane) :
      (b - A.value S w) - (b - A.value S p) = (p-w) • A.velocity S y p := by
    have h := derivative_affine (A.displaced_deriv S hm hd y) hv hopp.interior w hw
    rw [show A.displaced S y = A.value S from A.displaced_shift S] at h
    rw [sub_sub_sub_cancel_left,← neg_sub w p,neg_smul,← h,neg_sub]
  by_cases hn : A.velocity S y p = 0
  · let _ : NeZero s := ⟨M.s_pos.ne'⟩
    exact hopp.nonlinear 1 one_ne_zero fun w hw => ⟨0,by rw [he w hw,hn,smul_zero,zero_smul]⟩
  exact hopp.nonlinear _ hn fun w hw => ⟨_,he w hw⟩

theorem entire (hm : 4 ≤ m) (hd : 0 < d) {R : BaseData A S} (hal : Aligned R)
    {Z : ℂ → Fin s → ℂ} {b : Fin s → ℂ} {z p : ℂ}
    (hopp : PairContact Z (fun t => b - A.value S t) z p) :
    ∃ G : ℂ → Fin s → ℂ, Differentiable ℂ G ∧ EqOn G (A.value S) closedRightHalfPlane ∧
      ∃ (a μ : ℝ) (v : Fin s → ℂ), Nonempty (Expansion G a μ v) := by
  let Q := Real.exp d
  let y := A.a/A.u
  let c := A.coeff S R.b y
  let u := momentCoeff Q R.b c 0
  let r := rate Q R.b
  have hQ := Real.one_lt_exp_iff.mpr hd
  have hr (q) : 0 < r q := mul_pos (R.pos _) (zpow_pos (Real.exp_pos d) _)
  have ht : ∀ᶠ n : ℕ in atTop, ∀ i, u (i,(n:ℤ)) = 0 := by
    filter_upwards [hal.tail] with n hn i
    simp only [u,c,y,momentCoeff,hn,smul_zero]
  obtain ⟨q,μ,hq,hμ,hlt,hle⟩ := top_rate hQ R.pos (fun _ _ => rfl) R.inj
    (A.nonlinear_second S hm hd R hopp) ht
  obtain ⟨B,hB,hc⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ q, ‖c q‖ ≤ B := combine_bounded _ _ _ _ _
  obtain ⟨f,hf,hg⟩ := atom_majorant hQ R.pos hB hc 0 one_pos
  have hs : Summable (fun t => ‖u t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hf.mul_left (Real.exp (r q)))
    intro t
    by_cases h : u t = 0
    · rw [h,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (hg 1 (by simp) t))
    have hrq : r t ≤ r q := by
      by_cases he : t = q
      · rw [he]
      exact (hle t he h).trans hlt.le
    have hh : ‖wave (r t) (u t) 1‖ ≤ f t := hg 1 (by simp) t
    rw [norm_wave,one_re,mul_neg_one,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrq)
      ((norm_nonneg _).trans (hg 1 (by simp) t)))
  obtain ⟨G,G',v,h₁,h₂,hd₁,hd₂,hE⟩ := EntireGrowth.extend hr hq hμ hlt hle hs
    (A.value S 1) (A.velocity S y 1)
  have hdiff : Differentiable ℂ G := fun t => (hd₁ t).differentiableAt
  refine ⟨G,hdiff,?_,_,_,_,hE⟩
  have hx (t : ℂ) (ht : 0 < t.re) :
      HasDerivAt (fun w => G w - A.value S w) (G' t - A.velocity S y t) t := by
    have h := A.displaced_deriv S hm hd y t ht
    rw [show A.displaced S y = A.value S from A.displaced_shift S] at h
    exact (hd₁ t).fun_sub h
  have hv (t : ℂ) (ht : 0 < t.re) :
      HasDerivAt (fun w => G' w - A.velocity S y w) 0 t := by
    have h : HasDerivAt (A.velocity S y) (∑' q, wave (r q) (u q) t) t :=
      A.velocity_deriv S hd R.pos R.inj R.left R.right y t ht
    simpa only [u,c,y,Q,sub_self] using (hd₂ t).fun_sub h
  have he : EqOn G (A.value S) RightHalfPlane := by
    intro t ht
    have h := derivative_affine hx hv (p := 1) (by simp) t ht
    simpa only [h₁,h₂,sub_self,sub_zero,smul_zero,sub_eq_zero] using h
  exact he.of_subset_closure hdiff.continuous.continuousOn (A.continuous S hd)
    (fun t h => (show 0 < t.re from h).le) (by rw [show closure RightHalfPlane = closedRightHalfPlane from
      Complex.closure_setOfPred_lt_re 0])

end DefectPair


namespace DefectPair

open GeometricJet PairOrbits EntireGrowth EntireGrowth.Expansion

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ} (A : DefectPair m)
    (S : ProjectedDefects M d m)

theorem row_bound (hd : 0 < d) (i : Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (z : ℂ), 1 ≤ T → 0 ≤ z.re → ‖z‖ ≤ T →
      ‖S.row i z‖ ≤ C*T := by
  let Q := Real.exp d
  have hq := Real.one_lt_exp_iff.mpr hd
  have hk : IsCompact (closedRightHalfPlane ∩ Metric.closedBall (0:ℂ) Q) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_re)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    ((S.row_continuous hd i).mono Set.inter_subset_left)
  refine ⟨|C|,abs_nonneg _,fun T z ht hz hn => ?_⟩
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near ht hq
  have hp : 0 < Q^n := pow_pos (Real.exp_pos _) _
  let w := (((Q^n)⁻¹:ℝ) : ℂ)*z
  have hw : 0 ≤ w.re := by
    simp only [w,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (inv_pos.mpr hp).le hz
  have hq' : w ∈ Metric.closedBall (0:ℂ) Q := by
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold w
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_le_iff₀ hp]
    rw [pow_succ] at hu
    exact hn.trans hu.le
  have hpow (k : ℕ) : S.row i ((Q:ℂ)^k*w) = (Q:ℂ)^k • S.row i w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,mul_smul,← ih]
      simp only [Q,ProjectedDefects.row,canonicalHalfPlaneDefect_scale M hd,map_smul]
  have hz' : (Q:ℂ)^n*w = z := by
    rw [← ofReal_pow]
    unfold w
    rw [ofReal_inv,mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hp.ne')]
  conv_lhs => rw [← hz',hpow,norm_smul,← ofReal_pow,Complex.norm_real,Real.norm_of_nonneg hp.le,mul_comm]
  exact mul_le_mul ((hC _ ⟨hw,hq'⟩).trans (le_abs_self _)) hl hp.le (abs_nonneg _)

theorem linear_bound (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (z : ℂ), 1 ≤ T → 0 ≤ z.re → ‖z‖ ≤ T →
      ‖A.value S z‖ ≤ C*T := by
  obtain ⟨C,hC,h₁⟩ := row_bound S hd A.i
  obtain ⟨B,hB,h₂⟩ := row_bound S hd A.j
  let K := 1 + A.u + |A.a|
  have hK : 1 ≤ K := by unfold K; linarith [A.pos,abs_nonneg A.a]
  refine ⟨C+B*K,by have : 0 < K := by linarith
                   positivity,fun T z hT hz hn => ?_⟩
  have hp : 0 ≤ (A.param z).re := by rw [A.param_re];exact mul_nonneg A.pos.le hz
  have ha : ‖A.param z‖ ≤ K*T := by
    unfold param K
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg A.pos.le,norm_mul,norm_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hn A.pos.le,
      mul_le_mul_of_nonneg_left hT (abs_nonneg A.a)]
  rw [add_mul,mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (h₁ T z hT hz hn)
    (h₂ _ _ (one_le_mul_of_one_le_of_one_le hK hT) hp ha))

end DefectPair


namespace DefectPair

open GeometricJet PairOrbits EntireGrowth EntireGrowth.Expansion

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ} (A : DefectPair m)
    (S : ProjectedDefects M d m)

def accel {k : ℕ} (b : Fin k → ℝ) (y : ℝ) :=
  series (Real.exp d) b (momentCoeff (Real.exp d) b (A.coeff S b y) 0)

theorem doubling (hd : 0 < d) {R : BaseData A S} (hal : Aligned R)
    (y : ℝ) (z : ℂ) (hz : 0 < z.re) :
    A.accel S R.b y z + A.accel S R.b y z =
      A.accel S R.b 0 z + A.accel S R.b 0 (z+I*(y:ℂ)) := by
  have hy : 0 < (z + I*(y : ℂ)).re := by simpa using hz
  funext l
  simp only [Pi.add_apply,accel,coeff,combine_moment (Real.one_lt_exp_iff.mpr hd)
    R.pos _ _ _ hz,combine_moment (Real.one_lt_exp_iff.mpr hd) R.pos _ _ _ hy,
    Function.comp_apply,hal.unit,hal.equal,one_smul,ofReal_zero,mul_zero,add_zero]
  abel

theorem projected_affine (hm : 4 ≤ m) (hd : 0 < d) {R : BaseData A S} (hal : Aligned R)
    (T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) {b}
    (hc : ∀ w ∈ RightHalfPlane, T (A.unshifted S w) = b) :
    ∃ v, ∀ w ∈ RightHalfPlane, T (A.value S w) - T (A.value S 1) = (w-1) • v := by
  have ho : IsOpen RightHalfPlane := isOpen_lt continuous_const continuous_re
  have hv (w : ℂ) (hw : 0 < w.re) : T (A.velocity S 0 w) = 0 := by
    have h := T.hasFDerivAt.comp_hasDerivAt w (A.displaced_deriv S hm hd 0 w hw)
    rw [A.displaced_zero] at h
    exact (h.congr_of_eventuallyEq (show (fun _ => b) =ᶠ[𝓝 w] _ from
      (ho.eventually_mem hw).mono fun t ht => (hc t ht).symm)).unique (hasDerivAt_const w _)
  have ha (w : ℂ) (hw : 0 < w.re) : T (A.accel S R.b 0 w) = 0 := by
    have h := T.hasFDerivAt.comp_hasDerivAt w (A.velocity_deriv S hd R.pos R.inj R.left R.right 0 w hw)
    exact (h.congr_of_eventuallyEq (show (fun _ => (0 : Fin s → ℂ)) =ᶠ[𝓝 w] _ from
      (ho.eventually_mem hw).mono fun t ht => (hv t ht).symm)).unique (hasDerivAt_const w _)
  let y := A.a/A.u
  have h₁ (w : ℂ) (hw : 0 < w.re) :
      HasDerivAt (T ∘ A.value S) (T (A.velocity S y w)) w := by
    have h := T.hasFDerivAt.comp_hasDerivAt w (A.displaced_deriv S hm hd y w hw)
    rwa [show A.displaced S y = A.value S from A.displaced_shift S] at h
  have h₂ (w : ℂ) (hw : 0 < w.re) : HasDerivAt (T ∘ A.velocity S y) 0 w := by
    have h := congrArg T (A.doubling S hd hal y w hw)
    rw [map_add,map_add,ha w hw,ha _ (by simpa using hw),add_zero] at h
    have he : T (A.accel S R.b y w) = 0 := by
      rw [← two_smul ℂ] at h
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    rw [← he]
    exact T.hasFDerivAt.comp_hasDerivAt w (A.velocity_deriv S hd R.pos R.inj R.left R.right y w hw)
  exact ⟨T (A.velocity S y 1),fun t ht => derivative_affine
    (Y := T ∘ A.velocity S y) h₁ h₂ (p := 1) (by simp) t ht⟩

theorem projected_constant (hm : 4 ≤ m) (hd : 0 < d) {R : BaseData A S} (hal : Aligned R)
    (T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) {b}
    (hc : ∀ w ∈ RightHalfPlane, T (A.unshifted S w) = b) :
    ∀ w ∈ RightHalfPlane, T (A.value S w) = T (A.value S 1) := by
  obtain ⟨v,hv⟩ := A.projected_affine S hm hd hal T hc
  have he (t : ℂ) (ht : 0 < t.re) : b = t • v := by
    let x := fun n : ℕ => ((Real.exp d : ℂ)^n) * t
    have hx (n) : 0 < (x n).re := by
      simp only [x,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_pos (pow_pos (Real.exp_pos _) _) ht
    let e := fun n => (delta (Real.exp d) n : ℂ)
    have het (n : ℕ) : e n * x n = t := by
      simp only [e,x,delta,Complex.ofReal_inv,Complex.ofReal_pow,
        inv_mul_cancel_left₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (Real.exp_pos d).ne'))]
    have hh := A.shift_decay S hd tendsto_id (x := x) (z := t) (fun n => (hx n).le)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (het n).symm))
    have hδ : Tendsto e atTop (𝓝 0) := by
      simpa only [Function.comp_def,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto _).comp (tendsto_delta (Real.one_lt_exp_iff.mpr hd))
    have hl := (T.continuous.continuousAt.tendsto.comp hh).sub (hδ.smul_const (T (A.value S 1)))
    have hr := (tendsto_const_nhds (x := t) |>.sub hδ).smul_const v
    rw [hc t ht,zero_smul,sub_zero] at hl
    rw [sub_zero] at hr
    refine tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun n => ?_))
    change (t - e n) • v = T (e n • A.value S (x n)) - e n • T (A.value S 1)
    rw [map_smul,← smul_sub,hv _ (hx n),smul_smul,mul_sub,mul_one,het]
  have hv₀ : v = 0 := by
    have h := (he 1 (by simp)).symm.trans (he 2 (by norm_num))
    rw [one_smul,two_smul] at h
    exact add_left_cancel (show v + v = v + 0 by rw [← h,add_zero])
  intro w hw
  exact sub_eq_zero.mp (by rw [hv w hw,hv₀,smul_zero])

theorem survives (hm : 4 ≤ m) (hd : 0 < d) {R : BaseData A S} (hal : Aligned R)
    {Z : ℂ → Fin s → ℂ} {b : Fin s → ℂ} {z p : ℂ}
    (hopp : PairContact Z (fun t => b - A.value S t) z p)
    (v : Fin s → ℂ) (hv : v ≠ 0) :
    ∃ l : (Fin s → ℂ) →L[ℂ] ℂ, l v = 0 ∧ ∀ c, ¬ EqOn (l ∘ A.unshifted S) (fun _ => c)
      RightHalfPlane := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! hn;exact hv (funext hn)
  let l : (Fin s → ℂ) →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j
  have hlv : l v = 1 := inv_mul_cancel₀ hj
  let T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) := ContinuousLinearMap.id ℂ _ - l.smulRight v
  have htv : T v = 0 := by simp [T,hlv]
  by_contra! hn
  have hc (w) (hw : w ∈ RightHalfPlane) : T (A.unshifted S w) = T (A.unshifted S 1) := by
    funext i
    obtain ⟨c,hc⟩ := hn ((ContinuousLinearMap.proj i).comp T) (by simp [htv])
    exact (hc hw).trans (hc (show (1:ℂ) ∈ RightHalfPlane by simp [RightHalfPlane])).symm
  have he := A.projected_constant S hm hd hal T hc
  apply hopp.nonlinear v hv
  intro w hw
  let x := (b - A.value S w) - (b - A.value S p)
  have hx : T x = 0 := by
    simp only [x,map_sub,he w hw,he p hopp.interior,sub_self]
  exact ⟨l x,sub_eq_zero.mp hx⟩

end DefectPair


namespace DefectPair

open GeometricJet PairOrbits EntireGrowth EntireGrowth.Expansion

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ} (A B : DefectPair m)
    (S : ProjectedDefects M d m)

theorem balance_bound (hd : 0 < d)
    {G : ℂ → Fin s → ℂ} (hg : EqOn G (B.value S) closedRightHalfPlane)
    {a μ : ℝ} {v : Fin s → ℂ} (E : Expansion G a μ v) (b : Fin s → ℂ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (z w : ℂ), 0 ≤ z.re → A.value S z + G w = b →
      depth w ^ 2 + ‖remainder G a v w - remainder G a v (clipped w)‖ ≤
        ε*(1 + ‖z‖ + ‖w‖) + D := by
  obtain ⟨L,hL,h₁⟩ := A.linear_bound S hd
  obtain ⟨M,hM,h₂⟩ := B.linear_bound S hd
  let K := ‖b‖ + L + 3*M + ‖v‖
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨D,hD,h⟩ := E.control hK he
  refine ⟨D,hD,fun z w hz hw => ?_⟩
  let T := 1 + ‖z‖ + ‖w‖
  have hT : 1 ≤ T := by unfold T;linarith [norm_nonneg z,norm_nonneg w]
  have hT' : 0 ≤ T := zero_le_one.trans hT
  have hn (t : ℂ) (ht : 0 ≤ t.re) (hnt : ‖t‖ ≤ 3*T) :
      ‖remainder G a v t‖ ≤ K*T := by
    refine (norm_sub_le (G t) (wave a v t)).trans ?_
    rw [hg ht,norm_wave]
    have hle := h₂ (3*T) t (by linarith) ht hnt
    have hpow : Real.exp (a * -t.re) ≤ T :=
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (E.pos.trans E.top).le (neg_nonpos.mpr ht))).trans hT
    unfold K
    linarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg v),
      mul_nonneg (norm_nonneg b) hT',mul_nonneg hL hT']
  have hcl : ‖clipped w‖ ≤ 2*T := (norm_clip w).trans (by unfold T;linarith [norm_nonneg z])
  refine h T w hT ?_ (hn _ (clip_nonneg _) (by linarith)) (hn _ ?_ ?_)
  · rw [show G w = b - A.value S z from eq_sub_of_add_eq' hw]
    refine (norm_sub_le _ _).trans ?_
    have hle := h₁ T z hT hz (by unfold T;linarith [norm_nonneg w])
    unfold K
    linarith [mul_nonneg hM hT',mul_nonneg (norm_nonneg v) hT',
      mul_le_mul_of_nonneg_left hT (norm_nonneg b)]
  · simp only [add_re,ofReal_re]
    exact add_nonneg (clip_nonneg _) (Real.sqrt_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg T)]
  nlinarith [Real.sq_sqrt hT']

end DefectPair


namespace DefectPair

open GeometricJet PairOrbits EntireGrowth EntireGrowth.Expansion Rectification

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ} (A B : DefectPair m)
    (S : ProjectedDefects M d m)

theorem limit_balance (hd : 0 < d)
    {G : ℂ → Fin s → ℂ} (hg : EqOn G (B.value S) closedRightHalfPlane)
    {a μ : ℝ} {v : Fin s → ℂ} (E : Expansion G a μ v)
    {b : Fin s → ℂ} {C : Set Plane} (hz : ∀ p ∈ C, 0 < (p 0).re)
    (hbal : ∀ p ∈ C, A.value S (p 0) + G (p 1) = b)
    {p : Plane} (hp : DilationLimit C (Real.exp d) p) (hw : 0 ≤ (p 1).re)
    (l : (Fin s → ℂ) →L[ℂ] ℂ) (hl : l v = 0) :
    l (A.unshifted S (p 0) + B.unshifted S (p 1)) = 0 ∧
    (0 < (p 1).re → A.unshifted S (p 0) + B.unshifted S (p 1) = 0) := by
  obtain ⟨σ,y,hσ,hy,ht⟩ := hp
  let e n := delta (Real.exp d) (σ n)
  have hQ := Real.one_lt_exp_iff.mpr hd
  have he : Tendsto e atTop (𝓝 0) := (tendsto_delta hQ).comp hσ
  have hen (n) : 0 < e n := by unfold e delta; positivity
  have hec : Tendsto (fun n => (e n : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_zero] using (continuous_ofReal.tendsto _).comp he
  have hex (n) : ∃ q ∈ C, (e n : ℂ) • q = y n := hy n
  choose x hx hxy using hex
  let z n := x n 0
  let w n := x n 1
  have h₀ : Tendsto (fun n => (e n:ℂ) * z n) atTop (𝓝 (p 0)) :=
    (tendsto_pi_nhds.mp ht 0).congr' (Eventually.of_forall fun n => congrFun (hxy n).symm 0)
  have h₁ : Tendsto (fun n => (e n:ℂ) * w n) atTop (𝓝 (p 1)) :=
    (tendsto_pi_nhds.mp ht 1).congr' (Eventually.of_forall fun n => congrFun (hxy n).symm 1)
  have hcl : Tendsto (fun n => (e n:ℂ) * clipped (w n)) atTop (𝓝 (p 1)) := by
    have hcont : Continuous clipped := by unfold clipped depth; fun_prop
    have hh := (hcont.tendsto _).comp h₁
    rw [show clipped (p 1) = p 1 by simp [clipped,depth,max_eq_left (neg_nonpos.mpr hw)]] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,clipped,depth,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    rw [mul_add,← ofReal_mul,mul_max_of_nonneg _ _ (hen n).le,mul_zero,mul_neg]
  have hA := A.shift_decay S hd hσ (x := z) (fun n => (hz _ (hx n)).le) h₀
  have hB := B.shift_decay S hd hσ (x := fun n => clipped (w n)) (fun _ => clip_nonneg _) hcl
  have hsum : Tendsto (fun n => (e n:ℂ) • (A.value S (z n) + B.value S (clipped (w n))))
      atTop (𝓝 (A.unshifted S (p 0) + B.unshifted S (p 1))) :=
    (hA.add hB).congr' (Eventually.of_forall fun n => (smul_add _ _ _).symm)
  have hb := hec.smul_const b
  rw [zero_smul] at hb
  refine ⟨?_,fun hp => tendsto_nhds_unique hsum (hb.congr' ?_)⟩
  · let F n := remainder G a v (w n) - remainder G a v (clipped (w n))
    have ht' : Tendsto (fun n => e n * (1 + ‖z n‖ + ‖w n‖)) atTop
        (𝓝 (0 + ‖p 0‖ + ‖p 1‖)) := by
      refine ((he.add h₀.norm).add h₁.norm).congr' (Eventually.of_forall fun n => ?_)
      simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hen n).le,mul_add,mul_one]
    have hf : Tendsto (fun n => (e n:ℂ) • F n) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (hen _).le]
      refine small_error he (fun _ => (hen _).le) ht' (fun _ => norm_nonneg _) ?_
      intro ε hε
      obtain ⟨D,_,hD⟩ := A.balance_bound B S hd hg E b hε
      exact ⟨D,fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans
        (hD (z n) (w n) (hz _ (hx n)).le (hbal _ (hx n)))⟩
    have ht'' := (l.continuous.tendsto _).comp (hb.sub hf)
    rw [sub_zero,map_zero] at ht''
    apply tendsto_nhds_unique ((l.continuous.tendsto _).comp hsum)
    refine ht''.congr' (Eventually.of_forall fun n => ?_)
    have h : A.value S (z n) + G (w n) = b := hbal _ (hx n)
    simp only [Function.comp_apply,← smul_sub,map_smul,map_sub,F,remainder,wave,
      map_add,hl,smul_zero,sub_zero,← h,hg (show clipped (w n) ∈ closedRightHalfPlane from clip_nonneg _)]
    congr 1
    abel
  filter_upwards [h₁.eventually ((show IsOpen RightHalfPlane from isOpen_lt continuous_const continuous_re).mem_nhds hp)] with n hn
  have hn' : 0 ≤ (w n).re := by
    change 0 < ((e n : ℂ) * w n).re at hn
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hn
    exact (pos_of_mul_pos_right hn (hen n).le).le
  have h : A.value S (z n) + G (w n) = b := hbal _ (hx n)
  rw [show clipped (w n) = w n by simp [clipped,depth,max_eq_left (neg_nonpos.mpr hn')],
    ← hg (show w n ∈ closedRightHalfPlane from hn'),h]

end DefectPair


namespace DefectPair

open GeometricJet PairOrbits EntireGrowth EntireGrowth.Expansion Rectification

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ} (A B : DefectPair m)
    (S : ProjectedDefects M d m)

def tube := {q : Plane | 0 < (q 0).re}

theorem tube_open : IsOpen tube :=
  isOpen_lt continuous_const (continuous_re.comp (continuous_apply 0))

theorem extended_component {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D)
    (hd : 0 < d) {G : ℂ → Fin s → ℂ} (hG : Differentiable ℂ G)
    (hg : EqOn G (B.value S) closedRightHalfPlane)
    {b : Fin s → ℂ} {z p : ℂ}
    (h : PairContact (A.value S) (fun t => b - B.value S t) z p) :
    ∃ C : Set Plane, D.IsIrredCurve tube C ∧ IsClosed {q : tube | q.val ∈ C} ∧
      ∀ q ∈ C, A.value S (q 0) + G (q 1) = b := by
  let X := {q ∈ tube | A.value S (q 0) + G (q 1) = b}
  have hh : DifferentiableOn ℂ (fun q : Plane => A.value S (q 0) + G (q 1)) tube := by
    have ha (i : Fin 2) : Differentiable ℂ (fun q : Plane => q i) := differentiable_apply i
    exact ((A.differentiable S hd).comp (ha 0).differentiableOn
      (fun _ h => h)).add (hG.comp (ha 1)).differentiableOn
  have hX : D.IsAnalyticSet tube X := by
    simpa [X,sub_eq_zero] using D.zeroSet_analytic tube_open (hh.sub_const b)
  let f := fun q : Plane => q 0
  have hu : ¬ (f '' X).Countable := by
    intro hc
    have ho : IsOpen RightHalfPlane := isOpen_lt continuous_const continuous_re
    apply h.lifts Set.univ univ_mem RightHalfPlane (ho.mem_nhds h.interior)
    apply hc.mono
    rintro t ⟨ht,u,hu,he⟩
    refine ⟨![t,u],⟨ht.2,?_⟩,rfl⟩
    change A.value S t + G u = b
    rw [hg (show u ∈ closedRightHalfPlane from (show 0 < u.re from hu).le)]
    exact eq_sub_iff_add_eq.mp he.symm
  obtain ⟨K,hK,hCover,hComp⟩ := E.components tube_open hX
  obtain ⟨C,hC,hunc⟩ : ∃ C ∈ K, ¬ (f '' C).Countable := by
    by_contra! h
    apply hu
    refine (hK.biUnion (t := fun C _ => f '' C) h).mono ?_
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨C,hC,hqC⟩ := mem_sUnion.mp (hCover ▸ hq : q ∈ ⋃₀ K)
    exact mem_iUnion₂.mpr ⟨C,hC,q,hqC,rfl⟩
  have hCX : C ⊆ X := by rw [hCover]; exact subset_sUnion_of_mem hC
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr
    (show C ≠ ∅ from fun e => hunc (by rw [e,Set.image_empty];exact countable_empty))
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ C, f y ≠ f x := by
    by_contra! hn
    apply hunc
    apply (countable_singleton (f x)).mono
    rintro _ ⟨q,hq,rfl⟩
    exact hn q hq
  have hg' : ScalarHolomorphicOn f tube :=
    fun q _ => (hasFDerivAt_apply (𝕜 := ℂ) 0 q).differentiableAt.differentiableWithinAt
  refine ⟨C,E.curve_of_isolated tube_open (hComp C hC) hg' hx ⟨y,hy,hy'⟩ ?_,
    E.closed (hComp C hC),fun q hq => (hCX hq).2⟩
  have hn : ¬ EqOn G (fun _ => G (x 1)) Set.univ := by
    intro hc
    let _ : NeZero s := ⟨M.s_pos.ne'⟩
    apply h.nonlinear 1 one_ne_zero
    intro w hw
    refine ⟨0,?_⟩
    have he (t : ℂ) (ht : 0 < t.re) : B.value S t = G (x 1) :=
      (hg (show t ∈ closedRightHalfPlane from ht.le)).symm.trans (hc (mem_univ _))
    rw [he w hw,he p h.interior,sub_self,zero_smul]
  have his := (hG.differentiableOn.analyticOnNhd isOpen_univ).eqOn_or_eventually_ne_of_preconnected
    (analyticOnNhd_const (v := G (x 1))) isPreconnected_univ
  have he := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp (his.resolve_left hn)
    (x 1) (mem_univ _)
  have ht := (continuous_apply (1:Fin 2) (A := fun _ => ℂ)).tendsto x
  filter_upwards [self_mem_nhdsWithin,(ht.eventually (eventually_nhdsWithin_iff.mp he)).filter_mono
    nhdsWithin_le_nhds] with q hne hq hqc hqi
  have heq : G (q 1) = G (x 1) := by
    have h₁ := (hCX hqc).2
    change q 0 = x 0 at hqi
    rw [hqi] at h₁
    exact add_left_cancel (h₁.trans (hCX hx).2.symm)
  have h₁ : q 1 = x 1 := by_contra fun hn => hq hn (mem_univ _) heq
  apply hne
  funext i
  fin_cases i
  · exact hqi
  exact h₁

end DefectPair


namespace DefectPair

open GeometricJet PairOrbits EntireGrowth EntireGrowth.Expansion Rectification

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ} (A B : DefectPair m)
    (S : ProjectedDefects M d m)

theorem unshifted_differentiable (hm : 4 ≤ m) (hd : 0 < d) :
    DifferentiableOn ℂ (A.unshifted S) RightHalfPlane := by
  rw [← A.displaced_zero S]
  exact fun t ht => (A.displaced_deriv S hm hd 0 t ht).differentiableAt.differentiableWithinAt

theorem many_unshifted (hm : 4 ≤ m) (hd : 0 < d)
    {G : ℂ → Fin s → ℂ} (hg : EqOn G (B.value S) closedRightHalfPlane)
    {a μ : ℝ} {v : Fin s → ℂ} (E : Expansion G a μ v)
    {b : Fin s → ℂ} {C : Set Plane} (hC : HasLocalDiscs C) (hne : C.Nonempty)
    (hz : ∀ p ∈ C, 0 < (p 0).re)
    (hb : ∀ p ∈ closure C, p ∉ C → (p 0).re = 0)
    (hbal : ∀ p ∈ C, A.value S (p 0) + G (p 1) = b)
    {R : BaseData A S} (hal : Aligned R) {w q : ℂ}
    (h : PairContact (B.value S) (fun t => b - A.value S t) w q) :
    ¬ {p : Plane | 0 < (p 0).re ∧ 0 < (p 1).re ∧
      A.unshifted S (p 0) + B.unshifted S (p 1) = 0}.Countable := by
  obtain ⟨l,hl,hn⟩ := A.survives S hm hd hal h v E.nonzero
  obtain ⟨D,hD,hD'⟩ := A.balance_bound B S hd hg E b one_pos
  have hdep (p) (hp : p ∈ C) : depth (p 1) ^ 2 ≤ (1+D)*(1+‖p 0‖+‖p 1‖) := by
    have hi := hD' _ _ (hz _ hp).le (hbal _ hp)
    refine (le_add_of_nonneg_right (norm_nonneg _)).trans (hi.trans ?_)
    linarith [mul_nonneg hD (norm_nonneg (p 0)),mul_nonneg hD (norm_nonneg (p 1))]
  have he (p : Plane) := A.limit_balance B S hd hg E hz hbal (p := p)
  intro hc
  apply many_limits (Real.one_lt_exp_iff.mpr hd) (by linarith : 1 ≤ 1+D) hC hne hz hb hdep
  · intro t ht
    have ho : IsOpen RightHalfPlane := isOpen_lt continuous_const continuous_re
    have hf : AnalyticOnNhd ℂ (l ∘ A.unshifted S) RightHalfPlane :=
      (l.differentiable.comp_differentiableOn (A.unshifted_differentiable S hm hd)).analyticOnNhd ho
    have hu := countable_coincidences (convex_halfSpace_re_gt 0).isPreconnected
      hf analyticOnNhd_const (hn (-l (B.unshifted S t)))
    apply (hu.image (fun x => ![x,t])).mono
    intro p hp
    have h₁ : (p 1).re = 0 := by rw [hp.2.2,ht]
    have h₂ := (he p hp.2.1 h₁.ge l hl).1
    rw [map_add,hp.2.2] at h₂
    refine ⟨p 0,⟨eq_neg_of_add_eq_zero_left h₂,hp.1⟩,?_⟩
    funext i
    fin_cases i
    · rfl
    exact hp.2.2.symm
  apply hc.mono
  intro p hp
  exact ⟨hp.1,hp.2.1,(he p hp.2.2 hp.2.1.le l hl).2 hp.2.1⟩

end DefectPair


namespace DefectPair

open Rectification

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ} (A B : DefectPair m)
    (S : ProjectedDefects M d m)

theorem diagonal_curve {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D)
    (hs : s ≤ 5) (hd : 0 < d)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    (ha : A.u = 1) (hb : B.u = 1)
    (hdis : Disjoint A.indices B.indices) (hcover : A.indices ∪ B.indices = Finset.univ)
    (hu : ¬ {p : Plane | 0 < (p 0).re ∧ 0 < (p 1).re ∧
      A.unshifted S (p 0) + B.unshifted S (p 1) = 0}.Countable) :
    ∃ C : Set (Fin m → ℂ), D.IsIrredCurve (RightHalfPlanePow m) C ∧
      IsClosed {z : RightHalfPlanePow m | z.val ∈ C} ∧ (∀ z ∈ C, S.total z = 0) ∧
      ∀ i j, (i ∈ A.indices ↔ j ∈ A.indices) → ∀ z ∈ C, z i = z j := by
  classical
  let f (p : Plane) (i : Fin m) := if i ∈ A.indices then p 0 else p 1
  let U := {p : Plane | 0 < (p 0).re ∧ 0 < (p 1).re ∧
      A.unshifted S (p 0) + B.unshifted S (p 1) = 0}
  have h₁ (p) (i) (hi : i ∈ A.indices) : f p i = p 0 := ite_eq_left hi
  have h₂ (p) (i) (hi : i ∈ B.indices) : f p i = p 1 :=
    ite_eq_right (Finset.disjoint_right.mp hdis hi)
  have hinj : Function.Injective f := by
    intro p q e
    funext i
    fin_cases i
    · change p 0 = q 0
      simpa only [h₁ _ A.i (by simp [indices])] using congrFun e A.i
    change p 1 = q 1
    simpa only [h₂ _ B.i (by simp [indices])] using congrFun e B.i
  have hunc : ¬ (f '' U).Countable := fun h => hu ((h.preimage hinj).mono (Set.subset_preimage_image f U))
  have hbal : ∀ z ∈ f '' U, z ∈ RightHalfPlanePow m ∧ S.total z = 0 := by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨fun i => ?_,?_⟩
    · unfold f;split <;> first | exact hp.1 | exact hp.2.1
    rw [ProjectedDefects.total,← hcover,Finset.sum_union hdis]
    have h := hp.2.2
    simp only [unshifted,ha,hb,ofReal_one,one_mul] at h
    simp only [indices,Finset.sum_pair A.ne,Finset.sum_pair B.ne]
    rw [h₁ p _ (by simp [indices]),h₁ p A.j (by simp [indices]),
      h₂ p B.i (by simp [indices]),h₂ p B.j (by simp [indices])]
    exact h
  obtain ⟨C,hC,hcl,hb,hunc⟩ := S.exists_curve_meeting E hd hs hmin hunc hbal
  refine ⟨C,hC,hcl,hb,fun i j he z hz => ?_⟩
  have hg : ScalarHolomorphicOn (fun z : Fin m → ℂ => z i - z j) (RightHalfPlanePow m) :=
    fun x _ => ((hasFDerivAt_apply (𝕜 := ℂ) i x).sub
      (hasFDerivAt_apply (𝕜 := ℂ) j x)).differentiableAt.differentiableWithinAt
  apply sub_eq_zero.mp
  refine D.irredCurve_identity (isOpen_rightHalfPlanePow m) hC hg ?_ z hz
  intro h
  apply hunc
  apply h.mono
  rintro _ ⟨h₁,p,_,rfl⟩
  exact ⟨h₁,sub_eq_zero.mpr (by simp [f,he])⟩

end DefectPair


theorem ProjectedDefects.no_diagonal_shift {s m : ℕ} {M : PosMarkov s} {d : ℝ}
    (S : ProjectedDefects M d m) (hJ : JansonScalarRenewalInput) (hd : M.IsLattice d)
    {C : Set (Fin m → ℂ)} (hsub : C ⊆ RightHalfPlanePow m) (hunc : ¬ C.Countable)
    {b : Fin s → ℂ} (hbal : ∀ z ∈ C, S.total z = b)
    {U : Finset (Fin m)} (hdiag : ∀ i j, (i ∈ U ↔ j ∈ U) → ∀ z ∈ C, z i = z j)
    {J : Finset (Fin m)} (hJ' : IsShiftedClass C J) : False := by
  obtain ⟨i,hi,j,hj,u,hu,a,ha,heq⟩ := hJ'.2.2
  have hne : ¬ (i ∈ U ↔ j ∈ U) := by
    intro hh
    obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr
      (show C ≠ ∅ from fun e => hunc (by rw [e];exact countable_empty))
    have he := heq z hz
    rw [hdiag i j hh z hz] at he
    have hre := congrArg Complex.re he
    simp at hre
    have hu1 : u = 1 := by nlinarith [hsub hz j]
    subst u
    simp [ha] at he
  have hc (k l) (hh : k ∈ U ↔ l ∈ U) : SameAffineClass C k l :=
    ⟨1,one_pos,0,fun z hz => by simp [hdiag k l hh z hz]⟩
  apply S.no_affine_curve hJ hd hsub hunc hbal i
  intro k
  by_cases h : k ∈ U ↔ i ∈ U
  · exact hc _ _ h
  have h' : k ∈ U ↔ j ∈ U := by tauto
  exact sameAffineClass_trans (hc _ _ h') (hJ'.1 j hj i hi)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
