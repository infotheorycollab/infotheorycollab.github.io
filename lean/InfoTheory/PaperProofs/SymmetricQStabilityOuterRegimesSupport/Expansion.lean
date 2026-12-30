import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Hypercontractivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Theorem 1: Dimension-Uniform `O(q^{-2})` Expansion of `Z_q(f, c)`

Formalizes Theorem 1 (`thm:expansion`) from the manuscript:
uniformly over all dimensions `n ≥ 1`, all balanced sign functions `f : {-1, 1}^n → {-1, 1}`,
all `c ∈ (0, c_max]`, and all real `q ≥ max 2 (2 * c_max)`,
  `Z_q(f, c) = E[cosh L] - (1 / (2q)) E[L^2 cosh L] + O_{c_max}(q^{-2})`,
where `L = c ∑_i a_i X_i` and `E[cosh L] = ∏_i cosh(c a_i)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes

noncomputable section

/-- `L^p` bound for `U = q T_{c/q} f`: `‖U‖_p ≤ c √(p - 1)` for all `p ≥ 2`, `c > 0`, `q ≥ c`. -/
lemma lpNorm_U_le {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f)
    {c q p : ℝ} (hc : 0 < c) (hq : c ≤ q) (hp : 2 ≤ p) :
    lpNorm p (fun x => q * noiseOp (c / q) f x) ≤ c * Real.sqrt (p - 1) := by
  have hq_pos : 0 < q := lt_of_lt_of_le hc hq
  have hp1_pos : 0 < p - 1 := by linarith
  by_cases hregime : (p - 1) * (c / q) ^ 2 ≤ 1
  · -- Hypercontractive regime: √(p - 1) * c / q ≤ 1
    let τ : ℝ := 1 / Real.sqrt (p - 1)
    let σ : ℝ := Real.sqrt (p - 1) * (c / q)
    have hσ_nonneg : 0 ≤ σ := by positivity
    have hσ_le_one : σ ≤ 1 := by
      have hsq : σ ^ 2 ≤ 1 ^ 2 := by
        dsimp [σ]
        rw [mul_pow, Real.sq_sqrt hp1_pos.le]
        linarith
      nlinarith [sq_nonneg (σ - 1)]
    have hcomp : noiseOp (c / q) f = noiseOp τ (noiseOp σ f) := by
      funext x
      rw [noiseOp_comp]
      congr 1
      dsimp [τ, σ]
      field_simp [(Real.sqrt_pos.mpr hp1_pos).ne']
    have hscale : lpNorm p (fun x => q * noiseOp (c / q) f x) =
        q * lpNorm p (noiseOp (c / q) f) := by
      unfold lpNorm
      have h1 : expect (fun x => |q * noiseOp (c / q) f x| ^ p) =
          q ^ p * expect (fun x => |noiseOp (c / q) f x| ^ p) := by
        rw [← expect_mul_left]
        congr 1; funext x
        rw [abs_mul, abs_of_pos hq_pos, Real.mul_rpow hq_pos.le (abs_nonneg _)]
      rw [h1, Real.mul_rpow (Real.rpow_nonneg hq_pos.le p)
        (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul hq_pos.le, mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one]
    rw [hscale, hcomp]
    have hhc : lpNorm p (noiseOp τ (noiseOp σ f)) ≤ lpNorm 2 (noiseOp σ f) :=
      noiseOp_lq_le_l2 hp (by dsimp [τ]; rw [abs_of_pos (by positivity)]) (noiseOp σ f)
    -- Parseval on `noiseOp σ f` using `f̂(∅) = 0` and `‖f‖_2 = 1`
    have hl2 : lpNorm 2 (noiseOp σ f) ≤ σ := by
      rw [lpNorm_two_eq_sqrt]
      refine Real.sqrt_le_iff.mpr ⟨hσ_nonneg, ?_⟩
      rw [parseval]
      have hparseval_f : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
        rw [← parseval]
        simp_rw [sq_eq_one_of_isBalancedSign hf]
        exact expect_const 1
      have hterm : ∀ S : Finset (Fin n),
          (fourierCoeff (noiseOp σ f) S) ^ 2 ≤ σ ^ 2 * (fourierCoeff f S) ^ 2 := by
        intro S
        rw [fourierCoeff_noiseOp, mul_pow]
        by_cases hS : S = ∅
        · subst hS
          have hf0 : fourierCoeff f ∅ = 0 := by
            unfold fourierCoeff
            simp_rw [chi_empty, mul_one]
            exact hf.2
          simp [hf0]
        · have hcard : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
          have hpow : (σ ^ S.card) ^ 2 ≤ σ ^ 2 := by
            rw [← pow_mul, mul_comm]
            have h2 : (σ ^ 2) ^ S.card ≤ (σ ^ 2) ^ 1 :=
              pow_le_pow_of_le_one (sq_nonneg σ) (by nlinarith) hcard
            simpa [pow_mul] using h2
          exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      calc
        ∑ S : Finset (Fin n), (fourierCoeff (noiseOp σ f) S) ^ 2
          ≤ ∑ S : Finset (Fin n), σ ^ 2 * (fourierCoeff f S) ^ 2 :=
            Finset.sum_le_sum fun S _ => hterm S
        _ = σ ^ 2 * ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by rw [← Finset.mul_sum]
        _ = σ ^ 2 := by rw [hparseval_f, mul_one]
    calc
      q * lpNorm p (noiseOp τ (noiseOp σ f))
        ≤ q * lpNorm 2 (noiseOp σ f) := mul_le_mul_of_nonneg_left hhc hq_pos.le
      _ ≤ q * σ := mul_le_mul_of_nonneg_left hl2 hq_pos.le
      _ = c * Real.sqrt (p - 1) := by dsimp [σ]; field_simp [hq_pos.ne']
  · -- Trivial regime: `|U| ≤ q < c √(p - 1)`
    push Not at hregime
    have hq_lt : q ≤ c * Real.sqrt (p - 1) := by
      have hsq : q ^ 2 < (c * Real.sqrt (p - 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp1_pos.le]
        have h1 := mul_lt_mul_of_pos_right hregime (sq_pos_of_pos hq_pos)
        rw [one_mul] at h1
        have h2 : (p - 1) * (c / q) ^ 2 * q ^ 2 = c ^ 2 * (p - 1) := by
          field_simp [hq_pos.ne']
        linarith
      nlinarith [sq_nonneg (c * Real.sqrt (p - 1) - q), mul_nonneg hc.le (Real.sqrt_nonneg (p - 1))]
    have hhcq : |c / q| ≤ 1 := by
      rw [abs_of_pos (div_pos hc hq_pos)]
      exact (div_le_one hq_pos).mpr hq
    have hpt : ∀ x, |q * noiseOp (c / q) f x| ≤ q := by
      intro x
      rw [abs_mul, abs_of_pos hq_pos]
      have h1 := abs_noiseOp_le_one hhcq (fun y => le_of_eq (abs_eq_one_of_isBalancedSign hf y)) x
      nlinarith
    have hlp : lpNorm p (fun x => q * noiseOp (c / q) f x) ≤ q := by
      unfold lpNorm
      have h1 : expect (fun x => |q * noiseOp (c / q) f x| ^ p) ≤ q ^ p := by
        calc
          expect (fun x => |q * noiseOp (c / q) f x| ^ p)
            ≤ expect (fun _ => q ^ p) :=
              expect_mono fun x => Real.rpow_le_rpow (abs_nonneg _) (hpt x) (by linarith)
          _ = q ^ p := expect_const _
      calc
        (expect (fun x => |q * noiseOp (c / q) f x| ^ p)) ^ (1 / p)
          ≤ (q ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) h1 (by positivity)
        _ = q := by rw [← Real.rpow_mul hq_pos.le, mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one]
    exact le_trans hlp hq_lt

/-- `L^p` bound for `L = c f_1`: `‖L‖_p ≤ c √(p - 1)` for all `p ≥ 2`, `c ≥ 0`. -/
lemma lpNorm_L_le {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f)
    {c p : ℝ} (hc : 0 ≤ c) (hp : 2 ≤ p) :
    lpNorm p (linPart f c) ≤ c * Real.sqrt (p - 1) := by
  have hp1_pos : 0 < p - 1 := by linarith
  let τ : ℝ := 1 / Real.sqrt (p - 1)
  have hlin : linPart f c = noiseOp τ (fun x => c * Real.sqrt (p - 1) * degPart f 1 x) := by
    funext x
    unfold linPart
    rw [← degPart_one_eq, noiseOp_mul_left]
    unfold degPart
    rw [noiseOp_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 1),
        noiseOp τ (fun y => fourierCoeff f S * chi S y) x =
          τ * (fourierCoeff f S * chi S x) := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [noiseOp_mul_left, noiseOp_chi, hS, pow_one]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    dsimp [τ]
    field_simp [(Real.sqrt_pos.mpr hp1_pos).ne']
  rw [hlin]
  calc
    lpNorm p (noiseOp τ (fun x => c * Real.sqrt (p - 1) * degPart f 1 x))
      ≤ lpNorm 2 (fun x => c * Real.sqrt (p - 1) * degPart f 1 x) :=
        noiseOp_lq_le_l2 hp (by dsimp [τ]; rw [abs_of_pos (by positivity)]) _
    _ ≤ c * Real.sqrt (p - 1) := by
        rw [lpNorm_two_eq_sqrt]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hsq : expect (fun x => (c * Real.sqrt (p - 1) * degPart f 1 x) ^ 2) =
            (c * Real.sqrt (p - 1)) ^ 2 * expect (fun x => (degPart f 1 x) ^ 2) := by
          rw [← expect_mul_left]; congr 1; funext x; ring
        rw [hsq]
        have hdeg1 : expect (fun x => (degPart f 1 x) ^ 2) = W1 f := by
          rw [parseval, W1_eq_Wk_one]
          unfold Wk
          have hfc : ∀ S : Finset (Fin n),
              fourierCoeff (degPart f 1) S = if S.card = 1 then fourierCoeff f S else 0 := by
            intro S
            unfold fourierCoeff degPart
            simp_rw [Finset.sum_mul]
            rw [expect_sum]
            have ht : ∀ T : Finset (Fin n),
                expect (fun x => fourierCoeff f T * chi T x * chi S x) =
                  if T = S then fourierCoeff f T else 0 := by
              intro T
              have : expect (fun x => fourierCoeff f T * chi T x * chi S x) =
                  fourierCoeff f T * expect (fun x => chi T x * chi S x) := by
                rw [← expect_mul_left]; congr 1; funext x; ring
              rw [this, expect_chi_mul_chi]
              split_ifs <;> ring
            simp_rw [ht]
            rw [Finset.sum_ite_eq']
            by_cases hS : S.card = 1
            · simp [hS, fourierCoeff]
            · simp [hS]
          simp_rw [hfc]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => ?_
          split_ifs <;> simp
        rw [hdeg1]
        nlinarith [W1_le_one hf, sq_nonneg (c * Real.sqrt (p - 1))]

/-- Summability of the hypercontractive exponential-moment majorant `∑ (A √k)^k / k!`. -/
lemma summable_exp_moment_series (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun k : ℕ => (A * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ)) := by
  refine summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num) ?_
  have hN : ∃ N : ℕ, 1 ≤ N ∧ (4 * A) ^ 2 ≤ (N : ℝ) :=
    ⟨max 1 (Nat.ceil ((4 * A) ^ 2)), le_max_left _ _,
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))⟩
  rcases hN with ⟨N, hN1, hNA⟩
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  have hk1 : 1 ≤ k := le_trans hN1 hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  -- Bound `(1 + 1/k)^k ≤ 3` via `1 + x ≤ exp x`
  have h1k : ((k : ℝ) + 1) ^ k ≤ 3 * (k : ℝ) ^ k := by
    have hdiv : (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      have h1 : ((k : ℝ) + 1) / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
        have := Real.add_one_le_exp (1 / (k : ℝ))
        have heq : 1 / (k : ℝ) + 1 = ((k : ℝ) + 1) / (k : ℝ) := by field_simp [hk_pos.ne']; ring
        linarith
      calc
        (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h2 : (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ 3 := le_trans hdiv he3
    rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)] at h2
    exact h2
  have hsqrt_pow : (Real.sqrt ((k : ℝ) + 1)) ^ k ≤ 2 * (Real.sqrt (k : ℝ)) ^ k := by
    have hsq : ((Real.sqrt ((k : ℝ) + 1)) ^ k) ^ 2 ≤ (2 * (Real.sqrt (k : ℝ)) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hk1_pos.le,
          mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hk_pos.le]
      nlinarith [pow_nonneg hk_pos.le k]
    nlinarith [sq_nonneg (2 * (Real.sqrt (k : ℝ)) ^ k - (Real.sqrt ((k : ℝ) + 1)) ^ k),
      pow_nonneg (Real.sqrt_nonneg ((k : ℝ) + 1)) k, pow_nonneg (Real.sqrt_nonneg (k : ℝ)) k]
  have hA_le : 2 * A ≤ (1 / 2) * Real.sqrt ((k : ℝ) + 1) := by
    have h1 : (4 * A) ^ 2 ≤ (k : ℝ) + 1 := by
      have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have h2 : 4 * A ≤ Real.sqrt ((k : ℝ) + 1) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * A)]
      exact Real.sqrt_le_sqrt h1
    linarith
  have hnum : (A * Real.sqrt ((k : ℝ) + 1)) ^ (k + 1) ≤
      (1 / 2) * ((k : ℝ) + 1) * (A * Real.sqrt (k : ℝ)) ^ k := by
    rw [pow_succ, mul_pow, mul_pow]
    have hsq1 : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
      Real.mul_self_sqrt hk1_pos.le
    calc
      A ^ k * Real.sqrt ((k : ℝ) + 1) ^ k * (A * Real.sqrt ((k : ℝ) + 1))
        ≤ A ^ k * (2 * Real.sqrt (k : ℝ) ^ k) * (A * Real.sqrt ((k : ℝ) + 1)) := by
          gcongr
      _ = (2 * A) * Real.sqrt ((k : ℝ) + 1) * (A ^ k * Real.sqrt (k : ℝ) ^ k) := by ring
      _ ≤ ((1 / 2) * Real.sqrt ((k : ℝ) + 1)) * Real.sqrt ((k : ℝ) + 1) *
            (A ^ k * Real.sqrt (k : ℝ) ^ k) := by gcongr
      _ = (1 / 2) * (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) *
            (A ^ k * Real.sqrt (k : ℝ) ^ k) := by ring
      _ = (1 / 2) * ((k : ℝ) + 1) * (A ^ k * Real.sqrt (k : ℝ) ^ k) := by rw [hsq1]
  have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hk1_pos hfac_pos).le
  have hrhs : (1 / 2) * ((k : ℝ) + 1) * (A * Real.sqrt (k : ℝ)) ^ k /
      (((k : ℝ) + 1) * (k.factorial : ℝ)) =
      (1 / 2) * ((A * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ)) := by
    field_simp [hk1_pos.ne', hfac_pos.ne']
  linarith

/-- Uniform exponential moment bound `E[exp(B |X|)] ≤ M_exp B c_max` from hypercontractive
    `L^p` bounds `‖X‖_p ≤ c √(p - 1)`. -/
def expMomentBound (B c_max : ℝ) : ℝ :=
  1 + B * c_max + ∑' k : ℕ, (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ)

lemma expMomentBound_pos {B c_max : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c_max) :
    0 < expMomentBound B c_max := by
  unfold expMomentBound
  have htsum : 0 ≤ ∑' k : ℕ, (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ) :=
    tsum_nonneg fun k => by positivity
  linarith [mul_nonneg hB hc]

lemma expect_exp_abs_le {n : ℕ} {X : BoolCube n → ℝ} {B c c_max : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hcle : c ≤ c_max)
    (hlp : ∀ p : ℝ, 2 ≤ p → lpNorm p X ≤ c * Real.sqrt (p - 1)) :
    expect (fun x => Real.exp (B * |X x|)) ≤ expMomentBound B c_max := by
  have hsumm_x : ∀ x : BoolCube n,
      Summable (fun k : ℕ => (B * |X x|) ^ k / (k.factorial : ℝ)) := by
    intro x
    simpa [div_eq_mul_inv] using (NormedSpace.expSeries_div_summable (B * |X x|))
  have hexp_eq : ∀ x : BoolCube n,
      Real.exp (B * |X x|) = ∑' k : ℕ, (B * |X x|) ^ k / (k.factorial : ℝ) := by
    intro x
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hexp_eq]
  unfold expect
  rw [← Summable.tsum_finsetSum (fun x _ => hsumm_x x), ← tsum_mul_left]
  have hterm_le : ∀ k : ℕ,
      (2 ^ n : ℝ)⁻¹ * ∑ x : BoolCube n, (B * |X x|) ^ k / (k.factorial : ℝ) ≤
        if k = 0 then 1
        else if k = 1 then B * c_max
        else (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ) := by
    intro k
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hrew : (2 ^ n : ℝ)⁻¹ * ∑ x : BoolCube n, (B * |X x|) ^ k / (k.factorial : ℝ) =
        (B ^ k / (k.factorial : ℝ)) * expect (fun x => |X x| ^ k) := by
      unfold expect
      simp_rw [mul_pow, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hrew]
    by_cases hk0 : k = 0
    · subst hk0; simp [expect_const]
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        have h1 : expect (fun x => |X x|) ≤ lpNorm 2 X := by
          have h := lpNorm_mono (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2) X
          simpa [lpNorm] using h
        have h2 := hlp 2 le_rfl
        norm_num at h2
        nlinarith [mul_le_mul_of_nonneg_left (le_trans h1 h2) hB]
      · simp only [hk0, hk1, ↓reduceIte]
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
          have : 2 ≤ k := by omega
          exact_mod_cast this
        have hlp_k := hlp (k : ℝ) hk2
        have hexp_k : expect (fun x => |X x| ^ k) = (lpNorm (k : ℝ) X) ^ k := by
          unfold lpNorm
          rw [← Real.rpow_natCast,
              ← Real.rpow_mul (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
              one_div_mul_cancel (by linarith : (k : ℝ) ≠ 0), Real.rpow_one]
          congr 1; funext x
          exact (Real.rpow_natCast |X x| k).symm
        rw [hexp_k]
        have hpow_le : (lpNorm (k : ℝ) X) ^ k ≤ (c_max * Real.sqrt (k : ℝ)) ^ k := by
          refine pow_le_pow_left₀ (lpNorm_nonneg _ _) ?_ k
          calc
            lpNorm (k : ℝ) X ≤ c * Real.sqrt ((k : ℝ) - 1) := hlp_k
            _ ≤ c_max * Real.sqrt (k : ℝ) :=
                mul_le_mul hcle (Real.sqrt_le_sqrt (by linarith))
                  (Real.sqrt_nonneg _) (le_trans hc hcle)
        calc
          B ^ k / (k.factorial : ℝ) * (lpNorm (k : ℝ) X) ^ k
            ≤ B ^ k / (k.factorial : ℝ) * (c_max * Real.sqrt (k : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ) := by
              rw [mul_pow, mul_pow]; ring
  have hsumm_lhs : Summable (fun k : ℕ =>
      (2 ^ n : ℝ)⁻¹ * ∑ x : BoolCube n, (B * |X x|) ^ k / (k.factorial : ℝ)) :=
    (summable_sum (fun x _ => hsumm_x x)).mul_left _
  have hsumm_rhs : Summable (fun k : ℕ =>
      if k = 0 then (1 : ℝ)
      else if k = 1 then B * c_max
      else (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ)) := by
    have hs := summable_exp_moment_series (B * c_max) (mul_nonneg hB (le_trans hc hcle))
    refine (summable_congr_cofinite ?_).mp hs
    refine Set.Finite.subset (Set.finite_singleton 0 |>.union (Set.finite_singleton 1)) ?_
    intro k hk
    by_contra hnot
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hnot
    exact hk (by simp [hnot.1, hnot.2])
  have hle := Summable.tsum_le_tsum hterm_le hsumm_lhs hsumm_rhs
  refine le_trans hle ?_
  -- Bound the modified tsum by `1 + B * c_max + ∑' k, (B * c_max * √k)^k / k!`
  have hpt : ∀ k : ℕ,
      (if k = 0 then (1 : ℝ)
       else if k = 1 then B * c_max
       else (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ)) ≤
      (if k = 0 then (1 : ℝ) else 0) + (if k = 1 then B * c_max else 0) +
        (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ) := by
    intro k
    have hBc : 0 ≤ B * c_max := mul_nonneg hB (le_trans hc hcle)
    have hnn : 0 ≤ (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ) := by positivity
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp [hBc]
      · simp [hk0, hk1]
  have hs0 : Summable (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp_all)
  have hs1 : Summable (fun k : ℕ => if k = 1 then B * c_max else 0) :=
    summable_of_ne_finset_zero (s := {1}) (fun k hk => by simp_all)
  have hs2 := summable_exp_moment_series (B * c_max) (mul_nonneg hB (le_trans hc hcle))
  calc
    (∑' k : ℕ, if k = 0 then (1 : ℝ)
      else if k = 1 then B * c_max
      else (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ))
      ≤ ∑' k : ℕ, ((if k = 0 then (1 : ℝ) else 0) + (if k = 1 then B * c_max else 0) +
          (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ)) :=
        hsumm_rhs.tsum_le_tsum hpt ((hs0.add hs1).add hs2)
    _ = (∑' k : ℕ, if k = 0 then (1 : ℝ) else 0) +
        (∑' k : ℕ, if k = 1 then B * c_max else 0) +
        (∑' k : ℕ, (B * c_max * Real.sqrt (k : ℝ)) ^ k / (k.factorial : ℝ)) := by
        rw [(hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1]
    _ = expMomentBound B c_max := by
        unfold expMomentBound
        rw [tsum_ite_eq, tsum_ite_eq]

/-- Fourier coefficients of `U - L`: vanishes for `|S| ≤ 1`, equals `q (c/q)^{|S|} f̂(S)` for `|S| ≥ 2`. -/
lemma fourierCoeff_U_sub_L {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f)
    {c q : ℝ} (hq : q ≠ 0) (S : Finset (Fin n)) :
    fourierCoeff (fun x => q * noiseOp (c / q) f x - linPart f c x) S =
      if 2 ≤ S.card then q * (c / q) ^ S.card * fourierCoeff f S else 0 := by
  have hlin_fc : fourierCoeff (linPart f c) S = if S.card = 1 then c * fourierCoeff f S else 0 := by
    unfold fourierCoeff linPart
    simp_rw [← degPart_one_eq]
    have : expect (fun x => c * degPart f 1 x * chi S x) =
        c * expect (fun x => degPart f 1 x * chi S x) := by
      rw [← expect_mul_left]; congr 1; funext x; ring
    rw [this]
    unfold degPart
    simp_rw [Finset.sum_mul]
    rw [expect_sum]
    have ht : ∀ T : Finset (Fin n),
        expect (fun x => fourierCoeff f T * chi T x * chi S x) =
          if T = S then fourierCoeff f T else 0 := by
      intro T
      have : expect (fun x => fourierCoeff f T * chi T x * chi S x) =
          fourierCoeff f T * expect (fun x => chi T x * chi S x) := by
        rw [← expect_mul_left]; congr 1; funext x; ring
      rw [this, expect_chi_mul_chi]
      split_ifs <;> ring
    simp_rw [ht]
    rw [Finset.sum_ite_eq']
    by_cases hS : S.card = 1
    · simp [hS, fourierCoeff]
    · simp [hS]
  have hU_fc : fourierCoeff (fun x => q * noiseOp (c / q) f x) S =
      q * (c / q) ^ S.card * fourierCoeff f S := by
    change expect (fun x => q * noiseOp (c / q) f x * chi S x) = _
    have : expect (fun x => q * noiseOp (c / q) f x * chi S x) =
        q * expect (fun x => noiseOp (c / q) f x * chi S x) := by
      rw [← expect_mul_left]; congr 1; funext x; ring
    rw [this]
    change q * fourierCoeff (noiseOp (c / q) f) S = _
    rw [fourierCoeff_noiseOp]
    ring
  have hsub : fourierCoeff (fun x => q * noiseOp (c / q) f x - linPart f c x) S =
      fourierCoeff (fun x => q * noiseOp (c / q) f x) S - fourierCoeff (linPart f c) S := by
    unfold fourierCoeff
    simp_rw [sub_mul, expect_sub]
  rw [hsub, hU_fc, hlin_fc]
  by_cases h2 : 2 ≤ S.card
  · have h1 : S.card ≠ 1 := by omega
    simp [h2, h1]
  · simp only [h2, ↓reduceIte]
    have hle1 : S.card = 0 ∨ S.card = 1 := by omega
    rcases hle1 with h0 | h1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS0
      have hf0 : fourierCoeff f ∅ = 0 := by
        unfold fourierCoeff; simp_rw [chi_empty, mul_one]; exact hf.2
      simp [hf0]
    · simp only [h1, ↓reduceIte, pow_one]
      field_simp [hq]
      ring

/-- Equation (12): `‖U - L‖_2 ≤ c^2 / q`, `‖U - L‖_4 ≤ 3 c^2 / q`, `‖U - L - (c^2/q) f_2‖_2 ≤ c^3 / q^2`. -/
lemma ul_norm_bounds {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f)
    {c q : ℝ} (hc : 0 < c) (hq : 2 * c ≤ q) :
    lpNorm 2 (fun x => q * noiseOp (c / q) f x - linPart f c x) ≤ c ^ 2 / q ∧
    lpNorm 4 (fun x => q * noiseOp (c / q) f x - linPart f c x) ≤ 3 * c ^ 2 / q ∧
    lpNorm 2 (fun x => q * noiseOp (c / q) f x - linPart f c x - (c ^ 2 / q) * degPart f 2 x) ≤
      c ^ 3 / q ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hcq_pos : 0 < c / q := div_pos hc hq_pos
  have hcq_le : c / q ≤ 1 / 2 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
  have hparseval_f : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
    rw [← parseval]; simp_rw [sq_eq_one_of_isBalancedSign hf]; exact expect_const 1
  -- 1. L^2 bound
  have hl2 : lpNorm 2 (fun x => q * noiseOp (c / q) f x - linPart f c x) ≤ c ^ 2 / q := by
    rw [lpNorm_two_eq_sqrt]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [parseval]
    have hterm : ∀ S : Finset (Fin n),
        (fourierCoeff (fun x => q * noiseOp (c / q) f x - linPart f c x) S) ^ 2 ≤
          (c ^ 2 / q) ^ 2 * (fourierCoeff f S) ^ 2 := by
      intro S
      rw [fourierCoeff_U_sub_L hf hq_pos.ne']
      split_ifs with h2
      · rw [mul_pow]
        have hpow : (q * (c / q) ^ S.card) ^ 2 ≤ (c ^ 2 / q) ^ 2 := by
          have h1 : (c / q) ^ S.card ≤ (c / q) ^ 2 :=
            pow_le_pow_of_le_one hcq_pos.le (by linarith) h2
          have h2' : q * (c / q) ^ S.card ≤ c ^ 2 / q := by
            calc q * (c / q) ^ S.card ≤ q * (c / q) ^ 2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
              _ = c ^ 2 / q := by field_simp [hq_pos.ne']
          exact pow_le_pow_left₀ (by positivity) h2' 2
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      · simp only [zero_pow (by norm_num : 2 ≠ 0)]; positivity
    calc
      ∑ S : Finset (Fin n), (fourierCoeff (fun x => q * noiseOp (c / q) f x - linPart f c x) S) ^ 2
        ≤ ∑ S : Finset (Fin n), (c ^ 2 / q) ^ 2 * (fourierCoeff f S) ^ 2 :=
          Finset.sum_le_sum fun S _ => hterm S
      _ = (c ^ 2 / q) ^ 2 * ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by rw [← Finset.mul_sum]
      _ = (c ^ 2 / q) ^ 2 := by rw [hparseval_f, mul_one]
  -- 2. L^4 bound via hypercontractivity with τ = 1 / √3
  have hl4 : lpNorm 4 (fun x => q * noiseOp (c / q) f x - linPart f c x) ≤ 3 * c ^ 2 / q := by
    let τ : ℝ := 1 / Real.sqrt 3
    let σ : ℝ := Real.sqrt 3 * (c / q)
    have hσ_le_one : σ ≤ 1 := by
      have h3 : Real.sqrt 3 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      dsimp [σ]; nlinarith
    let h_pre : BoolCube n → ℝ := fun x =>
      q * noiseOp σ f x - linPart f (Real.sqrt 3 * c) x
    have hcomp : (fun x => q * noiseOp (c / q) f x - linPart f c x) = noiseOp τ h_pre := by
      funext x
      rw [fourier_expansion (fun y => q * noiseOp (c / q) f y - linPart f c y) x,
          noiseOp_fourier]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [fourierCoeff_U_sub_L hf hq_pos.ne']
      have hpre_fc : fourierCoeff h_pre S =
          if 2 ≤ S.card then q * σ ^ S.card * fourierCoeff f S else 0 := by
        have heq : h_pre = fun y => q * noiseOp ((Real.sqrt 3 * c) / q) f y - linPart f (Real.sqrt 3 * c) y := by
          funext y; dsimp [h_pre, σ]; rw [mul_div_assoc]
        rw [heq, fourierCoeff_U_sub_L hf hq_pos.ne']
        split_ifs
        · congr 2; dsimp [σ]; rw [mul_div_assoc]
        · rfl
      rw [hpre_fc]
      split_ifs with h2
      · have hτσ : τ * σ = c / q := by
          dsimp [τ, σ]; field_simp [hq_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        have hcoeff : q * (c / q) ^ S.card * fourierCoeff f S =
            τ ^ S.card * (q * σ ^ S.card * fourierCoeff f S) := by
          rw [← hτσ, mul_pow]; ring
        rw [hcoeff]
      · simp
    rw [hcomp]
    have hτ_le : |τ| ≤ 1 / Real.sqrt ((4 : ℝ) - 1) := by
      dsimp [τ]
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 3)]
      norm_num
    have hhc := noiseOp_lq_le_l2 (q := 4) (τ := τ) (by norm_num) hτ_le h_pre
    refine le_trans hhc ?_
    rw [lpNorm_two_eq_sqrt]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [parseval]
    have hterm : ∀ S : Finset (Fin n),
        (fourierCoeff h_pre S) ^ 2 ≤ (3 * c ^ 2 / q) ^ 2 * (fourierCoeff f S) ^ 2 := by
      intro S
      have hpre_fc : fourierCoeff h_pre S =
          if 2 ≤ S.card then q * σ ^ S.card * fourierCoeff f S else 0 := by
        have heq : h_pre = fun y => q * noiseOp ((Real.sqrt 3 * c) / q) f y - linPart f (Real.sqrt 3 * c) y := by
          funext y; dsimp [h_pre, σ]; rw [mul_div_assoc]
        rw [heq, fourierCoeff_U_sub_L hf hq_pos.ne']
        split_ifs
        · congr 2; dsimp [σ]; rw [mul_div_assoc]
        · rfl
      rw [hpre_fc]
      split_ifs with h2
      · rw [mul_pow]
        have hpow : (q * σ ^ S.card) ^ 2 ≤ (3 * c ^ 2 / q) ^ 2 := by
          have h1 : σ ^ S.card ≤ σ ^ 2 := pow_le_pow_of_le_one (by positivity) hσ_le_one h2
          have h2' : q * σ ^ S.card ≤ 3 * c ^ 2 / q := by
            calc q * σ ^ S.card ≤ q * σ ^ 2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
              _ = 3 * c ^ 2 / q := by
                dsimp [σ]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
                field_simp [hq_pos.ne']
          exact pow_le_pow_left₀ (by positivity) h2' 2
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      · simp only [zero_pow (by norm_num : 2 ≠ 0)]; positivity
    calc
      ∑ S : Finset (Fin n), (fourierCoeff h_pre S) ^ 2
        ≤ ∑ S : Finset (Fin n), (3 * c ^ 2 / q) ^ 2 * (fourierCoeff f S) ^ 2 :=
          Finset.sum_le_sum fun S _ => hterm S
      _ = (3 * c ^ 2 / q) ^ 2 * ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by rw [← Finset.mul_sum]
      _ = (3 * c ^ 2 / q) ^ 2 := by rw [hparseval_f, mul_one]
  -- 3. L^2 bound for U - L - (c^2 / q) f_2
  have hl2_3 : lpNorm 2 (fun x => q * noiseOp (c / q) f x - linPart f c x -
      (c ^ 2 / q) * degPart f 2 x) ≤ c ^ 3 / q ^ 2 := by
    rw [lpNorm_two_eq_sqrt]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [parseval]
    have hdeg2_fc : ∀ S : Finset (Fin n),
        fourierCoeff (fun x => (c ^ 2 / q) * degPart f 2 x) S =
          if S.card = 2 then (c ^ 2 / q) * fourierCoeff f S else 0 := by
      intro S
      unfold fourierCoeff degPart
      have : expect (fun x => (c ^ 2 / q) * (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = 2),
          fourierCoeff f T * chi T x) * chi S x) =
          (c ^ 2 / q) * expect (fun x => (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = 2),
          fourierCoeff f T * chi T x) * chi S x) := by
        rw [← expect_mul_left]; congr 1; funext x; ring
      rw [this]
      simp_rw [Finset.sum_mul]
      rw [expect_sum]
      have ht : ∀ T : Finset (Fin n),
          expect (fun x => fourierCoeff f T * chi T x * chi S x) =
            if T = S then fourierCoeff f T else 0 := by
        intro T
        have : expect (fun x => fourierCoeff f T * chi T x * chi S x) =
            fourierCoeff f T * expect (fun x => chi T x * chi S x) := by
          rw [← expect_mul_left]; congr 1; funext x; ring
        rw [this, expect_chi_mul_chi]
        split_ifs <;> ring
      simp_rw [ht]
      rw [Finset.sum_ite_eq']
      by_cases hS : S.card = 2
      · simp [hS, fourierCoeff]
      · simp [hS]
    have hterm : ∀ S : Finset (Fin n),
        (fourierCoeff (fun x => q * noiseOp (c / q) f x - linPart f c x -
            (c ^ 2 / q) * degPart f 2 x) S) ^ 2 ≤
          (c ^ 3 / q ^ 2) ^ 2 * (fourierCoeff f S) ^ 2 := by
      intro S
      have hsub : fourierCoeff (fun x => q * noiseOp (c / q) f x - linPart f c x -
          (c ^ 2 / q) * degPart f 2 x) S =
          fourierCoeff (fun x => q * noiseOp (c / q) f x - linPart f c x) S -
          fourierCoeff (fun x => (c ^ 2 / q) * degPart f 2 x) S := by
        unfold fourierCoeff; simp_rw [sub_mul, expect_sub]
      rw [hsub, fourierCoeff_U_sub_L hf hq_pos.ne', hdeg2_fc]
      by_cases h3 : 3 ≤ S.card
      · have h2 : 2 ≤ S.card := by omega
        have hne2 : S.card ≠ 2 := by omega
        simp only [h2, hne2, ↓reduceIte, sub_zero]
        rw [mul_pow]
        have h1 : (c / q) ^ S.card ≤ (c / q) ^ 3 := pow_le_pow_of_le_one hcq_pos.le (by linarith) h3
        have h2' : q * (c / q) ^ S.card ≤ c ^ 3 / q ^ 2 := by
          calc q * (c / q) ^ S.card ≤ q * (c / q) ^ 3 := mul_le_mul_of_nonneg_left h1 hq_pos.le
            _ = c ^ 3 / q ^ 2 := by field_simp [hq_pos.ne']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2' 2) (sq_nonneg _)
      · by_cases h2 : S.card = 2
        · simp only [h2, le_refl, ↓reduceIte]
          have heq : q * (c / q) ^ 2 * fourierCoeff f S - c ^ 2 / q * fourierCoeff f S = 0 := by
            field_simp [hq_pos.ne']; ring
          rw [heq, zero_pow (by norm_num : 2 ≠ 0)]; positivity
        · have hlt2 : ¬ 2 ≤ S.card := by omega
          simp only [hlt2, h2, ↓reduceIte, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
          positivity
    calc
      ∑ S : Finset (Fin n), (fourierCoeff (fun x => q * noiseOp (c / q) f x - linPart f c x -
          (c ^ 2 / q) * degPart f 2 x) S) ^ 2
        ≤ ∑ S : Finset (Fin n), (c ^ 3 / q ^ 2) ^ 2 * (fourierCoeff f S) ^ 2 :=
          Finset.sum_le_sum fun S _ => hterm S
      _ = (c ^ 3 / q ^ 2) ^ 2 * ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by rw [← Finset.mul_sum]
      _ = (c ^ 3 / q ^ 2) ^ 2 := by rw [hparseval_f, mul_one]
  exact ⟨hl2, hl4, hl2_3⟩

/-- Elementary bound `|log(1 + t) - (t - t^2 / 2)| ≤ (2 / 3) |t|^3` for `|t| ≤ 1 / 2`. -/
private lemma abs_log_one_add_sub_quad_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - (t - t ^ 2 / 2)| ≤ 2 / 3 * |t| ^ 3 := by
  have h1t : 0 < 1 + t := by linarith [neg_abs_le t]
  -- Compare `F(s) = log(1 + s) - (s - s^2 / 2)` with `G(s) = (2/3) s^3` on `[0, t]` or `[t, 0]`
  have hderiv : ∀ s : ℝ, |s| ≤ 1 / 2 →
      HasDerivAt (fun x => Real.log (1 + x) - (x - x ^ 2 / 2)) (s ^ 2 / (1 + s)) s := by
    intro s hs
    have h1s : 1 + s ≠ 0 := by linarith [neg_abs_le s]
    have hlog : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s :=
      ((hasDerivAt_id s).const_add 1).log h1s
    have hpoly : HasDerivAt (fun x => x - x ^ 2 / 2) (1 - 2 * s ^ 1 / 2) s :=
      (hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)
    convert hlog.sub hpoly using 1
    field_simp [h1s]; ring
  have hbound : ∀ s : ℝ, |s| ≤ 1 / 2 → |s ^ 2 / (1 + s)| ≤ 2 * s ^ 2 := by
    intro s hs
    have h1s : 1 / 2 ≤ 1 + s := by linarith [neg_abs_le s]
    rw [abs_div, abs_of_nonneg (sq_nonneg s), abs_of_pos (by linarith : 0 < 1 + s),
        div_le_iff₀ (by linarith : 0 < 1 + s)]
    nlinarith [sq_nonneg s]
  rcases le_or_gt 0 t with ht0 | ht0
  · let H : ℝ → ℝ := fun x => 2 / 3 * x ^ 3 - (Real.log (1 + x) - (x - x ^ 2 / 2))
    let K : ℝ → ℝ := fun x => 2 / 3 * x ^ 3 + (Real.log (1 + x) - (x - x ^ 2 / 2))
    have hH_deriv : ∀ s ∈ Set.Icc 0 t,
        HasDerivAt H (2 * s ^ 2 - s ^ 2 / (1 + s)) s := by
      intro s hs
      have habs : |s| ≤ 1 / 2 := by rw [abs_of_nonneg hs.1]; linarith [hs.2, abs_of_nonneg ht0]
      convert (((hasDerivAt_pow 3 s).const_mul (2 / 3)).sub (hderiv s habs)) using 1
      ring
    have hK_deriv : ∀ s ∈ Set.Icc 0 t,
        HasDerivAt K (2 * s ^ 2 + s ^ 2 / (1 + s)) s := by
      intro s hs
      have habs : |s| ≤ 1 / 2 := by rw [abs_of_nonneg hs.1]; linarith [hs.2, abs_of_nonneg ht0]
      convert (((hasDerivAt_pow 3 s).const_mul (2 / 3)).add (hderiv s habs)) using 1
      ring
    have hH : 0 ≤ H t := by
      have hmono : MonotoneOn H (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact fun s hs => (hH_deriv s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hH_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hH_deriv s hs').deriv]
          have habs : |s| ≤ 1 / 2 := by rw [abs_of_nonneg hs'.1]; linarith [hs'.2, abs_of_nonneg ht0]
          linarith [hbound s habs, le_abs_self (s ^ 2 / (1 + s))]
      have := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
      simp only [H] at this ⊢; norm_num at this; linarith
    have hK : 0 ≤ K t := by
      have hmono : MonotoneOn K (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact fun s hs => (hK_deriv s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hK_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hK_deriv s hs').deriv]
          have habs : |s| ≤ 1 / 2 := by rw [abs_of_nonneg hs'.1]; linarith [hs'.2, abs_of_nonneg ht0]
          linarith [hbound s habs, neg_abs_le (s ^ 2 / (1 + s))]
      have := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
      simp only [K] at this ⊢; norm_num at this; linarith
    rw [abs_of_nonneg ht0, abs_le]
    dsimp [H, K] at hH hK
    constructor <;> linarith
  · let H : ℝ → ℝ := fun x => -(2 / 3) * x ^ 3 - (Real.log (1 + x) - (x - x ^ 2 / 2))
    let K : ℝ → ℝ := fun x => -(2 / 3) * x ^ 3 + (Real.log (1 + x) - (x - x ^ 2 / 2))
    have hH_deriv : ∀ s ∈ Set.Icc t 0,
        HasDerivAt H (-(2 * s ^ 2) - s ^ 2 / (1 + s)) s := by
      intro s hs
      have habs : |s| ≤ 1 / 2 := by rw [abs_of_nonpos hs.2]; linarith [hs.1, abs_of_neg ht0]
      convert (((hasDerivAt_pow 3 s).const_mul (-(2 / 3))).sub (hderiv s habs)) using 1
      ring
    have hK_deriv : ∀ s ∈ Set.Icc t 0,
        HasDerivAt K (-(2 * s ^ 2) + s ^ 2 / (1 + s)) s := by
      intro s hs
      have habs : |s| ≤ 1 / 2 := by rw [abs_of_nonpos hs.2]; linarith [hs.1, abs_of_neg ht0]
      convert (((hasDerivAt_pow 3 s).const_mul (-(2 / 3))).add (hderiv s habs)) using 1
      ring
    have hH : 0 ≤ H t := by
      have hanti : AntitoneOn H (Set.Icc t 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t 0)
        · exact fun s hs => (hH_deriv s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hH_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hH_deriv s hs').deriv]
          have habs : |s| ≤ 1 / 2 := by rw [abs_of_nonpos hs'.2]; linarith [hs'.1, abs_of_neg ht0]
          linarith [hbound s habs, neg_abs_le (s ^ 2 / (1 + s))]
      have := hanti (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le) ht0.le
      simp only [H] at this ⊢; norm_num at this; linarith
    have hK : 0 ≤ K t := by
      have hanti : AntitoneOn K (Set.Icc t 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t 0)
        · exact fun s hs => (hK_deriv s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hK_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hK_deriv s hs').deriv]
          have habs : |s| ≤ 1 / 2 := by rw [abs_of_nonpos hs'.2]; linarith [hs'.1, abs_of_neg ht0]
          linarith [hbound s habs, le_abs_self (s ^ 2 / (1 + s))]
      have := hanti (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le) ht0.le
      simp only [K] at this ⊢; norm_num at this; linarith
    rw [abs_of_neg ht0, abs_le]
    dsimp [H, K] at hH hK
    have hneg3 : (-t) ^ 3 = -t ^ 3 := by ring
    rw [hneg3]
    constructor <;> linarith

/-- Elementary bound `0 ≤ exp z - 1 - z ≤ z^2 / 2` for `z ≤ 0`. -/
private lemma exp_sub_one_sub_le_half_sq {z : ℝ} (hz : z ≤ 0) :
    0 ≤ Real.exp z - 1 - z ∧ Real.exp z - 1 - z ≤ z ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp z]
  · let F : ℝ → ℝ := fun x => x ^ 2 / 2 - (Real.exp x - 1 - x)
    have hF_deriv : ∀ s : ℝ, HasDerivAt F (s - Real.exp s + 1) s := by
      intro s
      have h1 : HasDerivAt (fun x => x ^ 2 / 2) s s := by
        simpa using (hasDerivAt_pow 2 s).div_const 2
      have h2 : HasDerivAt (fun x => Real.exp x - 1 - x) (Real.exp s - 1) s :=
        ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
      convert h1.sub h2 using 1
      ring
    have hanti : AntitoneOn F (Set.Icc z 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc z 0)
      · exact fun s _ => (hF_deriv s).continuousAt.continuousWithinAt
      · exact fun s _ => (hF_deriv s).differentiableAt.differentiableWithinAt
      · intro s _
        rw [(hF_deriv s).deriv]
        linarith [Real.add_one_le_exp s]
    have := hanti (Set.left_mem_Icc.mpr hz) (Set.right_mem_Icc.mpr hz) hz
    simp only [F, Real.exp_zero] at this
    linarith

/-- Pointwise `PhiQ` comparison: for `q ≥ 2` and `|u| ≤ q`,
    `|Φ_q(u) - (cosh u - (u^2 / (2q)) cosh u)| ≤ 124 exp(2 |u|) / q^2`. -/
lemma abs_PhiQ_sub_approx_le {q u : ℝ} (hq : 2 ≤ q) (hu : |u| ≤ q) :
    |PhiQ q u - (Real.cosh u - u ^ 2 / (2 * q) * Real.cosh u)| ≤
      124 * Real.exp (2 * |u|) / q ^ 2 := by
  have hq_pos : 0 < q := by linarith
  -- First prove one-sided bound `|(1 + v/q)^q - exp v * (1 - v^2/(2q))| ≤ exp |v| / q^2 * (2/3 |v|^3 + 5 v^4)`
  have hone : ∀ v : ℝ, |v| ≤ q →
      |(1 + v / q) ^ q - Real.exp v * (1 - v ^ 2 / (2 * q))| ≤
        Real.exp |v| / q ^ 2 * (2 / 3 * |v| ^ 3 + 5 * v ^ 4) := by
    intro v hv
    by_cases hsmall : |v| ≤ q / 2
    · have ht : |v / q| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos]; linarith
      have h1v : 0 < 1 + v / q := by linarith [neg_abs_le (v / q)]
      let z := q * Real.log (1 + v / q) - v
      have hz_nonpos : z ≤ 0 := by
        have := Real.log_le_sub_one_of_pos h1v
        dsimp [z]
        have hmul := mul_le_mul_of_nonneg_left this hq_pos.le
        have hqmul : q * (1 + v / q - 1) = v := by field_simp [hq_pos.ne']; ring
        linarith
      have hR := abs_log_one_add_sub_quad_le ht
      let R := z + v ^ 2 / (2 * q)
      have hR_eq : R = q * (Real.log (1 + v / q) - (v / q - (v / q) ^ 2 / 2)) := by
        dsimp [R, z]; field_simp [hq_pos.ne']; ring
      have hR_le : |R| ≤ 2 / 3 * |v| ^ 3 / q ^ 2 := by
        rw [hR_eq, abs_mul, abs_of_pos hq_pos]
        calc
          q * |Real.log (1 + v / q) - (v / q - (v / q) ^ 2 / 2)|
            ≤ q * (2 / 3 * |v / q| ^ 3) := mul_le_mul_of_nonneg_left hR hq_pos.le
          _ = 2 / 3 * |v| ^ 3 / q ^ 2 := by
              rw [abs_div, abs_of_pos hq_pos, div_pow]; field_simp [hq_pos.ne']
      have hz_abs : |z| ≤ v ^ 2 / q := by
        have h1 : |z| ≤ v ^ 2 / (2 * q) + |R| := by
          have : z = -(v ^ 2 / (2 * q)) + R := by dsimp [R]; ring
          rw [this]
          calc |-(v ^ 2 / (2 * q)) + R| ≤ |-(v ^ 2 / (2 * q))| + |R| := abs_add_le _ _
            _ = v ^ 2 / (2 * q) + |R| := by rw [abs_neg, abs_of_nonneg (by positivity)]
        have h2 : 2 / 3 * |v| ^ 3 / q ^ 2 ≤ v ^ 2 / (2 * q) := by
          have h3 : |v| ^ 3 = v ^ 2 * |v| := by rw [pow_succ, sq_abs]
          rw [h3, div_le_div_iff₀ (sq_pos_of_pos hq_pos) (by positivity)]
          nlinarith [sq_nonneg v, mul_nonneg (sq_nonneg v) hq_pos.le]
        have hhalf : v ^ 2 / (2 * q) + v ^ 2 / (2 * q) = v ^ 2 / q := by ring
        linarith [h1, h2, hR_le, hhalf]
      have hexpz := exp_sub_one_sub_le_half_sq hz_nonpos
      have hrpow : (1 + v / q) ^ q = Real.exp v * Real.exp z := by
        rw [Real.rpow_def_of_pos h1v, ← Real.exp_add]
        congr 1; dsimp [z]; ring
      have hdiff : (1 + v / q) ^ q - Real.exp v * (1 - v ^ 2 / (2 * q)) =
          Real.exp v * ((Real.exp z - 1 - z) + R) := by
        rw [hrpow]; dsimp [R]; ring
      rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos v)]
      have hexp_le : Real.exp v ≤ Real.exp |v| := Real.exp_le_exp.mpr (le_abs_self v)
      have hz2 : z ^ 2 / 2 ≤ v ^ 4 / (2 * q ^ 2) := by
        have : z ^ 2 ≤ (v ^ 2 / q) ^ 2 := by
          rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg _) hz_abs 2
        rw [div_pow] at this
        have hv4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
        rw [hv4] at this
        have : v ^ 4 / q ^ 2 / 2 = v ^ 4 / (2 * q ^ 2) := by ring
        linarith
      calc
        Real.exp v * |Real.exp z - 1 - z + R|
          ≤ Real.exp |v| * (|Real.exp z - 1 - z| + |R|) := by
            gcongr; exact abs_add_le _ _
        _ ≤ Real.exp |v| * (v ^ 4 / (2 * q ^ 2) + 2 / 3 * |v| ^ 3 / q ^ 2) := by
            rw [abs_of_nonneg hexpz.1]
            gcongr; exact le_trans hexpz.2 hz2
        _ ≤ Real.exp |v| / q ^ 2 * (2 / 3 * |v| ^ 3 + 5 * v ^ 4) := by
            have : Real.exp |v| * (v ^ 4 / (2 * q ^ 2) + 2 / 3 * |v| ^ 3 / q ^ 2) =
                Real.exp |v| / q ^ 2 * (2 / 3 * |v| ^ 3 + (1 / 2) * v ^ 4) := by
              field_simp [hq_pos.ne']; ring
            rw [this]
            gcongr
            nlinarith [pow_nonneg (sq_nonneg v) 2, show (v ^ 2) ^ 2 = v ^ 4 by ring]
    · -- Large `|v|`: `q / 2 < |v| ≤ q`
      push Not at hsmall
      have h1v : 0 ≤ 1 + v / q := by
        have := neg_abs_le v
        have : -1 ≤ v / q := by rw [le_div_iff₀ hq_pos]; linarith
        linarith
      have hrpow_le : (1 + v / q) ^ q ≤ Real.exp v := by
        have h1 : 1 + v / q ≤ Real.exp (v / q) := by linarith [Real.add_one_le_exp (v / q)]
        calc
          (1 + v / q) ^ q ≤ (Real.exp (v / q)) ^ q :=
            Real.rpow_le_rpow h1v h1 hq_pos.le
          _ = Real.exp (v / q * q) := (Real.exp_mul (v / q) q).symm
          _ = Real.exp v := by rw [div_mul_cancel₀ _ hq_pos.ne']
      have hdist : |(1 + v / q) ^ q - Real.exp v * (1 - v ^ 2 / (2 * q))| ≤
          Real.exp |v| * (1 + v ^ 2 / (2 * q)) := by
        have hnn : 0 ≤ (1 + v / q) ^ q := Real.rpow_nonneg h1v q
        have hexp_le : Real.exp v ≤ Real.exp |v| := Real.exp_le_exp.mpr (le_abs_self v)
        rw [abs_le]
        constructor
        · have : Real.exp v * (1 - v ^ 2 / (2 * q)) ≤ Real.exp v * (1 + v ^ 2 / (2 * q)) := by
            gcongr; linarith [show 0 ≤ v ^ 2 / (2 * q) by positivity]
          nlinarith [Real.exp_pos v, Real.exp_pos |v|]
        · nlinarith [Real.exp_pos v, Real.exp_pos |v|, show 0 ≤ v ^ 2 / (2 * q) by positivity]
      have hlarge : 1 + v ^ 2 / (2 * q) ≤ 5 * v ^ 4 / q ^ 2 := by
        have h4 : q ^ 2 < 4 * v ^ 2 := by
          have : (q / 2) ^ 2 < |v| ^ 2 := pow_lt_pow_left₀ hsmall (by positivity) (by norm_num)
          rw [sq_abs] at this; linarith
        have h16 : q ^ 4 < 16 * v ^ 4 := by
          have := pow_lt_pow_left₀ h4 (by positivity) (by norm_num : 2 ≠ 0)
          nlinarith [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (4 * v ^ 2) ^ 2 = 16 * v ^ 4 by ring]
        -- Since `q ≥ 2`, `v^2 / (2q) = q * v^2 / (2 q^2) ≤ (q^2 / 2) * v^2 / (2 q^2) = v^2 / 4`?
        -- Better: `1 ≤ 16 v^4 / q^4 ≤ 4 v^4 / q^2` (since `q^2 ≥ 4`) and `v^2 / (2q) ≤ 2 v^4 / q^3 ≤ v^4 / q^2`!
        have hterm1 : 1 ≤ 4 * v ^ 4 / q ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hq_pos)]
          have hq2' : 4 ≤ q ^ 2 := by nlinarith
          have hq4 : 4 * q ^ 2 ≤ q ^ 4 := by
            have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
            rw [this]; nlinarith [sq_nonneg q]
          linarith
        have hterm2 : v ^ 2 / (2 * q) ≤ v ^ 4 / q ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hq_pos)]
          have hv4 : v ^ 4 = v ^ 2 * v ^ 2 := by ring
          rw [hv4]
          nlinarith [sq_nonneg v, mul_nonneg (sq_nonneg v) hq_pos.le]
        have hsum : 4 * v ^ 4 / q ^ 2 + v ^ 4 / q ^ 2 = 5 * v ^ 4 / q ^ 2 := by ring
        linarith
      calc
        |(1 + v / q) ^ q - Real.exp v * (1 - v ^ 2 / (2 * q))|
          ≤ Real.exp |v| * (1 + v ^ 2 / (2 * q)) := hdist
        _ ≤ Real.exp |v| * (5 * v ^ 4 / q ^ 2) := mul_le_mul_of_nonneg_left hlarge (Real.exp_pos _).le
        _ ≤ Real.exp |v| / q ^ 2 * (2 / 3 * |v| ^ 3 + 5 * v ^ 4) := by
            have : Real.exp |v| * (5 * v ^ 4 / q ^ 2) = Real.exp |v| / q ^ 2 * (5 * v ^ 4) := by ring
            rw [this]
            gcongr
            linarith [show 0 ≤ 2 / 3 * |v| ^ 3 by positivity]
  -- Average `v = u` and `v = -u`
  have h1 := hone u hu
  have h2 := hone (-u) (by rwa [abs_neg])
  have havg : PhiQ q u - (Real.cosh u - u ^ 2 / (2 * q) * Real.cosh u) =
      (((1 + u / q) ^ q - Real.exp u * (1 - u ^ 2 / (2 * q))) +
       ((1 + (-u) / q) ^ q - Real.exp (-u) * (1 - (-u) ^ 2 / (2 * q)))) / 2 := by
    unfold PhiQ
    rw [Real.cosh_eq, neg_div, ← sub_eq_add_neg]
    ring
  rw [havg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |((1 + u / q) ^ q - Real.exp u * (1 - u ^ 2 / (2 * q))) +
      ((1 + (-u) / q) ^ q - Real.exp (-u) * (1 - (-u) ^ 2 / (2 * q)))| / 2 ≤
      Real.exp |u| / q ^ 2 * (2 / 3 * |u| ^ 3 + 5 * u ^ 4) := by
    have h2' : |(1 + (-u) / q) ^ q - Real.exp (-u) * (1 - (-u) ^ 2 / (2 * q))| ≤
        Real.exp |u| / q ^ 2 * (2 / 3 * |u| ^ 3 + 5 * u ^ 4) := by
      have hu4 : (-u) ^ 4 = u ^ 4 := by ring
      simpa [abs_neg, neg_sq, hu4] using h2
    linarith [abs_add_le ((1 + u / q) ^ q - Real.exp u * (1 - u ^ 2 / (2 * q)))
      ((1 + (-u) / q) ^ q - Real.exp (-u) * (1 - (-u) ^ 2 / (2 * q)))]
  -- Bound `2/3 |u|^3 + 5 u^4 ≤ 124 exp |u|` via `t^3 ≤ 6 exp t` and `t^4 ≤ 24 exp t`
  have ht3 : |u| ^ 3 ≤ 6 * Real.exp |u| := by
    have h := Real.pow_div_factorial_le_exp |u| (abs_nonneg u) 3
    norm_num [Nat.factorial] at h
    linarith
  have ht4 : u ^ 4 ≤ 24 * Real.exp |u| := by
    have h := Real.pow_div_factorial_le_exp |u| (abs_nonneg u) 4
    norm_num [Nat.factorial] at h
    have hu4 : |u| ^ 4 = u ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hu4] at h
    linarith
  calc
    |((1 + u / q) ^ q - Real.exp u * (1 - u ^ 2 / (2 * q))) +
        ((1 + (-u) / q) ^ q - Real.exp (-u) * (1 - (-u) ^ 2 / (2 * q)))| / 2
      ≤ Real.exp |u| / q ^ 2 * (2 / 3 * |u| ^ 3 + 5 * u ^ 4) := htri
    _ ≤ Real.exp |u| / q ^ 2 * (124 * Real.exp |u|) := by
        gcongr; linarith
    _ = 124 * Real.exp (2 * |u|) / q ^ 2 := by
        rw [two_mul, Real.exp_add]; ring

/-- Antipodal cancellation of the level-2 term: `E[f_2 sinh L] = 0` for every `f`. -/
lemma expect_degPart_two_mul_sinh_linPart {n : ℕ} (f : BoolCube n → ℝ) (c : ℝ) :
    expect (fun x => degPart f 2 x * Real.sinh (linPart f c x)) = 0 := by
  have hanti : expect (fun x => degPart f 2 x * Real.sinh (linPart f c x)) =
      -expect (fun x => degPart f 2 x * Real.sinh (linPart f c x)) := by
    conv_lhs => rw [← expect_antipodal]
    rw [← expect_neg]
    congr 1; funext x
    have hdeg2 : degPart f 2 (fun i => !(x i)) = degPart f 2 x := by
      unfold degPart
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [chi_antipodal, hS]
      norm_num
    have hlin : linPart f c (fun i => !(x i)) = -linPart f c x := by
      unfold linPart
      simp_rw [bitSign_not, mul_neg, Finset.sum_neg_distrib, mul_neg]
    rw [hdeg2, hlin, Real.sinh_neg]
    ring
  linarith

/-- Second-order remainder for `cosh`:
    `|cosh b - cosh a - (b - a) sinh a| ≤ (b - a)^2 / 2 * (exp |a| + exp |b|)`. -/
private lemma abs_cosh_sub_linear_le (a b : ℝ) :
    |Real.cosh b - Real.cosh a - (b - a) * Real.sinh a| ≤
      (b - a) ^ 2 / 2 * (Real.exp |a| + Real.exp |b|) := by
  by_cases hab : b = a
  · subst hab; simp
  · let F : ℝ → ℝ := fun t => Real.cosh (a + t * (b - a)) - Real.cosh a - t * (b - a) * Real.sinh a
    let G : ℝ → ℝ := fun t => t ^ 2
    have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt F ((b - a) * (Real.sinh (a + t * (b - a)) - Real.sinh a)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => a + s * (b - a)) (b - a) t := by
        simpa [one_mul] using ((hasDerivAt_id t).mul_const (b - a)).const_add a
      have h2 : HasDerivAt (fun s => Real.cosh (a + s * (b - a)))
          (Real.sinh (a + t * (b - a)) * (b - a)) t :=
        (Real.hasDerivAt_cosh _).comp t h1
      have h3 : HasDerivAt (fun s => s * (b - a) * Real.sinh a) ((b - a) * Real.sinh a) t := by
        simpa [one_mul] using ((hasDerivAt_id t).mul_const (b - a)).mul_const (Real.sinh a)
      convert (h2.sub (hasDerivAt_const t (Real.cosh a))).sub h3 using 1
      ring
    have hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (2 * t) t := by
      intro t _
      simpa using hasDerivAt_pow 2 t
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F _ (by norm_num : (0 : ℝ) < 1)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
      (fun t ht => hF t (Set.Ioo_subset_Icc_self ht))
      G _ (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
      (fun t ht => hG t (Set.Ioo_subset_Icc_self ht))
    have hF0 : F 0 = 0 := by simp [F]
    have hG0 : G 0 = 0 := by simp [G]
    have hG1 : G 1 = 1 := by simp [G]
    rw [hF0, hG0, hG1, sub_zero, sub_zero, one_mul] at hratio
    -- Apply MVT to `sinh` between `a` and `a + c * (b - a)`
    have hsinh : ∃ ξ : ℝ, |ξ| ≤ max |a| |b| ∧
        Real.sinh (a + c * (b - a)) - Real.sinh a = c * (b - a) * Real.cosh ξ := by
      rcases lt_or_gt_of_ne (Ne.symm hab) with hlt | hgt
      · have hlt' : a < a + c * (b - a) := by nlinarith [hc.1]
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hlt'
          Real.continuous_sinh.continuousOn
          (fun x _ => Real.hasDerivAt_sinh x)
        refine ⟨ξ, ?_, ?_⟩
        · have hξ_le : ξ ≤ b := by nlinarith [hξ.2, hc.2]
          rw [abs_le]
          constructor
          · linarith [neg_abs_le a, le_max_left |a| |b|, hξ.1]
          · linarith [le_abs_self b, le_max_right |a| |b|, hξ_le]
        · have hne : a + c * (b - a) - a ≠ 0 := by linarith
          rw [eq_div_iff hne] at hslope
          linarith
      · have hlt' : a + c * (b - a) < a := by nlinarith [hc.1]
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hlt'
          Real.continuous_sinh.continuousOn
          (fun x _ => Real.hasDerivAt_sinh x)
        refine ⟨ξ, ?_, ?_⟩
        · have hξ_ge : b ≤ ξ := by nlinarith [hξ.1, hc.2]
          rw [abs_le]
          constructor
          · linarith [neg_abs_le b, le_max_right |a| |b|, hξ_ge]
          · linarith [le_abs_self a, le_max_left |a| |b|, hξ.2]
        · have hne : a - (a + c * (b - a)) ≠ 0 := by linarith
          rw [eq_div_iff hne] at hslope
          linarith
    rcases hsinh with ⟨ξ, hξ_abs, hξ_eq⟩
    have hc0 : 2 * c ≠ 0 := by linarith [hc.1]
    have hF1 : F 1 = (b - a) ^ 2 / 2 * Real.cosh ξ := by
      have h1 : 2 * c * F 1 = (b - a) * (c * (b - a) * Real.cosh ξ) := by
        rw [← hξ_eq]; linarith [hratio]
      have h2 : 2 * c * F 1 = 2 * c * ((b - a) ^ 2 / 2 * Real.cosh ξ) := by linarith
      exact mul_left_cancel₀ hc0 h2
    have hF1_eq : F 1 = Real.cosh b - Real.cosh a - (b - a) * Real.sinh a := by
      simp [F]
    rw [← hF1_eq, hF1, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.cosh_pos ξ)]
    have hcosh_le : Real.cosh ξ ≤ Real.exp |a| + Real.exp |b| := by
      have h1 : Real.cosh ξ ≤ Real.exp |ξ| := by
        rw [Real.cosh_eq]
        have ha1 : Real.exp ξ ≤ Real.exp |ξ| := Real.exp_le_exp.mpr (le_abs_self ξ)
        have ha2 : Real.exp (-ξ) ≤ Real.exp |ξ| := Real.exp_le_exp.mpr (neg_le_abs ξ)
        linarith
      have h2 : Real.exp |ξ| ≤ Real.exp (max |a| |b|) := Real.exp_le_exp.mpr hξ_abs
      rcases le_total |a| |b| with h | h
      · rw [max_eq_right h] at h2; linarith [Real.exp_pos |a|]
      · rw [max_eq_left h] at h2; linarith [Real.exp_pos |b|]
    exact mul_le_mul_of_nonneg_left hcosh_le (by positivity)

/-- Lipschitz bound for `η(x) = x^2 cosh x`:
    `|b^2 cosh b - a^2 cosh a| ≤ 4 |b - a| (exp(2|a|) + exp(2|b|))`. -/
private lemma abs_sq_cosh_sub_le (a b : ℝ) :
    |b ^ 2 * Real.cosh b - a ^ 2 * Real.cosh a| ≤
      4 * |b - a| * (Real.exp (2 * |a|) + Real.exp (2 * |b|)) := by
  let η : ℝ → ℝ := fun x => x ^ 2 * Real.cosh x
  let η' : ℝ → ℝ := fun x => 2 * x * Real.cosh x + x ^ 2 * Real.sinh x
  have hη : ∀ x : ℝ, HasDerivAt η (η' x) x := by
    intro x
    convert ((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_cosh x)) using 1
    dsimp [η']; ring
  have hη'_le : ∀ ξ : ℝ, |η' ξ| ≤ 4 * Real.exp (2 * |ξ|) := by
    intro ξ
    have hcosh : Real.cosh ξ ≤ Real.exp |ξ| := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (le_abs_self ξ), Real.exp_le_exp.mpr (neg_le_abs ξ)]
    have hsinh : |Real.sinh ξ| ≤ Real.exp |ξ| := by
      rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := Real.exp_le_exp.mpr (le_abs_self ξ)
      have h2 := Real.exp_le_exp.mpr (neg_le_abs ξ)
      have h3 := Real.exp_pos ξ
      have h4 := Real.exp_pos (-ξ)
      rw [div_le_iff₀ (by norm_num), abs_le]
      constructor <;> linarith
    have htri : |η' ξ| ≤ (2 * |ξ| + ξ ^ 2) * Real.exp |ξ| := by
      dsimp [η']
      calc
        |2 * ξ * Real.cosh ξ + ξ ^ 2 * Real.sinh ξ|
          ≤ |2 * ξ * Real.cosh ξ| + |ξ ^ 2 * Real.sinh ξ| := abs_add_le _ _
        _ = 2 * |ξ| * Real.cosh ξ + ξ ^ 2 * |Real.sinh ξ| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (Real.cosh_pos ξ), abs_of_nonneg (sq_nonneg ξ)]
        _ ≤ 2 * |ξ| * Real.exp |ξ| + ξ ^ 2 * Real.exp |ξ| := by gcongr
        _ = (2 * |ξ| + ξ ^ 2) * Real.exp |ξ| := by ring
    have hpoly : 2 * |ξ| + ξ ^ 2 ≤ 4 * Real.exp |ξ| := by
      have h := Real.sum_le_exp_of_nonneg (abs_nonneg ξ) 3
      simp [Finset.sum_range_succ, Nat.factorial, sq_abs] at h
      linarith [abs_nonneg ξ, sq_nonneg ξ]
    calc
      |η' ξ| ≤ (2 * |ξ| + ξ ^ 2) * Real.exp |ξ| := htri
      _ ≤ (4 * Real.exp |ξ|) * Real.exp |ξ| := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = 4 * Real.exp (2 * |ξ|) := by rw [two_mul, Real.exp_add]; ring
  by_cases hab : a = b
  · subst hab; simp
  · have hmvt : ∃ ξ : ℝ, |ξ| ≤ max |a| |b| ∧ η b - η a = (b - a) * η' ξ := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope η η' hlt
          (fun x _ => (hη x).continuousAt.continuousWithinAt) (fun x _ => hη x)
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_le]
          constructor
          · linarith [neg_abs_le a, le_max_left |a| |b|, hξ.1]
          · linarith [le_abs_self b, le_max_right |a| |b|, hξ.2]
        · rw [eq_div_iff (by linarith)] at hslope; linarith
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope η η' hgt
          (fun x _ => (hη x).continuousAt.continuousWithinAt) (fun x _ => hη x)
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_le]
          constructor
          · linarith [neg_abs_le b, le_max_right |a| |b|, hξ.1]
          · linarith [le_abs_self a, le_max_left |a| |b|, hξ.2]
        · rw [eq_div_iff (by linarith)] at hslope; linarith
    rcases hmvt with ⟨ξ, hξ_abs, hξ_eq⟩
    change |η b - η a| ≤ _
    rw [hξ_eq, abs_mul]
    have hexp_le : Real.exp (2 * |ξ|) ≤ Real.exp (2 * |a|) + Real.exp (2 * |b|) := by
      have h1 : Real.exp (2 * |ξ|) ≤ Real.exp (2 * max |a| |b|) :=
        Real.exp_le_exp.mpr (by linarith)
      rcases le_total |a| |b| with h | h
      · rw [max_eq_right h] at h1; linarith [Real.exp_pos (2 * |a|)]
      · rw [max_eq_left h] at h1; linarith [Real.exp_pos (2 * |b|)]
    calc
      |b - a| * |η' ξ| ≤ |b - a| * (4 * Real.exp (2 * |ξ|)) :=
        mul_le_mul_of_nonneg_left (hη'_le ξ) (abs_nonneg _)
      _ ≤ |b - a| * (4 * (Real.exp (2 * |a|) + Real.exp (2 * |b|))) := by gcongr
      _ = 4 * |b - a| * (Real.exp (2 * |a|) + Real.exp (2 * |b|)) := by ring

/-- **Theorem 1 (`thm:expansion`)**: Dimension-uniform `O(q^{-2})` expansion of `Z_q(f, c)`. -/
theorem thm_expansion (c_max : ℝ) (hc_max : 0 < c_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
        ∀ (c q : ℝ), 0 < c → c ≤ c_max → max 2 (2 * c_max) ≤ q →
          |Zq f c q - (expect (fun x => Real.cosh (linPart f c x)) -
            (1 / (2 * q)) * expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x)))| ≤
            C / q ^ 2 ∧
          expect (fun x => Real.cosh (linPart f c x)) = ∏ i : Fin n, Real.cosh (c * deg1Coeff f i) := by
  let M2 := expMomentBound 2 c_max
  let M4 := expMomentBound 4 c_max
  have hM2_pos : 0 < M2 := expMomentBound_pos (by norm_num) hc_max.le
  have hM4_pos : 0 < M4 := expMomentBound_pos (by norm_num) hc_max.le
  let C : ℝ := 124 * M2 + c_max ^ 3 * Real.sqrt M2 + 9 * c_max ^ 4 * Real.sqrt M2 +
    4 * c_max ^ 2 * Real.sqrt M4
  refine ⟨C, by positivity, fun n _ f hf c q hc hcle hq => ?_⟩
  have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
  have hq2c : 2 * c ≤ q := le_trans (by linarith) (le_trans (le_max_right _ _) hq)
  have hq_pos : 0 < q := by linarith
  let U : BoolCube n → ℝ := fun x => q * noiseOp (c / q) f x
  let L : BoolCube n → ℝ := linPart f c
  have hU_lp : ∀ p : ℝ, 2 ≤ p → lpNorm p U ≤ c * Real.sqrt (p - 1) :=
    fun p hp => lpNorm_U_le hf hc (by linarith) hp
  have hL_lp : ∀ p : ℝ, 2 ≤ p → lpNorm p L ≤ c * Real.sqrt (p - 1) :=
    fun p hp => lpNorm_L_le hf hc.le hp
  have hU_exp2 : expect (fun x => Real.exp (2 * |U x|)) ≤ M2 :=
    expect_exp_abs_le (by norm_num) hc.le hcle hU_lp
  have hL_exp2 : expect (fun x => Real.exp (2 * |L x|)) ≤ M2 :=
    expect_exp_abs_le (by norm_num) hc.le hcle hL_lp
  have hU_exp4 : expect (fun x => Real.exp (4 * |U x|)) ≤ M4 :=
    expect_exp_abs_le (by norm_num) hc.le hcle hU_lp
  have hL_exp4 : expect (fun x => Real.exp (4 * |L x|)) ≤ M4 :=
    expect_exp_abs_le (by norm_num) hc.le hcle hL_lp
  have hU_l2_exp1 : lpNorm 2 (fun x => Real.exp |U x|) ≤ Real.sqrt M2 := by
    rw [lpNorm_two_eq_sqrt]
    refine Real.sqrt_le_sqrt ?_
    have : ∀ x, (Real.exp |U x|) ^ 2 = Real.exp (2 * |U x|) := fun x => by
      rw [sq, ← Real.exp_add, two_mul]
    simp_rw [this]; exact hU_exp2
  have hL_l2_exp1 : lpNorm 2 (fun x => Real.exp |L x|) ≤ Real.sqrt M2 := by
    rw [lpNorm_two_eq_sqrt]
    refine Real.sqrt_le_sqrt ?_
    have : ∀ x, (Real.exp |L x|) ^ 2 = Real.exp (2 * |L x|) := fun x => by
      rw [sq, ← Real.exp_add, two_mul]
    simp_rw [this]; exact hL_exp2
  have hU_l2_exp2 : lpNorm 2 (fun x => Real.exp (2 * |U x|)) ≤ Real.sqrt M4 := by
    rw [lpNorm_two_eq_sqrt]
    refine Real.sqrt_le_sqrt ?_
    have : ∀ x, (Real.exp (2 * |U x|)) ^ 2 = Real.exp (4 * |U x|) := fun x => by
      rw [sq, ← Real.exp_add]; congr 1; ring
    simp_rw [this]; exact hU_exp4
  have hL_l2_exp2 : lpNorm 2 (fun x => Real.exp (2 * |L x|)) ≤ Real.sqrt M4 := by
    rw [lpNorm_two_eq_sqrt]
    refine Real.sqrt_le_sqrt ?_
    have : ∀ x, (Real.exp (2 * |L x|)) ^ 2 = Real.exp (4 * |L x|) := fun x => by
      rw [sq, ← Real.exp_add]; congr 1; ring
    simp_rw [this]; exact hL_exp4
  -- Step 1: `|Z_q(f, c) - (E[cosh U] - (1/(2q)) E[U^2 cosh U])| ≤ 124 M2 / q^2`
  have hstep1 : |Zq f c q - (expect (fun x => Real.cosh (U x)) -
      (1 / (2 * q)) * expect (fun x => (U x) ^ 2 * Real.cosh (U x)))| ≤ 124 * M2 / q ^ 2 := by
    have hdiff : Zq f c q - (expect (fun x => Real.cosh (U x)) -
        (1 / (2 * q)) * expect (fun x => (U x) ^ 2 * Real.cosh (U x))) =
        expect (fun x => PhiQ q (U x) - (Real.cosh (U x) - (U x) ^ 2 / (2 * q) * Real.cosh (U x))) := by
      unfold Zq
      rw [← expect_mul_left, ← expect_sub, ← expect_sub]
      congr 1; funext x; ring
    rw [hdiff]
    have hU_le : ∀ x, |U x| ≤ q := by
      intro x; dsimp [U]; rw [abs_mul, abs_of_pos hq_pos]
      have hcq : |c / q| ≤ 1 := by rw [abs_of_pos (div_pos hc hq_pos), div_le_one hq_pos]; linarith
      have := abs_noiseOp_le_one hcq (fun y => le_of_eq (abs_eq_one_of_isBalancedSign hf y)) x
      nlinarith
    calc
      |expect (fun x => PhiQ q (U x) - (Real.cosh (U x) - (U x) ^ 2 / (2 * q) * Real.cosh (U x)))|
        ≤ expect (fun x => |PhiQ q (U x) - (Real.cosh (U x) - (U x) ^ 2 / (2 * q) * Real.cosh (U x))|) :=
          abs_expect_le _
      _ ≤ expect (fun x => 124 * Real.exp (2 * |U x|) / q ^ 2) :=
          expect_mono fun x => abs_PhiQ_sub_approx_le hq2 (hU_le x)
      _ = (124 / q ^ 2) * expect (fun x => Real.exp (2 * |U x|)) := by
          rw [← expect_mul_left]; congr 1; funext x; ring
      _ ≤ (124 / q ^ 2) * M2 := mul_le_mul_of_nonneg_left hU_exp2 (by positivity)
      _ = 124 * M2 / q ^ 2 := by ring
  -- Step 2: `|E[cosh U - cosh L]| ≤ (c_max^3 √M2 + 9 c_max^4 √M2) / q^2`
  obtain ⟨hul2, hul4, hul3⟩ := ul_norm_bounds hf hc hq2c
  have hstep2 : |expect (fun x => Real.cosh (U x)) - expect (fun x => Real.cosh (L x))| ≤
      (c_max ^ 3 * Real.sqrt M2 + 9 * c_max ^ 4 * Real.sqrt M2) / q ^ 2 := by
    have hsplit : expect (fun x => Real.cosh (U x)) - expect (fun x => Real.cosh (L x)) =
        expect (fun x => (U x - L x - (c ^ 2 / q) * degPart f 2 x) * Real.sinh (L x)) +
        expect (fun x => Real.cosh (U x) - Real.cosh (L x) - (U x - L x) * Real.sinh (L x)) := by
      have hzero := expect_degPart_two_mul_sinh_linPart f c
      have h1 : expect (fun x => (c ^ 2 / q) * degPart f 2 x * Real.sinh (L x)) = 0 := by
        have : expect (fun x => (c ^ 2 / q) * degPart f 2 x * Real.sinh (L x)) =
            (c ^ 2 / q) * expect (fun x => degPart f 2 x * Real.sinh (L x)) := by
          rw [← expect_mul_left]; congr 1; funext x; ring
        rw [this, hzero, mul_zero]
      rw [← expect_sub, ← expect_add]
      have : expect (fun x => (U x - L x - c ^ 2 / q * degPart f 2 x) * Real.sinh (L x) +
          (Real.cosh (U x) - Real.cosh (L x) - (U x - L x) * Real.sinh (L x))) =
          expect (fun x => Real.cosh (U x) - Real.cosh (L x)) -
          expect (fun x => (c ^ 2 / q) * degPart f 2 x * Real.sinh (L x)) := by
        rw [← expect_sub]; congr 1; funext x; ring
      rw [this, h1, sub_zero]
    rw [hsplit]
    have hlin_bd : |expect (fun x => (U x - L x - (c ^ 2 / q) * degPart f 2 x) * Real.sinh (L x))| ≤
        c_max ^ 3 * Real.sqrt M2 / q ^ 2 := by
      have hsinh_l2 : lpNorm 2 (fun x => Real.sinh (L x)) ≤ Real.sqrt M2 := by
        refine le_trans ?_ hL_l2_exp1
        rw [lpNorm_two_eq_sqrt, lpNorm_two_eq_sqrt]
        refine Real.sqrt_le_sqrt (expect_mono fun x => ?_)
        have hs : |Real.sinh (L x)| ≤ Real.exp |L x| := by
          rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              div_le_iff₀ (by norm_num), abs_le]
          constructor <;>
            linarith [Real.exp_le_exp.mpr (le_abs_self (L x)), Real.exp_le_exp.mpr (neg_le_abs (L x)),
              Real.exp_pos (L x), Real.exp_pos (-L x)]
        rw [← sq_abs (Real.sinh (L x))]
        exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      calc
        |expect (fun x => (U x - L x - (c ^ 2 / q) * degPart f 2 x) * Real.sinh (L x))|
          ≤ lpNorm 2 (fun x => U x - L x - (c ^ 2 / q) * degPart f 2 x) *
              lpNorm 2 (fun x => Real.sinh (L x)) := abs_expect_mul_le_lpNorm_two _ _
        _ ≤ (c ^ 3 / q ^ 2) * Real.sqrt M2 :=
            mul_le_mul hul3 hsinh_l2 (lpNorm_nonneg 2 _) (by positivity)
        _ ≤ (c_max ^ 3 / q ^ 2) * Real.sqrt M2 := by gcongr
        _ = c_max ^ 3 * Real.sqrt M2 / q ^ 2 := by ring
    have hquad_bd : |expect (fun x => Real.cosh (U x) - Real.cosh (L x) - (U x - L x) * Real.sinh (L x))| ≤
        9 * c_max ^ 4 * Real.sqrt M2 / q ^ 2 := by
      have h1 : lpNorm 2 (fun x => (U x - L x) ^ 2) = (lpNorm 4 (fun x => U x - L x)) ^ 2 := by
        unfold lpNorm
        rw [← Real.rpow_natCast,
            ← Real.rpow_mul (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
        have hexp : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
        rw [hexp]
        congr 1; congr 1; funext x
        rw [abs_of_nonneg (sq_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        dsimp only
        rw [← sq_abs (U x - L x)]
        ring
      calc
        |expect (fun x => Real.cosh (U x) - Real.cosh (L x) - (U x - L x) * Real.sinh (L x))|
          ≤ expect (fun x => |Real.cosh (U x) - Real.cosh (L x) - (U x - L x) * Real.sinh (L x)|) :=
            abs_expect_le _
        _ ≤ expect (fun x => (U x - L x) ^ 2 / 2 * (Real.exp |L x| + Real.exp |U x|)) :=
            expect_mono fun x => abs_cosh_sub_linear_le (L x) (U x)
        _ = (1 / 2) * (expect (fun x => (U x - L x) ^ 2 * Real.exp |L x|) +
              expect (fun x => (U x - L x) ^ 2 * Real.exp |U x|)) := by
            rw [← expect_add, ← expect_mul_left]; congr 1; funext x; ring
        _ ≤ (1 / 2) * (lpNorm 2 (fun x => (U x - L x) ^ 2) * lpNorm 2 (fun x => Real.exp |L x|) +
              lpNorm 2 (fun x => (U x - L x) ^ 2) * lpNorm 2 (fun x => Real.exp |U x|)) := by
            gcongr
            · exact le_trans (le_abs_self _) (abs_expect_mul_le_lpNorm_two _ _)
            · exact le_trans (le_abs_self _) (abs_expect_mul_le_lpNorm_two _ _)
        _ = (lpNorm 4 (fun x => U x - L x)) ^ 2 *
              ((lpNorm 2 (fun x => Real.exp |L x|) + lpNorm 2 (fun x => Real.exp |U x|)) / 2) := by
            rw [h1]; ring
        _ ≤ (3 * c ^ 2 / q) ^ 2 * ((Real.sqrt M2 + Real.sqrt M2) / 2) :=
            mul_le_mul (pow_le_pow_left₀ (lpNorm_nonneg 4 _) hul4 2)
              (div_le_div_of_nonneg_right (add_le_add hL_l2_exp1 hU_l2_exp1) (by norm_num))
              (div_nonneg (add_nonneg (lpNorm_nonneg 2 _) (lpNorm_nonneg 2 _)) (by norm_num))
              (by positivity)
        _ ≤ (3 * c_max ^ 2 / q) ^ 2 * Real.sqrt M2 := by
            have : (Real.sqrt M2 + Real.sqrt M2) / 2 = Real.sqrt M2 := by ring
            rw [this]; gcongr
        _ = 9 * c_max ^ 4 * Real.sqrt M2 / q ^ 2 := by ring
    calc
      |expect (fun x => (U x - L x - c ^ 2 / q * degPart f 2 x) * Real.sinh (L x)) +
          expect (fun x => Real.cosh (U x) - Real.cosh (L x) - (U x - L x) * Real.sinh (L x))|
        ≤ |expect (fun x => (U x - L x - c ^ 2 / q * degPart f 2 x) * Real.sinh (L x))| +
          |expect (fun x => Real.cosh (U x) - Real.cosh (L x) - (U x - L x) * Real.sinh (L x))| :=
          abs_add_le _ _
      _ ≤ c_max ^ 3 * Real.sqrt M2 / q ^ 2 + 9 * c_max ^ 4 * Real.sqrt M2 / q ^ 2 :=
          add_le_add hlin_bd hquad_bd
      _ = (c_max ^ 3 * Real.sqrt M2 + 9 * c_max ^ 4 * Real.sqrt M2) / q ^ 2 := by ring
  -- Step 3: `(1/(2q)) |E[U^2 cosh U - L^2 cosh L]| ≤ 4 c_max^2 √M4 / q^2`
  have hstep3 : (1 / (2 * q)) * |expect (fun x => (U x) ^ 2 * Real.cosh (U x)) -
      expect (fun x => (L x) ^ 2 * Real.cosh (L x))| ≤ 4 * c_max ^ 2 * Real.sqrt M4 / q ^ 2 := by
    have hsub : expect (fun x => (U x) ^ 2 * Real.cosh (U x)) -
        expect (fun x => (L x) ^ 2 * Real.cosh (L x)) =
        expect (fun x => (U x) ^ 2 * Real.cosh (U x) - (L x) ^ 2 * Real.cosh (L x)) := by
      rw [expect_sub]
    rw [hsub]
    have hbd : |expect (fun x => (U x) ^ 2 * Real.cosh (U x) - (L x) ^ 2 * Real.cosh (L x))| ≤
        8 * c_max ^ 2 * Real.sqrt M4 / q := by
      calc
        |expect (fun x => (U x) ^ 2 * Real.cosh (U x) - (L x) ^ 2 * Real.cosh (L x))|
          ≤ expect (fun x => |(U x) ^ 2 * Real.cosh (U x) - (L x) ^ 2 * Real.cosh (L x)|) :=
            abs_expect_le _
        _ ≤ expect (fun x => 4 * |U x - L x| * (Real.exp (2 * |L x|) + Real.exp (2 * |U x|))) :=
            expect_mono fun x => abs_sq_cosh_sub_le (L x) (U x)
        _ = 4 * (expect (fun x => |U x - L x| * Real.exp (2 * |L x|)) +
              expect (fun x => |U x - L x| * Real.exp (2 * |U x|))) := by
            rw [← expect_add, ← expect_mul_left]; congr 1; funext x; ring
        _ ≤ 4 * (lpNorm 2 (fun x => |U x - L x|) * lpNorm 2 (fun x => Real.exp (2 * |L x|)) +
              lpNorm 2 (fun x => |U x - L x|) * lpNorm 2 (fun x => Real.exp (2 * |U x|))) := by
            gcongr
            · exact le_trans (le_abs_self _) (abs_expect_mul_le_lpNorm_two _ _)
            · exact le_trans (le_abs_self _) (abs_expect_mul_le_lpNorm_two _ _)
        _ = 4 * lpNorm 2 (fun x => U x - L x) *
              (lpNorm 2 (fun x => Real.exp (2 * |L x|)) + lpNorm 2 (fun x => Real.exp (2 * |U x|))) := by
            have habs : lpNorm 2 (fun x => |U x - L x|) = lpNorm 2 (fun x => U x - L x) := by
              unfold lpNorm; simp_rw [abs_abs]
            rw [habs]; ring
        _ ≤ 4 * (c ^ 2 / q) * (Real.sqrt M4 + Real.sqrt M4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hul2 (by norm_num))
              (add_le_add hL_l2_exp2 hU_l2_exp2)
              (add_nonneg (lpNorm_nonneg 2 _) (lpNorm_nonneg 2 _)) (by positivity)
        _ ≤ 4 * (c_max ^ 2 / q) * (2 * Real.sqrt M4) := by
            have : Real.sqrt M4 + Real.sqrt M4 = 2 * Real.sqrt M4 := by ring
            rw [this]; gcongr
        _ = 8 * c_max ^ 2 * Real.sqrt M4 / q := by ring
    calc
      1 / (2 * q) * |expect (fun x => (U x) ^ 2 * Real.cosh (U x) - (L x) ^ 2 * Real.cosh (L x))|
        ≤ 1 / (2 * q) * (8 * c_max ^ 2 * Real.sqrt M4 / q) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 4 * c_max ^ 2 * Real.sqrt M4 / q ^ 2 := by ring
  -- Combine Steps 1, 2, 3 and product formula for `E[cosh L]`
  refine ⟨?_, ?_⟩
  · have htri : Zq f c q - (expect (fun x => Real.cosh (L x)) -
        (1 / (2 * q)) * expect (fun x => (L x) ^ 2 * Real.cosh (L x))) =
        (Zq f c q - (expect (fun x => Real.cosh (U x)) -
          (1 / (2 * q)) * expect (fun x => (U x) ^ 2 * Real.cosh (U x)))) +
        (expect (fun x => Real.cosh (U x)) - expect (fun x => Real.cosh (L x))) -
        (1 / (2 * q)) * (expect (fun x => (U x) ^ 2 * Real.cosh (U x)) -
          expect (fun x => (L x) ^ 2 * Real.cosh (L x))) := by ring
    rw [htri]
    have h1 := abs_sub
      ((Zq f c q - (expect (fun x => Real.cosh (U x)) -
          (1 / (2 * q)) * expect (fun x => (U x) ^ 2 * Real.cosh (U x)))) +
        (expect (fun x => Real.cosh (U x)) - expect (fun x => Real.cosh (L x))))
      ((1 / (2 * q)) * (expect (fun x => (U x) ^ 2 * Real.cosh (U x)) -
          expect (fun x => (L x) ^ 2 * Real.cosh (L x))))
    have h2 := abs_add_le
      (Zq f c q - (expect (fun x => Real.cosh (U x)) -
          (1 / (2 * q)) * expect (fun x => (U x) ^ 2 * Real.cosh (U x))))
      (expect (fun x => Real.cosh (U x)) - expect (fun x => Real.cosh (L x)))
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * q))] at h1
    dsimp [C]
    have hsum : 124 * M2 / q ^ 2 +
        (c_max ^ 3 * Real.sqrt M2 + 9 * c_max ^ 4 * Real.sqrt M2) / q ^ 2 +
        4 * c_max ^ 2 * Real.sqrt M4 / q ^ 2 =
        (124 * M2 + c_max ^ 3 * Real.sqrt M2 + 9 * c_max ^ 4 * Real.sqrt M2 +
          4 * c_max ^ 2 * Real.sqrt M4) / q ^ 2 := by ring
    linarith
  · have hL_eq : ∀ x, linPart f c x = ∑ i : Fin n, (c * deg1Coeff f i) * bitSign (x i) := by
      intro x; unfold linPart; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hL_eq]
    exact expect_cosh_linear (fun i => c * deg1Coeff f i)

end

end InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes
