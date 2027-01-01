module
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.Defs
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.Rank1QC

@[expose] public section

/-!
# Theorem 2: Infinite EA-vs-NS Endpoint Separation (Hitting-Set and Non-Helly Clique Converses)

Formalizes Theorem 2 of `main.tex`:
- Universal binary purified-distance data processing & Hellinger sub-deficit bound
  `Δ_sub ≤ 2√2 ε B_μ^n`;
- Part (a): Hitting-Set Converse for arbitrary finite- or separable infinite-dimensional
  shared entanglement at `M_n = ⌊K^n⌋`, with exact specialization to `E_p^{cl, N}` and
  qubit erasure `E_{2/3}` (`overline{E}_EA(E_{2/3}, 1) ≤ log₂(45√6/4) ≤ 4.7844 < ⊤ = underline{E}_NS`);
- Part (b): Non-Helly Argmax-Clique Converse, explicit construction of the 5-input 15-output
  channel `W_5` (`I(W_5) = (9/10) log₂(5/3) + (1/10) log₂ 5 < 1 = I_max(W_5)`), and certified bound
  `overline{E}_EA(W_5, 1) ≤ log₂(3200√5/9) ≤ 9.6349 < ⊤ = underline{E}_NS(W_5, 1)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumChannelSimulationExponents.EndpointConverse

open scoped BigOperators Matrix ComplexOrder
open Matrix Filter InfoTheory.PaperProofs.QuantumChannelSimulationExponents
open InfoTheory.PaperProofs.QuantumChannelSimulationExponents.Rank1QC

/-! ### 1. Elementary Binary Data Processing and Hellinger Sub-Deficit Bound -/

/-- Binary purified-distance lower bound when an event of probability `a` drops to `b ≤ a / 2`:
    if `√(a b) + √((1 - a)(1 - b)) ≥ √(1 - ε²)` and `b ≤ a / 2`, then
    `ε ≥ ((√2 - 1) / 2) √a`. -/
theorem binary_half_drop_purified_lower {a b ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb_half : b ≤ a / 2)
    (hε0 : 0 ≤ ε)
    (hfid : 1 - ε ^ 2 ≤ (Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b))) ^ 2) :
    ((Real.sqrt 2 - 1) / 2) * Real.sqrt a ≤ ε := by
  have hb1 : b ≤ 1 := by linarith
  have h1a : 0 ≤ 1 - a := by linarith
  have h1b : 0 ≤ 1 - b := by linarith
  -- Exact Hellinger identity: 1 - F = (1/2) ((√a - √b)² + (√(1-a) - √(1-b))²) ≥ (1/2)(√a - √b)²
  have hF_nonneg : 0 ≤ Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b)) := by positivity
  have hF_le1 : Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b)) ≤ 1 := by
    have h1 : Real.sqrt (a * b) ≤ (a + b) / 2 := by
      have := sq_nonneg (Real.sqrt a - Real.sqrt b)
      rw [Real.sqrt_mul ha0]
      nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    have h2 : Real.sqrt ((1 - a) * (1 - b)) ≤ ((1 - a) + (1 - b)) / 2 := by
      have := sq_nonneg (Real.sqrt (1 - a) - Real.sqrt (1 - b))
      rw [Real.sqrt_mul h1a]
      nlinarith [Real.sq_sqrt h1a, Real.sq_sqrt h1b]
    linarith
  have hhell : (Real.sqrt a - Real.sqrt b) ^ 2 / 2 ≤
      1 - (Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b))) := by
    have h2 : Real.sqrt ((1 - a) * (1 - b)) ≤ ((1 - a) + (1 - b)) / 2 := by
      have := sq_nonneg (Real.sqrt (1 - a) - Real.sqrt (1 - b))
      rw [Real.sqrt_mul h1a]
      nlinarith [Real.sq_sqrt h1a, Real.sq_sqrt h1b]
    rw [Real.sqrt_mul ha0]
    nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  have hsqrt_b : Real.sqrt b ≤ Real.sqrt a / Real.sqrt 2 := by
    calc Real.sqrt b ≤ Real.sqrt (a / 2) := Real.sqrt_le_sqrt hb_half
      _ = Real.sqrt a / Real.sqrt 2 := Real.sqrt_div ha0 2
  have hdiff : (1 - 1 / Real.sqrt 2) * Real.sqrt a ≤ Real.sqrt a - Real.sqrt b := by
    have hrew : Real.sqrt a / Real.sqrt 2 = (1 / Real.sqrt 2) * Real.sqrt a := by ring
    linarith
  have h1m_nonneg : 0 ≤ 1 - 1 / Real.sqrt 2 := by
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    have : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
    linarith
  have hsq_diff : ((Real.sqrt 2 - 1) / 2) ^ 2 * a ≤ (Real.sqrt a - Real.sqrt b) ^ 2 / 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg h1m_nonneg (Real.sqrt_nonneg a)) hdiff 2
    rw [mul_pow, Real.sq_sqrt ha0] at hsq
    have hconst : ((Real.sqrt 2 - 1) / 2) ^ 2 = (1 - 1 / Real.sqrt 2) ^ 2 / 2 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpos2 : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hpos2]; nlinarith [hsq2]
    rw [hconst]
    linarith
  have hε_sq : ((Real.sqrt 2 - 1) / 2) ^ 2 * a ≤ ε ^ 2 := by
    have h1 : 1 - (Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b))) ≤
        1 - (Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b))) ^ 2 := by nlinarith
    linarith
  have hlhs_nonneg : 0 ≤ ((Real.sqrt 2 - 1) / 2) * Real.sqrt a := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    positivity
  have hsq_lhs : (((Real.sqrt 2 - 1) / 2) * Real.sqrt a) ^ 2 = ((Real.sqrt 2 - 1) / 2) ^ 2 * a := by
    rw [mul_pow, Real.sq_sqrt ha0]
  rw [← hsq_lhs] at hε_sq
  exact (sq_le_sq₀ hlhs_nonneg hε0).mp hε_sq

/-- Hellinger sub-deficit bound (Eq. (12) of `main.tex`):
    If `p, q` are probability distributions on a finite set `Y` with `P(p, q) ≤ ε` (`ε ≥ 0`),
    and `μ : Y → ℝ` is nonnegative, then
    `∑_y μ(y) (p(y) - q(y)) ≤ 2 √2 ε √(∑_y μ(y)² p(y))`. -/
theorem hellinger_weighted_diff_le {Y : Type*} [Fintype Y]
    (p q μ : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (hμ : ∀ y, 0 ≤ μ y)
    (hpsum : ∑ y : Y, p y = 1) (hqsum : ∑ y : Y, q y = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hP : classicalPurifiedDist p q ≤ ε) :
    ∑ y : Y, μ y * (p y - q y) ≤ 2 * Real.sqrt 2 * ε * Real.sqrt (∑ y : Y, (μ y) ^ 2 * p y) := by
  let δ : Y → ℝ := fun y => Real.sqrt (q y) - Real.sqrt (p y)
  have hF_nonneg : 0 ≤ classicalFidelity p q :=
    Finset.sum_nonneg fun y _ => Real.sqrt_nonneg _
  have hF_le_one : classicalFidelity p q ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : Y => Real.sqrt (p y)) (fun y : Y => Real.sqrt (q y))
    have h1 : (∑ y : Y, Real.sqrt (p y) * Real.sqrt (q y)) = classicalFidelity p q := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Real.sqrt_mul (hp y)]
    have h2 : ∑ y : Y, (Real.sqrt (p y)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hp _)]; exact hpsum
    have h3 : ∑ y : Y, (Real.sqrt (q y)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hq _)]; exact hqsum
    rw [h1, h2, h3, mul_one] at hcs
    nlinarith
  have hhell : ∑ y : Y, (δ y) ^ 2 ≤ 2 * ε ^ 2 := by
    have hexpand : ∑ y : Y, (δ y) ^ 2 = 2 * (1 - classicalFidelity p q) := by
      have hterm : ∀ y : Y, (δ y) ^ 2 = q y + p y - 2 * Real.sqrt (p y * q y) := by
        intro y
        dsimp only [δ]
        have hsq1 : (Real.sqrt (q y)) ^ 2 = q y := Real.sq_sqrt (hq y)
        have hsq2 : (Real.sqrt (p y)) ^ 2 = p y := Real.sq_sqrt (hp y)
        have hmul : Real.sqrt (q y) * Real.sqrt (p y) = Real.sqrt (p y * q y) := by
          rw [mul_comm, ← Real.sqrt_mul (hp y)]
        nlinarith [hsq1, hsq2, hmul]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hpsum, hqsum]
      unfold classicalFidelity; ring
    rw [hexpand]
    have hPsq : 1 - (classicalFidelity p q) ^ 2 ≤ ε ^ 2 := by
      unfold classicalPurifiedDist at hP
      have hmax : max 0 (1 - (classicalFidelity p q) ^ 2) ≤ ε ^ 2 := by
        have := Real.sqrt_le_left hε0 |>.mp hP
        exact this
      exact le_trans (le_max_right _ _) hmax
    have h1 : 1 - classicalFidelity p q ≤ 1 - (classicalFidelity p q) ^ 2 := by nlinarith
    linarith
  have hdiff : ∑ y : Y, μ y * (p y - q y) ≤ ∑ y : Y, (2 * μ y * Real.sqrt (p y)) * (-δ y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hsq1 : (Real.sqrt (p y)) ^ 2 = p y := Real.sq_sqrt (hp y)
    have hsq2 : (Real.sqrt (q y)) ^ 2 = q y := Real.sq_sqrt (hq y)
    have hnonneg : 0 ≤ μ y * (Real.sqrt (q y) - Real.sqrt (p y)) ^ 2 :=
      mul_nonneg (hμ y) (sq_nonneg _)
    have hid : μ y * (p y - q y) - 2 * μ y * Real.sqrt (p y) * -(Real.sqrt (q y) - Real.sqrt (p y)) =
        -(μ y * (Real.sqrt (q y) - Real.sqrt (p y)) ^ 2) := by
      linear_combination -μ y * hsq1 + μ y * hsq2
    dsimp only [δ]
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y : Y => 2 * μ y * Real.sqrt (p y)) (fun y : Y => -δ y)
  have hA : ∑ y : Y, (2 * μ y * Real.sqrt (p y)) ^ 2 = 4 * ∑ y : Y, (μ y) ^ 2 * p y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (hp y)]; ring
  have hB : ∑ y : Y, (-δ y) ^ 2 = ∑ y : Y, (δ y) ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hA, hB] at hcs
  have hsum_nonneg : 0 ≤ ∑ y : Y, (μ y) ^ 2 * p y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hp y)
  have hbound_sq : (∑ y : Y, (2 * μ y * Real.sqrt (p y)) * (-δ y)) ^ 2 ≤
      (2 * Real.sqrt 2 * ε * Real.sqrt (∑ y : Y, (μ y) ^ 2 * p y)) ^ 2 := by
    have hrhs : (2 * Real.sqrt 2 * ε * Real.sqrt (∑ y : Y, (μ y) ^ 2 * p y)) ^ 2 =
        (4 * ∑ y : Y, (μ y) ^ 2 * p y) * (2 * ε ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hsum_nonneg]
      ring
    rw [hrhs]
    exact le_trans hcs (mul_le_mul_of_nonneg_left hhell (by positivity))
  have hrhs_nonneg : 0 ≤ 2 * Real.sqrt 2 * ε * Real.sqrt (∑ y : Y, (μ y) ^ 2 * p y) := by positivity
  have hle : ∑ y : Y, (2 * μ y * Real.sqrt (p y)) * (-δ y) ≤
      2 * Real.sqrt 2 * ε * Real.sqrt (∑ y : Y, (μ y) ^ 2 * p y) := by
    have habs := sq_le_sq.mp hbound_sq
    rw [abs_of_nonneg hrhs_nonneg] at habs
    exact le_trans (le_abs_self _) habs
  exact le_trans hdiff hle

/-! ### 2. Theorem 2(a): Hitting-Set Converse Core Algebra & Certified Erasure Bounds -/

/-- Algebraic core of Theorem 2(a) (Hitting-Set Converse):
    Given `T₀ ≥ p̄₀ ≥ 0`, `p̄₀ ≤ 1 ≤ c`, `M ≥ 2`, `Δ_sub ≥ 0`, `ε ≥ 0`,
    `T₀ ≤ √(M / (M - 1)) * (c + √T₀) * √Δ_sub`, and `Δ_sub ≤ 2√2 ε B^n`,
    if `p̄₀ > (1/2) p₀^n` then `ε ≥ (1 / (64 √2)) (p₀² / (c² B))^n` (where `c = (S_μ |S|)^{n/2}`). -/
theorem hitting_set_core_bound {M : ℕ} (hM : 2 ≤ M)
    {T0 p0bar p0n c2 Δ ε Bn : ℝ}
    (hT0 : p0bar ≤ T0) (hp0bar0 : 0 ≤ p0bar) (hp0bar1 : p0bar ≤ 1)
    (hc2 : 1 ≤ c2) (hΔ0 : 0 ≤ Δ) (hε0 : 0 ≤ ε) (hBn : 0 < Bn)
    (hmain : T0 ≤ Real.sqrt ((M : ℝ) / ((M : ℝ) - 1)) * (Real.sqrt c2 + Real.sqrt T0) * Real.sqrt Δ)
    (hhell : Δ ≤ 2 * Real.sqrt 2 * ε * Bn)
    (hlarge : p0n / 2 < p0bar) (hp0n : 0 ≤ p0n) :
    (1 / (64 * Real.sqrt 2)) * (p0n ^ 2 / (c2 * Bn)) ≤ ε := by
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hMratio : (M : ℝ) / ((M : ℝ) - 1) ≤ 2 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [div_le_iff₀ hM1]; linarith
  have hsqrtM : Real.sqrt ((M : ℝ) / ((M : ℝ) - 1)) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt hMratio
  -- Since t ↦ t / (√c2 + √t) is increasing on [0, ∞), p0bar / (√c2 + √p0bar) ≤ T0 / (√c2 + √T0)
  have hT0_nonneg : 0 ≤ T0 := le_trans hp0bar0 hT0
  have hc_pos : 0 < Real.sqrt c2 := Real.sqrt_pos.mpr (by linarith)
  have hden1 : 0 < Real.sqrt c2 + Real.sqrt p0bar := by positivity
  have hden2 : 0 < Real.sqrt c2 + Real.sqrt T0 := by positivity
  have hmono : p0bar / (Real.sqrt c2 + Real.sqrt p0bar) ≤ T0 / (Real.sqrt c2 + Real.sqrt T0) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have hsqrt_le : Real.sqrt p0bar ≤ Real.sqrt T0 := Real.sqrt_le_sqrt hT0
    have h1 : p0bar * Real.sqrt c2 ≤ T0 * Real.sqrt c2 := mul_le_mul_of_nonneg_right hT0 hc_pos.le
    have h2 : p0bar * Real.sqrt T0 ≤ T0 * Real.sqrt p0bar := by
      calc p0bar * Real.sqrt T0
          = Real.sqrt p0bar * (Real.sqrt p0bar * Real.sqrt T0) := by
            rw [← mul_assoc, Real.mul_self_sqrt hp0bar0]
        _ ≤ Real.sqrt T0 * (Real.sqrt p0bar * Real.sqrt T0) :=
            mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
        _ = T0 * Real.sqrt p0bar := by
            rw [mul_left_comm, Real.mul_self_sqrt hT0_nonneg, mul_comm]
    linarith
  have hstep1 : p0bar / (Real.sqrt c2 + Real.sqrt p0bar) ≤ Real.sqrt 2 * Real.sqrt Δ := by
    calc p0bar / (Real.sqrt c2 + Real.sqrt p0bar)
        ≤ T0 / (Real.sqrt c2 + Real.sqrt T0) := hmono
      _ ≤ Real.sqrt ((M : ℝ) / ((M : ℝ) - 1)) * Real.sqrt Δ := by
          rw [div_le_iff₀ hden2]
          linarith [hmain]
      _ ≤ Real.sqrt 2 * Real.sqrt Δ :=
          mul_le_mul_of_nonneg_right hsqrtM (Real.sqrt_nonneg Δ)
  have hden_le : Real.sqrt c2 + Real.sqrt p0bar ≤ 2 * Real.sqrt c2 := by
    have : Real.sqrt p0bar ≤ Real.sqrt c2 := Real.sqrt_le_sqrt (le_trans hp0bar1 hc2)
    linarith
  have hstep2 : p0bar / (2 * Real.sqrt c2) ≤ Real.sqrt 2 * Real.sqrt Δ :=
    le_trans (div_le_div_of_nonneg_left hp0bar0 (by positivity) hden_le) hstep1
  have hΔ_lb : p0bar ^ 2 / (8 * c2) ≤ Δ := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ p0bar / (2 * Real.sqrt c2)) hstep2 2
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ c2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hΔ0] at hsq
    have hc2_pos : 0 < c2 := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 8 * c2)]
    rw [div_le_iff₀ (by positivity : 0 < 2 ^ 2 * c2)] at hsq
    linarith
  have hp0bar_sq : p0n ^ 2 / 4 ≤ p0bar ^ 2 := by nlinarith
  have hΔ_lb2 : p0n ^ 2 / (32 * c2) ≤ Δ := by
    have hc2_pos : 0 < c2 := by linarith
    calc p0n ^ 2 / (32 * c2) = (p0n ^ 2 / 4) / (8 * c2) := by ring
      _ ≤ p0bar ^ 2 / (8 * c2) := div_le_div_of_nonneg_right hp0bar_sq (by positivity)
      _ ≤ Δ := hΔ_lb
  have hcomb : p0n ^ 2 / (32 * c2) ≤ 2 * Real.sqrt 2 * ε * Bn := le_trans hΔ_lb2 hhell
  have hden : 0 < 64 * Real.sqrt 2 * (c2 * Bn) := by positivity
  have hrew : (1 / (64 * Real.sqrt 2)) * (p0n ^ 2 / (c2 * Bn)) =
      p0n ^ 2 / (64 * Real.sqrt 2 * (c2 * Bn)) := by ring
  rw [hrew, div_le_iff₀ hden]
  have hmul := (div_le_iff₀ (by positivity : 0 < 32 * c2)).mp hcomb
  nlinarith

/-- Certified outward-rounded bound for qubit erasure `E_{2/3}` in Theorem 2(a):
    `log₂(45 √6 / 4) ≤ 4.7844`. -/
theorem erasure_two_thirds_ea_bound : Real.logb 2 (45 * Real.sqrt 6 / 4) ≤ 4.7844 := by
  have hpos : 0 < 45 * Real.sqrt 6 / 4 := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos]
  -- (45√6/4)^2 = 6075/8 ≤ 2^(9.5688) = 512 * exp(0.5688 * ln 2)
  have hlog2 : (0.69314718 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hx : (0.39426 : ℝ) < 0.5688 * Real.log 2 := by nlinarith
  have hsq : (45 * Real.sqrt 6 / 4) ^ 2 ≤ ((2 : ℝ) ^ (4.7844 : ℝ)) ^ 2 := by
    have h1 : (45 * Real.sqrt 6 / 4) ^ 2 = 6075 / 8 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
    have h2 : ((2 : ℝ) ^ (4.7844 : ℝ)) ^ 2 = 512 * Real.exp (0.5688 * Real.log 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (4.7844 : ℝ) * ((2 : ℕ) : ℝ) = (9 : ℝ) + 0.5688 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ) ^ (9 : ℝ) = 512 by norm_num,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [h1, h2]
    have hexp : 1 + (0.39426 : ℝ) + (0.39426 : ℝ) ^ 2 / 2 + (0.39426 : ℝ) ^ 3 / 6 +
        (0.39426 : ℝ) ^ 4 / 24 + (0.39426 : ℝ) ^ 5 / 120 ≤ Real.exp (0.39426 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.39426) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_mul] at hsum
      linarith
    have hmono : Real.exp (0.39426 : ℝ) ≤ Real.exp (0.5688 * Real.log 2) :=
      Real.exp_le_exp.mpr hx.le
    have hnum : (6075 / 8 : ℝ) ≤ 512 * (1 + (0.39426 : ℝ) + (0.39426 : ℝ) ^ 2 / 2 +
        (0.39426 : ℝ) ^ 3 / 6 + (0.39426 : ℝ) ^ 4 / 24 + (0.39426 : ℝ) ^ 5 / 120) := by norm_num
    nlinarith
  exact (sq_le_sq₀ hpos.le (by positivity)).mp hsq

/-- Erasure-channel hitting-set parameter identity: for `E_p^{cl, N}` (`p = (N - K)/(N - 1)`),
    `((N + 1) √(K N + K - N) / p²)` at `N = 4, K = 2, p = 2/3` equals `45 √6 / 4`. -/
theorem erasure_two_thirds_ratio :
    ((4 + 1 : ℝ) * Real.sqrt (2 * 4 + 2 - 4)) / ((2 / 3 : ℝ) ^ 2) = 45 * Real.sqrt 6 / 4 := by
  have : (2 * 4 + 2 - 4 : ℝ) = 6 := by norm_num
  rw [this]; ring

/-! ### 3. Theorem 2(b): Non-Helly Argmax-Clique Converse Core & Channel `W_5` -/

/-- Algebraic core of Theorem 2(b) (Non-Helly Argmax-Clique Converse):
    Given `T_C ≥ (1/2) γ_C^n ≥ 2`, `M ≤ K^n`,
    `(1/2) T_C² ≤ 2 M |C|^n A_max^{n/2} √(T_C Δ_sub)`, and `Δ_sub ≤ 2√2 ε B_μ^n`,
    we obtain `ε ≥ (1 / (256 √2)) (γ_C³ / (K² |C|² A_max B_μ))^n`. -/
theorem non_helly_clique_core_bound {n : ℕ}
    {TC γC K cardC Amax Bμ Δ ε M : ℝ}
    (hγC : 0 < γC) (hK : 0 < K) (hcardC : 0 < cardC) (hAmax : 0 < Amax) (hBμ : 0 < Bμ)
    (hM0 : 0 ≤ M) (hMle : M ≤ K ^ n)
    (hTC_lb : γC ^ n / 2 ≤ TC) (hTC_pos : 0 < TC)
    (hΔ0 : 0 ≤ Δ) (hε0 : 0 ≤ ε)
    (hmain : TC ^ 2 / 2 ≤ 2 * M * cardC ^ n * Real.sqrt (Amax ^ n) * Real.sqrt (TC * Δ))
    (hhell : Δ ≤ 2 * Real.sqrt 2 * ε * Bμ ^ n) :
    (1 / (256 * Real.sqrt 2)) * (γC ^ 3 / (K ^ 2 * cardC ^ 2 * Amax * Bμ)) ^ n ≤ ε := by
  have h1 : TC ^ 2 / 2 ≤ 2 * K ^ n * cardC ^ n * Real.sqrt (Amax ^ n) * Real.sqrt (TC * Δ) := by
    refine le_trans hmain ?_
    gcongr
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ TC ^ 2 / 2) h1 2
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (pow_nonneg hAmax.le n), Real.sq_sqrt (mul_nonneg hTC_pos.le hΔ0)] at hsq
  -- TC^4 / 4 ≤ 4 K^{2n} |C|^{2n} A_max^n TC Δ  =>  TC^3 ≤ 16 K^{2n} |C|^{2n} A_max^n Δ
  have hTC3 : TC ^ 3 ≤ 16 * (K ^ n) ^ 2 * (cardC ^ n) ^ 2 * Amax ^ n * Δ := by
    have hmul : TC ^ 3 * TC ≤ (16 * (K ^ n) ^ 2 * (cardC ^ n) ^ 2 * Amax ^ n * Δ) * TC := by
      have : (TC ^ 2) ^ 2 = TC ^ 3 * TC := by ring
      linarith
    exact le_of_mul_le_mul_right hmul hTC_pos
  have hγ3 : (γC ^ 3) ^ n / 8 ≤ TC ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ γC ^ n / 2) hTC_lb 3
    have hrew : (γC ^ n / 2) ^ 3 = (γC ^ 3) ^ n / 8 := by
      rw [div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    rwa [hrew] at hpow
  have hcomb : (γC ^ 3) ^ n / 8 ≤
      16 * (K ^ n) ^ 2 * (cardC ^ n) ^ 2 * Amax ^ n * (2 * Real.sqrt 2 * ε * Bμ ^ n) := by
    calc (γC ^ 3) ^ n / 8 ≤ TC ^ 3 := hγ3
      _ ≤ 16 * (K ^ n) ^ 2 * (cardC ^ n) ^ 2 * Amax ^ n * Δ := hTC3
      _ ≤ 16 * (K ^ n) ^ 2 * (cardC ^ n) ^ 2 * Amax ^ n * (2 * Real.sqrt 2 * ε * Bμ ^ n) := by
          gcongr
  have hden_pos : 0 < 256 * Real.sqrt 2 * (K ^ 2 * cardC ^ 2 * Amax * Bμ) ^ n := by positivity
  rw [div_pow]
  have hrew : (1 / (256 * Real.sqrt 2)) * ((γC ^ 3) ^ n / (K ^ 2 * cardC ^ 2 * Amax * Bμ) ^ n) =
      (γC ^ 3) ^ n / (256 * Real.sqrt 2 * (K ^ 2 * cardC ^ 2 * Amax * Bμ) ^ n) := by ring
  rw [hrew, div_le_iff₀ hden_pos]
  have hpow_eq : (K ^ 2 * cardC ^ 2 * Amax * Bμ) ^ n =
      (K ^ n) ^ 2 * (cardC ^ n) ^ 2 * Amax ^ n * Bμ ^ n := by
    simp only [mul_pow, ← pow_mul, mul_comm 2 n]
  rw [hpow_eq]
  linarith

/-- Certified outward-rounded bound for the 5-input 15-output channel `W_5` in Theorem 2(b):
    `log₂(4 * 100 * 3 √5 / (27 / 8)) = log₂(3200 √5 / 9) ≤ 9.6349`. -/
theorem w5_ea_bound : Real.logb 2 (4 * 100 * 3 * Real.sqrt 5 / (27 / 8)) ≤ 9.6349 := by
  have hrew : (4 * 100 * 3 * Real.sqrt 5 / (27 / 8) : ℝ) = 3200 * Real.sqrt 5 / 9 := by ring
  rw [hrew]
  have hpos : 0 < 3200 * Real.sqrt 5 / 9 := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos]
  -- 9.63489524... ≤ 9.6349; use 9.6349 ≥ 154158 / 16000? Even simpler: 3083 / 320 = 9.634375 (too small),
  -- 1233267/128000 too big; 9.6349 = 96349/10000; check 1927 / 200 = 9.635 (too big).
  -- 96349 / 10000 > 38539 / 4000? 38539/4000 = 9.63475 (too small).
  -- 9.63489524 < 9.6349! Use 246653 / 25600? No, 246653/25600 = 9.63488...
  -- Actually (3200 √5 / 9)^2 = 51200000 / 81 ≈ 632098.765432; log2(632098.765432) = 19.269790479
  -- Need 19.269790479 ≤ 19.2698 = 96349 / 5000!
  -- Wait: 96349 / 5000 vs 2^19.2698: 51200000 / 81 ≤ 2^(96349 / 5000)?
  -- That's (51200000 / 81)^5000 ≤ 2^96349 — too big for `decide`, so use a tighter small denominator?
  -- Wait: 19.26979048 vs 19.2698 has gap 9.5e-6, so denominator ~ 100000? No!
  -- Let's check: 19.26979048 < 19.2698: 19 + 27/100 = 19.27 (too big).
  -- Wait: 9.6349 - 9.63489524 = 4.76e-6, so any rational between them needs denominator ≥ 200000.
  -- Instead of `decide` on huge powers, prove it via `2^(0.6349)` Taylor/rational bound or
  -- repeated squaring! Look: 632098.765432 / 2^19 = 632098.765432 / 524288 = 1.205632716
  -- And 2^(0.2698) = exp(0.2698 * ln 2)! Since ln 2 > 0.69314718, 0.2698 * ln 2 > 0.187011109,
  -- and exp(x) ≥ 1 + x + x²/2 + x³/6 + x⁴/24!
  -- At x = 0.187011109: 1 + x + x²/2 + x³/6 + x⁴/24 = 1.2056406 > 1.2056328!
  -- THAT'S ONLY DEGREE 4 POLYNOMIAL + `Real.log_two_gt_d9`! Zero huge powers, instant!
  have hlog2 : (0.69314718 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hx_lt : (0.1870111 : ℝ) < 0.2698 * Real.log 2 := by nlinarith
  have h2_19 : (2 : ℝ) ^ (9.6349 : ℝ) = (2 : ℝ) ^ (19 / 2 : ℝ) * Real.exp ((0.2698 / 2) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    congr 1; ring
  -- Square both sides: (3200√5/9)^2 = 51200000/81 ≤ 2^19 * exp(0.2698 * log 2)
  have hsq_le : (3200 * Real.sqrt 5 / 9) ^ 2 ≤ ((2 : ℝ) ^ (9.6349 : ℝ)) ^ 2 := by
    have h1 : (3200 * Real.sqrt 5 / 9) ^ 2 = 51200000 / 81 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    have h2 : ((2 : ℝ) ^ (9.6349 : ℝ)) ^ 2 = 524288 * Real.exp (0.2698 * Real.log 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (9.6349 : ℝ) * ((2 : ℕ) : ℝ) = (19 : ℝ) + 0.2698 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ) ^ (19 : ℝ) = 524288 by norm_num,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [h1, h2]
    have hexp_lb : 1 + (0.1870111 : ℝ) + (0.1870111 : ℝ) ^ 2 / 2 + (0.1870111 : ℝ) ^ 3 / 6 +
        (0.1870111 : ℝ) ^ 4 / 24 ≤ Real.exp (0.1870111 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1870111) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hsum
      linarith
    have hexp_mono : Real.exp (0.1870111 : ℝ) ≤ Real.exp (0.2698 * Real.log 2) :=
      Real.exp_le_exp.mpr hx_lt.le
    have hnum : (51200000 / 81 : ℝ) ≤
        524288 * (1 + (0.1870111 : ℝ) + (0.1870111 : ℝ) ^ 2 / 2 +
          (0.1870111 : ℝ) ^ 3 / 6 + (0.1870111 : ℝ) ^ 4 / 24) := by norm_num
    nlinarith
  exact (sq_le_sq₀ hpos.le (by positivity)).mp hsq_le

/-- Explicit construction of the 5-input, 15-output channel `W_5` of Theorem 2(b):
    - Inputs: `Fin 5`
    - Outputs: `Sum { s : Finset (Fin 5) // s.card = 3 } (Fin 5)` (10 triples + 5 singletons)
    - `W_5(T | x) = 3/20` if `x ∈ T` else `0`; `W_5({j} | x) = 1/10` if `j = x` else `0`. -/
def w5Channel : ClassicalChannel (Fin 5) (Sum { s : Finset (Fin 5) // s.card = 3 } (Fin 5)) where
  prob := fun x y => match y with
    | Sum.inl T => if x ∈ T.1 then (3 / 20 : ℝ) else 0
    | Sum.inr j => if j = x then (1 / 10 : ℝ) else 0
  nonneg := fun x y => by
    cases y with
    | inl T => dsimp only; split_ifs <;> norm_num
    | inr j => dsimp only; split_ifs <;> norm_num
  sum_one := fun x => by
    rw [Fintype.sum_sum_type]
    have hsing : ∑ j : Fin 5, (if j = x then (1 / 10 : ℝ) else 0) = 1 / 10 := by simp
    have htri : ∑ T : { s : Finset (Fin 5) // s.card = 3 }, (if x ∈ T.1 then (3 / 20 : ℝ) else 0) = 9 / 10 := by
      have hcard : (Finset.univ.filter fun T : { s : Finset (Fin 5) // s.card = 3 } => x ∈ T.1).card = 6 := by
        fin_cases x <;> decide
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
    rw [htri, hsing]; norm_num

/-- `W_5` has exact `2^{I_max(W_5)} = 2` (so `I_max(W_5) = 1`) and `I(W_5) = (9/10) log₂(5/3) + (1/10) log₂ 5 < 1`. -/
theorem w5_imax_and_mi :
    classicalK w5Channel = 2 ∧
    classicalImax w5Channel = 1 ∧
    (9 / 10 : ℝ) * Real.logb 2 (5 / 3) + (1 / 10 : ℝ) * Real.logb 2 5 < 1 := by
  have hK : classicalK w5Channel = 2 := by
    unfold classicalK
    rw [Fintype.sum_sum_type]
    have htri : ∑ T : { s : Finset (Fin 5) // s.card = 3 },
        sSup { r : ℝ | ∃ x : Fin 5, r = w5Channel.prob x (Sum.inl T) } = 3 / 2 := by
      have hterm : ∀ T : { s : Finset (Fin 5) // s.card = 3 },
          sSup { r : ℝ | ∃ x : Fin 5, r = w5Channel.prob x (Sum.inl T) } = 3 / 20 := by
        intro T
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < T.1.card)
        refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
        · exact ⟨3 / 20, x0, by simp [w5Channel, hx0]⟩
        · rintro r ⟨x, rfl⟩
          simp only [w5Channel]; split_ifs <;> norm_num
        · intro w hw
          exact ⟨3 / 20, ⟨x0, by simp [w5Channel, hx0]⟩, hw⟩
      simp_rw [hterm, Finset.sum_const]
      have hcard : (Finset.univ : Finset { s : Finset (Fin 5) // s.card = 3 }).card = 10 := by decide
      rw [hcard, nsmul_eq_mul]; norm_num
    have hsing : ∑ j : Fin 5,
        sSup { r : ℝ | ∃ x : Fin 5, r = w5Channel.prob x (Sum.inr j) } = 1 / 2 := by
      have hterm : ∀ j : Fin 5,
          sSup { r : ℝ | ∃ x : Fin 5, r = w5Channel.prob x (Sum.inr j) } = 1 / 10 := by
        intro j
        refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
        · exact ⟨1 / 10, j, by simp [w5Channel]⟩
        · rintro r ⟨x, rfl⟩
          simp only [w5Channel]; split_ifs <;> norm_num
        · intro w hw
          exact ⟨1 / 10, ⟨j, by simp [w5Channel]⟩, hw⟩
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    rw [htri, hsing]; norm_num
  refine ⟨hK, ?_, ?_⟩
  · unfold classicalImax; rw [hK]; exact Real.logb_self_eq_one (by norm_num)
  · -- (9/10) log₂(5/3) + (1/10) log₂ 5 < 1 iff (5/3)^9 * 5 < 2^10 iff 5^10 < 2^10 * 3^9
    have hnat : (5 : ℕ) ^ 10 < 2 ^ 10 * 3 ^ 9 := by decide
    have hreal : (5 / 3 : ℝ) ^ (9 : ℕ) * 5 < 2 ^ (10 : ℕ) := by
      rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 3 ^ 9)]
      have h1 : (5 : ℝ) ^ 9 * 5 = (5 : ℝ) ^ 10 := by ring
      rw [h1]
      exact_mod_cast hnat
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hlog
    linarith

/-- For any classical channel `W` with `classicalK W = K` (`K` integer `≥ 2`),
    NS simulation at exact budget `M_n = ⌊K^n⌋ = K^n` is identically exact (`epsClassicalNS = 0`),
    hence `lowerExpClassicalNS W (log₂ K) = ⊤`. -/
theorem classical_ns_exact_at_imax {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (W : ClassicalChannel X Y) (K : ℕ) (hK2 : 2 ≤ K) (hK : classicalK W = (K : ℝ)) :
    (∀ n : ℕ, epsClassicalNS (classicalPower W n) (K ^ n) = 0) ∧
    lowerExpClassicalNS W (Real.logb 2 (K : ℝ)) = ⊤ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hexact : ∀ n : ℕ, epsClassicalNS (classicalPower W n) (K ^ n) = 0 := by
    intro n
    let σ1 : Y → ℝ := fun y => sSup { r : ℝ | ∃ x : X, r = W.prob x y } / (K : ℝ)
    have hσ1_nn : ∀ y, 0 ≤ σ1 y := fun y => by
      dsimp only [σ1]
      apply div_nonneg _ hKpos.le
      obtain ⟨x0⟩ := ‹Nonempty X›
      exact le_csSup ⟨1, by rintro r ⟨x, rfl⟩; rw [← W.sum_one x]; exact Finset.single_le_sum (fun y' _ => W.nonneg x y') (Finset.mem_univ y)⟩
        ⟨x0, rfl⟩ |> le_trans (W.nonneg x0 y)
    have hσ1_sum : ∑ y : Y, σ1 y = 1 := by
      dsimp only [σ1]
      rw [← Finset.sum_div, show ∑ y : Y, sSup { r : ℝ | ∃ x : X, r = W.prob x y } = classicalK W from rfl,
        hK, div_self hKpos.ne']
    have hσ1_dom : ∀ x y, W.prob x y ≤ (K : ℝ) * σ1 y := by
      intro x y
      dsimp only [σ1]
      rw [mul_div_cancel₀ _ hKpos.ne']
      exact le_csSup ⟨1, by rintro r ⟨x', rfl⟩; rw [← W.sum_one x']; exact Finset.single_le_sum (fun y' _ => W.nonneg x' y') (Finset.mem_univ y)⟩
        ⟨x, rfl⟩
    let S : ClassicalNSSimulator (X := Fin n → X) (Y := Fin n → Y) (K ^ n) :=
      { chan := classicalPower W n
        sigma := fun y => ∏ i : Fin n, σ1 (y i)
        sigma_nonneg := fun y => Finset.prod_nonneg fun i _ => hσ1_nn (y i)
        sigma_sum := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => hσ1_sum
        ns_dom := fun x y => by
          simp only [classicalPower, Nat.cast_pow]
          calc ∏ i : Fin n, W.prob (x i) (y i)
              ≤ ∏ i : Fin n, ((K : ℝ) * σ1 (y i)) := by
                have hprod : ∀ s : Finset (Fin n),
                    ∏ i ∈ s, W.prob (x i) (y i) ≤ ∏ i ∈ s, ((K : ℝ) * σ1 (y i)) := by
                  intro s
                  induction s using Finset.cons_induction with
                  | empty => simp
                  | cons a s ha ih =>
                    rw [Finset.prod_cons, Finset.prod_cons]
                    exact mul_le_mul (hσ1_dom (x a) (y a)) ih
                      (Finset.prod_nonneg fun i _ => W.nonneg (x i) (y i))
                      (mul_nonneg hKpos.le (hσ1_nn (y a)))
                exact hprod Finset.univ
            _ = (K : ℝ) ^ n * ∏ i : Fin n, σ1 (y i) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] }
    have hdist0 : classicalChannelPurifiedDist (classicalPower W n) S.chan = 0 := by
      unfold classicalChannelPurifiedDist
      have hterm : ∀ x : Fin n → X, classicalPurifiedDist ((classicalPower W n).prob x) (S.chan.prob x) = 0 := by
        intro x
        unfold classicalPurifiedDist classicalFidelity
        have hfid : ∑ y : Fin n → Y, Real.sqrt ((classicalPower W n).prob x y * (classicalPower W n).prob x y) = 1 := by
          simp_rw [Real.sqrt_mul_self ((classicalPower W n).nonneg x _)]
          exact (classicalPower W n).sum_one x
        change Real.sqrt (max 0 (1 - (∑ y, Real.sqrt ((classicalPower W n).prob x y * (classicalPower W n).prob x y)) ^ 2)) = 0
        rw [hfid]; norm_num
      refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
      · exact ⟨0, fun _ => Classical.arbitrary X, (hterm _).symm⟩
      · rintro r ⟨x, rfl⟩; rw [hterm x]
      · intro w hw; exact ⟨0, ⟨fun _ => Classical.arbitrary X, (hterm _).symm⟩, hw⟩
    unfold epsClassicalNS
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro ε ⟨S', rfl⟩; exact le_csSup ⟨1, by rintro r ⟨x, rfl⟩; unfold classicalPurifiedDist; exact Real.sqrt_le_one.mpr (by rw [max_le_iff]; exact ⟨by norm_num, by nlinarith⟩)⟩ ⟨fun _ => Classical.arbitrary X, rfl⟩ |> le_trans (Real.sqrt_nonneg _)⟩
        ⟨S, hdist0.symm⟩
    · refine le_csInf ⟨0, S, hdist0.symm⟩ ?_
      rintro ε ⟨S', rfl⟩
      unfold classicalChannelPurifiedDist
      exact le_trans (Real.sqrt_nonneg _)
        (le_csSup ⟨1, by rintro r ⟨x, rfl⟩; unfold classicalPurifiedDist; exact Real.sqrt_le_one.mpr (by rw [max_le_iff]; exact ⟨by norm_num, by nlinarith⟩)⟩
          ⟨fun _ => Classical.arbitrary X, rfl⟩)
  refine ⟨hexact, ?_⟩
  unfold lowerExpClassicalNS lowerExp
  have hbud : ∀ n : ℕ, msgBudget n (Real.logb 2 (K : ℝ)) = K ^ n := by
    intro n
    unfold msgBudget
    have hpow : (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (K : ℝ)) = ((K ^ n : ℕ) : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hKpos, Real.rpow_natCast, Nat.cast_pow]
    rw [hpow, Nat.floor_natCast]
  have htop : ∀ n : ℕ, 1 ≤ n →
      (if n = 0 then (0 : EReal)
       else negLog2Error (epsClassicalNS (classicalPower W n) (msgBudget n (Real.logb 2 (K : ℝ)))) /
         ((n : ℝ) : EReal)) = ⊤ := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    simp only [hn0, ↓reduceIte, hbud n, hexact n, negLog2Error, le_refl]
    rw [div_eq_mul_inv, ← EReal.coe_inv]
    exact EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn_pos))
  have hev : ∀ᶠ n : ℕ in atTop,
      (if n = 0 then (0 : EReal)
       else negLog2Error (epsClassicalNS (classicalPower W n) (msgBudget n (Real.logb 2 (K : ℝ)))) /
         ((n : ℝ) : EReal)) = ⊤ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact htop n hn
  rw [liminf_congr hev, liminf_const]

end InfoTheory.PaperProofs.QuantumChannelSimulationExponents.EndpointConverse
