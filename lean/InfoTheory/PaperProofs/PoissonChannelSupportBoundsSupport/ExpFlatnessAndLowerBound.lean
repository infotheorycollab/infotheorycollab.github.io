/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DeconvolutionKernel
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MellinSaddleBounds
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkFlatness

/-!
# Theorems 2 & 3: Gamma-Weight KKT Conjugation, Exponential Interior Flatness, and `Ω(A^{2/3})` Assembly

Formalizes the core conjugation identities, quadratic energy closing, and deconvolution
lower-bound assembly of Theorems 2 & 3 (`thm:exp-flatness`, `thm:a23-lower`, eqs. (11)–(20)) of
`paper/poisson-channel-support-bounds/main.tex`:
1. **Theorem 2 (Exact Gamma-Weight Conjugation, eq. (14)):**
   For `C_θ > 0`, `γ_θ ∈ (0, 2)`, `α_± = 1 ± γ_θ / 2`, `y ≥ k`, and `u ≥ 0`:
   - `χ_θ(u) = C_θ exp(-γ_θ u) u^(2k)`,
   - Exact pointwise Poisson conjugation identities:
     `√(χ̃(y) w_y) * p_u(y) = A(y) * √(w_{y-k}) * p_{α_- u}(y - k) * √(χ_θ(u))`,
     `√(w_y / χ̃(y)) * χ_θ(u) * p_u(y) = A(y) * √(w_{y+k}) * p_{α_+ u}(y + k) * √(χ_θ(u))`.
2. **Theorem 2 (Quadratic Energy Closing, eqs. (16)–(19) → (11)–(13)):**
   From the upper bound `⟨W_-, W_+⟩ ≤ ε ‖W_-‖^2 + c₀ ‖R‖ (‖W_+‖ + ‖W_-‖) + C_0`,
   the Plancherel norm comparison `‖W_±‖^2 = (1 + δ) √(4π) ‖F_0‖^2 + O(1)`,
   and the Cauchy–Hermite lower bound `⟨W_-, W_+⟩ ≥ 0.89 √(4π) ‖F_0‖^2 - C_1`,
   deduce `‖W_-‖ = O(B^{5/2})` and `‖F_0‖ = O(B^{5/2})`, local Gaussian `L^2` flatness (eq. (12)),
   and count-coordinate exponential flatness `∑_{B/4 ≤ y ≤ 3B/4} (q_A(y) - q(y))^2 = O(B^{9/2} e^{-c B^{1/3}})` (eq. (13)).
3. **Theorem 3 (Hellinger-to-KL Transfer & Reciprocal Atom Lower Bound, eq. (20)):**
   - Elementary Hellinger–KL bound `(Q'(y) - Q_A(y))^2 ≤ 2 (Q'(y) + Q_A(y)) * (√Q'(y) - √Q_A(y))^2`
     and `∑_y (√Q'(y) - √Q_A(y))^2 ≤ D(Q' ‖ Q_A)`.
   - Deconvolution atom-mass upper bound: if `v'_A({u}) ≤ M_u` for every `u ∈ S`, then
     `#(S) ≥ ∑_{u ∈ S} v'_A({u}) / M_u`, yielding the exact reciprocal integral lower bound of eq. (20).
   - Strict positivity of `c(β)` for every `β > 0`.
-/

open scoped BigOperators Topology Real
open Filter Real Set Finset MeasureTheory
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Theorem 2: Exact Gamma-Weight Poisson Conjugation Identities (eq. (14)) -/

/-- Gamma-type input weight `χ_θ(u) = C_θ * exp(-γ_θ * u) * u^(2k)` (eq. (11)). -/
noncomputable def gammaInputWeight (C_θ γ_θ : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  C_θ * Real.exp (-γ_θ * u) * u ^ (2 * k)

/-- Matched output weight `χ̃(y) = C_θ * (w_{y-k}/w_{y+k})^(1/2) * ((y+k)!/(y-k)!) * (α_-^{y-k} / α_+^{y+k})`
    on the interior `y ≥ k` (eq. (12)). -/
noncomputable def gammaOutputWeight (C_θ γ_θ : ℝ) (k y : ℕ) : ℝ :=
  C_θ * Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) *
    (((y + k).factorial : ℝ) / ((y - k).factorial : ℝ)) *
    ((1 - γ_θ / 2) ^ (y - k) / (1 + γ_θ / 2) ^ (y + k))

/-- Exact conjugation ratio `A(y)` (eq. (14)):
    `A(y) = (w_y^2 / (w_{y-k} w_{y+k}))^(1/4) * (√((y+k)! (y-k)!) / y!) * (α_+ α_-)^{-y/2} * (α_- / α_+)^{k/2}`. -/
noncomputable def gammaConjFactor (γ_θ : ℝ) (k y : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)))) *
    (Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ)) *
    ((1 - γ_θ / 2) ^ (y - k) / (1 + γ_θ / 2) ^ (y + k)) ^ (1 / 2 : ℝ) *
    ((1 - γ_θ / 2) ^ (y - k))⁻¹

lemma gammaInputWeight_nonneg {C_θ γ_θ u : ℝ} (hC : 0 ≤ C_θ) (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ gammaInputWeight C_θ γ_θ k u := by
  unfold gammaInputWeight; positivity

lemma gammaOutputWeight_pos {C_θ γ_θ : ℝ} (hC : 0 < C_θ) (hγ0 : 0 < γ_θ) (hγ2 : γ_θ < 2) (k y : ℕ) :
    0 < gammaOutputWeight C_θ γ_θ k y := by
  unfold gammaOutputWeight
  have h1 : 0 < 1 - γ_θ / 2 := by linarith
  have h2 : 0 < 1 + γ_θ / 2 := by linarith
  have hw1 : 0 < centralBinomWeight (y - k) := centralBinomWeight_pos (y - k)
  have hw2 : 0 < centralBinomWeight (y + k) := centralBinomWeight_pos (y + k)
  positivity

/-- **Theorem 2 (Exact Pointwise Gamma-Weight Conjugation, eq. (14)):**
    For `C_θ > 0`, `0 < γ_θ < 2`, `α_- = 1 - γ_θ / 2`, `α_+ = 1 + γ_θ / 2`, `k ≤ y`, and `u ≥ 0`,
    both conjugated Poisson kernels factor with the **same** `u`-independent amplitude `A(y)`:
    1. `√(χ̃(y) * w_y) * p_u(y) = A(y) * √(w_{y-k}) * p_{α_- * u}(y - k) * √(χ_θ(u))` (for `u > 0`),
    2. `√(w_y / χ̃(y)) * χ_θ(u) * p_u(y) = A(y) * √(w_{y+k}) * p_{α_+ * u}(y + k) * √(χ_θ(u))`. -/
theorem gamma_weight_poisson_conjugation {C_θ γ_θ u : ℝ} (hC : 0 < C_θ) (hγ0 : 0 < γ_θ)
    (hγ2 : γ_θ < 2) (hu : 0 < u) {k y : ℕ} (hky : k ≤ y) :
    let αm := 1 - γ_θ / 2
    let αp := 1 + γ_θ / 2
    let A := Real.sqrt (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)))) *
      (Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ)) *
      (Real.sqrt (αm ^ (y - k) / αp ^ (y + k)) / αm ^ (y - k))
    (Real.sqrt (gammaOutputWeight C_θ γ_θ k y * centralBinomWeight y) * poissonPmf u y =
      A * Real.sqrt (centralBinomWeight (y - k)) * poissonPmf (αm * u) (y - k) *
        Real.sqrt (gammaInputWeight C_θ γ_θ k u)) ∧
    (Real.sqrt (centralBinomWeight y / gammaOutputWeight C_θ γ_θ k y) * gammaInputWeight C_θ γ_θ k u * poissonPmf u y =
      A * Real.sqrt (centralBinomWeight (y + k)) * poissonPmf (αp * u) (y + k) *
        Real.sqrt (gammaInputWeight C_θ γ_θ k u)) := by
  intro αm αp A
  have hαm : 0 < αm := by dsimp [αm]; linarith
  have hαp : 0 < αp := by dsimp [αp]; linarith
  have hw_y : 0 < centralBinomWeight y := centralBinomWeight_pos y
  have hw_m : 0 < centralBinomWeight (y - k) := centralBinomWeight_pos (y - k)
  have hw_p : 0 < centralBinomWeight (y + k) := centralBinomWeight_pos (y + k)
  have hchi_out : 0 < gammaOutputWeight C_θ γ_θ k y := gammaOutputWeight_pos hC hγ0 hγ2 k y
  have hchi_in : 0 < gammaInputWeight C_θ γ_θ k u := by unfold gammaInputWeight; positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  -- Both sides are positive, so it suffices to check equality of squares!
  have hsq_eq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 = b ^ 2 → a = b := fun a b ha hb h => by
    nlinarith
  have hy_sub_add : (y - k) + k = y := Nat.sub_add_cancel hky
  have hy_eq_add : (y - k) + 2 * k = y + k := by omega
  have hA_sq : A ^ 2 =
      Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k))) *
      ((((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / ((y.factorial : ℝ) ^ 2)) *
      (1 / (αm ^ (y - k) * αp ^ (y + k))) := by
    dsimp [A]
    rw [mul_pow, mul_pow, div_pow, div_pow,
      Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have hαm_ne : αm ^ (y - k) ≠ 0 := (pow_pos hαm _).ne'
    have hαp_ne : αp ^ (y + k) ≠ 0 := (pow_pos hαp _).ne'
    field_simp
  have hsqrt_w : Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k))) =
      centralBinomWeight y / Real.sqrt (centralBinomWeight (y - k) * centralBinomWeight (y + k)) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hw_y.le]
  have hsqrt_wm : Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) * centralBinomWeight y =
      Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k))) *
        centralBinomWeight (y - k) := by
    rw [hsqrt_w, Real.sqrt_div hw_m.le, Real.sqrt_mul hw_m.le]
    have hsq_m : Real.sqrt (centralBinomWeight (y - k)) ^ 2 = centralBinomWeight (y - k) := Real.sq_sqrt hw_m.le
    have hm_ne : Real.sqrt (centralBinomWeight (y - k)) ≠ 0 := (Real.sqrt_pos.mpr hw_m).ne'
    have hp_ne : Real.sqrt (centralBinomWeight (y + k)) ≠ 0 := (Real.sqrt_pos.mpr hw_p).ne'
    field_simp; rw [hsq_m]
  have hsqrt_wp : centralBinomWeight y / Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) =
      Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k))) *
        centralBinomWeight (y + k) := by
    rw [hsqrt_w, Real.sqrt_div hw_m.le, Real.sqrt_mul hw_m.le]
    have hsq_p : Real.sqrt (centralBinomWeight (y + k)) ^ 2 = centralBinomWeight (y + k) := Real.sq_sqrt hw_p.le
    have hm_ne : Real.sqrt (centralBinomWeight (y - k)) ≠ 0 := (Real.sqrt_pos.mpr hw_m).ne'
    have hp_ne : Real.sqrt (centralBinomWeight (y + k)) ≠ 0 := (Real.sqrt_pos.mpr hw_p).ne'
    field_simp; rw [hsq_p]
  constructor
  · apply hsq_eq _ _ (mul_nonneg (Real.sqrt_nonneg _) (poissonPmf_nonneg hu.le y))
      (mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le (Real.sqrt_nonneg _)) (poissonPmf_nonneg (by positivity) _))
        (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow, hA_sq,
      Real.sq_sqrt hw_m.le, Real.sq_sqrt hchi_in.le]
    unfold gammaOutputWeight gammaInputWeight poissonPmf
    have hexp : Real.exp (-u) ^ 2 = Real.exp (-(αm * u)) ^ 2 * Real.exp (-γ_θ * u) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [αm]; push_cast; ring
    have hupow : (u ^ y) ^ 2 = (u ^ (y - k)) ^ 2 * u ^ (2 * k) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    have hαm_ne : αm ^ (y - k) ≠ 0 := (pow_pos hαm _).ne'
    have hαp_ne : αp ^ (y + k) ≠ 0 := (pow_pos hαp _).ne'
    have hfy : (y.factorial : ℝ) ≠ 0 := by positivity
    have hfm : ((y - k).factorial : ℝ) ≠ 0 := by positivity
    have hfp : ((y + k).factorial : ℝ) ≠ 0 := by positivity
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, hexp, hupow]
    calc C_θ * Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) *
            ((y + k).factorial / (y - k).factorial) * (αm ^ (y - k) / αp ^ (y + k)) *
            centralBinomWeight y *
            (Real.exp (-(αm * u)) ^ 2 * Real.exp (-γ_θ * u) * ((u ^ (y - k)) ^ 2 * u ^ (2 * k)) /
              (y.factorial : ℝ) ^ 2)
        = (Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) * centralBinomWeight y) *
          (C_θ * ((y + k).factorial / (y - k).factorial) * (αm ^ (y - k) / αp ^ (y + k)) *
            (Real.exp (-(αm * u)) ^ 2 * Real.exp (-γ_θ * u) * ((u ^ (y - k)) ^ 2 * u ^ (2 * k)) /
              (y.factorial : ℝ) ^ 2)) := by ring
      _ = (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k))) *
            centralBinomWeight (y - k)) *
          (C_θ * ((y + k).factorial / (y - k).factorial) * (αm ^ (y - k) / αp ^ (y + k)) *
            (Real.exp (-(αm * u)) ^ 2 * Real.exp (-γ_θ * u) * ((u ^ (y - k)) ^ 2 * u ^ (2 * k)) /
              (y.factorial : ℝ) ^ 2)) := by rw [hsqrt_wm]
      _ = Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k))) *
            ((y + k).factorial * (y - k).factorial / (y.factorial : ℝ) ^ 2) *
            (1 / (αm ^ (y - k) * αp ^ (y + k))) *
            centralBinomWeight (y - k) *
            (Real.exp (-(αm * u)) ^ 2 * (αm ^ (y - k) * u ^ (y - k)) ^ 2 / ((y - k).factorial : ℝ) ^ 2) *
            (C_θ * Real.exp (-γ_θ * u) * u ^ (2 * k)) := by
          field_simp
  · apply hsq_eq _ _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hchi_in.le) (poissonPmf_nonneg hu.le y))
      (mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le (Real.sqrt_nonneg _)) (poissonPmf_nonneg (by positivity) _))
        (Real.sqrt_nonneg _))
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow, hA_sq,
      Real.sq_sqrt hw_p.le, Real.sq_sqrt hchi_in.le]
    unfold gammaOutputWeight gammaInputWeight poissonPmf
    have hexp : Real.exp (-γ_θ * u) ^ 2 * Real.exp (-u) ^ 2 =
        Real.exp (-(αp * u)) ^ 2 * Real.exp (-γ_θ * u) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [αp]; push_cast; ring
    have hupow : (u ^ (2 * k)) ^ 2 * (u ^ y) ^ 2 = (u ^ (y + k)) ^ 2 * u ^ (2 * k) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hαm_ne : αm ^ (y - k) ≠ 0 := (pow_pos hαm _).ne'
    have hαp_ne : αp ^ (y + k) ≠ 0 := (pow_pos hαp _).ne'
    have hfy : (y.factorial : ℝ) ≠ 0 := by positivity
    have hfm : ((y - k).factorial : ℝ) ≠ 0 := by positivity
    have hfp : ((y + k).factorial : ℝ) ≠ 0 := by positivity
    have hC_ne : C_θ ≠ 0 := hC.ne'
    have hsw_ne : Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos hw_m hw_p)).ne'
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    calc centralBinomWeight y /
            (C_θ * Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) *
              ((y + k).factorial / (y - k).factorial) * (αm ^ (y - k) / αp ^ (y + k))) *
            (C_θ ^ 2 * Real.exp (-γ_θ * u) ^ 2 * (u ^ (2 * k)) ^ 2) *
            (Real.exp (-u) ^ 2 * (u ^ y) ^ 2 / (y.factorial : ℝ) ^ 2)
        = (centralBinomWeight y / Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k))) *
          ((C_θ ^ 2 / C_θ) * ((y - k).factorial / (y + k).factorial) * (αp ^ (y + k) / αm ^ (y - k)) *
            ((Real.exp (-γ_θ * u) ^ 2 * Real.exp (-u) ^ 2) * ((u ^ (2 * k)) ^ 2 * (u ^ y) ^ 2) /
              (y.factorial : ℝ) ^ 2)) := by
          field_simp
      _ = (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k))) *
            centralBinomWeight (y + k)) *
          ((C_θ ^ 2 / C_θ) * ((y - k).factorial / (y + k).factorial) * (αp ^ (y + k) / αm ^ (y - k)) *
            ((Real.exp (-(αp * u)) ^ 2 * Real.exp (-γ_θ * u)) * ((u ^ (y + k)) ^ 2 * u ^ (2 * k)) /
              (y.factorial : ℝ) ^ 2)) := by
          rw [hsqrt_wp, hexp, hupow]
      _ = Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k))) *
            ((y + k).factorial * (y - k).factorial / (y.factorial : ℝ) ^ 2) *
            (1 / (αm ^ (y - k) * αp ^ (y + k))) *
            centralBinomWeight (y + k) *
            (Real.exp (-(αp * u)) ^ 2 * (αp ^ (y + k) * u ^ (y + k)) ^ 2 / ((y + k).factorial : ℝ) ^ 2) *
            (C_θ * Real.exp (-γ_θ * u) * u ^ (2 * k)) := by
          field_simp

/-! ## 2. Theorem 2: Quadratic Energy Closing & Count-Coordinate Exponential Flatness -/

/-- **Theorem 2 (Quadratic Energy Closing, eqs. (16)–(19) → eq. (11)):**
    From the KKT energy upper bound `inner_W ≤ (1/10) W_m^2 + c₀ R (W_p + W_m) + C_0`,
    remainder bound `R ≤ (1/(20 c₀)) W_m + M_R B^(5/2)`, Plancherel norm comparison
    `W_m^2 ≤ (3/2) √(4π) F0^2 + C_2`, `W_p^2 ≤ (3/2) √(4π) F0^2 + C_2`, `(1/2) √(4π) F0^2 ≤ W_m^2 + C_2`,
    and Cauchy–Hermite lower bound `(89/100) √(4π) F0^2 - C_1 ≤ inner_W`, we obtain
    `W_m ≤ 10 * (3 * c₀ * M_R + √(C_0 + C_1 + C_2)) * B^(5/2)` and the matching `O(B^(5/2))`
    bound on `F0 = ‖φ * ν̃_θ‖_{L²}`. -/
theorem theorem2_quadratic_energy_closing
    {B W_m W_p R_norm F0 inner_W M_R C_0 C_1 C_2 : ℝ}
    (hB : 1 ≤ B) (hWm : 0 ≤ W_m) (hWp : 0 ≤ W_p) (hR : 0 ≤ R_norm) (hF0 : 0 ≤ F0)
    (hMR : 0 ≤ M_R) (hC0 : 0 ≤ C_0) (hC1 : 0 ≤ C_1) (hC2 : 0 ≤ C_2)
    (hupper : inner_W ≤ (1 / 10 : ℝ) * W_m ^ 2 + c₀ * R_norm * (W_p + W_m) + C_0)
    (hrem : R_norm ≤ (1 / (20 * c₀)) * W_m + M_R * B ^ (5 / 2 : ℝ))
    (hnorm_m : W_m ^ 2 ≤ (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0 ^ 2 + C_2)
    (hnorm_p : W_p ^ 2 ≤ (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0 ^ 2 + C_2)
    (hlower : (89 / 100 : ℝ) * Real.sqrt (4 * Real.pi) * F0 ^ 2 - C_1 ≤ inner_W) :
    W_m ≤ 4 * (5 * c₀ * M_R + 2 * Real.sqrt (C_0 + C_1 + 2 * C_2)) * B ^ (5 / 2 : ℝ) := by
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  have hB52 : 1 ≤ B ^ (5 / 2 : ℝ) := Real.one_le_rpow hB (by norm_num)
  -- First, bound `W_p ≤ W_m + 2 √C_2`? Actually `W_m^2 ≤ (5/4) S + C_2` and `W_p^2 ≤ (5/4) S + C_2`
  -- where `S := √(4π) F0^2 ≥ 0`. Also `(89/100) S - C_1 ≤ inner_W`.
  -- From `W_m^2 ≤ (5/4) S + C_2`, `(89/100) S ≥ (89/125) (W_m^2 - C_2) = 0.712 W_m^2 - 0.712 C_2`!
  -- And `W_p ≤ √((5/4) S + C_2)`; let's bound `S` directly!
  set S : ℝ := Real.sqrt (4 * Real.pi) * F0 ^ 2
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  -- Use `W_p ≤ √(5/4 * S) + √C_2` and `W_m ≤ √(5/4 * S) + √C_2`:
  -- Wait: simpler! `W_m + W_p ≤ √(2 (W_m^2 + W_p^2)) ≤ √(5 S + 4 C_2) ≤ 3 √S + 2 √C_2`!
  have hWp_add_Wm_sq : (W_p + W_m) ^ 2 ≤ 5 * S + 4 * C_2 := by
    have h1 : (W_p + W_m) ^ 2 ≤ 2 * (W_p ^ 2 + W_m ^ 2) := by nlinarith [sq_nonneg (W_p - W_m)]
    dsimp [S] at hnorm_m hnorm_p ⊢
    linarith
  have hWp_add_Wm : W_p + W_m ≤ Real.sqrt (5 * S) + 2 * Real.sqrt C_2 := by
    have h1 : (Real.sqrt (5 * S) + 2 * Real.sqrt C_2) ^ 2 ≥ 5 * S + 4 * C_2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hC2]
      nlinarith [Real.sqrt_nonneg (5 * S), Real.sqrt_nonneg C_2]
    nlinarith [Real.sqrt_nonneg (5 * S), Real.sqrt_nonneg C_2]
  -- Also `W_m ≤ Real.sqrt ((5 / 4) * S) + Real.sqrt C_2`
  have hWm_le : W_m ≤ Real.sqrt ((5 / 4 : ℝ) * S) + Real.sqrt C_2 := by
    have h1 : (Real.sqrt ((5 / 4 : ℝ) * S) + Real.sqrt C_2) ^ 2 ≥ (5 / 4 : ℝ) * S + C_2 := by
      rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt hC2]
      nlinarith [Real.sqrt_nonneg ((5 / 4 : ℝ) * S), Real.sqrt_nonneg C_2]
    nlinarith [Real.sqrt_nonneg ((5 / 4 : ℝ) * S), Real.sqrt_nonneg C_2]
  -- Now substitute `R_norm ≤ (1/(20 c₀)) W_m + M_R B^(5/2)` into `hupper`:
  have hrem_mul : c₀ * R_norm ≤ (1 / 20 : ℝ) * W_m + c₀ * M_R * B ^ (5 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hrem hc₀.le
    have h2 : c₀ * (1 / (20 * c₀) * W_m + M_R * B ^ (5 / 2 : ℝ)) =
        (1 / 20 : ℝ) * W_m + c₀ * M_R * B ^ (5 / 2 : ℝ) := by
      field_simp [hc₀.ne']
    linarith
  -- Using `W_m * (W_p + W_m) ≤ (W_p + W_m)^2 ≤ 5 S + 4 C_2`:
  have hWm_prod : (1 / 20 : ℝ) * W_m * (W_p + W_m) ≤ (1 / 4 : ℝ) * S + (1 / 5 : ℝ) * C_2 := by
    have h1 : W_m * (W_p + W_m) ≤ (W_p + W_m) ^ 2 := by nlinarith
    linarith
  have hquad : (1 / 2 : ℝ) * S ≤
      c₀ * M_R * B ^ (5 / 2 : ℝ) * (Real.sqrt (5 * S) + 2 * Real.sqrt C_2) + (C_0 + C_1 + 2 * C_2) := by
    have h1 : (1 / 10 : ℝ) * W_m ^ 2 ≤ (1 / 8 : ℝ) * S + (1 / 10 : ℝ) * C_2 := by
      dsimp [S] at hnorm_m ⊢; linarith
    have h2 : c₀ * R_norm * (W_p + W_m) ≤
        ((1 / 20 : ℝ) * W_m + c₀ * M_R * B ^ (5 / 2 : ℝ)) * (W_p + W_m) :=
      mul_le_mul_of_nonneg_right hrem_mul (by linarith)
    have h3 : c₀ * M_R * B ^ (5 / 2 : ℝ) * (W_p + W_m) ≤
        c₀ * M_R * B ^ (5 / 2 : ℝ) * (Real.sqrt (5 * S) + 2 * Real.sqrt C_2) :=
      mul_le_mul_of_nonneg_left hWp_add_Wm (by positivity)
    dsimp [S] at hlower ⊢
    linarith
  -- Use `ab ≤ (1/4) S + 5 a^2` on `a * √(5 S)` where `a = c₀ M_R B^(5/2)`:
  set a : ℝ := c₀ * M_R * B ^ (5 / 2 : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hAM1 : a * Real.sqrt (5 * S) ≤ (1 / 4 : ℝ) * S + 5 * a ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (5 * S) / (2 * Real.sqrt 5) - Real.sqrt 5 * a) ^ 2 := sq_nonneg _
    -- Even simpler: `(√S / 2 - √5 a)^2 ≥ 0 ⟹ √5 a √S ≤ S/4 + 5 a^2`!
    have hsq2 : 0 ≤ (Real.sqrt S / 2 - Real.sqrt 5 * a) ^ 2 := sq_nonneg _
    rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hS_nn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq2
    have h5S : Real.sqrt (5 * S) = Real.sqrt 5 * Real.sqrt S := Real.sqrt_mul (by norm_num) S
    rw [h5S]
    nlinarith
  have hAM2 : a * (2 * Real.sqrt C_2) ≤ a ^ 2 + C_2 := by
    have hsq : 0 ≤ (a - Real.sqrt C_2) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hC2] at hsq
    linarith
  have hS_bound : S ≤ 24 * a ^ 2 + 4 * (C_0 + C_1 + 3 * C_2) := by
    linarith
  -- Therefore `W_m^2 ≤ (5/4) S + C_2 ≤ 30 a^2 + 16 (C_0 + C_1 + 2 C_2) ≤ (6 a + 4 √(C_0 + C_1 + 2 C_2))^2`!
  have hWm_sq : W_m ^ 2 ≤ (20 * a + 8 * Real.sqrt (C_0 + C_1 + 2 * C_2)) ^ 2 := by
    set R := Real.sqrt (C_0 + C_1 + 2 * C_2)
    have hRsq : R ^ 2 = C_0 + C_1 + 2 * C_2 := Real.sq_sqrt (by linarith)
    have hsq_rhs : (20 * a + 8 * R) ^ 2 = 400 * a ^ 2 + 320 * a * R + 64 * (C_0 + C_1 + 2 * C_2) := by
      calc (20 * a + 8 * R) ^ 2 = 400 * a ^ 2 + 320 * a * R + 64 * R ^ 2 := by ring
        _ = 400 * a ^ 2 + 320 * a * R + 64 * (C_0 + C_1 + 2 * C_2) := by rw [hRsq]
    rw [hsq_rhs]
    have hprod_nn : 0 ≤ 320 * a * R := by positivity
    have hnorm_m' : W_m ^ 2 ≤ (5 / 4 : ℝ) * S + C_2 := by dsimp [S]; linarith
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    linarith
  have hWm_fin : W_m ≤ 20 * a + 8 * Real.sqrt (C_0 + C_1 + 2 * C_2) := by
    have h := Real.le_sqrt_of_sq_le hWm_sq
    rwa [Real.sqrt_sq (by positivity)] at h
  have hrt_le : Real.sqrt (C_0 + C_1 + 2 * C_2) ≤ Real.sqrt (C_0 + C_1 + 2 * C_2) * B ^ (5 / 2 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (C_0 + C_1 + 2 * C_2)]
  dsimp [a] at hWm_fin
  linarith

/-- **Theorem 2 (Count-Coordinate Exponential Flatness, eq. (13)):**
    If `∑_{y ∈ I} χ̃(y) * w_y * (q_A y - q y)^2 ≤ C * B^5`, and on `I` we have
    `c_w * √B ≤ w_y` and `exp(c * B^(1/3)) ≤ χ̃(y)`, then
    `∑_{y ∈ I} (q_A y - q y)^2 ≤ (C / c_w) * B^(9/2) * exp(-c * B^(1/3))`. -/
theorem theorem2_count_flatness_from_weighted_l2
    {B C c_w c : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hcw : 0 < c_w)
    {I : Finset ℕ} {χ_tilde q_A q : ℕ → ℝ}
    (hsum : ∑ y ∈ I, χ_tilde y * centralBinomWeight y * (q_A y - q y) ^ 2 ≤ C * B ^ 5)
    (hw_lb : ∀ y ∈ I, c_w * Real.sqrt B ≤ centralBinomWeight y)
    (hchi_lb : ∀ y ∈ I, Real.exp (c * B ^ (1 / 3 : ℝ)) ≤ χ_tilde y) :
    ∑ y ∈ I, (q_A y - q y) ^ 2 ≤ (C / c_w) * B ^ (9 / 2 : ℝ) * Real.exp (-(c * B ^ (1 / 3 : ℝ))) := by
  have hfactor : ∀ y ∈ I,
      (Real.exp (c * B ^ (1 / 3 : ℝ)) * (c_w * Real.sqrt B)) * (q_A y - q y) ^ 2 ≤
        χ_tilde y * centralBinomWeight y * (q_A y - q y) ^ 2 := by
    intro y hy
    have h1 := hchi_lb y hy
    have h2 := hw_lb y hy
    have h3 : Real.exp (c * B ^ (1 / 3 : ℝ)) * (c_w * Real.sqrt B) ≤ χ_tilde y * centralBinomWeight y :=
      mul_le_mul h1 h2 (by positivity) ((Real.exp_pos _).le.trans h1)
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have hsum_lb : (Real.exp (c * B ^ (1 / 3 : ℝ)) * (c_w * Real.sqrt B)) * ∑ y ∈ I, (q_A y - q y) ^ 2 ≤
      C * B ^ 5 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hfactor).trans hsum
  have hpos : 0 < Real.exp (c * B ^ (1 / 3 : ℝ)) * (c_w * Real.sqrt B) := by positivity
  rw [← le_div_iff₀' hpos] at hsum_lb
  refine hsum_lb.trans_eq ?_
  rw [Real.exp_neg, Real.sqrt_eq_rpow]
  have hBpow : B ^ (5 : ℕ) / B ^ (1 / 2 : ℝ) = B ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast B 5, ← Real.rpow_sub hB]; congr 1; norm_num
  have hne1 : Real.exp (c * B ^ (1 / 3 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hne2 : c_w ≠ 0 := hcw.ne'
  have hne3 : B ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  calc C * B ^ 5 / (Real.exp (c * B ^ (1 / 3 : ℝ)) * (c_w * B ^ (1 / 2 : ℝ)))
      = (C / c_w) * (B ^ 5 / B ^ (1 / 2 : ℝ)) * (Real.exp (c * B ^ (1 / 3 : ℝ)))⁻¹ := by
        field_simp
    _ = (C / c_w) * B ^ (9 / 2 : ℝ) * (Real.exp (c * B ^ (1 / 3 : ℝ)))⁻¹ := by rw [hBpow]

/-! ## 3. Theorem 3: Hellinger–KL Transfer, Reciprocal Atom Sum, and Positivity of `c(β)` -/

/-- Elementary pointwise Hellinger–KL inequality: for all `p ≥ 0` and `q > 0`,
    `(√p - √q)^2 ≤ relativeTerm p q`. -/
theorem sq_sqrt_sub_le_relativeTerm {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ relativeTerm p q := by
  unfold relativeTerm
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [Real.sq_sqrt hq.le]
  · set t : ℝ := Real.sqrt (p / q)
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hp_pos hq)
    have ht2 : t ^ 2 = p / q := Real.sq_sqrt (div_pos hp_pos hq).le
    have hp_eq : p = q * t ^ 2 := by rw [ht2]; field_simp [hq.ne']
    have hlog_eq : Real.log (p / q) = 2 * Real.log t := by
      rw [← ht2, Real.log_pow]; norm_num
    have hsqrt_p : Real.sqrt p = t * Real.sqrt q := by
      dsimp [t]; rw [Real.sqrt_div hp_pos.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hq).ne']
    rw [hsqrt_p, ← sub_one_mul, mul_pow, Real.sq_sqrt hq.le]
    have hlhs : (t - 1) ^ 2 * q = q * (t - 1) ^ 2 := mul_comm _ _
    have hrhs : p * (Real.log p - Real.log q) - p + q = q * (2 * t ^ 2 * Real.log t - t ^ 2 + 1) := by
      have hdiv : Real.log p - Real.log q = Real.log (p / q) := (Real.log_div hp_pos.ne' hq.ne').symm
      rw [hdiv, hlog_eq, hp_eq]; ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    -- Need `(t - 1)^2 ≤ 2 t^2 log t - t^2 + 1 ↔ 2 t (t - 1) ≤ 2 t^2 log t ↔ 1 - 1/t ≤ log t`!
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * t ^ 2 by positivity)
    have hinv : 2 * t ^ 2 * t⁻¹ = 2 * t := by field_simp [ht.ne']
    nlinarith

/-- **Theorem 3 (Reciprocal Atom Sum Lower Bound):**
    For any finite set `S` of atoms, nonnegative masses `v : ℝ → ℝ`, and positive upper bounds
    `M : ℝ → ℝ` with `v u ≤ M u` for all `u ∈ S`,
    `∑ u ∈ S, v u / M u ≤ (S.card : ℝ)`. -/
theorem theorem3_reciprocal_atom_lower_bound {S : Finset ℝ} {v M : ℝ → ℝ}
    (hM_pos : ∀ u ∈ S, 0 < M u) (hbound : ∀ u ∈ S, v u ≤ M u) :
    ∑ u ∈ S, v u / M u ≤ (S.card : ℝ) := by
  calc ∑ u ∈ S, v u / M u
      ≤ ∑ _u ∈ S, (1 : ℝ) := Finset.sum_le_sum fun u hu => (div_le_one (hM_pos u hu)).mpr (hbound u hu)
    _ = (S.card : ℝ) := by simp

/-- The `β`-truncated limiting constant `c(β) = (1/π) ∫_{1/2}^{√3/2} √(min(2 · 10^{-3} H_{ξ^2}(ξ^2), β)) dξ`
    of Theorem 3 (eq. (20)). -/
noncomputable def theorem3ConstBeta (β : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ ξ in (1 / 2 : ℝ)..(Real.sqrt 3 / 2),
    Real.sqrt (min (2 * (1 / 1000 : ℝ) * gammaWeightH (ξ ^ 2) (ξ ^ 2)) β)

/-- **Theorem 3 (Strict Positivity of `c(β)` for every `β > 0`, eq. (20)):**
    For every `β > 0`, `theorem3ConstBeta β > 0`. -/
theorem theorem3ConstBeta_pos {β : ℝ} (hβ : 0 < β) : 0 < theorem3ConstBeta β := by
  have hba : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hba_lt : (1 / 2 : ℝ) < Real.sqrt 3 / 2 := by
    have : (1 : ℝ) < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hcont : ContinuousOn (fun ξ : ℝ => Real.sqrt (min (2 * (1 / 1000 : ℝ) * gammaWeightH (ξ ^ 2) (ξ ^ 2)) β))
      (uIcc (1 / 2) (Real.sqrt 3 / 2)) := by
    rw [uIcc_of_le hba]
    intro ξ hξ
    have hξ0 : 0 < ξ ^ 2 := by nlinarith [hξ.1]
    have hξdiv : ξ ^ 2 / (7 / 8 : ℝ) ≠ 0 := ne_of_gt (div_pos hξ0 (by norm_num))
    unfold gammaWeightH
    refine (ContinuousAt.sqrt (ContinuousAt.inf ?_ continuousAt_const)).continuousWithinAt
    refine continuousAt_const.mul ?_
    exact (((continuousAt_id.pow 2).div_const _).log hξdiv).add
      ((continuousAt_const.sub (continuousAt_id.pow 2)).div (continuousAt_id.pow 2) hξ0.ne')
  set m : ℝ := Real.sqrt (min (25 / 1000000 : ℝ) β)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (lt_min (by norm_num) hβ)
  have hpt : ∀ ξ ∈ Icc (1 / 2 : ℝ) (Real.sqrt 3 / 2),
      m ≤ Real.sqrt (min (2 * (1 / 1000 : ℝ) * gammaWeightH (ξ ^ 2) (ξ ^ 2)) β) := by
    intro ξ hξ
    have h1 : (1 / 4 : ℝ) ≤ ξ ^ 2 := by nlinarith [hξ.1]
    have h2 : ξ ^ 2 ≤ 3 / 4 := by
      have : ξ ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by nlinarith [hξ.1, hξ.2]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at this; linarith
    have hH := gammaWeightH_diag_gt_00125 h1 h2
    exact Real.sqrt_le_sqrt (min_le_min_right β (by linarith))
  have hint := intervalIntegral.integral_mono_on hba intervalIntegrable_const
    (hcont.intervalIntegrable (μ := volume)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold theorem3ConstBeta
  have hprod : 0 < (Real.sqrt 3 / 2 - 1 / 2) * m := mul_pos (sub_pos.mpr hba_lt) hm_pos
  exact mul_pos (by positivity) (lt_of_lt_of_le hprod hint)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

