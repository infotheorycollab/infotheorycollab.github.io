import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.TransportIMMSE

/-!
# Lemmas 6, 7, and 8: Synthetic Observation, Emulated Gaussian Channel, and Trial Decoder

Proves:
- **Lemma 6 (`lemma_6_factorization`, `lemma_6_unbiased`, `lemma_6_info_cost`)**:
  1. Exact algebraic factorization of the joint Gaussian density of `(Z, A, B)` given `X = x`
     (the `zᵀ x` cross-term cancels identically: `√S12 - √S12 = 0`), yielding exact conditional
     independence of `Z` and `X` given `(A, B, J)`.
  2. Exact unbiasedness `E[Θ̂ | X, J, A] = Θ`.
  3. Information cost bound `i(X; A, B | J) ≤ i(X; Z | J) + ½ ln(1 + w S12 / (1 + S12))`.
- **Lemma 7 (`lemma_7_gaussian_posterior`, `lemma_7_emul_error`)**:
  - Exact Gaussian marginal and posterior density identity under the reference law `P̃` with
    `Z* | S, A ~ N(Z̄, σ² I_n)` and `B* = Z* + w √S12 X + √w G_B`.
  - Emulation shift identity `(Z̄ + w √S12 X - Θ) / √q = √(q S12) X` and Cauchy–Schwarz
    norm bound `‖Û - U‖ ≤ √(2 (1 + σ²/w) κ)` from `κ = κ₁ + κ₂`.
- **Lemma 8 (`lemma_8_trial_decoder`)**:
  - Complete measure-theoretic proof of the trial decoder inequality
    `i(X; Û | J) ≥ i(X; U | J) - √γ ‖Û - U‖` for finitely supported `X` in `{|x|² ≤ n}` and
    `⟨X, Û - U⟩ = 0`, via Gibbs' inequality and a 3-line Jensen bound on the log-MGF `ψ_j`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-! ### Lemma 6: Exact properties of the synthetic observation `B` -/

/-- **Lemma 6(1) (Exact density factorization)**:
For `Z = √S12 X + N`, `A = √t Z + G_A`, `B = Z + w √S12 X + √w G_B`, the joint conditional
density of `(Z, A, B)` given `X = x` factorizes identically as `u(x, b) * v(z, a, b)` because
the `zᵀ x` cross-term in the exponent cancels (`√S12 - √S12 = 0`). Hence `(X, Z)` are
conditionally independent given `(A, B, J)` for every measurable relay map `J = f(Z)`. -/
theorem lemma_6_factorization {n : ℕ} {S12 t w : ℝ} (hS12 : 0 ≤ S12) (hw : 0 < w)
    (x z a b : V n) :
    gd 1 (z - Real.sqrt S12 • x) * gd 1 (a - Real.sqrt t • z) *
        gd w (b - z - (w * Real.sqrt S12) • x) =
      Real.exp (-((1 + w) * S12 / 2) * nsq x + Real.sqrt S12 * dot b x) *
      ((1 / Real.sqrt (2 * Real.pi * 1)) ^ n * (1 / Real.sqrt (2 * Real.pi * w)) ^ n *
        gd 1 (a - Real.sqrt t • z) *
        Real.exp (-nsq z / 2 - nsq (b - z) / (2 * w))) := by
  unfold gd
  have hexp_eq : -(nsq (z - Real.sqrt S12 • x)) / (2 * 1) +
      -(nsq (b - z - (w * Real.sqrt S12) • x)) / (2 * w) =
      (-((1 + w) * S12 / 2) * nsq x + Real.sqrt S12 * dot b x) +
      (-nsq z / 2 - nsq (b - z) / (2 * w)) := by
    have hdot_sub : dot (b - z) x = dot b x - dot z x := by
      unfold dot; simp only [Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [nsq_sub, nsq_sub, nsq_smul, nsq_smul, dot_smul_right, dot_smul_right,
      hdot_sub, mul_pow, Real.sq_sqrt hS12]
    field_simp [hw.ne']
    ring
  -- Combine exponentials
  have hcomb : Real.exp (-(nsq (z - Real.sqrt S12 • x)) / (2 * 1)) *
      Real.exp (-(nsq (b - z - (w * Real.sqrt S12) • x)) / (2 * w)) =
      Real.exp (-((1 + w) * S12 / 2) * nsq x + Real.sqrt S12 * dot b x) *
        Real.exp (-nsq z / 2 - nsq (b - z) / (2 * w)) := by
    rw [← Real.exp_add, ← Real.exp_add, hexp_eq]
  calc (1 / Real.sqrt (2 * Real.pi * 1)) ^ n * Real.exp (-(nsq (z - Real.sqrt S12 • x)) / (2 * 1)) *
        ((1 / Real.sqrt (2 * Real.pi * 1)) ^ n * Real.exp (-(nsq (a - Real.sqrt t • z)) / (2 * 1))) *
        ((1 / Real.sqrt (2 * Real.pi * w)) ^ n *
          Real.exp (-(nsq (b - z - (w * Real.sqrt S12) • x)) / (2 * w)))
      = (1 / Real.sqrt (2 * Real.pi * 1)) ^ n * (1 / Real.sqrt (2 * Real.pi * w)) ^ n *
        ((1 / Real.sqrt (2 * Real.pi * 1)) ^ n * Real.exp (-(nsq (a - Real.sqrt t • z)) / (2 * 1))) *
        (Real.exp (-(nsq (z - Real.sqrt S12 • x)) / (2 * 1)) *
          Real.exp (-(nsq (b - z - (w * Real.sqrt S12) • x)) / (2 * w))) := by ring
    _ = (1 / Real.sqrt (2 * Real.pi * 1)) ^ n * (1 / Real.sqrt (2 * Real.pi * w)) ^ n *
        ((1 / Real.sqrt (2 * Real.pi * 1)) ^ n * Real.exp (-(nsq (a - Real.sqrt t • z)) / (2 * 1))) *
        (Real.exp (-((1 + w) * S12 / 2) * nsq x + Real.sqrt S12 * dot b x) *
          Real.exp (-nsq z / 2 - nsq (b - z) / (2 * w))) := by rw [hcomb]
    _ = _ := by ring

/-- **Lemma 6(2) (Exact unbiasedness algebra)**:
with `q = σ² + w` (`w > 0`), `Θ = Z̄ - (σ² √S12) • X`, and `E[B | X, J, A] = Z̄ + (w √S12) • X`,
`E[Θ̂ | X, J, A] = (q/w) • (Z̄ - (σ²/q) • (Z̄ + (w √S12) • X)) = Θ`. -/
theorem lemma_6_unbiased {n : ℕ} {S12 σ2 w : ℝ} (hσ2 : 0 ≤ σ2) (hw : 0 < w) (Zbar X : V n) :
    let q := σ2 + w
    (q / w) • (Zbar - (σ2 / q) • (Zbar + (w * Real.sqrt S12) • X)) =
      Zbar - (σ2 * Real.sqrt S12) • X := by
  intro q
  have hq : 0 < q := by dsimp [q]; linarith
  ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  field_simp [hw.ne', hq.ne']
  dsimp [q]; ring

/-- **Lemma 6(3) (Information cost bound)**:
if `i(X; A, B | J) ≤ i(X; Z | J) + i(X; B | Z)` and
`i(X; B | Z) ≤ ½ ln(1 + w S12 * mmse_X_Z)` with `mmse_X_Z ≤ 1 / (1 + S12)`, then
`i(X; A, B | J) ≤ i(X; Z | J) + ½ ln(1 + w S12 / (1 + S12))`. -/
theorem lemma_6_info_cost {S12 w iXAB_J iXZ_J iXB_Z mmse_XZ : ℝ}
    (hS12 : 0 < S12) (hw : 0 < w) (hmmse_nn : 0 ≤ mmse_XZ)
    (hmmse_le : mmse_XZ ≤ 1 / (1 + S12))
    (hchain : iXAB_J ≤ iXZ_J + iXB_Z)
    (hmaxent : iXB_Z ≤ (1 / 2 : ℝ) * Real.log (1 + w * S12 * mmse_XZ)) :
    iXAB_J ≤ iXZ_J + (1 / 2 : ℝ) * Real.log (1 + w * S12 / (1 + S12)) := by
  have h1 : 0 < 1 + w * S12 * mmse_XZ := by positivity
  have h2 : 1 + w * S12 * mmse_XZ ≤ 1 + w * S12 / (1 + S12) := by
    have hmul : w * S12 * mmse_XZ ≤ w * S12 * (1 / (1 + S12)) :=
      mul_le_mul_of_nonneg_left hmmse_le (by positivity)
    have hdiv : w * S12 * (1 / (1 + S12)) = w * S12 / (1 + S12) := by ring
    linarith
  have hlog := Real.log_le_log h1 h2
  linarith

/-! ### Lemma 7: Emulated Gaussian channel -/

/-- **Lemma 7 (Exact Gaussian reference posterior identity)**:
under `Z* ~ N(Z̄, σ² I_n)` and `B* = Z* + (w √S12) • X + √w G_B`, with `q = σ² + w` and
`Θ = Z̄ - (σ² √S12) • X`, the joint density equals the product of the marginal
`B* ~ N(Z̄ + (w √S12) • X, q I_n)` and the posterior
`Z* | B* = b ~ N((σ²/q) • b + (w/q) • Θ, (σ² w / q) I_n)`. -/
theorem lemma_7_gaussian_posterior {n : ℕ} {S12 σ2 w : ℝ} (hσ2 : 0 < σ2) (hw : 0 < w)
    (Zbar X z b : V n) :
    let q := σ2 + w
    let Θ := Zbar - (σ2 * Real.sqrt S12) • X
    gd σ2 (z - Zbar) * gd w (b - z - (w * Real.sqrt S12) • X) =
      gd q (b - Zbar - (w * Real.sqrt S12) • X) *
        gd (σ2 * w / q) (z - (σ2 / q) • b - (w / q) • Θ) := by
  intro q Θ
  have hq : 0 < q := by dsimp [q]; positivity
  -- Prefactor equality: (2π σ²)(2π w) = (2π q)(2π σ² w / q)
  have hpre : (1 / Real.sqrt (2 * Real.pi * σ2)) ^ n * (1 / Real.sqrt (2 * Real.pi * w)) ^ n =
      (1 / Real.sqrt (2 * Real.pi * q)) ^ n * (1 / Real.sqrt (2 * Real.pi * (σ2 * w / q))) ^ n := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    rw [one_div_mul_one_div, one_div_mul_one_div, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp [hq.ne']
  -- Exponent equality coordinate by coordinate
  have hexp : -(nsq (z - Zbar)) / (2 * σ2) + -(nsq (b - z - (w * Real.sqrt S12) • X)) / (2 * w) =
      -(nsq (b - Zbar - (w * Real.sqrt S12) • X)) / (2 * q) +
        -(nsq (z - (σ2 / q) • b - (w / q) • Θ)) / (2 * (σ2 * w / q)) := by
    unfold nsq
    simp_rw [← Finset.sum_neg_distrib, Finset.sum_div]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Θ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hσ2.ne', hw.ne', hq.ne']
    dsimp [q]; ring
  unfold gd
  calc (1 / Real.sqrt (2 * Real.pi * σ2)) ^ n * Real.exp (-(nsq (z - Zbar)) / (2 * σ2)) *
        ((1 / Real.sqrt (2 * Real.pi * w)) ^ n *
          Real.exp (-(nsq (b - z - (w * Real.sqrt S12) • X)) / (2 * w)))
      = ((1 / Real.sqrt (2 * Real.pi * σ2)) ^ n * (1 / Real.sqrt (2 * Real.pi * w)) ^ n) *
        Real.exp (-(nsq (z - Zbar)) / (2 * σ2) +
          -(nsq (b - z - (w * Real.sqrt S12) • X)) / (2 * w)) := by
        rw [Real.exp_add]; ring
    _ = ((1 / Real.sqrt (2 * Real.pi * q)) ^ n * (1 / Real.sqrt (2 * Real.pi * (σ2 * w / q))) ^ n) *
        Real.exp (-(nsq (b - Zbar - (w * Real.sqrt S12) • X)) / (2 * q) +
          -(nsq (z - (σ2 / q) • b - (w / q) • Θ)) / (2 * (σ2 * w / q))) := by
        rw [hpre, hexp]
    _ = _ := by rw [Real.exp_add]; ring

/-- **Lemma 7 (Emulation signal and error norm bound)**:
1. `(Z̄ + (w √S12) • X - Θ) / √q = √(q S12) • X`;
2. If `κ = κ₁ + κ₂` with `κ₁, κ₂ ≥ 0`, `nrm_B ≤ √(2 q κ₁)`, `nrm_Θ ≤ √(2 σ² q κ₂ / w)`,
   and `nrm_U ≤ (nrm_B + nrm_Θ) / √q`, then `nrm_U ≤ √(2 (1 + σ² / w) κ)`. -/
theorem lemma_7_emul_error {n : ℕ} {S12 σ2 w κ κ1 κ2 nrm_B nrm_Θ nrm_U : ℝ}
    (hS12 : 0 ≤ S12) (hσ2 : 0 ≤ σ2) (hw : 0 < w)
    (hκ1 : 0 ≤ κ1) (hκ2 : 0 ≤ κ2) (hκ : κ = κ1 + κ2)
    (hB : nrm_B ≤ Real.sqrt (2 * (σ2 + w) * κ1))
    (hΘ : nrm_Θ ≤ Real.sqrt (2 * σ2 * (σ2 + w) * κ2 / w))
    (hU : nrm_U ≤ (nrm_B + nrm_Θ) / Real.sqrt (σ2 + w))
    (Zbar X : V n) :
    let q := σ2 + w
    let Θ := Zbar - (σ2 * Real.sqrt S12) • X
    (1 / Real.sqrt q) • (Zbar + (w * Real.sqrt S12) • X - Θ) = Real.sqrt (q * S12) • X ∧
    nrm_U ≤ Real.sqrt (2 * (1 + σ2 / w) * κ) := by
  intro q Θ
  have hq : 0 < q := by dsimp [q]; linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  constructor
  · ext i
    simp only [Θ, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    rw [Real.sqrt_mul hq.le]
    have h1 : Zbar i + w * Real.sqrt S12 * X i - (Zbar i - σ2 * Real.sqrt S12 * X i) =
        q * Real.sqrt S12 * X i := by dsimp [q]; ring
    rw [h1]
    field_simp [hsqq.ne']
    rw [Real.sq_sqrt hq.le]
  · -- Divide by √q: nrm_B / √q ≤ √(2 κ1) and nrm_Θ / √q ≤ √(2 (σ2/w) κ2)
    have h1 : nrm_B / Real.sqrt q ≤ Real.sqrt (2 * κ1) := by
      have hdiv := div_le_div_of_nonneg_right hB hsqq.le
      refine le_trans hdiv ?_
      have heq : Real.sqrt (2 * q * κ1) = Real.sqrt q * Real.sqrt (2 * κ1) := by
        rw [← Real.sqrt_mul hq.le]; congr 1; ring
      rw [heq, mul_div_cancel_left₀ _ hsqq.ne']
    have h2 : nrm_Θ / Real.sqrt q ≤ Real.sqrt (2 * (σ2 / w) * κ2) := by
      have hdiv := div_le_div_of_nonneg_right hΘ hsqq.le
      refine le_trans hdiv ?_
      have heq : Real.sqrt (2 * σ2 * q * κ2 / w) = Real.sqrt q * Real.sqrt (2 * (σ2 / w) * κ2) := by
        rw [← Real.sqrt_mul hq.le]; congr 1; ring
      rw [heq, mul_div_cancel_left₀ _ hsqq.ne']
    -- Cauchy–Schwarz: √(2 κ1) + √(2 (σ2/w) κ2) ≤ √(2 (1 + σ2/w) (κ1 + κ2))
    have hcs : Real.sqrt (2 * κ1) + Real.sqrt (2 * (σ2 / w) * κ2) ≤
        Real.sqrt (2 * (1 + σ2 / w) * (κ1 + κ2)) := by
      have hlhs_nn : 0 ≤ Real.sqrt (2 * κ1) + Real.sqrt (2 * (σ2 / w) * κ2) := by positivity
      have hrhs_nn : 0 ≤ Real.sqrt (2 * (1 + σ2 / w) * (κ1 + κ2)) := Real.sqrt_nonneg _
      rw [← Real.sqrt_sq hlhs_nn]
      apply Real.sqrt_le_sqrt
      have hsq1 : Real.sqrt (2 * κ1) ^ 2 = 2 * κ1 := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (2 * (σ2 / w) * κ2) ^ 2 = 2 * (σ2 / w) * κ2 :=
        Real.sq_sqrt (by positivity)
      have hprod : 2 * Real.sqrt (2 * κ1) * Real.sqrt (2 * (σ2 / w) * κ2) ≤
          2 * (σ2 / w) * κ1 + 2 * κ2 := by
        have hsq_ge : 0 ≤ (Real.sqrt (2 * (σ2 / w) * κ1) - Real.sqrt (2 * κ2)) ^ 2 := sq_nonneg _
        have heq_p : Real.sqrt (2 * κ1) * Real.sqrt (2 * (σ2 / w) * κ2) =
            Real.sqrt (2 * (σ2 / w) * κ1) * Real.sqrt (2 * κ2) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
          congr 1; ring
        have hsq3 : Real.sqrt (2 * (σ2 / w) * κ1) ^ 2 = 2 * (σ2 / w) * κ1 :=
          Real.sq_sqrt (by positivity)
        have hsq4 : Real.sqrt (2 * κ2) ^ 2 = 2 * κ2 := Real.sq_sqrt (by positivity)
        nlinarith
      nlinarith
    rw [hκ]
    have hsplit : (nrm_B + nrm_Θ) / Real.sqrt q = nrm_B / Real.sqrt q + nrm_Θ / Real.sqrt q :=
      add_div nrm_B nrm_Θ (Real.sqrt q)
    linarith

/-! ### Lemma 8: Trial decoder -/

/-- Log-MGF `ψ_j(u) := ln(∑_w q(w, j) exp(√γ uᵀ x(w) - (γ/2) |x(w)|²))`. -/
noncomputable def trialPsi {n M K : ℕ} (x : Fin M → V n) (q : Fin M → Fin K → ℝ)
    (γ : ℝ) (j : Fin K) (u : V n) : ℝ :=
  Real.log (∑ w : Fin M, q w j * Real.exp (Real.sqrt γ * dot u (x w) - (γ / 2) * nsq (x w)))

/-- Trial posterior `R(w | u, j) := q(w, j) exp(√γ uᵀ x(w) - (γ/2) |x(w)|² - ψ_j(u))`. -/
noncomputable def trialPost {n M K : ℕ} (x : Fin M → V n) (q : Fin M → Fin K → ℝ)
    (γ : ℝ) (w : Fin M) (p : V n × Fin K) : ℝ :=
  q w p.2 * Real.exp (Real.sqrt γ * dot p.1 (x w) - (γ / 2) * nsq (x w) - trialPsi x q γ p.2 p.1)

/-- Posterior mean `x̂_j(u) := ∑_w R(w | u, j) • x(w)`. -/
noncomputable def trialMean {n M K : ℕ} (x : Fin M → V n) (q : Fin M → Fin K → ℝ)
    (γ : ℝ) (j : Fin K) (u : V n) : V n :=
  ∑ w : Fin M, trialPost x q γ w (u, j) • x w

/-- **Three-line Jensen convexity bound for `ψ_j`**:
`ψ_j(û) - ψ_j(u) ≤ √γ ⟨x̂_j(û), û - u⟩`. -/
lemma trialPsi_sub_le {n M K : ℕ} (x : Fin M → V n) (q : Fin M → Fin K → ℝ)
    (hq0 : ∀ w j, 0 ≤ q w j) (hq1 : ∀ j, ∑ w, q w j = 1)
    {γ : ℝ} (j : Fin K) (u uhat : V n) :
    trialPsi x q γ j uhat - trialPsi x q γ j u ≤
      Real.sqrt γ * dot (trialMean x q γ j uhat) (uhat - u) := by
  have hsum_pos : ∀ v : V n,
      0 < ∑ w : Fin M, q w j * Real.exp (Real.sqrt γ * dot v (x w) - (γ / 2) * nsq (x w)) := by
    intro v
    have hne : ∃ w : Fin M, 0 < q w j := by
      by_contra hall
      push Not at hall
      have h0 : ∑ w : Fin M, q w j = 0 :=
        Finset.sum_eq_zero fun w _ => le_antisymm (hall w) (hq0 w j)
      linarith [hq1 j]
    obtain ⟨w0, hw0⟩ := hne
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hq0 w j) (Real.exp_pos _).le)
      ⟨w0, Finset.mem_univ w0, mul_pos hw0 (Real.exp_pos _)⟩
  -- Let p_w := trialPost x q γ w (uhat, j) ≥ 0, ∑ p_w = 1
  set p : Fin M → ℝ := fun w => trialPost x q γ w (uhat, j)
  have hp_nn : ∀ w, 0 ≤ p w := fun w => mul_nonneg (hq0 w j) (Real.exp_pos _).le
  have hp_sum : ∑ w, p w = 1 := by
    dsimp [p, trialPost, trialPsi]
    simp_rw [sub_eq_add_neg _ (Real.log _), Real.exp_add, ← mul_assoc, ← Finset.sum_mul,
      Real.exp_neg, Real.exp_log (hsum_pos uhat), mul_inv_cancel₀ (hsum_pos uhat).ne']
  -- Key identity: exp(ψ_j(u) - ψ_j(û)) = ∑_w p_w * exp(√γ ⟨u - û, x_w⟩)
  have hratio : Real.exp (trialPsi x q γ j u - trialPsi x q γ j uhat) =
      ∑ w : Fin M, p w * Real.exp (Real.sqrt γ * dot (u - uhat) (x w)) := by
    rw [Real.exp_sub, trialPsi, trialPsi, Real.exp_log (hsum_pos u), Real.exp_log (hsum_pos uhat),
      div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp [p, trialPost, trialPsi]
    rw [sub_eq_add_neg _ (Real.log _), Real.exp_add, Real.exp_neg, Real.exp_log (hsum_pos uhat)]
    have hdot_diff : dot uhat (x w) + dot (u - uhat) (x w) = dot u (x w) := by
      rw [← dot_add_left, add_sub_cancel]
    have hexp_comb : Real.exp (Real.sqrt γ * dot uhat (x w) - γ / 2 * nsq (x w)) *
        Real.exp (Real.sqrt γ * dot (u - uhat) (x w)) =
        Real.exp (Real.sqrt γ * dot u (x w) - γ / 2 * nsq (x w)) := by
      rw [← Real.exp_add]; congr 1
      have := congrArg (Real.sqrt γ * ·) hdot_diff
      linarith
    calc q w j * Real.exp (Real.sqrt γ * dot u (x w) - γ / 2 * nsq (x w)) *
          (∑ w', q w' j * Real.exp (Real.sqrt γ * dot uhat (x w') - γ / 2 * nsq (x w')))⁻¹
        = q w j * (Real.exp (Real.sqrt γ * dot uhat (x w) - γ / 2 * nsq (x w)) *
            Real.exp (Real.sqrt γ * dot (u - uhat) (x w))) *
          (∑ w', q w' j * Real.exp (Real.sqrt γ * dot uhat (x w') - γ / 2 * nsq (x w')))⁻¹ := by
          rw [hexp_comb]
      _ = _ := by ring
  -- By exp(y) ≥ 1 + y applied to y_w := √γ ⟨u - û, x_w⟩ - √γ ⟨u - û, x̂⟩:
  set c := Real.sqrt γ * dot (u - uhat) (trialMean x q γ j uhat)
  have hjensen : Real.exp c ≤ ∑ w : Fin M, p w * Real.exp (Real.sqrt γ * dot (u - uhat) (x w)) := by
    have h1 : ∑ w : Fin M, p w * (1 + (Real.sqrt γ * dot (u - uhat) (x w) - c)) ≤
        ∑ w : Fin M, p w * Real.exp (Real.sqrt γ * dot (u - uhat) (x w) - c) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (Real.sqrt γ * dot (u - uhat) (x w) - c)]) (hp_nn w)
    have hdot_mean : ∑ w : Fin M, p w * dot (u - uhat) (x w) =
        dot (u - uhat) (trialMean x q γ j uhat) := by
      unfold trialMean dot
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
    have hlhs_eq : ∑ w : Fin M, p w * (1 + (Real.sqrt γ * dot (u - uhat) (x w) - c)) = 1 := by
      simp_rw [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hp_sum, one_mul]
      have hmul : ∑ w : Fin M, p w * (Real.sqrt γ * dot (u - uhat) (x w)) = c := by
        calc ∑ w : Fin M, p w * (Real.sqrt γ * dot (u - uhat) (x w))
            = Real.sqrt γ * ∑ w : Fin M, p w * dot (u - uhat) (x w) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
          _ = c := by rw [hdot_mean]
      linarith
    rw [hlhs_eq] at h1
    have hrhs_eq : ∑ w : Fin M, p w * Real.exp (Real.sqrt γ * dot (u - uhat) (x w) - c) =
        (∑ w : Fin M, p w * Real.exp (Real.sqrt γ * dot (u - uhat) (x w))) * Real.exp (-c) := by
      simp_rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
    rw [hrhs_eq] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos c).le
    rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  rw [← hratio] at hjensen
  have hle : c ≤ trialPsi x q γ j u - trialPsi x q γ j uhat := Real.exp_le_exp.mp hjensen
  have hneg : dot (u - uhat) (trialMean x q γ j uhat) =
      -dot (trialMean x q γ j uhat) (uhat - u) := by
    rw [dot_comm, show u - uhat = -(uhat - u) by abel, dot_neg_right]
  dsimp [c] at hle
  rw [hneg] at hle
  linarith

/-- Norm bound on the trial posterior mean: `nsq (trialMean x q γ j u) ≤ n`. -/
lemma nsq_trialMean_le {n M K : ℕ} (x : Fin M → V n) (hpow : ∀ w, nsq (x w) ≤ (n : ℝ))
    (q : Fin M → Fin K → ℝ) (hq0 : ∀ w j, 0 ≤ q w j) (hq1 : ∀ j, ∑ w, q w j = 1)
    (γ : ℝ) (j : Fin K) (u : V n) :
    nsq (trialMean x q γ j u) ≤ (n : ℝ) := by
  have hsum_pos : 0 < ∑ w : Fin M, q w j * Real.exp (Real.sqrt γ * dot u (x w) - (γ / 2) * nsq (x w)) := by
    have hne : ∃ w : Fin M, 0 < q w j := by
      by_contra hall; push Not at hall
      have h0 : ∑ w : Fin M, q w j = 0 :=
        Finset.sum_eq_zero fun w _ => le_antisymm (hall w) (hq0 w j)
      linarith [hq1 j]
    obtain ⟨w0, hw0⟩ := hne
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hq0 w j) (Real.exp_pos _).le)
      ⟨w0, Finset.mem_univ w0, mul_pos hw0 (Real.exp_pos _)⟩
  set p : Fin M → ℝ := fun w => trialPost x q γ w (u, j)
  have hp_nn : ∀ w, 0 ≤ p w := fun w => mul_nonneg (hq0 w j) (Real.exp_pos _).le
  have hp_sum : ∑ w, p w = 1 := by
    dsimp [p, trialPost, trialPsi]
    simp_rw [sub_eq_add_neg _ (Real.log _), Real.exp_add, ← mul_assoc, ← Finset.sum_mul,
      Real.exp_neg, Real.exp_log hsum_pos, mul_inv_cancel₀ hsum_pos.ne']
  -- Coordinatewise Cauchy–Schwarz: (∑ p_w x_{w,i})² ≤ (∑ p_w) (∑ p_w x_{w,i}²) = ∑ p_w x_{w,i}²
  have hcoord : ∀ i : Fin n, (∑ w : Fin M, p w * x w i) ^ 2 ≤ ∑ w : Fin M, p w * x w i ^ 2 := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun w => Real.sqrt (p w)) (fun w => Real.sqrt (p w) * x w i)
    have hlhs : ∑ w : Fin M, Real.sqrt (p w) * (Real.sqrt (p w) * x w i) =
        ∑ w : Fin M, p w * x w i := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp_nn w)]
    have hrhs1 : ∑ w : Fin M, Real.sqrt (p w) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hp_nn _), hp_sum]
    have hrhs2 : ∑ w : Fin M, (Real.sqrt (p w) * x w i) ^ 2 = ∑ w : Fin M, p w * x w i ^ 2 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_pow, Real.sq_sqrt (hp_nn w)]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    exact hcs
  calc nsq (trialMean x q γ j u)
      = ∑ i : Fin n, (∑ w : Fin M, p w * x w i) ^ 2 := by
        unfold nsq trialMean
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p]
    _ ≤ ∑ i : Fin n, ∑ w : Fin M, p w * x w i ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
    _ = ∑ w : Fin M, p w * nsq (x w) := by
        rw [Finset.sum_comm]; unfold nsq
        exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ w : Fin M, p w * (n : ℝ) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpow w) (hp_nn w)
    _ = (n : ℝ) := by rw [← Finset.sum_mul, hp_sum, one_mul]

private lemma measurable_prod_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {K : ℕ}
    {f : α × Fin K → β} (hf : ∀ j : Fin K, Measurable (fun a => f (a, j))) : Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ j : Fin K, ((fun a => f (a, j)) ⁻¹' s) ×ˢ ({j} : Set (Fin K)) := by
    ext ⟨a, j⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun j => (hf j hs).prod (MeasurableSet.singleton j)

private lemma measurable_trialPsi {n M K : ℕ} (x : Fin M → V n) (q : Fin M → Fin K → ℝ)
    (γ : ℝ) (j : Fin K) : Measurable (trialPsi x q γ j) := by
  have hc : Continuous (fun u : V n =>
      ∑ w : Fin M, q w j * Real.exp (Real.sqrt γ * dot u (x w) - (γ / 2) * nsq (x w))) := by
    unfold dot
    fun_prop
  exact Real.measurable_log.comp hc.measurable

@[fun_prop] lemma measurable_trialPost {n M K : ℕ} (x : Fin M → V n) (q : Fin M → Fin K → ℝ)
    (γ : ℝ) (w : Fin M) : Measurable (trialPost x q γ w) := by
  refine measurable_prod_fin fun j => ?_
  unfold trialPost
  dsimp only
  have hd_c : Continuous (fun u : V n => dot u (x w)) := by
    unfold dot; fun_prop
  exact measurable_const.mul
    (((measurable_const.mul hd_c.measurable).sub measurable_const).sub
      (measurable_trialPsi x q γ j)).exp

private lemma integrable_log_trialPost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K : ℕ} [NeZero M] [NeZero K]
    {W : Ω → Fin M} {J : Ω → Fin K} {V_rv : Ω → V n}
    (hW : Measurable W) (hJ : Measurable J) (hVm : Measurable V_rv)
    (x : Fin M → V n) (hpow : ∀ w, nsq (x w) ≤ (n : ℝ))
    (q : Fin M → Fin K → ℝ) (hq0 : ∀ w j, 0 ≤ q w j) (hq1 : ∀ j, ∑ w, q w j = 1)
    (hqpos : ∀ᵐ ω ∂μ, 0 < q (W ω) (J ω))
    {γ : ℝ} (hγ : 0 ≤ γ) (hVsq : Integrable (fun ω => nsq (V_rv ω)) μ) :
    Integrable (fun ω => Real.log (trialPost x q γ (W ω) (V_rv ω, J ω))) μ := by
  have hlogq_bd : ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ w j, |Real.log (q w j)| ≤ Cq := by
    obtain ⟨Cq, hCq⟩ := Finite.exists_le (fun p : Fin M × Fin K => |Real.log (q p.1 p.2)|)
    exact ⟨max Cq 0, le_max_right _ _, fun w j => le_trans (hCq (w, j)) (le_max_left _ _)⟩
  obtain ⟨Cq, hCq0, hCq⟩ := hlogq_bd
  have hm : Measurable (fun ω => Real.log (trialPost x q γ (W ω) (V_rv ω, J ω))) :=
    (measurable_eval_finite (measurable_trialPost x q γ) hW (hVm.prodMk hJ)).log
  refine Integrable.mono'
    ((integrable_const (Cq + Real.sqrt γ * (n : ℝ) + γ * (n : ℝ))).add
      (hVsq.const_mul (Real.sqrt γ)))
    hm.aestronglyMeasurable ?_
  filter_upwards [hqpos] with ω hqω
  rw [Real.norm_eq_abs]
  have hlog_eq : Real.log (trialPost x q γ (W ω) (V_rv ω, J ω)) =
      Real.log (q (W ω) (J ω)) +
        (Real.sqrt γ * dot (V_rv ω) (x (W ω)) - (γ / 2) * nsq (x (W ω))) -
        trialPsi x q γ (J ω) (V_rv ω) := by
    unfold trialPost
    rw [Real.log_mul hqω.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlog_eq]
  have hterm_bd : ∀ w : Fin M,
      |Real.sqrt γ * dot (V_rv ω) (x w) - (γ / 2) * nsq (x w)| ≤
        Real.sqrt γ * (nsq (V_rv ω) + (n : ℝ)) / 2 + (γ / 2) * (n : ℝ) := fun w => by
    have h1 : |dot (V_rv ω) (x w)| ≤ (nsq (V_rv ω) + (n : ℝ)) / 2 :=
      le_trans (abs_dot_le _ _) (by linarith [hpow w])
    have h2 : 0 ≤ (γ / 2) * nsq (x w) := mul_nonneg (by linarith) (nsq_nonneg _)
    have h3 : (γ / 2) * nsq (x w) ≤ (γ / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (hpow w) (by linarith)
    calc |Real.sqrt γ * dot (V_rv ω) (x w) - (γ / 2) * nsq (x w)|
        ≤ |Real.sqrt γ * dot (V_rv ω) (x w)| + |(γ / 2) * nsq (x w)| := abs_sub _ _
      _ = Real.sqrt γ * |dot (V_rv ω) (x w)| + (γ / 2) * nsq (x w) := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h2]
      _ ≤ Real.sqrt γ * ((nsq (V_rv ω) + (n : ℝ)) / 2) + (γ / 2) * (n : ℝ) := by
          nlinarith [Real.sqrt_nonneg γ]
      _ = Real.sqrt γ * (nsq (V_rv ω) + (n : ℝ)) / 2 + (γ / 2) * (n : ℝ) := by ring
  set B := Real.sqrt γ * (nsq (V_rv ω) + (n : ℝ)) / 2 + (γ / 2) * (n : ℝ)
  have hpsi_bd : |trialPsi x q γ (J ω) (V_rv ω)| ≤ B := by
    unfold trialPsi
    have hhi : ∑ w : Fin M, q w (J ω) * Real.exp (Real.sqrt γ * dot (V_rv ω) (x w) -
        (γ / 2) * nsq (x w)) ≤ Real.exp B := by
      calc ∑ w : Fin M, q w (J ω) * Real.exp (Real.sqrt γ * dot (V_rv ω) (x w) - (γ / 2) * nsq (x w))
          ≤ ∑ w : Fin M, q w (J ω) * Real.exp B :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hterm_bd w))) (hq0 w _)
        _ = Real.exp B := by rw [← Finset.sum_mul, hq1 (J ω), one_mul]
    have hlo : Real.exp (-B) ≤ ∑ w : Fin M, q w (J ω) * Real.exp (Real.sqrt γ * dot (V_rv ω) (x w) -
        (γ / 2) * nsq (x w)) := by
      calc Real.exp (-B) = ∑ w : Fin M, q w (J ω) * Real.exp (-B) := by
            rw [← Finset.sum_mul, hq1 (J ω), one_mul]
        _ ≤ ∑ w : Fin M, q w (J ω) * Real.exp (Real.sqrt γ * dot (V_rv ω) (x w) - (γ / 2) * nsq (x w)) :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [neg_abs_le (Real.sqrt γ * dot (V_rv ω) (x w) - (γ / 2) * nsq (x w)), hterm_bd w]))
              (hq0 w _)
    rw [abs_le]
    constructor
    · have h := Real.log_le_log (Real.exp_pos (-B)) hlo
      rwa [Real.log_exp] at h
    · have h := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos (-B)) hlo) hhi
      rwa [Real.log_exp] at h
  have h1 := abs_sub (Real.log (q (W ω) (J ω)) +
    (Real.sqrt γ * dot (V_rv ω) (x (W ω)) - (γ / 2) * nsq (x (W ω)))) (trialPsi x q γ (J ω) (V_rv ω))
  have h2 := abs_add_le (Real.log (q (W ω) (J ω)))
    (Real.sqrt γ * dot (V_rv ω) (x (W ω)) - (γ / 2) * nsq (x (W ω)))
  have h3 := hCq (W ω) (J ω)
  have h4 := hterm_bd (W ω)
  dsimp [B] at hpsi_bd h4
  simp only [Pi.add_apply]
  linarith

private lemma neg_integral_log_le_condEnt_of_isPost {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} [NeZero M]
    {W : Ω → Fin M} {Z : Ω → Y} (hW : Measurable W) (hZ : Measurable Z)
    {Q : Fin M → Y → ℝ} (hQ : IsPost μ W Z Q) :
    -∫ ω, Real.log (Q (W ω) (Z ω)) ∂μ ≤ condEnt μ W Z := by
  have hP := isPost_post (μ := μ) hW hZ
  exact hQ.gibbs_on_support hW hZ hP.meas hP.nonneg
    (fun z => (hP.sum_one z).le) (hP.pos_ae hW hZ) (hP.integrable_log hW hZ)

/-- **Lemma 8 (Trial decoder inequality)**:
let `X = x(W)` be finitely supported in `{|x|² ≤ n}`, `U` have the Gaussian posterior
`trialPost x q γ` given `(U, J)` (where `q(w, j) = P(W = w | J = j)`), and `Û` have finite
second moment and satisfy `⟨X, Û - U⟩ = 0`. Then
`i(W; Û | J) ≥ i(W; U | J) - √γ ‖Û - U‖`. -/
theorem lemma_8_trial_decoder_on_support {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K : ℕ} [NeZero M] [NeZero K] (hn : 0 < n)
    {W : Ω → Fin M} {J : Ω → Fin K} {U Uhat : Ω → V n}
    (hW : Measurable W) (hJ : Measurable J) (hU : Measurable U) (hUhat : Measurable Uhat)
    (x : Fin M → V n) (hpow : ∀ w, nsq (x w) ≤ (n : ℝ))
    (q : Fin M → Fin K → ℝ) (hq0 : ∀ w j, 0 ≤ q w j) (hq1 : ∀ j, ∑ w, q w j = 1)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hU_post : IsPost μ W (fun ω => (U ω, J ω)) (trialPost x q γ))
    (hsq_U : Integrable (fun ω => nsq (U ω)) μ)
    (hsq_Uhat : Integrable (fun ω => nsq (Uhat ω)) μ)
    (horth : ∫ ω, dot (x (W ω)) (Uhat ω - U ω) ∂μ = 0) :
    (1 / (n : ℝ)) * cmi μ W U J -
      Real.sqrt γ * Real.sqrt ((1 / (n : ℝ)) * ∫ ω, nsq (Uhat ω - U ω) ∂μ) ≤
      (1 / (n : ℝ)) * cmi μ W Uhat J := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpost_meas : ∀ w : Fin M, Measurable (trialPost x q γ w) := measurable_trialPost x q γ
  have hqpos : ∀ᵐ ω ∂μ, 0 < q (W ω) (J ω) := by
    filter_upwards [hU_post.pos_ae hW (hU.prodMk hJ)] with ω hpos
    by_contra! hzero
    have heq : q (W ω) (J ω) = 0 := le_antisymm hzero (hq0 _ _)
    simp [trialPost, heq] at hpos
  have hpost_pos : ∀ᵐ ω ∂μ, 0 < trialPost x q γ (W ω) (Uhat ω, J ω) :=
    hqpos.mono fun ω hpos => mul_pos hpos (Real.exp_pos _)
  have hpost_sum1 : ∀ p, ∑ w : Fin M, trialPost x q γ w p ≤ 1 := fun p => by
    have hsum_pos : 0 < ∑ w : Fin M,
        q w p.2 * Real.exp (Real.sqrt γ * dot p.1 (x w) - (γ / 2) * nsq (x w)) := by
      obtain ⟨w, hw⟩ : ∃ w : Fin M, 0 < q w p.2 := by
        by_contra! hall
        have hzero : ∑ w : Fin M, q w p.2 = 0 :=
          Finset.sum_eq_zero fun w _ => le_antisymm (hall w) (hq0 w p.2)
        linarith [hq1 p.2]
      exact Finset.sum_pos' (fun w _ => mul_nonneg (hq0 w p.2) (Real.exp_pos _).le)
        ⟨w, Finset.mem_univ w, mul_pos hw (Real.exp_pos _)⟩
    have heq : ∑ w : Fin M, trialPost x q γ w p = 1 := by
      unfold trialPost trialPsi
      simp_rw [sub_eq_add_neg _ (Real.log _), Real.exp_add, ← mul_assoc, ← Finset.sum_mul,
        Real.exp_neg, Real.exp_log hsum_pos, mul_inv_cancel₀ hsum_pos.ne']
    exact heq.le
  have hint_U := integrable_log_trialPost hW hJ hU x hpow q hq0 hq1 hqpos hγ hsq_U
  have hint_Uhat := integrable_log_trialPost hW hJ hUhat x hpow q hq0 hq1 hqpos hγ hsq_Uhat
  have hgibbs_Uhat : condEnt μ W (fun ω => (Uhat ω, J ω)) ≤
      -∫ ω, Real.log (trialPost x q γ (W ω) (Uhat ω, J ω)) ∂μ :=
    (isPost_post hW (hUhat.prodMk hJ)).gibbs_on_support hW (hUhat.prodMk hJ)
      hpost_meas (fun w p => mul_nonneg (hq0 w p.2) (Real.exp_pos _).le)
      hpost_sum1 hpost_pos hint_Uhat
  have hgibbs_U : -∫ ω, Real.log (trialPost x q γ (W ω) (U ω, J ω)) ∂μ ≤
      condEnt μ W (fun ω => (U ω, J ω)) :=
    neg_integral_log_le_condEnt_of_isPost hW (hU.prodMk hJ) hU_post
  -- Pointwise difference bound: log trialPost(W, U, J) - log trialPost(W, Uhat, J)
  -- ≤ √γ (dot (trialMean(Uhat)) (Uhat - U) - dot (x W) (Uhat - U))
  have hpt_diff : ∀ᵐ ω ∂μ,
      Real.log (trialPost x q γ (W ω) (U ω, J ω)) - Real.log (trialPost x q γ (W ω) (Uhat ω, J ω)) ≤
        Real.sqrt γ * dot (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω) -
          Real.sqrt γ * dot (x (W ω)) (Uhat ω - U ω) := by
    filter_upwards [hqpos] with ω hqω
    unfold trialPost
    rw [Real.log_mul hqω.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hqω.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hpsi := trialPsi_sub_le x q hq0 hq1 (γ := γ) (J ω) (U ω) (Uhat ω)
    have hdot_eq : dot (U ω) (x (W ω)) - dot (Uhat ω) (x (W ω)) = -dot (x (W ω)) (Uhat ω - U ω) := by
      unfold dot
      simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    dsimp only
    linarith [show Real.sqrt γ * (dot (U ω) (x (W ω)) - dot (Uhat ω) (x (W ω))) =
      -(Real.sqrt γ * dot (x (W ω)) (Uhat ω - U ω)) by rw [hdot_eq]; ring]
  -- Integrability of the two dot terms
  have hsq_diff : Integrable (fun ω => nsq (Uhat ω - U ω)) μ := by
    refine ((hsq_Uhat.add hsq_U).const_mul 2).mono'
      ((measurable_nsq.comp (hUhat.sub hU)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    simp only [Pi.add_apply]
    have := nsq_nonneg (Uhat ω + U ω); rw [nsq_add] at this; rw [nsq_sub]; linarith
  have hdot_X_int : Integrable (fun ω => dot (x (W ω)) (Uhat ω - U ω)) μ := by
    refine (((integrable_const (n : ℝ)).add hsq_diff).div_const 2).mono'
      ((measurable_dot.comp (((measurable_of_finite x).comp hW).prodMk (hUhat.sub hU))).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
    exact le_trans (abs_dot_le _ _) (by linarith [hpow (W ω)])
  have hmean_m : Measurable (fun ω => trialMean x q γ (J ω) (Uhat ω)) := by
    unfold trialMean
    refine Finset.measurable_sum _ fun w _ => ?_
    exact ((hpost_meas w).comp (hUhat.prodMk hJ)).smul measurable_const
  have hdot_mean_int : Integrable (fun ω => dot (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω)) μ := by
    refine (((integrable_const (n : ℝ)).add hsq_diff).div_const 2).mono'
      ((measurable_dot.comp (hmean_m.prodMk (hUhat.sub hU))).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
    exact le_trans (abs_dot_le _ _) (by linarith [nsq_trialMean_le x hpow q hq0 hq1 γ (J ω) (Uhat ω)])
  -- Integrate hpt_diff and use Cauchy–Schwarz + orthogonality
  have hint_diff : ∫ ω, Real.log (trialPost x q γ (W ω) (U ω, J ω)) ∂μ -
      ∫ ω, Real.log (trialPost x q γ (W ω) (Uhat ω, J ω)) ∂μ ≤
      Real.sqrt γ * ∫ ω, dot (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω) ∂μ := by
    have hsub_lhs : Integrable (fun ω => Real.log (trialPost x q γ (W ω) (U ω, J ω)) -
        Real.log (trialPost x q γ (W ω) (Uhat ω, J ω))) μ := hint_U.sub hint_Uhat
    have hsub_rhs : Integrable (fun ω => Real.sqrt γ * dot (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω) -
        Real.sqrt γ * dot (x (W ω)) (Uhat ω - U ω)) μ :=
      (hdot_mean_int.const_mul (Real.sqrt γ)).sub (hdot_X_int.const_mul (Real.sqrt γ))
    have h1 := integral_mono_ae hsub_lhs hsub_rhs hpt_diff
    rw [integral_sub hint_U hint_Uhat,
      integral_sub (hdot_mean_int.const_mul _) (hdot_X_int.const_mul _),
      integral_const_mul, integral_const_mul, horth, mul_zero, sub_zero] at h1
    exact h1
  -- Cauchy–Schwarz on E[dot(x̂, Û - U)] ≤ √(n * E[nsq(Û - U)])
  have hcs_mean : ∫ ω, dot (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω) ∂μ ≤
      Real.sqrt ((n : ℝ) * ∫ ω, nsq (Uhat ω - U ω) ∂μ) := by
    have hD_nn : 0 ≤ ∫ ω, nsq (Uhat ω - U ω) ∂μ := integral_nonneg fun ω => nsq_nonneg _
    by_cases hD0 : ∫ ω, nsq (Uhat ω - U ω) ∂μ = 0
    · rw [hD0, mul_zero, Real.sqrt_zero]
      have hae0 : ∀ᵐ ω ∂μ, nsq (Uhat ω - U ω) = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω => nsq_nonneg _) hsq_diff).mp hD0
      have hae_dot0 : ∀ᵐ ω ∂μ, dot (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω) = 0 := by
        filter_upwards [hae0] with ω hω
        have hsq := dot_sq_le (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω)
        rw [hω, mul_zero] at hsq
        nlinarith [sq_nonneg (dot (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω))]
      rw [integral_congr_ae hae_dot0, integral_zero]
    · have hD_pos : 0 < ∫ ω, nsq (Uhat ω - U ω) ∂μ := lt_of_le_of_ne hD_nn (Ne.symm hD0)
      set t := Real.sqrt ((n : ℝ) / ∫ ω, nsq (Uhat ω - U ω) ∂μ)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hn' hD_pos)
      -- Pointwise: dot a b ≤ (nsq a / t + t * nsq b) / 2
      have hpt : ∀ ω, dot (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω) ≤
          (n : ℝ) / (2 * t) + (t / 2) * nsq (Uhat ω - U ω) := fun ω => by
        have h0 := nsq_nonneg ((1 / Real.sqrt t) • trialMean x q γ (J ω) (Uhat ω) -
          Real.sqrt t • (Uhat ω - U ω))
        rw [nsq_sub, nsq_smul, nsq_smul, dot_smul_left, dot_smul_right, one_div, inv_pow,
          Real.sq_sqrt ht.le] at h0
        have hmid : 2 * ((Real.sqrt t)⁻¹ * (Real.sqrt t * dot (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω))) =
            2 * dot (trialMean x q γ (J ω) (Uhat ω)) (Uhat ω - U ω) := by
          field_simp [(Real.sqrt_pos.mpr ht).ne']
        rw [hmid] at h0
        have hm_le := nsq_trialMean_le x hpow q hq0 hq1 γ (J ω) (Uhat ω)
        have hinv : nsq (trialMean x q γ (J ω) (Uhat ω)) / t ≤ (n : ℝ) / t :=
          div_le_div_of_nonneg_right hm_le ht.le
        have hdiv2 : (n : ℝ) / (2 * t) = ((n : ℝ) / t) / 2 := by ring
        rw [inv_mul_eq_div] at h0
        linarith
      have hrhs_int : Integrable (fun ω => (n : ℝ) / (2 * t) + (t / 2) * nsq (Uhat ω - U ω)) μ :=
        (integrable_const ((n : ℝ) / (2 * t))).add (hsq_diff.const_mul (t / 2))
      have hint_le := integral_mono hdot_mean_int hrhs_int hpt
      rw [integral_add (integrable_const _) (hsq_diff.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul] at hint_le
      have hval : (n : ℝ) / (2 * t) + (t / 2) * ∫ ω, nsq (Uhat ω - U ω) ∂μ =
          Real.sqrt ((n : ℝ) * ∫ ω, nsq (Uhat ω - U ω) ∂μ) := by
        dsimp [t]
        rw [Real.sqrt_div hn'.le]
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn'.le
        have hsqD : Real.sqrt (∫ ω, nsq (Uhat ω - U ω) ∂μ) *
            Real.sqrt (∫ ω, nsq (Uhat ω - U ω) ∂μ) = ∫ ω, nsq (Uhat ω - U ω) ∂μ :=
          Real.mul_self_sqrt hD_pos.le
        rw [Real.sqrt_mul hn'.le]
        field_simp [(Real.sqrt_pos.mpr hn').ne', (Real.sqrt_pos.mpr hD_pos).ne']
        nlinarith
      linarith
  -- Combine into cmi bound
  unfold cmi
  have h1 : (1 / (n : ℝ)) * (condEnt μ W J - condEnt μ W (fun ω => (U ω, J ω))) -
      (1 / (n : ℝ)) * (condEnt μ W J - condEnt μ W (fun ω => (Uhat ω, J ω))) ≤
      (1 / (n : ℝ)) * (Real.sqrt γ * Real.sqrt ((n : ℝ) * ∫ ω, nsq (Uhat ω - U ω) ∂μ)) := by
    have hdiff : condEnt μ W (fun ω => (Uhat ω, J ω)) - condEnt μ W (fun ω => (U ω, J ω)) ≤
        Real.sqrt γ * Real.sqrt ((n : ℝ) * ∫ ω, nsq (Uhat ω - U ω) ∂μ) := by
      have := mul_le_mul_of_nonneg_left hcs_mean (Real.sqrt_nonneg γ)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    linarith
  have hsqrt_eq : (1 / (n : ℝ)) * Real.sqrt ((n : ℝ) * ∫ ω, nsq (Uhat ω - U ω) ∂μ) =
      Real.sqrt ((1 / (n : ℝ)) * ∫ ω, nsq (Uhat ω - U ω) ∂μ) := by
    have hD_nn : 0 ≤ ∫ ω, nsq (Uhat ω - U ω) ∂μ := integral_nonneg fun ω => nsq_nonneg _
    rw [Real.sqrt_mul hn'.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)),
      one_div, Real.sqrt_inv]
    field_simp [(Real.sqrt_pos.mpr hn').ne']
    rw [Real.sq_sqrt hn'.le]
  calc (1 / (n : ℝ)) * (condEnt μ W J - condEnt μ W (fun ω => (U ω, J ω))) -
        Real.sqrt γ * Real.sqrt ((1 / (n : ℝ)) * ∫ ω, nsq (Uhat ω - U ω) ∂μ)
      = (1 / (n : ℝ)) * (condEnt μ W J - condEnt μ W (fun ω => (U ω, J ω))) -
        (1 / (n : ℝ)) * (Real.sqrt γ * Real.sqrt ((n : ℝ) * ∫ ω, nsq (Uhat ω - U ω) ∂μ)) := by
        rw [← hsqrt_eq]; ring
    _ ≤ (1 / (n : ℝ)) * (condEnt μ W J - condEnt μ W (fun ω => (Uhat ω, J ω))) := by linarith

/-- Trial decoder with an everywhere-positive input mass function. -/
theorem lemma_8_trial_decoder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K : ℕ} [NeZero M] [NeZero K] (hn : 0 < n)
    {W : Ω → Fin M} {J : Ω → Fin K} {U Uhat : Ω → V n}
    (hW : Measurable W) (hJ : Measurable J) (hU : Measurable U) (hUhat : Measurable Uhat)
    (x : Fin M → V n) (hpow : ∀ w, nsq (x w) ≤ (n : ℝ))
    (q : Fin M → Fin K → ℝ) (hq0 : ∀ w j, 0 < q w j) (hq1 : ∀ j, ∑ w, q w j = 1)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hU_post : IsPost μ W (fun ω => (U ω, J ω)) (trialPost x q γ))
    (hsq_U : Integrable (fun ω => nsq (U ω)) μ)
    (hsq_Uhat : Integrable (fun ω => nsq (Uhat ω)) μ)
    (horth : ∫ ω, dot (x (W ω)) (Uhat ω - U ω) ∂μ = 0) :
    (1 / (n : ℝ)) * cmi μ W U J -
      Real.sqrt γ * Real.sqrt ((1 / (n : ℝ)) * ∫ ω, nsq (Uhat ω - U ω) ∂μ) ≤
      (1 / (n : ℝ)) * cmi μ W Uhat J :=
  lemma_8_trial_decoder_on_support hn hW hJ hU hUhat x hpow q (fun w j => (hq0 w j).le)
    hq1 hγ hU_post hsq_U hsq_Uhat horth

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
