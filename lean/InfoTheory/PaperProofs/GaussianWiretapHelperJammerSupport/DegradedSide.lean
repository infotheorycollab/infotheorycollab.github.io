import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.CitedInputs
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.SatoAndStrongSecrecy

/-!
# Section V: The Physically Degraded Side (`τ > 1`): Proposition 1 and Theorem 4

First-principles Lean 4 proofs of:
* **Theorem 4(1) (`theorem4_part1`)**: Strong-secrecy lower bound `C_s(d) ≥ L(d)` across the
  entire closed interval `1 / τ ≤ |1 + d| ≤ √(1 + P) / τ` (including both endpoints) via the
  explicit `(η, δ₁, δ₂)` interior Gaussian MAC rate allocation.
* **Theorem 4(2) (`theorem4_part2_delta_identity`, `theorem4_part2_beta`,
  `theorem4_part2_fixed`, `theorem4_part2_opt`, `theorem4_part2_asymp`)**:
  Exact linear-coupling polynomial gap identity `Δ(d, β)`, fixed-`ρ` (`β = 0`), optimal
  tilted-`ρ` (`β = -w`), and asymptotic mirror-image gap `L(d) + V d² / (2 (τ² - 1)) + O(d³)`.
* **Theorem 4(3) (`theorem4_part3_weak`, `theorem4_part3_strong`)**:
  Exact differentiability at `d = 0` with `C_s'(0) = L'(0) = Q / (1 + S)` for `1 < τ² < 1 + P`.
* **Proposition 1(1) (`proposition1_part1`)**:
  Exact capacity `C_s(0) = C(S) - C(S / τ²)` for `1 < τ² ≤ 1 + P`, and strict suboptimality
  of every i.i.d. Gaussian noise jammer (`q ↦ C(P/(1+q)) - C(P/(τ²+q))` strictly decreasing).
* **Proposition 1(2) (`proposition1_part2`, `proposition1_part2_example`)**:
  Erratum to Tang et al. Remark 4: `C(S) - C(S / τ²) > C(P) ↔ Q (τ² - 1 - P) > P (1 + P)`,
  operational bound `C_s(0) ≤ C(P)`, and pure Lean proof of
  `C(11) - C(11/4) = (1/2) ln(16/5) > 0.5815 > 0.3466 > (1/2) ln 2 = C(1) ≥ C_s(0)`.
-/

noncomputable section

open Real Filter Topology

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer

/-! ### Theorem 4(1): Closed-Interval Strong-Secrecy Lower Bound -/

/-- **Theorem 4(1) (`thm:degraded-off`, part 1)**: For `P, Q > 0`, `τ > 1` with `τ² ≤ 1 + P`,
and every `d ∈ ℝ` with `1 / τ ≤ |1 + d| ≤ √(1 + P) / τ` (including both endpoints),
`L(d) ≤ C_s_strong(d)`. -/
theorem theorem4_part1 {M : WiretapHelperModel} (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ d : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) (_hτP : τ ^ 2 ≤ 1 + P)
    (hd_lo : 1 / τ ≤ |1 + d|) (hd_hi : |1 + d| ≤ Real.sqrt (1 + P) / τ) :
    L_rate P Q τ d ≤ M.C_s_strong P Q τ d := by
  have hτ0 : 0 < τ := by linarith
  have hτ2 : 1 < τ ^ 2 := by nlinarith
  have hτ2_pos : 0 < τ ^ 2 := by linarith
  have hd2_lo : 1 / τ ^ 2 ≤ (1 + d) ^ 2 := by
    have h := sq_le_sq₀ (by positivity) (abs_nonneg (1 + d)) |>.mpr hd_lo
    rw [sq_abs, div_pow, one_pow] at h
    exact h
  have hd2_hi : (1 + d) ^ 2 ≤ (1 + P) / τ ^ 2 := by
    have h := sq_le_sq₀ (abs_nonneg (1 + d)) (by positivity) |>.mpr hd_hi
    rw [sq_abs, div_pow, Real.sq_sqrt (by linarith)] at h
    exact h
  -- First show L(d) > 0
  have hL_pos : 0 < L_rate P Q τ d := by
    unfold L_rate
    have h1 : (P + Q) / τ ^ 2 < P + (1 + d) ^ 2 * Q := by
      have hP_gt : P / τ ^ 2 < P := by rw [div_lt_iff₀ hτ2_pos]; nlinarith
      have hQ_le : Q / τ ^ 2 ≤ (1 + d) ^ 2 * Q := by
        calc Q / τ ^ 2 = (1 / τ ^ 2) * Q := by ring
          _ ≤ (1 + d) ^ 2 * Q := mul_le_mul_of_nonneg_right hd2_lo hQ.le
      linarith [show (P + Q) / τ ^ 2 = P / τ ^ 2 + Q / τ ^ 2 by ring]
    have hnn : 0 ≤ (P + Q) / τ ^ 2 := by positivity
    linarith [C_lt_C (by linarith) h1]
  -- Show C(P + (1+d)² Q) - C(Q / τ²) - C(P) ≤ 0
  have hbob0 : C (P + (1 + d) ^ 2 * Q) - C (Q / τ ^ 2) - C P ≤ 0 := by
    unfold C
    have h1 : 0 < 1 + P := by linarith
    have h2 : 0 < 1 + Q / τ ^ 2 := by positivity
    have h3 : 0 < 1 + (P + (1 + d) ^ 2 * Q) := by positivity
    have hineq : 1 + (P + (1 + d) ^ 2 * Q) ≤ (1 + P) * (1 + Q / τ ^ 2) := by
      have hQterm : (1 + d) ^ 2 * Q ≤ ((1 + P) / τ ^ 2) * Q :=
        mul_le_mul_of_nonneg_right hd2_hi hQ.le
      linarith [show (1 + P) * (1 + Q / τ ^ 2) = 1 + P + ((1 + P) / τ ^ 2) * Q by ring]
    have hlog := Real.log_le_log h3 hineq
    rw [Real.log_mul h1.ne' h2.ne'] at hlog
    linarith
  -- It suffices to show R ≤ C_s_strong for every 0 < R < L(d)
  apply le_of_forall_lt_imp_le_of_dense
  intro R hRL
  by_cases hR0 : R ≤ 0
  · exact hR0.trans (M.strong_nonneg P Q τ d hP hQ hτ0.le)
  push Not at hR0
  set ε : ℝ := L_rate P Q τ d - R
  have hε : 0 < ε := by linarith
  -- Continuity at η = 0 gives η ∈ (0, 1) satisfying (14) and (15)
  let f1 : ℝ → ℝ := fun η =>
    C ((1 - η) * P + (1 + d) ^ 2 * ((1 - η) * Q)) - C (((1 - η) * P + (1 - η) * Q) / τ ^ 2)
  let f2 : ℝ → ℝ := fun η =>
    C ((1 - η) * P + (1 + d) ^ 2 * ((1 - η) * Q)) - C ((1 - η) * Q / τ ^ 2) - C ((1 - η) * P)
  have hf1_cont : ContinuousAt f1 0 := by
    unfold f1 C
    apply ContinuousAt.sub
    · apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log (by fun_prop)
      norm_num; positivity
    · apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log (by fun_prop)
      norm_num; positivity
  have hf2_cont : ContinuousAt f2 0 := by
    unfold f2 C
    apply ContinuousAt.sub
    · apply ContinuousAt.sub
      · apply ContinuousAt.mul continuousAt_const
        apply ContinuousAt.log (by fun_prop)
        norm_num; positivity
      · apply ContinuousAt.mul continuousAt_const
        apply ContinuousAt.log (by fun_prop)
        norm_num; positivity
    · apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log (by fun_prop)
      norm_num; linarith
  have hf1_0 : f1 0 = L_rate P Q τ d := by simp [f1, L_rate]
  have hf2_0 : f2 0 ≤ 0 := by simpa [f2] using hbob0
  have hev1 : ∀ᶠ η in nhds (0 : ℝ), R + (3 / 4) * ε < f1 η :=
    hf1_cont.eventually (Ioi_mem_nhds (by rw [hf1_0]; dsimp [ε]; linarith))
  have hev2 : ∀ᶠ η in nhds (0 : ℝ), f2 η < (1 / 4) * ε :=
    hf2_cont.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  set η : ℝ := min (δ / 2) (1 / 2)
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη_dist : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨h14, h15⟩ := hmem hη_dist
  set p : ℝ := (1 - η) * P
  set q : ℝ := (1 - η) * Q
  have hp0 : 0 < p := mul_pos (by linarith) hP
  have hpP : p < P := by nlinarith
  have hq0 : 0 < q := mul_pos (by linarith) hQ
  have hqQ : q < Q := by nlinarith
  -- Pick δ₁ ∈ (0, min(ε/4, C(q/τ²) - C(q/(τ²+p)))) and δ₂ = ε/8
  have hgap : 0 < C (q / τ ^ 2) - C (q / (τ ^ 2 + p)) := by
    have hlt : q / (τ ^ 2 + p) < q / τ ^ 2 :=
      div_lt_div_of_pos_left hq0 hτ2_pos (by linarith)
    have hnn : 0 ≤ q / (τ ^ 2 + p) := by positivity
    linarith [C_lt_C (by linarith) hlt]
  set δ₁ : ℝ := min (ε / 4) (C (q / τ ^ 2) - C (q / (τ ^ 2 + p))) / 2
  set δ₂ : ℝ := ε / 8
  have hδ₁_pos : 0 < δ₁ := div_pos (lt_min (by linarith) hgap) (by norm_num)
  have hδ₁_le1 : δ₁ < ε / 4 := by
    have : δ₁ ≤ (ε / 4) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hδ₁_le2 : δ₁ < C (q / τ ^ 2) - C (q / (τ ^ 2 + p)) := by
    have : δ₁ ≤ (C (q / τ ^ 2) - C (q / (τ ^ 2 + p))) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; linarith
  have hδ₂_lt : δ₂ < ε / 4 := by dsimp [δ₂]; linarith
  set R_H : ℝ := C (q / τ ^ 2) - δ₁
  set R' : ℝ := C (p / (τ ^ 2 + q)) + δ₁ + δ₂
  have hchain : C (q / τ ^ 2) + C (p / (τ ^ 2 + q)) = C ((p + q) / τ ^ 2) :=
    InfoTheory.PaperProofs.GaussianHelperDegradedLine.chain_identity p q (τ ^ 2) hp0.le hq0.le hτ2_pos
  have hRH_pos : 0 < R_H := by
    have hCpos : 0 < C (q / (τ ^ 2 + p)) := C_pos (by positivity)
    linarith
  have hR'_pos : 0 < R' := by
    have hCpos : 0 < C (p / (τ ^ 2 + q)) := C_pos (by positivity)
    linarith
  have hres1 : C (p / (τ ^ 2 + q)) < R' := by dsimp [R']; linarith
  have hres2 : C (q / (τ ^ 2 + p)) < R_H := by dsimp [R_H]; linarith
  have hres3 : C ((p + q) / τ ^ 2) < R' + R_H := by dsimp [R', R_H]; linarith
  have hdec2 : R_H < C ((1 + d) ^ 2 * q) := by
    have hle : C (q / τ ^ 2) ≤ C ((1 + d) ^ 2 * q) := by
      have hnn : 0 ≤ q / τ ^ 2 := by positivity
      apply C_le_C (by linarith)
      calc q / τ ^ 2 = (1 / τ ^ 2) * q := by ring
        _ ≤ (1 + d) ^ 2 * q := mul_le_mul_of_nonneg_right hd2_lo hq0.le
    dsimp [R_H]; linarith
  have hdec1 : R + R' < C p := by
    dsimp [f1, f2] at h14 h15
    dsimp [R']
    linarith
  have hdec3 : R + R' + R_H < C (p + (1 + d) ^ 2 * q) := by
    dsimp [f1] at h14
    dsimp [R', R_H]
    linarith
  exact lemma2_part2_gaussian_mac hRes hP hQ hτ0 hp0 hpP hq0 hqQ hR0 hR'_pos hRH_pos
    hres1 hres2 hres3 hdec1 hdec2 hdec3

/-! ### Theorem 4(2): Explicit Linear-Coupling Polynomial Gap and Asymptotics -/

/-- Exact polynomial gap identity `Δ(d, β)` for Theorem 4(2). -/
lemma theorem4_part2_delta_identity (P Q d β : ℝ) (hS : P + Q ≠ 0) :
    let S := P + Q
    let V := P * Q / S
    let w := Q / S
    let A := 1 + S + 2 * Q * d + Q * d ^ 2
    let B := 1 + S + (Q + β) * d
    A * (S + (1 + β * d) ^ 2) - B ^ 2 =
      d ^ 2 * (V * (1 + S) + S * (β + w) ^ 2 + 2 * Q * β * (1 + β) * d + Q * β ^ 2 * d ^ 2) := by
  dsimp only
  field_simp [hS]
  ring

/-- The linear-estimator bound at one channel point, quantified over all allowed
noise correlations and estimators. -/
def SatoUpperBound (rate P Q τ d : ℝ) : Prop :=
  ∀ ρ k : ℝ, -1 < ρ → ρ < 1 →
    rate ≤ (1 / 2) * Real.log
      (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) /
        (1 - ρ ^ 2))

private theorem cited_sato_upper_bound {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ d : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) :
    SatoUpperBound (M.C_s_weak P Q τ d) P Q τ d := by
  intro ρ k hρ1 hρ2
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  exact lemma1_sato_general hSato hP hQ hτ0.le hρ1 hρ2 (fun h => by linarith)

/-- **Theorem 4(2) (`thm:degraded-off`, eq. (16))**: Explicit linear-coupling upper bound
for any `d, β ∈ ℝ` with `|1 + β d| < τ`. -/
theorem theorem4_part2_beta_of_sato {P Q τ d β rate : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) (hSato : SatoUpperBound rate P Q τ d)
    (hβ : |1 + β * d| < τ) :
    rate ≤
      L_rate P Q τ d +
        (1 / 2) * Real.log (1 +
          d ^ 2 * (V_param P Q * (1 + S_param P Q) + S_param P Q * (β + w_param P Q) ^ 2 +
            2 * Q * β * (1 + β) * d + Q * β ^ 2 * d ^ 2) /
          ((1 + S_param P Q + 2 * Q * d + Q * d ^ 2) * (τ ^ 2 - (1 + β * d) ^ 2))) := by
  have hτ0 : 0 < τ := by linarith
  have hS : 0 < P + Q := by linarith
  set S := P + Q
  set A := 1 + S + 2 * Q * d + Q * d ^ 2
  set Γ := S + τ ^ 2
  set ρ := (1 + β * d) / τ
  set B := 1 + S + (Q + β) * d
  set k := B / Γ
  have hρ_abs : |ρ| < 1 := by
    dsimp [ρ]; rw [abs_div, abs_of_pos hτ0, div_lt_one hτ0]; exact hβ
  have hρ1 : -1 < ρ := (abs_lt.mp hρ_abs).1
  have hρ2 : ρ < 1 := (abs_lt.mp hρ_abs).2
  have hA_eq : A = 1 + P + (1 + d) ^ 2 * Q := by dsimp [A, S]; ring
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hΓ_pos : 0 < Γ := by dsimp [Γ, S]; positivity
  have hden_tau : 0 < τ ^ 2 - (1 + β * d) ^ 2 := by
    have hsq := sq_lt_sq₀ (abs_nonneg (1 + β * d)) hτ0.le |>.mpr hβ
    rw [sq_abs] at hsq; linarith
  have hsato := hSato ρ k hρ1 hρ2
  -- Express numerator / (1 - ρ²) as (τ² / Γ) * A * (1 + Δ / (A * (τ² - (1 + β d)²)))
  have hnum_eq :
      ((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) /
        (1 - ρ ^ 2) =
      (1 + (P + (1 + d) ^ 2 * Q)) / (1 + S / τ ^ 2) *
        (1 + d ^ 2 * (V_param P Q * (1 + S_param P Q) + S_param P Q * (β + w_param P Q) ^ 2 +
            2 * Q * β * (1 + β) * d + Q * β ^ 2 * d ^ 2) /
          (A * (τ ^ 2 - (1 + β * d) ^ 2))) := by
    have hdelta := theorem4_part2_delta_identity P Q d β hS.ne'
    dsimp only at hdelta
    have h1mρ2 : 1 - ρ ^ 2 = (τ ^ 2 - (1 + β * d) ^ 2) / τ ^ 2 := by
      dsimp [ρ]; field_simp [hτ0.ne']
    have hnum_quad : (1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2 =
        (A * Γ - B ^ 2) / Γ := by
      have hρτ : ρ * τ = 1 + β * d := by dsimp [ρ]; field_simp [hτ0.ne']
      rw [show 2 * k * ρ * τ = 2 * k * (ρ * τ) by ring, hρτ]
      dsimp [k, A, Γ, B, S]
      field_simp [hΓ_pos.ne']
      ring
    have hAGB : A * Γ - B ^ 2 = A * (τ ^ 2 - (1 + β * d) ^ 2) +
        (A * (S + (1 + β * d) ^ 2) - B ^ 2) := by
      dsimp [Γ]; ring
    rw [hnum_quad, h1mρ2, hAGB, hdelta]
    have h1S : 1 + S / τ ^ 2 = Γ / τ ^ 2 := by dsimp [Γ]; field_simp [hτ0.ne']; ring
    rw [h1S, show 1 + (P + (1 + d) ^ 2 * Q) = A by rw [hA_eq]; ring]
    unfold V_param S_param w_param
    field_simp [hΓ_pos.ne', hτ0.ne', hA_pos.ne', hden_tau.ne', hS.ne']
  have hterm_pos : 0 < 1 + d ^ 2 * (V_param P Q * (1 + S_param P Q) +
      S_param P Q * (β + w_param P Q) ^ 2 + 2 * Q * β * (1 + β) * d + Q * β ^ 2 * d ^ 2) /
      (A * (τ ^ 2 - (1 + β * d) ^ 2)) := by
    have hlhs_pos : 0 < ((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q +
        1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2) := by
      apply div_pos _ (by nlinarith)
      have hnoise := sato_noise_pos hρ1 hρ2 (τ := τ) (k := k)
      have h1 : 0 ≤ (1 - k) ^ 2 * P := mul_nonneg (sq_nonneg _) hP.le
      have h2 : 0 ≤ (1 + d - k) ^ 2 * Q := mul_nonneg (sq_nonneg _) hQ.le
      linarith
    rw [hnum_eq] at hlhs_pos
    have hfac_pos : 0 < (1 + (P + (1 + d) ^ 2 * Q)) / (1 + S / τ ^ 2) := by positivity
    exact pos_of_mul_pos_right hlhs_pos hfac_pos.le
  rw [hnum_eq, Real.log_mul (by positivity) hterm_pos.ne',
    Real.log_div (by positivity) (by positivity)] at hsato
  unfold L_rate C
  dsimp only [A, S, S_param] at hsato ⊢
  linarith

/-- **Theorem 4(2) (`thm:degraded-off`, eq. (17))**: Fixed-coupling (`β = 0`, `ρ = 1/τ`)
upper bound, valid for all `d ∈ ℝ`. -/
theorem theorem4_part2_fixed_of_sato {P Q τ d rate : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) (hSato : SatoUpperBound rate P Q τ d) :
    rate ≤
      L_rate P Q τ d +
        (1 / 2) * Real.log (1 +
          d ^ 2 * Q * (1 + P) /
            ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2))) := by
  have h0 := theorem4_part2_beta_of_sato hP hQ hτ hSato (β := 0) (by simp [hτ])
  have hS : P + Q ≠ 0 := by linarith
  have hEq : V_param P Q * (1 + S_param P Q) + S_param P Q * (0 + w_param P Q) ^ 2 +
      2 * Q * 0 * (1 + 0) * d + Q * 0 ^ 2 * d ^ 2 = Q * (1 + P) := by
    unfold V_param S_param w_param
    field_simp [hS]; ring
  rw [hEq] at h0
  convert h0 using 3
  ring

/-- **Theorem 4(2) (`thm:degraded-off`, eq. (18))**: Optimal tilted-coupling (`β = -w`,
`ρ(d) = (1 - w d)/τ`) upper bound, valid for `|1 - w d| < τ`. -/
theorem theorem4_part2_opt_of_sato {P Q τ d rate : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) (hSato : SatoUpperBound rate P Q τ d)
    (hd : |1 - w_param P Q * d| < τ) :
    rate ≤
      L_rate P Q τ d +
        (1 / 2) * Real.log (1 +
          d ^ 2 * (V_param P Q * (1 + S_param P Q) -
            2 * V_param P Q * w_param P Q * d + Q * w_param P Q ^ 2 * d ^ 2) /
          ((1 + S_param P Q + 2 * Q * d + Q * d ^ 2) *
            (τ ^ 2 - (1 - w_param P Q * d) ^ 2))) := by
  have hβ : |1 + (-w_param P Q) * d| < τ := by simpa [sub_eq_add_neg] using hd
  have h0 := theorem4_part2_beta_of_sato hP hQ hτ hSato (β := -w_param P Q) hβ
  have hS : P + Q ≠ 0 := by linarith
  have hEq : V_param P Q * (1 + S_param P Q) + S_param P Q * (-w_param P Q + w_param P Q) ^ 2 +
      2 * Q * (-w_param P Q) * (1 + -w_param P Q) * d + Q * (-w_param P Q) ^ 2 * d ^ 2 =
      V_param P Q * (1 + S_param P Q) - 2 * V_param P Q * w_param P Q * d +
        Q * w_param P Q ^ 2 * d ^ 2 := by
    unfold V_param S_param w_param
    field_simp [hS]; ring
  rw [hEq] at h0
  convert h0 using 3
  ring

/-- The beta upper estimate on the abstract cited-input model. -/
theorem theorem4_part2_beta {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ d β : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ)
    (hβ : |1 + β * d| < τ) :
    M.C_s_weak P Q τ d ≤
      L_rate P Q τ d +
        (1 / 2) * Real.log (1 +
          d ^ 2 * (V_param P Q * (1 + S_param P Q) + S_param P Q * (β + w_param P Q) ^ 2 +
            2 * Q * β * (1 + β) * d + Q * β ^ 2 * d ^ 2) /
          ((1 + S_param P Q + 2 * Q * d + Q * d ^ 2) * (τ ^ 2 - (1 + β * d) ^ 2))) :=
  theorem4_part2_beta_of_sato hP hQ hτ (cited_sato_upper_bound hSato hP hQ hτ) hβ

/-- The fixed upper estimate on the abstract cited-input model. -/
theorem theorem4_part2_fixed {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ d : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) :
    M.C_s_weak P Q τ d ≤
      L_rate P Q τ d +
        (1 / 2) * Real.log (1 +
          d ^ 2 * Q * (1 + P) /
            ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2))) :=
  theorem4_part2_fixed_of_sato hP hQ hτ (cited_sato_upper_bound hSato hP hQ hτ)

/-- The opt upper estimate on the abstract cited-input model. -/
theorem theorem4_part2_opt {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ d : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ)
    (hd : |1 - w_param P Q * d| < τ) :
    M.C_s_weak P Q τ d ≤
      L_rate P Q τ d +
        (1 / 2) * Real.log (1 +
          d ^ 2 * (V_param P Q * (1 + S_param P Q) -
            2 * V_param P Q * w_param P Q * d + Q * w_param P Q ^ 2 * d ^ 2) /
          ((1 + S_param P Q + 2 * Q * d + Q * d ^ 2) *
            (τ ^ 2 - (1 - w_param P Q * d) ^ 2))) :=
  theorem4_part2_opt_of_sato hP hQ hτ (cited_sato_upper_bound hSato hP hQ hτ) hd

/-- The quadratic gap coefficient attains its minimum at the printed tilt. -/
theorem theorem4_quadratic_gap_coefficient_min {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hτ : 1 < τ) (β : ℝ) :
    let S := S_param P Q
    let V := V_param P Q
    let w := w_param P Q
    let coefficient := fun b : ℝ =>
      (V * (1 + S) + S * (b + w) ^ 2) / (2 * (1 + S) * (τ ^ 2 - 1))
    coefficient (-w) = V / (2 * (τ ^ 2 - 1)) ∧ coefficient (-w) ≤ coefficient β := by
  intro S V w coefficient
  have hS : 0 < S := add_pos hP hQ
  have hSum : 0 < 1 + S := by positivity
  have hτ2 : 0 < τ ^ 2 - 1 := by nlinarith
  have htilt : coefficient (-w) = V * (1 + S) / (2 * (1 + S) * (τ ^ 2 - 1)) := by
    simp [coefficient]
  refine ⟨?_, ?_⟩
  · rw [htilt]
    field_simp [hSum.ne', hτ2.ne']
  · rw [htilt]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- A differentiable quotient determines the quadratic coefficient of the logarithmic gap. -/
private theorem quadratic_log_expansion {q : ℝ → ℝ} (hq_diff : DifferentiableAt ℝ q 0) :
    (fun d : ℝ => (1 / 2) * Real.log (1 + d ^ 2 * q d) - (1 / 2) * q 0 * d ^ 2) =O[nhds 0]
      (fun d : ℝ => d ^ 3) := by
  have hq_O : (fun d => q d - q 0) =O[nhds 0] (fun d => d) := by
    have h := hq_diff.hasDerivAt.isBigO_sub
    simpa [sub_zero] using h
  -- d² * q(d) = O(d²) and |ln(1 + x) - x| ≤ x² for |x| ≤ 1/2
  have hqd_O : (fun d => d ^ 2 * q d - d ^ 2 * q 0) =O[nhds 0] (fun d => d ^ 3) := by
    have hmul := (Asymptotics.isBigO_refl (fun d : ℝ => d ^ 2) (nhds 0)).mul hq_O
    refine hmul.congr' (Eventually.of_forall fun d => by ring)
      (Eventually.of_forall fun d => by ring)
  have hlog_O : (fun d => Real.log (1 + d ^ 2 * q d) - d ^ 2 * q d) =O[nhds 0] (fun d => d ^ 4) := by
    have hcont : ContinuousAt (fun d => d ^ 2 * q d) 0 :=
      (continuous_pow 2).continuousAt.mul hq_diff.continuousAt
    have h0 : (0 : ℝ) ^ 2 * q 0 = 0 := by simp
    have hev_small : ∀ᶠ d in nhds (0 : ℝ), |d ^ 2 * q d| ≤ 1 / 4 := by
      have h := hcont.eventually (Metric.ball_mem_nhds ((fun d => d ^ 2 * q d) 0) (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [h] with d hd
      change dist (d ^ 2 * q d) (0 ^ 2 * q 0) < 1 / 4 at hd
      rw [h0, Real.dist_eq, sub_zero] at hd
      exact hd.le
    have hq_bdd : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ᶠ d in nhds (0 : ℝ), |q d| ≤ C0 := by
      have h := hq_diff.continuousAt.eventually (Metric.ball_mem_nhds (q 0) zero_lt_one)
      refine ⟨|q 0| + 1, by positivity, ?_⟩
      filter_upwards [h] with d hd
      rw [Real.dist_eq] at hd
      linarith [abs_sub_abs_le_abs_sub (q d) (q 0)]
    obtain ⟨C0, hC0, hq_ev⟩ := hq_bdd
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C0 ^ 2, ?_⟩
    filter_upwards [hev_small, hq_ev] with d hd_small hq_d
    have hcub := abs_log_one_add_sub_quad_le hd_small
    have h1 : |Real.log (1 + d ^ 2 * q d) - d ^ 2 * q d| ≤
        (d ^ 2 * q d) ^ 2 / 2 + (8 / 3) * |d ^ 2 * q d| ^ 3 := by
      have hrew : Real.log (1 + d ^ 2 * q d) - d ^ 2 * q d =
          (Real.log (1 + d ^ 2 * q d) - (d ^ 2 * q d - (d ^ 2 * q d) ^ 2 / 2)) -
            (d ^ 2 * q d) ^ 2 / 2 := by ring
      rw [hrew]
      have habs2 : |(d ^ 2 * q d) ^ 2 / 2| = (d ^ 2 * q d) ^ 2 / 2 :=
        abs_of_nonneg (by positivity)
      linarith [abs_sub (Real.log (1 + d ^ 2 * q d) - (d ^ 2 * q d - (d ^ 2 * q d) ^ 2 / 2))
        ((d ^ 2 * q d) ^ 2 / 2)]
    have h3 : |d ^ 2 * q d| ^ 3 ≤ (1 / 4) * (d ^ 2 * q d) ^ 2 := by
      have : |d ^ 2 * q d| ^ 3 = |d ^ 2 * q d| * |d ^ 2 * q d| ^ 2 := by ring
      rw [this, sq_abs]
      nlinarith [sq_nonneg (d ^ 2 * q d)]
    have h4 : (d ^ 2 * q d) ^ 2 ≤ C0 ^ 2 * d ^ 4 := by
      have hq2 : (q d) ^ 2 ≤ C0 ^ 2 := by
        rw [← sq_abs (q d)]
        exact sq_le_sq₀ (abs_nonneg _) hC0 |>.mpr hq_d
      have : (d ^ 2 * q d) ^ 2 = (q d) ^ 2 * d ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hq2 (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ d ^ 4)]
    nlinarith
  have hlog_O3 : (fun d => Real.log (1 + d ^ 2 * q d) - d ^ 2 * q d) =O[nhds 0] (fun d => d ^ 3) := by
    have hd4_O3 : (fun d : ℝ => d ^ 4) =O[nhds 0] (fun d : ℝ => d ^ 3) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with d hd
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hd
      simp only [Real.norm_eq_abs, abs_pow, one_mul]
      have : |d| ^ 4 = |d| * |d| ^ 3 := by ring
      rw [this]
      nlinarith [pow_nonneg (abs_nonneg d) 3]
    exact hlog_O.trans hd4_O3
  have hcomb := (hlog_O3.add hqd_O).const_mul_left (1 / 2 : ℝ)
  refine hcomb.congr' (Eventually.of_forall fun d => ?_) (Eventually.of_forall fun _ => rfl)
  change (1 / 2) * ((Real.log (1 + d ^ 2 * q d) - d ^ 2 * q d) +
    (d ^ 2 * q d - d ^ 2 * q 0)) = _
  ring

/-- The quadratic coefficient for each fixed linear coupling is the coefficient
minimized in the tilted estimate. -/
theorem theorem4_part2_beta_asymp {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ)
    (β : ℝ) :
    let S := S_param P Q
    let V := V_param P Q
    let w := w_param P Q
    (fun d : ℝ =>
      (1 / 2) * Real.log (1 + d ^ 2 *
        (V * (1 + S) + S * (β + w) ^ 2 + 2 * Q * β * (1 + β) * d + Q * β ^ 2 * d ^ 2) /
        ((1 + S + 2 * Q * d + Q * d ^ 2) * (τ ^ 2 - (1 + β * d) ^ 2))) -
      ((V * (1 + S) + S * (β + w) ^ 2) / (2 * (1 + S) * (τ ^ 2 - 1))) * d ^ 2)
      =O[nhds 0] (fun d : ℝ => d ^ 3) := by
  intro S V w
  let num : ℝ → ℝ := fun d =>
    V * (1 + S) + S * (β + w) ^ 2 + 2 * Q * β * (1 + β) * d + Q * β ^ 2 * d ^ 2
  let den : ℝ → ℝ := fun d =>
    (1 + S + 2 * Q * d + Q * d ^ 2) * (τ ^ 2 - (1 + β * d) ^ 2)
  let q : ℝ → ℝ := fun d => num d / den d
  have hS : 0 < S := add_pos hP hQ
  have hτ2 : 0 < τ ^ 2 - 1 := by nlinarith
  have hden0 : den 0 = (1 + S) * (τ ^ 2 - 1) := by simp [den]
  have hq0 : q 0 = (V * (1 + S) + S * (β + w) ^ 2) / ((1 + S) * (τ ^ 2 - 1)) := by
    simp [q, num, hden0]
  have hq_diff : DifferentiableAt ℝ q 0 := by
    apply DifferentiableAt.div
    · exact (by fun_prop : Differentiable ℝ num).differentiableAt
    · exact (by fun_prop : Differentiable ℝ den).differentiableAt
    · change den 0 ≠ 0
      rw [hden0]
      positivity
  refine (quadratic_log_expansion hq_diff).congr' (Eventually.of_forall fun d => ?_)
    (Eventually.of_forall fun _ => rfl)
  rw [hq0]
  dsimp only [q, num, den]
  rw [mul_div_assoc]
  congr 1
  have hS1 : 0 < 1 + S := by positivity
  field_simp [hS1.ne', hτ2.ne'] <;> ring

/-- **Theorem 4(2) (`thm:degraded-off`, eq. (18) asymptotic)**: The tilted-coupling gap
equals `V d² / (2 (τ² - 1)) + O(d³)` as `d → 0`. -/
theorem theorem4_part2_asymp {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) :
    (fun d : ℝ =>
      (1 / 2) * Real.log (1 +
        d ^ 2 * (V_param P Q * (1 + S_param P Q) -
          2 * V_param P Q * w_param P Q * d + Q * w_param P Q ^ 2 * d ^ 2) /
        ((1 + S_param P Q + 2 * Q * d + Q * d ^ 2) *
          (τ ^ 2 - (1 - w_param P Q * d) ^ 2))) -
      V_param P Q * d ^ 2 / (2 * (τ ^ 2 - 1))) =O[nhds 0] (fun d : ℝ => d ^ 3) := by
  set S := S_param P Q
  set V := V_param P Q
  set w := w_param P Q
  have hS1 : 0 < 1 + S := by unfold S S_param; linarith
  have hτ2 : 0 < τ ^ 2 - 1 := by nlinarith
  let num : ℝ → ℝ := fun d => V * (1 + S) - 2 * V * w * d + Q * w ^ 2 * d ^ 2
  let den : ℝ → ℝ := fun d => (1 + S + 2 * Q * d + Q * d ^ 2) * (τ ^ 2 - (1 - w * d) ^ 2)
  let q : ℝ → ℝ := fun d => num d / den d
  have hden0 : den 0 = (1 + S) * (τ ^ 2 - 1) := by simp [den]
  have hnum0 : num 0 = V * (1 + S) := by simp [num]
  have hq0 : q 0 = V / (τ ^ 2 - 1) := by
    dsimp [q]; rw [hnum0, hden0]; field_simp [hS1.ne', hτ2.ne']
  have hq_diff : DifferentiableAt ℝ q 0 := by
    apply DifferentiableAt.div
    · exact (by fun_prop : Differentiable ℝ num).differentiableAt
    · exact (by fun_prop : Differentiable ℝ den).differentiableAt
    · change den 0 ≠ 0
      rw [hden0]; positivity
  refine (quadratic_log_expansion hq_diff).congr' (Eventually.of_forall fun d => ?_)
    (Eventually.of_forall fun _ => rfl)
  rw [hq0]
  dsimp only [q, num, den, S, V, w]
  have hmul_div : d ^ 2 *
      ((V_param P Q * (1 + S_param P Q) - 2 * V_param P Q * w_param P Q * d + Q * w_param P Q ^ 2 * d ^ 2) /
        ((1 + S_param P Q + 2 * Q * d + Q * d ^ 2) * (τ ^ 2 - (1 - w_param P Q * d) ^ 2))) =
      d ^ 2 *
        (V_param P Q * (1 + S_param P Q) - 2 * V_param P Q * w_param P Q * d + Q * w_param P Q ^ 2 * d ^ 2) /
        ((1 + S_param P Q + 2 * Q * d + Q * d ^ 2) * (τ ^ 2 - (1 - w_param P Q * d) ^ 2)) := by
    rw [mul_div_assoc]
  rw [hmul_div]
  have hterm : (1 / 2) * (d ^ 2 * (V_param P Q / (τ ^ 2 - 1))) = V_param P Q * d ^ 2 / (2 * (τ ^ 2 - 1)) := by
    field_simp [hτ2.ne']
  linarith only [hterm]

/-! ### Theorem 4(3): Exact First Derivative at `d = 0` -/

/-- Derivative of `L(d)` at `d = 0` is `Q / (1 + S)`. -/
lemma hasDerivAt_L_rate_zero {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    HasDerivAt (fun d : ℝ => L_rate P Q τ d) (Q / (1 + (P + Q))) 0 := by
  unfold L_rate
  have hlin : HasDerivAt (fun d : ℝ => 1 + d) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have h1 : HasDerivAt (fun d : ℝ => (1 + d) ^ 2) 2 0 := by
    have h : HasDerivAt (fun d : ℝ => (1 + d) * (1 + d)) (1 * (1 + 0) + (1 + 0) * 1) 0 :=
      hlin.mul hlin
    have hf : (fun d : ℝ => (1 + d) ^ 2) = fun d : ℝ => (1 + d) * (1 + d) := by ext d; ring
    rw [hf]
    have hv : (1 : ℝ) * (1 + 0) + (1 + 0) * 1 = 2 := by norm_num
    rwa [hv] at h
  have hinner : HasDerivAt (fun d : ℝ => P + (1 + d) ^ 2 * Q) (2 * Q) 0 :=
    (h1.mul_const Q).const_add P
  have hx0 : 1 + (P + (1 + (0 : ℝ)) ^ 2 * Q) ≠ 0 := by norm_num; linarith
  have hC := (hasDerivAt_C hx0).comp (0 : ℝ) hinner
  have hsub : HasDerivAt (fun d : ℝ => C (P + (1 + d) ^ 2 * Q) - C ((P + Q) / τ ^ 2))
      (1 / (2 * (1 + (P + (1 + (0 : ℝ)) ^ 2 * Q))) * (2 * Q) - 0) 0 :=
    hC.sub (hasDerivAt_const (0 : ℝ) (C ((P + Q) / τ ^ 2)))
  have hval : 1 / (2 * (1 + (P + (1 + (0 : ℝ)) ^ 2 * Q))) * (2 * Q) - 0 = Q / (1 + (P + Q)) := by
    field_simp [show 1 + (P + Q) ≠ 0 by linarith]; ring
  rwa [hval] at hsub

/-- **Theorem 4(3) (`thm:degraded-off`, part 3)**: Whenever `1 < τ² < 1 + P`,
`C_s_weak` and `C_s_strong` are differentiable at `d = 0` with derivative `Q / (1 + S)`. -/
theorem theorem4_part3 {M : WiretapHelperModel}
    (hSato : SatoFanoInput M) (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) (hτP : τ ^ 2 < 1 + P) :
    HasDerivAt (fun d : ℝ => M.C_s_weak P Q τ d) (Q / (1 + S_param P Q)) 0 ∧
    HasDerivAt (fun d : ℝ => M.C_s_strong P Q τ d) (Q / (1 + S_param P Q)) 0 := by
  have hτ0 : 0 < τ := by linarith
  have hτ2 : 1 < τ ^ 2 := by nlinarith
  have hL_deriv := hasDerivAt_L_rate_zero hP hQ (τ := τ)
  -- On a neighborhood of d = 0, L(d) ≤ C_s_strong(d) ≤ C_s_weak(d) ≤ L(d) + K * d²
  have h1_lo : 1 / τ < 1 := by rw [div_lt_one hτ0]; exact hτ
  have h1_hi : 1 < Real.sqrt (1 + P) / τ := by
    rw [one_lt_div hτ0]
    exact (Real.lt_sqrt hτ0.le).mpr hτP
  have hnbhd : ∀ᶠ d in nhds (0 : ℝ),
      1 / τ ≤ |1 + d| ∧ |1 + d| ≤ Real.sqrt (1 + P) / τ := by
    have hcont : ContinuousAt (fun d : ℝ => |1 + d|) 0 := by fun_prop
    have h1 := hcont.eventually (Ioi_mem_nhds (by simpa using h1_lo))
    have h2 := hcont.eventually (Iio_mem_nhds (by simpa using h1_hi))
    filter_upwards [h1, h2] with d hd1 hd2
    rw [one_div]
    exact ⟨le_of_lt hd1, le_of_lt hd2⟩
  have hC0_weak : M.C_s_weak P Q τ 0 = L_rate P Q τ 0 := by
    have hlo := theorem4_part1 hRes hP hQ hτ hτP.le (d := 0) (by simpa using h1_lo.le)
      (by simpa using h1_hi.le)
    have hhi := theorem4_part2_fixed hSato hP hQ hτ (d := 0)
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, add_zero, Real.log_one,
      mul_zero] at hhi
    linarith [M.strong_le_weak P Q τ 0 hP hQ hτ0.le]
  have hC0_strong : M.C_s_strong P Q τ 0 = L_rate P Q τ 0 := by
    have hlo := theorem4_part1 hRes hP hQ hτ hτP.le (d := 0) (by simpa using h1_lo.le)
      (by simpa using h1_hi.le)
    linarith [M.strong_le_weak P Q τ 0 hP hQ hτ0.le]
  -- Helper: squeeze any f with L(d) ≤ f(d) ≤ L(d) + fixedGap(d) near 0 and f(0) = L(0)
  have hsqueeze : ∀ f : ℝ → ℝ,
      f 0 = L_rate P Q τ 0 →
      (∀ᶠ d in nhds (0 : ℝ), L_rate P Q τ d ≤ f d) →
      (∀ᶠ d in nhds (0 : ℝ), f d ≤ L_rate P Q τ d +
        (1 / 2) * Real.log (1 + d ^ 2 * Q * (1 + P) /
          ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2)))) →
      HasDerivAt f (Q / (1 + S_param P Q)) 0 := by
    intro f hf0 hflo hfhi
    rw [hasDerivAt_iff_tendsto_slope]
    have hL_slope := hasDerivAt_iff_tendsto_slope.mp hL_deriv
    -- Upper gap / d → 0 as d → 0
    have hgap_tendsto : Tendsto
        (fun d : ℝ => d⁻¹ * ((1 / 2) * Real.log (1 + d ^ 2 * Q * (1 + P) /
          ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2)))))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hbound : ∀ᶠ d in nhdsWithin (0 : ℝ) {0}ᶜ,
          ‖d⁻¹ * ((1 / 2) * Real.log (1 + d ^ 2 * Q * (1 + P) /
            ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2))))‖ ≤
          |d| * (Q * (1 + P) / (2 * (τ ^ 2 - 1) * (1 + P))) := by
        filter_upwards [self_mem_nhdsWithin] with d hd
        have hdne : d ≠ 0 := Set.mem_compl_singleton_iff.mp hd
        have hA_ge : 1 + P ≤ 1 + S_param P Q + 2 * Q * d + Q * d ^ 2 := by
          unfold S_param
          have : 1 + (P + Q) + 2 * Q * d + Q * d ^ 2 = 1 + P + Q * (1 + d) ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg (1 + d)]
        have harg_nn : 0 ≤ d ^ 2 * Q * (1 + P) /
            ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2)) := by
          have : 0 < (τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2) := by
            apply mul_pos (by linarith) (by linarith)
          positivity
        have hlog_nn : 0 ≤ Real.log (1 + d ^ 2 * Q * (1 + P) /
            ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2))) :=
          Real.log_nonneg (by linarith)
        have hlog_le : Real.log (1 + d ^ 2 * Q * (1 + P) /
            ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2))) ≤
            d ^ 2 * Q * (1 + P) / ((τ ^ 2 - 1) * (1 + P)) := by
          have h1 := Real.log_le_sub_one_of_pos (by linarith :
            0 < 1 + d ^ 2 * Q * (1 + P) /
              ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2)))
          have h2 : d ^ 2 * Q * (1 + P) /
              ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2)) ≤
              d ^ 2 * Q * (1 + P) / ((τ ^ 2 - 1) * (1 + P)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hA_ge (by linarith))
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg hlog_nn]
        have hmul : |d|⁻¹ * ((1 / 2) * (d ^ 2 * Q * (1 + P) / ((τ ^ 2 - 1) * (1 + P)))) =
            |d| * (Q * (1 + P) / (2 * (τ ^ 2 - 1) * (1 + P))) := by
          rw [← sq_abs]
          field_simp [abs_ne_zero.mpr hdne, (by linarith : τ ^ 2 - 1 ≠ 0), (by linarith : 1 + P ≠ 0)]
        calc
          |d|⁻¹ * ((1 / 2) * Real.log (1 + d ^ 2 * Q * (1 + P) /
              ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2))))
            ≤ |d|⁻¹ * ((1 / 2) * (d ^ 2 * Q * (1 + P) / ((τ ^ 2 - 1) * (1 + P)))) := by
              gcongr
          _ = |d| * (Q * (1 + P) / (2 * (τ ^ 2 - 1) * (1 + P))) := hmul
      have hzero : Tendsto (fun d : ℝ => |d| * (Q * (1 + P) / (2 * (τ ^ 2 - 1) * (1 + P))))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have h : ContinuousAt (fun d : ℝ => |d| * (Q * (1 + P) / (2 * (τ ^ 2 - 1) * (1 + P)))) 0 := by
          fun_prop
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm' hbound hzero
    -- Now squeeze slope f 0 d between slope L 0 d - |gap/d| and slope L 0 d + |gap/d|
    have hdiff_zero : Tendsto (fun d : ℝ => slope f 0 d - slope (fun x => L_rate P Q τ x) 0 d)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hbound : ∀ᶠ d in nhdsWithin (0 : ℝ) {0}ᶜ,
          ‖slope f 0 d - slope (fun x => L_rate P Q τ x) 0 d‖ ≤
          ‖d⁻¹ * ((1 / 2) * Real.log (1 + d ^ 2 * Q * (1 + P) /
            ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2))))‖ := by
        filter_upwards [nhdsWithin_le_nhds hflo, nhdsWithin_le_nhds hfhi, self_mem_nhdsWithin]
          with d hlo hhi hd
        simp only [slope_def_field, sub_zero, hf0]
        rw [show (f d - L_rate P Q τ 0) / d - (L_rate P Q τ d - L_rate P Q τ 0) / d =
            d⁻¹ * (f d - L_rate P Q τ d) by ring]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hnn : 0 ≤ f d - L_rate P Q τ d := by linarith
        have hle : f d - L_rate P Q τ d ≤ (1 / 2) * Real.log (1 + d ^ 2 * Q * (1 + P) /
            ((τ ^ 2 - 1) * (1 + S_param P Q + 2 * Q * d + Q * d ^ 2))) := by linarith
        rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hle)]
        exact hle
      exact squeeze_zero_norm' hbound hgap_tendsto.norm
    have hadd := hdiff_zero.add hL_slope
    simpa [S_param] using hadd
  constructor
  · apply hsqueeze _ hC0_weak
    · filter_upwards [hnbhd] with d ⟨h1, h2⟩
      exact (theorem4_part1 hRes hP hQ hτ hτP.le h1 h2).trans
        (M.strong_le_weak P Q τ d hP hQ hτ0.le)
    · exact Eventually.of_forall fun d => theorem4_part2_fixed hSato hP hQ hτ
  · apply hsqueeze _ hC0_strong
    · filter_upwards [hnbhd] with d ⟨h1, h2⟩
      exact theorem4_part1 hRes hP hQ hτ hτP.le h1 h2
    · exact Eventually.of_forall fun d =>
        (M.strong_le_weak P Q τ d hP hQ hτ0.le).trans (theorem4_part2_fixed hSato hP hQ hτ)

/-! ### Proposition 1: Degraded Line (`d = 0`) and Erratum to Tang et al. Remark 4 -/

/-- For `P > 0` and `τ > 1`, the i.i.d. Gaussian noise-jamming rate
`q ↦ C(P / (1 + q)) - C(P / (τ² + q))` is strictly decreasing on `[0, ∞)`. -/
theorem iid_gaussian_jamming_strictAnti {P τ : ℝ} (hP : 0 < P) (hτ : 1 < τ) :
    StrictAntiOn (fun q : ℝ => C (P / (1 + q)) - C (P / (τ ^ 2 + q))) (Set.Ici 0) := by
  have hτ2 : 1 < τ ^ 2 := by nlinarith
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · intro q hq
    have hq0 : 0 ≤ q := hq
    have h1q : (1 + q : ℝ) ≠ 0 := by linarith
    have hτq : (τ ^ 2 + q : ℝ) ≠ 0 := by linarith
    unfold C
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.sub
    · apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log
      · exact continuousAt_const.add
          (continuousAt_const.div (continuousAt_const.add continuousAt_id) h1q)
      · positivity
    · apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log
      · exact continuousAt_const.add
          (continuousAt_const.div (continuousAt_const.add continuousAt_id) hτq)
      · positivity
  · intro q hq
    rw [interior_Ici] at hq
    have hq0 : 0 < q := hq
    have h1 : HasDerivAt (fun x : ℝ => C (P / (1 + x)))
        (-(P / (2 * (1 + q) * (1 + q + P)))) q := by
      have hdiv : HasDerivAt (fun x : ℝ => P / (1 + x)) (-P / (1 + q) ^ 2) q := by
        have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 q := by
          simpa using (hasDerivAt_id q).const_add (1 : ℝ)
        have hq' := (hasDerivAt_const q P).div hlin (by linarith : (1 + q : ℝ) ≠ 0)
        convert hq' using 1
        ring
      have h1P_ne : 1 + P / (1 + q) ≠ 0 := by positivity
      have hc := (hasDerivAt_C (x := P / (1 + q)) h1P_ne).comp q hdiv
      have hval : 1 / (2 * (1 + P / (1 + q))) * (-P / (1 + q) ^ 2) =
          -(P / (2 * (1 + q) * (1 + q + P))) := by
        field_simp [(by linarith : (1 + q : ℝ) ≠ 0), (by linarith : (1 + q + P : ℝ) ≠ 0)]
      exact hval ▸ hc
    have h2 : HasDerivAt (fun x : ℝ => C (P / (τ ^ 2 + x)))
        (-(P / (2 * (τ ^ 2 + q) * (τ ^ 2 + q + P)))) q := by
      have hdiv : HasDerivAt (fun x : ℝ => P / (τ ^ 2 + x)) (-P / (τ ^ 2 + q) ^ 2) q := by
        have hlin : HasDerivAt (fun x : ℝ => τ ^ 2 + x) 1 q := by
          simpa using (hasDerivAt_id q).const_add (τ ^ 2)
        have hq' := (hasDerivAt_const q P).div hlin (by linarith : (τ ^ 2 + q : ℝ) ≠ 0)
        convert hq' using 1
        ring
      have h1P_ne : 1 + P / (τ ^ 2 + q) ≠ 0 := by positivity
      have hc := (hasDerivAt_C (x := P / (τ ^ 2 + q)) h1P_ne).comp q hdiv
      have hval : 1 / (2 * (1 + P / (τ ^ 2 + q))) * (-P / (τ ^ 2 + q) ^ 2) =
          -(P / (2 * (τ ^ 2 + q) * (τ ^ 2 + q + P))) := by
        field_simp [(by linarith : (τ ^ 2 + q : ℝ) ≠ 0), (by linarith : (τ ^ 2 + q + P : ℝ) ≠ 0)]
      exact hval ▸ hc
    have hsub : HasDerivAt (fun x : ℝ => C (P / (1 + x)) - C (P / (τ ^ 2 + x)))
        (-(P / (2 * (1 + q) * (1 + q + P))) - -(P / (2 * (τ ^ 2 + q) * (τ ^ 2 + q + P)))) q :=
      h1.sub h2
    rw [hsub.deriv]
    have hlt : 2 * (1 + q) * (1 + q + P) < 2 * (τ ^ 2 + q) * (τ ^ 2 + q + P) := by nlinarith
    have hdiv_gt : P / (2 * (τ ^ 2 + q) * (τ ^ 2 + q + P)) < P / (2 * (1 + q) * (1 + q + P)) :=
      div_lt_div_of_pos_left hP (by positivity) hlt
    linarith

/-- For `τ > 1`, `s ↦ C(s) - C(s / τ²)` is strictly increasing on `[0, ∞)`. -/
lemma sato_value_strictMono {τ : ℝ} (hτ : 1 < τ) :
    StrictMonoOn (fun s : ℝ => C s - C (s / τ ^ 2)) (Set.Ici 0) := by
  have hτ2 : 1 < τ ^ 2 := by nlinarith
  intro s1 hs1 s2 hs2 hlt
  unfold C
  have h1 : 0 < 1 + s1 := by linarith [Set.mem_Ici.mp hs1]
  have h2 : 0 < 1 + s2 := by linarith [Set.mem_Ici.mp hs2]
  have hs1_nn : 0 ≤ s1 := Set.mem_Ici.mp hs1
  have hs2_nn : 0 ≤ s2 := Set.mem_Ici.mp hs2
  have h3 : 0 < 1 + s1 / τ ^ 2 := by positivity
  have h4 : 0 < 1 + s2 / τ ^ 2 := by positivity
  have hratio : (1 + s1) * (1 + s2 / τ ^ 2) < (1 + s2) * (1 + s1 / τ ^ 2) := by
    have : (1 + s2) * (1 + s1 / τ ^ 2) - (1 + s1) * (1 + s2 / τ ^ 2) =
        (s2 - s1) * (1 - 1 / τ ^ 2) := by ring
    have hpos : 0 < 1 - 1 / τ ^ 2 := by
      rw [sub_pos, div_lt_one (by linarith)]; exact hτ2
    nlinarith
  have hlog := Real.log_lt_log (by positivity) hratio
  rw [Real.log_mul h1.ne' h4.ne', Real.log_mul h2.ne' h3.ne'] at hlog
  linarith

/-- **Proposition 1(1) (`prop:degraded-line`, part 1)**:
On the degraded line `d = 0`, if `1 < τ² ≤ 1 + P`, then
`C_s_weak(0) = C_s_strong(0) = C(S) - C(S / τ²)`, whereas every i.i.d. Gaussian noise jammer
at power `q ∈ (0, Q]` is strictly suboptimal:
`C(P / (1 + q)) - C(P / (τ² + q)) < C(P) - C(P / τ²) < C(S) - C(S / τ²)`. -/
theorem proposition1_part1 {M : WiretapHelperModel}
    (hSato : SatoFanoInput M) (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) (hτP : τ ^ 2 ≤ 1 + P) :
    M.C_s_weak P Q τ 0 = C (S_param P Q) - C (S_param P Q / τ ^ 2) ∧
    M.C_s_strong P Q τ 0 = C (S_param P Q) - C (S_param P Q / τ ^ 2) ∧
    (∀ q : ℝ, 0 < q → q ≤ Q →
      C (P / (1 + q)) - C (P / (τ ^ 2 + q)) < C P - C (P / τ ^ 2) ∧
      C P - C (P / τ ^ 2) < C (S_param P Q) - C (S_param P Q / τ ^ 2)) := by
  have hτ0 : 0 < τ := by linarith
  have hlo : 1 / τ ≤ |1 + (0 : ℝ)| := by
    simp only [add_zero, abs_one]
    exact (div_le_one hτ0).mpr hτ.le
  have hhi : |1 + (0 : ℝ)| ≤ Real.sqrt (1 + P) / τ := by
    simp only [add_zero, abs_one]
    rw [le_div_iff₀ hτ0, one_mul]
    exact (Real.le_sqrt hτ0.le (by linarith)).mpr hτP
  have hach := theorem4_part1 hRes hP hQ hτ hτP hlo hhi
  have hconv := theorem4_part2_fixed hSato hP hQ hτ (d := 0)
  simp only [L_rate, S_param, add_zero, one_pow, one_mul, zero_pow (by norm_num : 2 ≠ 0),
    zero_mul, zero_div, Real.log_one, mul_zero] at hach hconv
  have hle := M.strong_le_weak P Q τ 0 hP hQ hτ0.le
  refine ⟨by unfold S_param; linarith, by unfold S_param; linarith, ?_⟩
  intro q hq0 _
  constructor
  · have hanti := iid_gaussian_jamming_strictAnti hP hτ
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq0.le) hq0
    simpa using hanti
  · exact sato_value_strictMono hτ (Set.mem_Ici.mpr hP.le)
      (Set.mem_Ici.mpr (by unfold S_param; linarith)) (by unfold S_param; linarith)

/-- **Proposition 1(2) (`prop:degraded-line`, part 2, eq. (12))**:
The Sato outer bound `C(S) - C(S / τ²)` strictly exceeds `C(P) ≥ C_s(0)` if and only if
`Q (τ² - 1 - P) > P (1 + P)`. -/
theorem proposition1_part2 {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) :
    M.C_s_weak P Q τ 0 ≤ C P ∧
    (C P < C (S_param P Q) - C (S_param P Q / τ ^ 2) ↔
      P * (1 + P) < Q * (τ ^ 2 - 1 - P)) := by
  refine ⟨hSato.main_channel_bound hP hQ (by linarith), ?_⟩
  unfold S_param
  exact InfoTheory.PaperProofs.GaussianHelperDegradedLine.sato_gt_main_iff
    P Q (τ ^ 2) hP.le hQ.le (by positivity)

/-- **Proposition 1(2) (`prop:degraded-line`, eq. (13))**:
Certified numerical erratum at `(P, Q, τ²) = (1, 10, 4)`:
`C(11) - C(11 / 4) = (1/2) ln(16/5) > 0.5815 > 0.3466 > (1/2) ln 2 = C(1) ≥ C_s(0)`. -/
theorem proposition1_part2_example {M : WiretapHelperModel} (hSato : SatoFanoInput M) :
    C (S_param 1 10) - C (S_param 1 10 / 2 ^ 2) = (1 / 2) * Real.log (16 / 5) ∧
    (0.5815 : ℝ) < (1 / 2) * Real.log (16 / 5) ∧
    (0.3466 : ℝ) < (0.5815 : ℝ) ∧
    (1 / 2) * Real.log 2 < (0.3466 : ℝ) ∧
    C 1 = (1 / 2) * Real.log 2 ∧
    M.C_s_weak 1 10 2 0 ≤ C 1 := by
  refine ⟨?_, half_log_16_5_gt, by norm_num, half_log_2_lt, by unfold C; norm_num,
    hSato.main_channel_bound (by norm_num) (by norm_num) (by norm_num)⟩
  unfold C S_param
  rw [← mul_sub, ← Real.log_div (by norm_num) (by norm_num)]
  congr 2; norm_num

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer
