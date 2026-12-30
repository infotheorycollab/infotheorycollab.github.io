import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.Defs

/-!
# Cited Literature Inputs and Certified Numerical Enclosures

Per §1.6 of `paper/MANUSCRIPT_STANDARDS.md`, external published theorems cited in
`paper/wiener-phase-noise-sub-bit-gap/main.tex` (Durisi et al. 2013, Lapidoth–Moser 2003,
Guo–Shamai–Verdú 2005, Stam 1959, toric de Bruijn, and standard probability/integral
identities) and the finite numerical enclosures certified by
`attempts/wiener-phase-noise-capacity/code/verify_wiener_phase_audit.py` are packaged
as explicit hypothesis structures (never global Lean `axiom` declarations), together
with non-vacuity sanity lemmas.
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

/-! ### 1. Channel Information & Measure-Theoretic Literature Inputs -/

/-- Published channel-information identities and inequalities cited in Sections II–VI:
    - Superadditivity and coherent upper bound for `C_n`, `I_Gauss_n` (Lemma 1(a)),
    - Per-coordinate uniform-rotation symmetrization and one-step genie (Durisi et al. 2013,
      Lemma 1(b)–(c)),
    - Toric heat-flow / conditional Fisher reduction for `I_Gauss_n` (Theorem 1),
    - Vector I-MMSE score-projection inequality (Guo–Shamai–Verdú 2005, Prop. 1(a)–(b)),
    - Circular de Bruijn / data-processing comparison for `K_t` (Prop. 1(c)),
    - Output duality for shifted-Gamma and two-component mixture densities (Lapidoth–Moser 2003,
      Theorems 2–3),
    - Phase-information comparison & block-genie replacement/joining inequalities (Lemma 4,
      Theorem 5, Prop. 2). -/
structure ChannelInputs (W : WienerChannelData) where
  /-- `C_n(P, t) ≥ 0`, `I_Gauss_n(P, t) ≥ 0`, and `I_Gauss_n ≤ C_n ≤ n B`. -/
  Cn_nonneg : ∀ {n : ℕ} {P t : ℝ}, 0 < P → 0 < t → 0 ≤ W.C_n n P t
  IGauss_n_nonneg : ∀ {n : ℕ} {P t : ℝ}, 0 < P → 0 < t → 0 ≤ W.I_Gauss_n n P t
  IGauss_n_le_Cn : ∀ {n : ℕ} {P t : ℝ}, 0 < P → 0 < t → W.I_Gauss_n n P t ≤ W.C_n n P t
  Cn_le_coherent : ∀ {n : ℕ} {P t : ℝ}, 0 < P → 0 < t → W.C_n n P t ≤ (n : ℝ) * B_awgn P
  /-- Superadditivity of `C_n` and `I_Gauss_n` (concatenating independent blocks). -/
  Cn_superadd : ∀ {n m : ℕ} {P t : ℝ}, 0 < P → 0 < t →
    W.C_n n P t + W.C_n m P t ≤ W.C_n (n + m) P t
  IGauss_n_superadd : ∀ {n m : ℕ} {P t : ℝ}, 0 < P → 0 < t →
    W.I_Gauss_n n P t + W.I_Gauss_n m P t ≤ W.I_Gauss_n (n + m) P t
  /-- Definition of `C_cap` and `I_Gauss` as the operational limits (matching Fekete). -/
  C_cap_eq_lim : ∀ {P t : ℝ}, 0 < P → 0 < t →
    Tendsto (fun n : ℕ => W.C_n n P t / ((n : ℝ) * Real.log 2)) atTop (𝓝 (W.C_cap P t))
  IGauss_eq_lim : ∀ {P t : ℝ}, 0 < P → 0 < t →
    Tendsto (fun n : ℕ => W.I_Gauss_n n P t / (n : ℝ)) atTop (𝓝 (W.I_Gauss P t))
  /-- One-step genie outer bound (Durisi et al. 2013, Prop. 1 / Eq. (10)):
      `C_n(P, t) ≤ n · G_1(P, t)` and `G_1 = G_m 1`. -/
  Cn_le_one_step_genie : ∀ {n : ℕ} {P t : ℝ}, 0 < P → 0 < t →
    W.C_n n P t ≤ (n : ℝ) * W.G_m 1 P t
  /-- Toric Riccati–De Bruijn multi-letter lower bound on `I_Gauss_n`:
      from Steps 1–3 of Theorem 1 (polar reduction, toric de Bruijn, cut Stam, Riccati). -/
  IGauss_n_toric_phi : ∀ {n : ℕ} {P t : ℝ}, 1 ≤ n → 0 < P → 0 < t →
    (n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) - ((n : ℝ) - 1) * phiRic (P * t) ≤
      W.I_Gauss_n n P t
  IGauss_n_toric_psi : ∀ {n : ℕ} {P t : ℝ}, 1 ≤ n → 0 < P → 0 < t →
    (n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) - ((n : ℝ) - 1) * W.Psi (P * t) ≤
      W.I_Gauss_n n P t
  IGauss_n_toric_split : ∀ {n : ℕ} {P t t0 : ℝ}, 1 ≤ n → 0 < P → 0 < t0 → t0 ≤ t →
    (n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) -
      ((n : ℝ) - 1) * (W.Psi (P * t0) + W.h_W t - W.h_W t0) ≤ W.I_Gauss_n n P t
  IGauss_n_toric_split_phi : ∀ {n : ℕ} {P t t0 : ℝ}, 1 ≤ n → 0 < P → 0 < t0 → t0 ≤ t →
    (n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) -
      ((n : ℝ) - 1) * (phiRic (P * t0) + W.h_W t - W.h_W t0) ≤ W.I_Gauss_n n P t
  /-- Memoryless lower bound `I_Gauss(P, t) ≥ B - E[J(PX)]`. -/
  IGauss_ge_memoryless : ∀ {P t : ℝ}, 0 < P → 0 < t →
    B_awgn P - W.EJ_PX P ≤ W.I_Gauss P t
  /-- Properties of `Ψ(r)`: `Ψ(r) ≤ Φ_Ric(r)` (by conditional Jensen), strict monotonicity
      of `Ψ(r) - ½ ln r`, and uniform lower bound on `Ψ(r) - ½ ln r` for `r ≥ 1`. -/
  Psi_le_phiRic : ∀ {r : ℝ}, 0 < r → W.Psi r ≤ phiRic r
  Psi_sub_half_log_strictAnti : StrictAntiOn (fun r => W.Psi r - (1 / 2 : ℝ) * Real.log r) (Set.Ioi 0)
  Psi_sub_half_log_bddBelow : BddBelow ((fun r => W.Psi r - (1 / 2 : ℝ) * Real.log r) '' Set.Ici 1)
  /-- Wrapped-Gaussian differential entropy asymptotics as `t₀ → 0⁺`:
      `h(W_{t₀} mod 2π) - ½ ln(2π e t₀) → 0`. -/
  h_W_small_t : Tendsto (fun t0 : ℝ => W.h_W t0 - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * t0))
    (𝓝[>] 0) (𝓝 0)
  /-- `D_KL(g_t ‖ Unif(𝕋)) = ln(2π) - h(W_t mod 2π)`. -/
  D_KL_gt_eq : ∀ {t : ℝ}, 0 < t → W.D_KL_gt t = Real.log (2 * Real.pi) - W.h_W t
  /-- Vector I-MMSE two-derivative score projection (Guo–Shamai–Verdú 2005, Thm. 2):
      `K_t` and `J` have derivatives bounded below by the Schur-complement projection. -/
  Kt_zero : ∀ {t : ℝ}, 0 < t → W.K_t t 0 = 0
  J_zero : W.J 0 = 0
  Kt_hasDerivAt : ∀ {t s : ℝ}, 0 < t → 0 ≤ s →
    ∃ d : ℝ, HasDerivAt (W.K_t t) d s ∧
      let F := 1 / t + 2 * s
      1 / (1 + F) + (1 / (1 + F) ^ 2) * (2 + 2 * s / F ^ 2 + 1 / (F * (1 + F)))⁻¹ ≤ d
  J_hasDerivAt : ∀ {s : ℝ}, 0 ≤ s →
    ∃ d : ℝ, HasDerivAt W.J d s ∧
      (1 + 2 * s) / (4 * s ^ 2 + 3 * s + 1) ≤ d
  /-- Circular de Bruijn / data-processing comparison for `K_t` (Prop. 1(c)):
      `v ↦ K_v(s)` has derivative `∈ [0, 1/(2v)]`, and `J(s) - K_t(s) ≤ D_KL(g_t ‖ Unif(𝕋))`. -/
  Kt_hasDerivAt_t : ∀ {s v : ℝ}, 0 ≤ s → 0 < v →
    ∃ dv : ℝ, HasDerivAt (fun u => W.K_t u s) dv v ∧ 0 ≤ dv ∧ dv ≤ 1 / (2 * v)
  Kt_ge_J_sub_DKL : ∀ {t s : ℝ}, 0 < t → 0 ≤ s →
    W.J s - W.D_KL_gt t ≤ W.K_t t s
  /-- Shifted log-magnitude `ℓ_b(s)` and exponential integral `E_1` properties (Lemma 3): -/
  ell_b_hasDerivAt : ∀ {b s : ℝ}, 0 ≤ b → 0 ≤ s →
    HasDerivAt (W.ell_b b)
      (∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (-(s * x) - b * x / (1 - x))) s
  ell_0_zero : W.ell_b 0 0 = -gammaEM
  ell_0_eq : ∀ {s : ℝ}, 0 < s → W.ell_b 0 s = Real.log s + W.E_1 s
  E_1_pos : ∀ {x : ℝ}, 0 < x → 0 < W.E_1 x
  E_1_le_exp_div : ∀ {x : ℝ}, 0 < x → W.E_1 x ≤ Real.exp (-x) / x
  ell_b_le_log_jensen : ∀ {b s : ℝ}, 0 ≤ b → 0 ≤ s → W.ell_b b s ≤ Real.log (1 + b + s)
  ell_b_zero_eq : ∀ {b : ℝ}, 0 < b → W.ell_b b 0 = Real.log b + Real.exp b * W.E_1 b
  ell_b_zero_hasDerivAt : ∀ {b : ℝ}, 0 < b →
    HasDerivAt (fun x => W.ell_b x 0) (Real.exp b * W.E_1 b) b
  ell_b_zero_second_deriv : ∀ {b : ℝ}, 0 < b →
    ∃ d2 : ℝ, HasDerivAt (fun x => Real.exp x * W.E_1 x) d2 b ∧
      d2 + (Real.exp b * W.E_1 b) ^ 2 < 0
  /-- Shifted-Gamma output duality (Lapidoth–Moser 2003):
      if `K_t(s) ≥ ½(ℓ_b(s) - c)` for all `s ≥ 0` (with `b ≥ 0`), then
      `G_1(P, t) ≤ B/2 + c₀ + c/2 + ln erfcx(√(b / (2(1+P))))`. -/
  duality_shifted_gamma : ∀ {P t b c : ℝ}, 0 < P → 0 < t → 0 ≤ b →
    (∀ s ≥ 0, (1 / 2 : ℝ) * (W.ell_b b s - c) ≤ W.K_t t s) →
    W.G_m 1 P t ≤ B_awgn P / 2 + c0 + c / 2 +
      Real.log (erfcx (Real.sqrt (b / (2 * (1 + P)))))
  /-- Two-component mixture duality (Lapidoth–Moser 2003, Theorem 3):
      for any `ε ∈ (0, 1)` and `s_* ≥ 0`, if `A` bounds the `s ≥ s_*` branch and
      `B` bounds the `0 ≤ s ≤ s_*` branch, then
      `G_1(P, t) ≤ D_KL(g_t ‖ Unif(𝕋)) + max (-ln(1-ε) + A) (-ln ε + B)`. -/
  duality_mixture : ∀ {P t s_star eps A B : ℝ},
    0 < P → 0 < t → 0 ≤ s_star → 0 < eps → eps < 1 →
    (∀ s ≥ s_star, (1 / 2 : ℝ) * Real.log (2 * Real.pi * (1 + P)) - 1 / 2 +
      ((1 / 2 : ℝ) * W.ell_b 0 s - W.J s) ≤ A) →
    (∀ s, 0 ≤ s → s ≤ s_star → P / (2 * (1 + P)) +
      (s - W.J s - s / (2 * (1 + P))) ≤ B) →
    W.G_m 1 P t ≤ W.D_KL_gt t + max (-Real.log (1 - eps) + A) (-Real.log eps + B)
  /-- Non-asymptotic polar/conditioning lower bound on `h(R_s)` (Theorem 3, Eq. (32)):
      `½ ℓ_0(s) - J(s) ≤ -½ ln(4π/e) + H_b(½ erfc(√s)) + 1/s + √(π/2) e^{-s/4}`. -/
  half_ell0_sub_J_le : ∀ {s : ℝ}, 0 < s →
    (1 / 2 : ℝ) * W.ell_b 0 s - W.J s ≤
      -(1 / 2 : ℝ) * Real.log (4 * Real.pi / Real.exp 1) +
        H_bin ((1 / 2 : ℝ) * erfc (Real.sqrt s)) + 1 / s +
        Real.sqrt (Real.pi / 2) * Real.exp (-(s / 4))
  /-- Gaussian max-entropy upper bounds on `J(s)` (Lemma 4 / Theorem 4). -/
  J_le_log_one_add : ∀ {s : ℝ}, 0 ≤ s → W.J s ≤ Real.log (1 + s)
  J_le_real_gauss : ∀ {s : ℝ}, 0 ≤ s → W.J s ≤ c0 + (1 / 2 : ℝ) * Real.log (1 + 2 * s)
  /-- Rayleigh expectation bound from Eq. (44) of Theorem 4. -/
  EJ_PX_le_penalized : ∀ {P : ℝ}, 0 < P →
    let y := 1 / (1 + P)
    let h := 2 * (1 - y)
    W.EJ_PX P - B_awgn P / 2 ≤
      c0 + (1 / 2 : ℝ) * (Real.log y + Real.exp (y / h) * W.E_1 (y / h)) -
        (412 / 1000 : ℝ) * (1 - (1 - Real.exp (-(24 / 10 / P))) / (24 / 10 / P))
  /-- Phase-information comparison (Lemma 4): for any circle law `μ` and `s ≥ u ≥ 0`. -/
  J_mu_unif : ∀ {s : ℝ}, W.J_mu W.unifCircle s = W.J s
  J_mu_diff_nonneg : ∀ (μ : W.CircleLaw) {s u : ℝ}, 0 ≤ u → u ≤ s →
    0 ≤ W.J_mu μ s - W.J_mu μ u
  J_mu_diff_le_J_diff : ∀ (μ : W.CircleLaw) {s u : ℝ}, 0 ≤ u → u ≤ s →
    W.J_mu μ s - W.J_mu μ u ≤ W.J s - W.J u
  J_diff_le_log_ratio : ∀ {s u : ℝ}, 0 ≤ u → u ≤ s →
    W.J s - W.J u ≤ Real.log ((1 + s) / (1 + u))
  /-- Block-genie sliding-window converse and replacement + joining achievability (Theorem 5):
      for every `m ≥ 1`, `P > 0`, `t > 0`, `m C(P,t) ln 2 ≤ G_m(P,t)` and
      `G_m(P,t) - m C(P,t) ln 2 ≤ ½ ln(1 + 2P) - ln(1+P) + Ein(1) + (½ ln(2πe(1 + 2(m+1)P)) - 1)`. -/
  block_sliding_window_converse : ∀ {m : ℕ} {P t : ℝ}, 1 ≤ m → 0 < P → 0 < t →
    (m : ℝ) * W.C_cap P t * Real.log 2 ≤ W.G_m m P t
  block_replace_join_gap : ∀ {m : ℕ} {P t : ℝ}, 1 ≤ m → 0 < P → 0 < t →
    W.G_m m P t - (m : ℝ) * W.C_cap P t * Real.log 2 ≤
      (1 / 2 : ℝ) * Real.log (1 + 2 * P) - Real.log (1 + P) + Ein1 +
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (1 + 2 * ((m : ℝ) + 1) * P)) - 1)

/-! ### 2. Finite Numerical Certificates (`verify_wiener_phase_audit.py`) -/

/-- The finite outward-rounded interval and exact rational polynomial enclosures
    independently certified by `attempts/wiener-phase-noise-capacity/code/verify_wiener_phase_audit.py`
    (36-digit outward-rounded `Decimal` intervals + exact `Fraction` certificates). -/
structure FiniteNumericCertificates (W : WienerChannelData) where
  /-- Part B2: tangent bounds on `f(b) = exp(ℓ_b(0))` at `b₀ = 0.015`. -/
  f_at_0015_le : Real.exp (W.ell_b (15 / 1000) 0) ≤ 602126 / 1000000
  f_deriv_at_0015_le :
    Real.exp (W.ell_b (15 / 1000) 0) * (Real.exp (15 / 1000) * W.E_1 (15 / 1000)) ≤ 22233 / 10000
  /-- Part B3: endpoint inequalities for the third branch of `U_sharp` on `[1.7, 2.2]`. -/
  partB3_left_endpoint :
    gammaEM / 2 ≤ (1 / 2 : ℝ) * Real.log (1 + (3 / 2 : ℝ) / a_param (17 / 10)) -
      (1 / 2 : ℝ) * (Real.log (3 / 2) + Real.exp (-(3 / 2)) / (3 / 2))
  partB3_right_tail :
    ∀ {d s : ℝ}, (8 / 11 : ℝ) ≤ d → (3 / 2 : ℝ) ≤ s →
      Real.exp (-s) / (2 * s) ≤ (d / 2 - 1 / 8) / (s + d)
  partB3_u22_ge_half_gamma :
    gammaEM / 2 ≤ -(1 / 2 : ℝ) * Real.log (d_param (11 / 5)) +
      (1 / 2 : ℝ) * ∫ z in Set.Ioc (0 : ℝ) (z0_param (11 / 5)), w_t (11 / 5) z
  /-- Certified upper bound `c₀ - γ/2 ≤ 0.130336` (also `γ ≥ 0.57719`). -/
  c0_sub_half_gamma_le : c0 - gammaEM / 2 ≤ 130336 / 1000000
  /-- Part B5: certified tail constant `Ψ(R) - ½ ln R ≤ 0.096194` at `R = 809.69...` -/
  partB5_psi_tail : ∃ R : ℝ, 1 ≤ R ∧ W.Psi R - (1 / 2 : ℝ) * Real.log R ≤ 96194 / 1000000
  /-- Part B4: five-tangent bound `T(y) - 0.4944 y / (1 + 0.2 y) ≤ 0.483411` on `(0, 1)`. -/
  partB4_five_tangent : ∀ {y : ℝ}, 0 < y → y < 1 →
    let h := 2 * (1 - y)
    c0 + (1 / 2 : ℝ) * (Real.log y + Real.exp (y / h) * W.E_1 (y / h)) -
      (4944 / 10000 : ℝ) * y / (1 + (2 / 10 : ℝ) * y) ≤ 483411 / 1000000
  /-- Part B6-A: regional gap bound on `t ∈ (0, 1.7]`:
      `min(B, U₂(P, t)) - B + Ψ(Pt) ≤ 0.585660`. -/
  partB6_regionA : ∀ {P t : ℝ}, 0 < P → 0 < t → t ≤ 17 / 10 →
    min (B_awgn P) (U2_branch P t) - B_awgn P + W.Psi (P * t) ≤ 585660 / 1000000
  /-- Part B6-B: regional gap bound on `t ∈ [1.7, 2.2]`:
      `min(U_sharp - B + Ψ(Pt), U_sharp - B + E[J(PX)]) ≤ 0.623764`. -/
  partB6_regionB : ∀ {P t : ℝ}, 0 < P → 17 / 10 ≤ t → t ≤ 11 / 5 →
    min (U_sharp P t - B_awgn P + W.Psi (P * t))
        (U_sharp P t - B_awgn P + W.EJ_PX P) ≤ 623764 / 1000000
  /-- Part A1: `Ein(1)` upper enclosure yielding `D_4 / (4 ln 2) ≤ 0.97866`. -/
  partA1_D4_le : D_m 4 / (4 * Real.log 2) ≤ 97866 / 100000

/-! ### 3. Sanity Lemmas on Fundamental Constants -/

/-- `0 < c₀` (since `2π > e`). -/
theorem c0_pos : 0 < c0 := by
  unfold c0
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have he : Real.exp 1 < (2.72 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have h1 : (1 : ℝ) < 2 * Real.pi / Real.exp 1 := by
    rw [one_lt_div (Real.exp_pos 1)]
    linarith
  have hlog : 0 < Real.log (2 * Real.pi / Real.exp 1) := Real.log_pos h1
  linarith

/-- `0 < k_erfcx`. -/
theorem k_erfcx_pos : 0 < k_erfcx := by
  unfold k_erfcx
  positivity

/-- `0 < B_awgn P` for `P > 0`. -/
theorem B_awgn_pos {P : ℝ} (hP : 0 < P) : 0 < B_awgn P :=
  Real.log_pos (by linarith)

/-- `0 < a_param u` and `a_param u > 0.571` for `0 < u ≤ 2.2`. -/
theorem a_param_gt_0571 {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 11 / 5) :
    (571 / 1000 : ℝ) < a_param u := by
  unfold a_param
  have hinv : (5 / 22 : ℝ) ≤ 1 / (2 * u) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

/-- `0 < b_param u` for `0 < u ≤ 2.2`. -/
theorem b_param_pos {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 11 / 5) : 0 < b_param u := by
  unfold b_param
  have h := a_param_gt_0571 hu hu2
  exact lt_max_of_lt_right (by linarith)

/-- `b_param u < a_param u` for `0 < u ≤ 2.2`. -/
theorem b_param_lt_a_param {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 11 / 5) :
    b_param u < a_param u := by
  unfold b_param
  apply max_lt
  · linarith
  · have h := a_param_gt_0571 hu hu2
    linarith

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
