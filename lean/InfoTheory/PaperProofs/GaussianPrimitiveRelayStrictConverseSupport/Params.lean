import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Basic

/-!
# Parameters and Algebraic Identities (Lemma 9 and Remark 1)

Defines the Gaussian primitive relay channel parameters `(S12, S13, S23)` in the non-DF regime
`0 < S12 < Λ := S13 + S23 + S13 * S23`, together with the strengthened cutset bound `C_EGN`,
the pinning constants `a, b, U0, ρ, α, V0, d_min, k_max, β`, the per-SNR test function `Φ`,
the transport penalty `g(x) = e^{2x}(e^{2x} - 1)`, and the asymptotic slack `Δ*`.

Proves **Lemma 9** (all three parts) and the closed-form formula of **Remark 1**.
-/

open Real Filter Topology

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Channel parameters `(S12, S13, S23)` in the open non-DF regime `0 < S12 < Λ`. -/
structure RelayParams where
  S12 : ℝ
  S13 : ℝ
  S23 : ℝ
  h12 : 0 < S12
  h13 : 0 < S13
  h23 : 0 < S23
  hnonDF : S12 < S13 + S23 + S13 * S23

namespace RelayParams

variable (p : RelayParams)

/-- The decode-and-forward threshold `Λ := S13 + S23 + S13 * S23`. -/
def Lam : ℝ := p.S13 + p.S23 + p.S13 * p.S23

/-- Relay-link capacity `C0 := ½ log₂(1 + S23)` in bits. -/
noncomputable def C0 : ℝ := (1 / 2 : ℝ) * Real.logb 2 (1 + p.S23)

/-- Relay-link capacity `c0 := ½ ln(1 + S23)` in nats. -/
noncomputable def c0 : ℝ := (1 / 2 : ℝ) * Real.log (1 + p.S23)

/-- `a := (Λ + S12 * S23) / (Λ * (1 + S23))`. -/
noncomputable def a : ℝ := (p.Lam + p.S12 * p.S23) / (p.Lam * (1 + p.S23))

/-- Strengthened cutset bound `b := ½ ln(a (1 + S13) (1 + S23))` in nats. -/
noncomputable def b : ℝ := (1 / 2 : ℝ) * Real.log (p.a * (1 + p.S13) * (1 + p.S23))

/-- Strengthened cutset bound `C_EGN := b / ln 2` in bits. -/
noncomputable def CEGN : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + p.S13 + p.S12 * (p.S13 + 1) * p.S23 / ((p.S13 + 1) * (p.S23 + 1) - 1))

/-- `U0 := ½ ln((1 + S12) / (a (1 + S23)))`. -/
noncomputable def U0 : ℝ := (1 / 2 : ℝ) * Real.log ((1 + p.S12) / (p.a * (1 + p.S23)))

/-- `ρ := √(S12 * S13 * (1 + S23) / (Λ * (Λ + S12 * S23)))`. -/
noncomputable def rho : ℝ :=
  Real.sqrt (p.S12 * p.S13 * (1 + p.S23) / (p.Lam * (p.Lam + p.S12 * p.S23)))

/-- `α := √(S12 * S13) * (Λ + 1) / (Λ * (1 + S12))`. -/
noncomputable def alpha : ℝ :=
  Real.sqrt (p.S12 * p.S13) * (p.Lam + 1) / (p.Lam * (1 + p.S12))

/-- `V0 := (√S13 - α √S12)² + 1 + α²`. -/
noncomputable def V0 : ℝ :=
  (Real.sqrt p.S13 - p.alpha * Real.sqrt p.S12) ^ 2 + 1 + p.alpha ^ 2

/-- `d_min(ε) := a * exp(-2 ε)`. -/
noncomputable def dMin (ε : ℝ) : ℝ := p.a * Real.exp (-2 * ε)

/-- Base of `k_max(ε)` before squaring. -/
noncomputable def sqrtKMax (ε : ℝ) : ℝ :=
  (p.V0 - Real.exp (2 * (p.b - ε)) * (1 - p.rho ^ 2) / (1 + p.S12)) / (2 * p.alpha * p.rho)

/-- `k_max(ε) := ((V0 - exp(2(b-ε))(1 - ρ²)/(1 + S12)) / (2 α ρ))²`. -/
noncomputable def kMax (ε : ℝ) : ℝ := (p.sqrtKMax ε) ^ 2

/-- `β(ε) := 2 ε + ½ ln(k_max(ε) / a)`. -/
noncomputable def beta (ε : ℝ) : ℝ := 2 * ε + (1 / 2 : ℝ) * Real.log (p.kMax ε / p.a)

/-- Per-SNR test function `Φ(q, w)`. -/
noncomputable def Phi (q w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + min (q * p.S12) p.S13) -
    (1 / 2 : ℝ) * Real.log (1 + w * p.S12 / (1 + p.S12)) - p.U0

/-- Closed-form asymptotic slack `Δ*` from Remark 1. -/
noncomputable def deltaStar : ℝ :=
  if p.a * p.S12 < p.S13 then
    (1 / 2 : ℝ) * Real.log (1 + p.S12 * p.S23 * (1 + p.S12) /
      (p.Lam * (1 + p.S23) * (1 + p.S13 + (1 - p.a) * p.S12)))
  else
    (1 / 2 : ℝ) * Real.log (1 + p.S13 * (p.Lam - p.S12) / (p.Lam * (1 + p.S12)))

/-! ### Basic positivity and algebraic identities -/

lemma Lam_pos : 0 < p.Lam := by
  unfold Lam; nlinarith [p.h13, p.h23]

lemma Lam_add_one : p.Lam + 1 = (1 + p.S13) * (1 + p.S23) := by
  unfold Lam; ring

lemma Lam_sub_S23 : p.Lam - p.S23 = p.S13 * (1 + p.S23) := by
  unfold Lam; ring

lemma Lam_sub_S13 : p.Lam - p.S13 = p.S23 * (1 + p.S13) := by
  unfold Lam; ring

lemma one_add_S12_pos : 0 < 1 + p.S12 := by linarith [p.h12]
lemma one_add_S13_pos : 0 < 1 + p.S13 := by linarith [p.h13]
lemma one_add_S23_pos : 0 < 1 + p.S23 := by linarith [p.h23]

lemma a_pos : 0 < p.a := by
  unfold a
  have hL := p.Lam_pos
  have h1 := p.one_add_S23_pos
  have h2 := p.h12
  have h3 := p.h23
  positivity

lemma one_sub_a : 1 - p.a = p.S23 * (p.Lam - p.S12) / (p.Lam * (1 + p.S23)) := by
  unfold a
  have hL : p.Lam ≠ 0 := p.Lam_pos.ne'
  have h23 : 1 + p.S23 ≠ 0 := p.one_add_S23_pos.ne'
  field_simp
  ring

lemma a_lt_one : p.a < 1 := by
  have h : 0 < 1 - p.a := by
    rw [p.one_sub_a]
    have hL := p.Lam_pos
    have h23 := p.one_add_S23_pos
    have hnd : 0 < p.Lam - p.S12 := sub_pos.mpr p.hnonDF
    have hs23 := p.h23
    positivity
  linarith

lemma exp_two_b : Real.exp (2 * p.b) = p.a * (1 + p.S13) * (1 + p.S23) := by
  unfold b
  have hpos : 0 < p.a * (1 + p.S13) * (1 + p.S23) := by
    have := p.a_pos; have := p.one_add_S13_pos; have := p.one_add_S23_pos; positivity
  rw [show 2 * ((1 / 2 : ℝ) * Real.log (p.a * (1 + p.S13) * (1 + p.S23))) =
    Real.log (p.a * (1 + p.S13) * (1 + p.S23)) by ring]
  exact Real.exp_log hpos

lemma exp_two_b_alt : Real.exp (2 * p.b) = (1 + p.S13) * (1 + p.S12 * p.S23 / p.Lam) := by
  rw [p.exp_two_b]
  unfold a
  have hL : p.Lam ≠ 0 := p.Lam_pos.ne'
  have h23 : 1 + p.S23 ≠ 0 := p.one_add_S23_pos.ne'
  field_simp

lemma CEGN_eq_b_div_log_two : p.CEGN = p.b / Real.log 2 := by
  unfold CEGN b Real.logb
  have harg : 1 + p.S13 + p.S12 * (p.S13 + 1) * p.S23 / ((p.S13 + 1) * (p.S23 + 1) - 1) =
      p.a * (1 + p.S13) * (1 + p.S23) := by
    have hden : (p.S13 + 1) * (p.S23 + 1) - 1 = p.Lam := by unfold Lam; ring
    rw [hden]
    unfold a
    have hL : p.Lam ≠ 0 := p.Lam_pos.ne'
    have h23 : 1 + p.S23 ≠ 0 := p.one_add_S23_pos.ne'
    field_simp
    ring
  rw [harg]; ring

lemma b_eq_c0_add : p.b = p.c0 + (1 / 2 : ℝ) * Real.log (p.a * (1 + p.S13)) := by
  unfold b c0
  have ha := p.a_pos
  have h13 := p.one_add_S13_pos
  have h23 := p.one_add_S23_pos
  rw [Real.log_mul (mul_pos ha h13).ne' h23.ne']
  ring

lemma exp_two_U0 : Real.exp (2 * p.U0) = (1 + p.S12) / (p.a * (1 + p.S23)) := by
  unfold U0
  have hpos : 0 < (1 + p.S12) / (p.a * (1 + p.S23)) := by
    have := p.one_add_S12_pos; have := p.a_pos; have := p.one_add_S23_pos; positivity
  rw [show 2 * ((1 / 2 : ℝ) * Real.log ((1 + p.S12) / (p.a * (1 + p.S23)))) =
    Real.log ((1 + p.S12) / (p.a * (1 + p.S23))) by ring]
  exact Real.exp_log hpos

lemma dMin_pos (ε : ℝ) : 0 < p.dMin ε := by
  unfold dMin; exact mul_pos p.a_pos (Real.exp_pos _)

/-! ### Lemma 9, Part 1 -/

lemma rho_pos : 0 < p.rho := by
  unfold rho
  apply Real.sqrt_pos.mpr
  have h12 := p.h12; have h13 := p.h13; have h23 := p.h23
  have hL := p.Lam_pos; have h1 := p.one_add_S23_pos
  positivity

lemma rho_sq : p.rho ^ 2 = p.S12 * p.S13 * (1 + p.S23) / (p.Lam * (p.Lam + p.S12 * p.S23)) := by
  unfold rho
  apply Real.sq_sqrt
  have h12 := p.h12; have h13 := p.h13; have h23 := p.h23
  have hL := p.Lam_pos; have h1 := p.one_add_S23_pos
  positivity

lemma rho_lt_one : p.rho < 1 := by
  have hsq : p.rho ^ 2 < 1 := by
    rw [p.rho_sq, div_lt_one (by have := p.Lam_pos; have := p.h12; have := p.h23; positivity)]
    have hdiff : p.Lam * (p.Lam + p.S12 * p.S23) - p.S12 * p.S13 * (1 + p.S23) =
        p.Lam * (p.Lam - p.S13) + p.S13 * (p.Lam - p.S12) +
          p.S12 * p.S23 * (p.Lam - p.S13) := by
      unfold Lam; ring
    have h1 : 0 < p.Lam - p.S13 := by rw [p.Lam_sub_S13]; have := p.h23; have := p.one_add_S13_pos; positivity
    have h2 : 0 < p.Lam - p.S12 := sub_pos.mpr p.hnonDF
    have hL := p.Lam_pos; have h12 := p.h12; have h13 := p.h13; have h23 := p.h23
    have hpos_rhs : 0 < p.Lam * (p.Lam - p.S13) + p.S13 * (p.Lam - p.S12) +
        p.S12 * p.S23 * (p.Lam - p.S13) := by positivity
    linarith
  nlinarith [p.rho_pos]

lemma alpha_pos : 0 < p.alpha := by
  unfold alpha
  have h12 := p.h12; have h13 := p.h13; have hL := p.Lam_pos; have h1 := p.one_add_S12_pos
  positivity

lemma rho_mul_sqrt_a : p.rho * Real.sqrt p.a = Real.sqrt (p.S12 * p.S13) / p.Lam := by
  unfold rho a
  rw [← Real.sqrt_mul (by
    have := p.h12; have := p.h13; have := p.h23; have := p.Lam_pos; have := p.one_add_S23_pos
    positivity)]
  have hL : p.Lam ≠ 0 := p.Lam_pos.ne'
  have h23 : 1 + p.S23 ≠ 0 := p.one_add_S23_pos.ne'
  have hden : p.Lam + p.S12 * p.S23 ≠ 0 := by
    have := p.Lam_pos; have := p.h12; have := p.h23; positivity
  have harg : p.S12 * p.S13 * (1 + p.S23) / (p.Lam * (p.Lam + p.S12 * p.S23)) *
      ((p.Lam + p.S12 * p.S23) / (p.Lam * (1 + p.S23))) =
      p.S12 * p.S13 / p.Lam ^ 2 := by
    field_simp
  rw [harg, Real.sqrt_div (by have := p.h12; have := p.h13; positivity),
    Real.sqrt_sq p.Lam_pos.le]

/-- Key algebraic identity of Lemma 9(1): `(1 + S12) (V0 - 2 α ρ √a) = e^{2b} (1 - ρ²)`. -/
lemma alg_identity_V0 :
    (1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * Real.sqrt p.a) =
      Real.exp (2 * p.b) * (1 - p.rho ^ 2) := by
  have h12 := p.h12; have h13 := p.h13; have h23 := p.h23
  have hL := p.Lam_pos
  have h12ne : 1 + p.S12 ≠ 0 := p.one_add_S12_pos.ne'
  have h23ne : 1 + p.S23 ≠ 0 := p.one_add_S23_pos.ne'
  have hLne : p.Lam ≠ 0 := hL.ne'
  have hden : p.Lam + p.S12 * p.S23 ≠ 0 := by positivity
  -- Compute 2 * α * ρ * √a
  have h2ar : 2 * p.alpha * p.rho * Real.sqrt p.a =
      2 * (p.S12 * p.S13) * (p.Lam + 1) / (p.Lam ^ 2 * (1 + p.S12)) := by
    rw [mul_assoc (2 * p.alpha), p.rho_mul_sqrt_a]
    unfold alpha
    have hsq : Real.sqrt (p.S12 * p.S13) ^ 2 = p.S12 * p.S13 :=
      Real.sq_sqrt (by positivity)
    field_simp
    exact hsq
  -- Compute V0 without square roots
  have hV0 : p.V0 = 1 + p.S13 - 2 * (p.S12 * p.S13) * (p.Lam + 1) / (p.Lam * (1 + p.S12)) +
      (p.S12 * p.S13) * (p.Lam + 1) ^ 2 / (p.Lam ^ 2 * (1 + p.S12)) := by
    unfold V0 alpha
    have hs12 : Real.sqrt p.S12 ^ 2 = p.S12 := Real.sq_sqrt h12.le
    have hs13 : Real.sqrt p.S13 ^ 2 = p.S13 := Real.sq_sqrt h13.le
    have hs1213 : Real.sqrt (p.S12 * p.S13) = Real.sqrt p.S12 * Real.sqrt p.S13 :=
      Real.sqrt_mul h12.le p.S13
    rw [hs1213]
    field_simp
    rw [hs12, hs13]
    ring
  rw [hV0, h2ar, p.exp_two_b, p.rho_sq]
  unfold a Lam at *
  field_simp
  ring

lemma sqrtKMax_zero : p.sqrtKMax 0 = Real.sqrt p.a := by
  unfold sqrtKMax
  rw [sub_zero, ← p.alg_identity_V0]
  have h12 : 1 + p.S12 ≠ 0 := p.one_add_S12_pos.ne'
  have ha : p.alpha ≠ 0 := p.alpha_pos.ne'
  have hr : p.rho ≠ 0 := p.rho_pos.ne'
  field_simp
  ring

lemma kMax_zero : p.kMax 0 = p.a := by
  unfold kMax
  rw [p.sqrtKMax_zero, Real.sq_sqrt p.a_pos.le]

lemma sqrtKMax_ge_sqrt_a {ε : ℝ} (hε : 0 ≤ ε) : Real.sqrt p.a ≤ p.sqrtKMax ε := by
  rw [← p.sqrtKMax_zero]
  unfold sqrtKMax
  have har : 0 < 2 * p.alpha * p.rho := by have := p.alpha_pos; have := p.rho_pos; positivity
  have h12 : 0 < 1 + p.S12 := p.one_add_S12_pos
  have hrho : 0 < 1 - p.rho ^ 2 := by nlinarith [p.rho_pos, p.rho_lt_one]
  have hexp : Real.exp (2 * (p.b - ε)) ≤ Real.exp (2 * (p.b - 0)) := by
    apply Real.exp_le_exp.mpr; linarith
  apply div_le_div_of_nonneg_right _ har.le
  have hdiv : Real.exp (2 * (p.b - ε)) * (1 - p.rho ^ 2) / (1 + p.S12) ≤
      Real.exp (2 * (p.b - 0)) * (1 - p.rho ^ 2) / (1 + p.S12) := by
    apply div_le_div_of_nonneg_right _ h12.le
    exact mul_le_mul_of_nonneg_right hexp hrho.le
  linarith

lemma a_le_kMax {ε : ℝ} (hε : 0 ≤ ε) : p.a ≤ p.kMax ε := by
  unfold kMax
  have h1 := p.sqrtKMax_ge_sqrt_a hε
  have h2 : 0 ≤ Real.sqrt p.a := Real.sqrt_nonneg _
  nlinarith [Real.sq_sqrt p.a_pos.le]

lemma continuous_sqrtKMax : Continuous p.sqrtKMax := by
  unfold sqrtKMax; fun_prop

lemma continuous_kMax : Continuous p.kMax := by
  unfold kMax; exact p.continuous_sqrtKMax.pow 2

lemma tendsto_kMax_zero : Tendsto p.kMax (𝓝 0) (𝓝 p.a) := by
  have h := p.continuous_kMax.continuousAt (x := 0) |>.tendsto
  rwa [p.kMax_zero] at h

lemma tendsto_dMin_zero : Tendsto p.dMin (𝓝 0) (𝓝 p.a) := by
  have hc : Continuous p.dMin := by unfold dMin; fun_prop
  have h := hc.continuousAt (x := 0) |>.tendsto
  have h0 : p.dMin 0 = p.a := by simp [dMin]
  rwa [h0] at h

lemma tendsto_beta_zero : Tendsto p.beta (𝓝 0) (𝓝 0) := by
  unfold beta
  have h1 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0)).const_mul (2 : ℝ)
  have h2 : Tendsto (fun ε : ℝ => p.kMax ε / p.a) (𝓝 0) (𝓝 1) := by
    have := p.tendsto_kMax_zero.div_const p.a
    rwa [div_self p.a_pos.ne'] at this
  have h3 : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) * Real.log (p.kMax ε / p.a)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
    rw [Real.log_one] at this
    simpa using this.const_mul (1 / 2 : ℝ)
  simpa using h1.add h3

lemma tendsto_delta_zero : Tendsto (fun ε => p.kMax ε - p.dMin ε) (𝓝 0) (𝓝 0) := by
  simpa using p.tendsto_kMax_zero.sub p.tendsto_dMin_zero

/-! ### Lemma 9, Part 2 -/

lemma alg_identity_part2a :
    p.a * (p.Lam + 1) - (1 + p.S13) - (1 - p.a) * p.S12 =
      p.S12 * p.S23 * (1 + p.S12) / (p.Lam * (1 + p.S23)) := by
  unfold a Lam
  have hL : p.S13 + p.S23 + p.S13 * p.S23 ≠ 0 := p.Lam_pos.ne'
  have h23 : 1 + p.S23 ≠ 0 := p.one_add_S23_pos.ne'
  field_simp
  ring

lemma alg_identity_part2a_pos :
    0 < p.a * (p.Lam + 1) - (1 + p.S13) - (1 - p.a) * p.S12 := by
  rw [p.alg_identity_part2a]
  have := p.h12; have := p.h23; have := p.Lam_pos; have := p.one_add_S12_pos; have := p.one_add_S23_pos
  positivity

lemma alg_identity_part2b :
    (1 + p.S13) * p.a * (1 + p.S23) - (1 + p.S12) =
      p.S13 * (p.Lam - p.S12) / p.Lam := by
  unfold a Lam
  have hL : p.S13 + p.S23 + p.S13 * p.S23 ≠ 0 := p.Lam_pos.ne'
  have h23 : 1 + p.S23 ≠ 0 := p.one_add_S23_pos.ne'
  field_simp
  ring

lemma alg_identity_part2b_pos :
    0 < (1 + p.S13) * p.a * (1 + p.S23) - (1 + p.S12) := by
  rw [p.alg_identity_part2b]
  have := p.h13; have := p.Lam_pos; have : 0 < p.Lam - p.S12 := sub_pos.mpr p.hnonDF
  positivity

/-! ### Lemma 9, Part 3 and Remark 1 -/

lemma Phi_mono_q {q1 q2 w : ℝ} (hq1 : 0 ≤ q1) (hle : q1 ≤ q2) :
    p.Phi q1 w ≤ p.Phi q2 w := by
  unfold Phi
  have h12 := p.h12; have h13 := p.h13
  have hm1 : 0 < 1 + min (q1 * p.S12) p.S13 := by
    have : 0 ≤ min (q1 * p.S12) p.S13 := le_min (mul_nonneg hq1 h12.le) h13.le
    linarith
  have hmle : 1 + min (q1 * p.S12) p.S13 ≤ 1 + min (q2 * p.S12) p.S13 := by
    gcongr
  have hlog := Real.log_le_log hm1 hmle
  linarith

lemma continuousOn_Phi_q (w : ℝ) : ContinuousOn (fun q => p.Phi q w) (Set.Ici 0) := by
  unfold Phi
  have h1 : ContinuousOn (fun q : ℝ => 1 + min (q * p.S12) p.S13) (Set.Ici 0) :=
    continuousOn_const.add (((continuous_id.mul continuous_const).min continuous_const).continuousOn)
  have h2 : ∀ q ∈ Set.Ici (0 : ℝ), 1 + min (q * p.S12) p.S13 ≠ 0 := fun q hq => by
    have : 0 ≤ min (q * p.S12) p.S13 := le_min (mul_nonneg hq p.h12.le) p.h13.le
    linarith
  exact ((continuousOn_const.mul (h1.log h2)).sub continuousOn_const).sub continuousOn_const

lemma Phi_a_add_eq {w : ℝ} (hw : 0 ≤ w) :
    p.Phi (p.a + w) w =
      (1 / 2 : ℝ) * Real.log ((1 + min ((p.a + w) * p.S12) p.S13) * (p.a * (1 + p.S23)) /
        (1 + p.S12 + w * p.S12)) := by
  unfold Phi U0
  have h12 := p.h12; have h13 := p.h13; have ha := p.a_pos; have h23 := p.one_add_S23_pos
  have h112 := p.one_add_S12_pos
  have hA : 0 < 1 + min ((p.a + w) * p.S12) p.S13 := by
    have : 0 ≤ min ((p.a + w) * p.S12) p.S13 := le_min (by positivity) h13.le
    linarith
  have hB : 0 < 1 + w * p.S12 / (1 + p.S12) := by positivity
  have hC : 0 < (1 + p.S12) / (p.a * (1 + p.S23)) := by positivity
  have hprod : (1 + w * p.S12 / (1 + p.S12)) * ((1 + p.S12) / (p.a * (1 + p.S23))) =
      (1 + p.S12 + w * p.S12) / (p.a * (1 + p.S23)) := by
    field_simp [h112.ne', (mul_pos ha h23).ne']
  have hlog : Real.log (1 + min ((p.a + w) * p.S12) p.S13) -
      Real.log (1 + w * p.S12 / (1 + p.S12)) -
      Real.log ((1 + p.S12) / (p.a * (1 + p.S23))) =
      Real.log ((1 + min ((p.a + w) * p.S12) p.S13) * (p.a * (1 + p.S23)) /
        (1 + p.S12 + w * p.S12)) := by
    rw [sub_sub, ← Real.log_mul hB.ne' hC.ne', hprod,
      ← Real.log_div hA.ne' (div_pos (by positivity) (mul_pos ha h23)).ne',
      div_div_eq_mul_div]
  linarith

lemma deltaStar_pos : 0 < p.deltaStar := by
  unfold deltaStar
  have h12 := p.h12; have h13 := p.h13; have h23 := p.h23
  have hL := p.Lam_pos; have h112 := p.one_add_S12_pos; have h123 := p.one_add_S23_pos
  have hnd : 0 < p.Lam - p.S12 := sub_pos.mpr p.hnonDF
  have h1ma : 0 < 1 - p.a := sub_pos.mpr p.a_lt_one
  split_ifs with h
  · apply mul_pos (by norm_num)
    apply Real.log_pos
    have : 0 < p.S12 * p.S23 * (1 + p.S12) /
        (p.Lam * (1 + p.S23) * (1 + p.S13 + (1 - p.a) * p.S12)) := by positivity
    linarith
  · apply mul_pos (by norm_num)
    apply Real.log_pos
    have : 0 < p.S13 * (p.Lam - p.S12) / (p.Lam * (1 + p.S12)) := by positivity
    linarith

lemma Phi_a_add_le_deltaStar {w : ℝ} (hw : 0 < w) : p.Phi (p.a + w) w ≤ p.deltaStar := by
  rw [p.Phi_a_add_eq hw.le]
  unfold deltaStar
  have h12 := p.h12; have h13 := p.h13; have h23 := p.h23
  have ha := p.a_pos; have ha1 := p.a_lt_one
  have hL := p.Lam_pos; have h112 := p.one_add_S12_pos; have h123 := p.one_add_S23_pos
  have h1ma : 0 < 1 - p.a := sub_pos.mpr ha1
  split_ifs with hlt
  · -- Case a * S12 < S13
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hnum_pos : 0 < (1 + min ((p.a + w) * p.S12) p.S13) * (p.a * (1 + p.S23)) /
        (1 + p.S12 + w * p.S12) := by
      have : 0 ≤ min ((p.a + w) * p.S12) p.S13 := le_min (by positivity) h13.le
      positivity
    apply Real.log_le_log hnum_pos
    have hrhs : 1 + p.S12 * p.S23 * (1 + p.S12) /
        (p.Lam * (1 + p.S23) * (1 + p.S13 + (1 - p.a) * p.S12)) =
        (1 + p.S13) * (p.a * (1 + p.S23)) / (1 + p.S13 + (1 - p.a) * p.S12) := by
      have hid := p.alg_identity_part2a
      have hlam1 := p.Lam_add_one
      have hden1 : p.Lam * (1 + p.S23) ≠ 0 := by positivity
      have hden2 : 1 + p.S13 + (1 - p.a) * p.S12 ≠ 0 := by positivity
      have hnum : p.a * (p.Lam + 1) = (1 + p.S13) * (p.a * (1 + p.S23)) := by rw [hlam1]; ring
      rw [← hnum]
      have hid2 : p.S12 * p.S23 * (1 + p.S12) =
          (p.a * (p.Lam + 1) - (1 + p.S13) - (1 - p.a) * p.S12) * (p.Lam * (1 + p.S23)) := by
        rw [hid, div_mul_cancel₀ _ hden1]
      field_simp
      linarith
    rw [hrhs]
    -- Show (1 + min((a+w)S12, S13)) / (1 + S12 + w S12) ≤ (1 + S13) / (1 + S13 + (1-a) S12)
    have hcore : (1 + min ((p.a + w) * p.S12) p.S13) / (1 + p.S12 + w * p.S12) ≤
        (1 + p.S13) / (1 + p.S13 + (1 - p.a) * p.S12) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      by_cases hle : (p.a + w) * p.S12 ≤ p.S13
      · rw [min_eq_left hle]
        have hdiff : (1 + p.S13) * (1 + p.S12 + w * p.S12) -
            (1 + (p.a + w) * p.S12) * (1 + p.S13 + (1 - p.a) * p.S12) =
            (1 - p.a) * p.S12 * (p.S13 - (p.a + w) * p.S12) := by ring
        have hnonneg : 0 ≤ (1 - p.a) * p.S12 * (p.S13 - (p.a + w) * p.S12) :=
          mul_nonneg (mul_nonneg h1ma.le h12.le) (sub_nonneg.mpr hle)
        linarith
      · push Not at hle
        rw [min_eq_right hle.le]
        have hdiff : (1 + p.S13) * (1 + p.S12 + w * p.S12) -
            (1 + p.S13) * (1 + p.S13 + (1 - p.a) * p.S12) =
            (1 + p.S13) * ((p.a + w) * p.S12 - p.S13) := by ring
        have hnonneg : 0 ≤ (1 + p.S13) * ((p.a + w) * p.S12 - p.S13) :=
          mul_nonneg p.one_add_S13_pos.le (sub_nonneg.mpr hle.le)
        linarith
    calc (1 + min ((p.a + w) * p.S12) p.S13) * (p.a * (1 + p.S23)) / (1 + p.S12 + w * p.S12)
        = (1 + min ((p.a + w) * p.S12) p.S13) / (1 + p.S12 + w * p.S12) * (p.a * (1 + p.S23)) := by ring
      _ ≤ (1 + p.S13) / (1 + p.S13 + (1 - p.a) * p.S12) * (p.a * (1 + p.S23)) :=
          mul_le_mul_of_nonneg_right hcore (by positivity)
      _ = (1 + p.S13) * (p.a * (1 + p.S23)) / (1 + p.S13 + (1 - p.a) * p.S12) := by ring
  · -- Case a * S12 ≥ S13
    push Not at hlt
    have hmin : min ((p.a + w) * p.S12) p.S13 = p.S13 := min_eq_right (by nlinarith)
    rw [hmin]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    have hrhs : 1 + p.S13 * (p.Lam - p.S12) / (p.Lam * (1 + p.S12)) =
        (1 + p.S13) * (p.a * (1 + p.S23)) / (1 + p.S12) := by
      have hid := p.alg_identity_part2b
      have hLne : p.Lam ≠ 0 := hL.ne'
      have h112ne : 1 + p.S12 ≠ 0 := h112.ne'
      have hid2 : p.S13 * (p.Lam - p.S12) =
          ((1 + p.S13) * p.a * (1 + p.S23) - (1 + p.S12)) * p.Lam := by
        rw [hid, div_mul_cancel₀ _ hLne]
      field_simp
      linarith
    rw [hrhs]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- **Lemma 9, Part 3**: `sSup {Φ(a + w, w) | w > 0} = Δ*`, and in particular `Δ* > 0`
and there exists `w0 > 0` with `Φ(a + w0, w0) > 0`. -/
lemma sSup_Phi_eq_deltaStar :
    sSup (Set.image (fun w => p.Phi (p.a + w) w) (Set.Ioi 0)) = p.deltaStar := by
  have hne : (Set.image (fun w => p.Phi (p.a + w) w) (Set.Ioi 0)).Nonempty :=
    ⟨p.Phi (p.a + 1) 1, 1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨w, hw, rfl⟩
    exact p.Phi_a_add_le_deltaStar hw
  · have hbdd : BddAbove (Set.image (fun w => p.Phi (p.a + w) w) (Set.Ioi 0)) :=
      ⟨p.deltaStar, by rintro _ ⟨w, hw, rfl⟩; exact p.Phi_a_add_le_deltaStar hw⟩
    by_cases hlt : p.a * p.S12 < p.S13
    · -- Attained at w = S13 / S12 - a > 0
      set w0 := p.S13 / p.S12 - p.a
      have hw0 : 0 < w0 := by
        dsimp [w0]; rw [sub_pos, lt_div_iff₀ p.h12]; exact hlt
      refine le_trans ?_ (le_csSup hbdd ⟨w0, Set.mem_Ioi.mpr hw0, rfl⟩)
      dsimp only
      rw [p.Phi_a_add_eq hw0.le]
      unfold deltaStar; simp only [hlt, ↓reduceIte]
      have h12 := p.h12; have h13 := p.h13; have h23 := p.h23
      have hL := p.Lam_pos; have ha := p.a_pos; have h123 := p.one_add_S23_pos
      have h1ma : 0 < 1 - p.a := sub_pos.mpr p.a_lt_one
      have hprod : (p.a + w0) * p.S12 = p.S13 := by
        dsimp [w0]; field_simp [h12.ne']; ring
      have hden : 1 + p.S12 + w0 * p.S12 = 1 + p.S13 + (1 - p.a) * p.S12 := by
        dsimp [w0]; field_simp [h12.ne']; ring
      rw [hprod, min_self, hden]
      have harg : 1 + p.S12 * p.S23 * (1 + p.S12) /
          (p.Lam * (1 + p.S23) * (1 + p.S13 + (1 - p.a) * p.S12)) =
          (1 + p.S13) * (p.a * (1 + p.S23)) / (1 + p.S13 + (1 - p.a) * p.S12) := by
        have hid := p.alg_identity_part2a
        have hlam1 := p.Lam_add_one
        have hnum : p.a * (p.Lam + 1) = (1 + p.S13) * (p.a * (1 + p.S23)) := by rw [hlam1]; ring
        rw [← hnum]
        have hden1 : p.Lam * (1 + p.S23) ≠ 0 := by positivity
        have hden2 : 1 + p.S13 + (1 - p.a) * p.S12 ≠ 0 := by positivity
        have hid2 : p.S12 * p.S23 * (1 + p.S12) =
            (p.a * (p.Lam + 1) - (1 + p.S13) - (1 - p.a) * p.S12) * (p.Lam * (1 + p.S23)) := by
          rw [hid, div_mul_cancel₀ _ hden1]
        field_simp; linarith
      rw [harg]
    · -- Approached as w ↓ 0
      push Not at hlt
      have hlim : Tendsto (fun w : ℝ => p.Phi (p.a + w) w) (𝓝[>] 0) (𝓝 p.deltaStar) := by
        have heq : ∀ᶠ w in 𝓝[>] (0 : ℝ),
            p.Phi (p.a + w) w =
              (1 / 2 : ℝ) * Real.log ((1 + p.S13) * (p.a * (1 + p.S23)) /
                (1 + p.S12 + w * p.S12)) := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hw0 : 0 < w := hw
          rw [p.Phi_a_add_eq hw0.le]
          have hmin : min ((p.a + w) * p.S12) p.S13 = p.S13 :=
            min_eq_right (by nlinarith [p.h12, hw0])
          rw [hmin]
        refine Tendsto.congr' (EventuallyEq.symm heq) ?_
        have hval : p.deltaStar =
            (1 / 2 : ℝ) * Real.log ((1 + p.S13) * (p.a * (1 + p.S23)) /
              (1 + p.S12 + 0 * p.S12)) := by
          unfold deltaStar
          have hnot : ¬ p.a * p.S12 < p.S13 := not_lt.mpr hlt
          simp only [hnot, ↓reduceIte]
          congr 2
          have hid := p.alg_identity_part2b
          have hLne : p.Lam ≠ 0 := p.Lam_pos.ne'
          have h112ne : 1 + p.S12 ≠ 0 := p.one_add_S12_pos.ne'
          have hid2 : p.S13 * (p.Lam - p.S12) =
              ((1 + p.S13) * p.a * (1 + p.S23) - (1 + p.S12)) * p.Lam := by
            rw [hid, div_mul_cancel₀ _ hLne]
          rw [zero_mul, add_zero]
          field_simp; linarith
        rw [hval]
        have hden0 : (1 + p.S12 + (0 : ℝ) * p.S12) ≠ 0 := by
          rw [zero_mul, add_zero]; exact p.one_add_S12_pos.ne'
        have hc_den : ContinuousAt (fun w : ℝ => 1 + p.S12 + w * p.S12) 0 :=
          continuousAt_const.add (continuousAt_id.mul continuousAt_const)
        have hc_div : ContinuousAt (fun w : ℝ => (1 + p.S13) * (p.a * (1 + p.S23)) /
            (1 + p.S12 + w * p.S12)) 0 :=
          continuousAt_const.div hc_den hden0
        have harg0 : (1 + p.S13) * (p.a * (1 + p.S23)) / (1 + p.S12 + (0 : ℝ) * p.S12) ≠ 0 := by
          rw [zero_mul, add_zero]
          have := p.one_add_S13_pos; have := p.a_pos
          have := p.one_add_S23_pos; have := p.one_add_S12_pos
          positivity
        have hc : ContinuousAt
            (fun w : ℝ => (1 / 2 : ℝ) * Real.log ((1 + p.S13) * (p.a * (1 + p.S23)) /
              (1 + p.S12 + w * p.S12))) 0 :=
          continuousAt_const.mul (hc_div.log harg0)
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hlim (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact le_csSup hbdd ⟨w, hw, rfl⟩)

lemma exists_w0_Phi_pos : ∃ w0 : ℝ, 0 < w0 ∧ 0 < p.Phi (p.a + w0) w0 := by
  have hsup := p.sSup_Phi_eq_deltaStar
  have hpos := p.deltaStar_pos
  rw [← hsup] at hpos
  have hne : (Set.image (fun w => p.Phi (p.a + w) w) (Set.Ioi 0)).Nonempty :=
    ⟨p.Phi (p.a + 1) 1, 1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
  obtain ⟨y, ⟨w0, hw0, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne hpos
  exact ⟨w0, hw0, hy⟩

/-- **Lemma 9 (Algebraic Identities)** bundled in one statement matching Appendix A. -/
theorem lemma_9 :
    (0 < p.rho ∧ p.rho < 1 ∧ 0 < p.alpha ∧
      (1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * Real.sqrt p.a) =
        Real.exp (2 * p.b) * (1 - p.rho ^ 2) ∧
      p.kMax 0 = p.a ∧ Continuous p.kMax) ∧
    (p.a * (p.Lam + 1) - (1 + p.S13) - (1 - p.a) * p.S12 =
        p.S12 * p.S23 * (1 + p.S12) / (p.Lam * (1 + p.S23)) ∧
      0 < p.a * (p.Lam + 1) - (1 + p.S13) - (1 - p.a) * p.S12 ∧
      (1 + p.S13) * p.a * (1 + p.S23) - (1 + p.S12) = p.S13 * (p.Lam - p.S12) / p.Lam ∧
      0 < (1 + p.S13) * p.a * (1 + p.S23) - (1 + p.S12)) ∧
    (sSup (Set.image (fun w => p.Phi (p.a + w) w) (Set.Ioi 0)) = p.deltaStar ∧
      0 < p.deltaStar ∧ ∃ w0 : ℝ, 0 < w0 ∧ 0 < p.Phi (p.a + w0) w0) :=
  ⟨⟨p.rho_pos, p.rho_lt_one, p.alpha_pos, p.alg_identity_V0, p.kMax_zero, p.continuous_kMax⟩,
   ⟨p.alg_identity_part2a, p.alg_identity_part2a_pos, p.alg_identity_part2b, p.alg_identity_part2b_pos⟩,
   ⟨p.sSup_Phi_eq_deltaStar, p.deltaStar_pos, p.exists_w0_Phi_pos⟩⟩

end RelayParams

/-! ### Transport penalty function `g(x) = e^{2x} (e^{2x} - 1)` -/

/-- Transport penalty function `g(x) := e^{2x} (e^{2x} - 1)`. -/
noncomputable def transportG (x : ℝ) : ℝ := Real.exp (2 * x) * (Real.exp (2 * x) - 1)

lemma transportG_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ transportG x := by
  unfold transportG
  have h1 : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
  nlinarith [Real.exp_pos (2 * x)]

lemma transportG_ge_two_mul {x : ℝ} (hx : 0 ≤ x) : 2 * x ≤ transportG x := by
  unfold transportG
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
  nlinarith

lemma transportG_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : transportG x ≤ transportG y := by
  unfold transportG
  have he1 : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
  have he2 : Real.exp (2 * x) ≤ Real.exp (2 * y) := Real.exp_le_exp.mpr (by linarith)
  nlinarith

lemma transportG_strictMono {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : transportG x < transportG y := by
  unfold transportG
  have he1 : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
  have he2 : Real.exp (2 * x) < Real.exp (2 * y) := Real.exp_lt_exp.mpr (by linarith)
  nlinarith

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
