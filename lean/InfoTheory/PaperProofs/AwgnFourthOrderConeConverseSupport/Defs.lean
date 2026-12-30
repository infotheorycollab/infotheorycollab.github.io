import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Core Definitions for Partial Sphere Coverings and Shannon's Cone Bound

This file defines all mathematical objects appearing in
`paper/awgn-fourth-order-cone-converse/main.tex`:

- AWGN channel parameters `C_awgn`, `V_awgn`, `S_skew`, `B_underline`, `B_bar`, `U_const`,
  `c_star`, `lam`, `lam_star`, `B_scale`, `tau_scale`, `kappa`, `L_n`.
- Standard normal density `phi`, CDF `Phi`, tail `Q_tail`, and quantile `z_eps`.
- Spherical cap density `f_n`, normalization `k_n`, cap area `v_n`, inverse `v_n_inv`,
  and threshold function `r_n`.
- Exponential integrals `E1`, `Ein`, covering profile functional `Delta_func`, and `Delta_val`.
- Ray-integrated Gaussian density `psi_n`, chi-square density `chiSqPDF`, noncentral-`t`
  CDF/density `F_W`/`f_W`, cosine CDF/density `F_S`/`f_S`, cone statistic CDF `F_n`,
  cone bound `j_n`, and cosine quantile `q_n`.
- Unit sphere, standard Gaussian `stdGaussN`, uniform spherical measure `unifSphere`,
  uncovered fraction `uncoveredFrac`, covered area `coveredArea`, uncovered-fraction
  profiles `IsUncoveredProfile` (Definition 1), ML error `epsML`, equal-power optimal
  code sizes `M_eq` and `M_eq_max`, and Shannon's exact random-coding average error `bar_e`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### 1. Standard Normal Distribution and Quantile -/

/-- Standard normal probability density function `φ(x) = (2π)^{-1/2} e^{-x²/2}`. -/
def phi (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

/-- Standard normal cumulative distribution function `Φ(x) = ∫_{-∞}^x φ(t) dt`. -/
def Phi (x : ℝ) : ℝ :=
  ∫ t in Iic x, phi t

/-- Standard normal upper tail `Q(x) = 1 - Φ(x)`. -/
def Q_tail (x : ℝ) : ℝ :=
  1 - Phi x

/-- Standard normal quantile `z = Φ⁻¹(ε)` for `ε ∈ (0, 1)`. -/
def z_eps (ε : ℝ) : ℝ :=
  sInf {x : ℝ | ε ≤ Phi x}

/-! ### 2. AWGN Channel Parameters and Fourth-Order Constants -/

/-- AWGN channel capacity `C(P) = ½ ln(1 + P)`. -/
def C_awgn (P : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + P)

/-- AWGN channel dispersion `V(P) = P(P + 2) / (2(1 + P)²)`. -/
def V_awgn (P : ℝ) : ℝ :=
  P * (P + 2) / (2 * (1 + P) ^ 2)

/-- Channel skewness `S(P) = (6 + 6P + 4P² + P³) / (6(1 + P)²(2 + P))`. -/
def S_skew (P : ℝ) : ℝ :=
  (6 + 6 * P + 4 * P ^ 2 + P ^ 3) / (6 * (1 + P) ^ 2 * (2 + P))

/-- Lower constant `B̲(P)` in Yavas–Kostina–Effros (2024, Th. 5). -/
def B_underline (P : ℝ) : ℝ :=
  P * (5 * P + 9) / (6 * (1 + P) * (2 + P)) - 1 +
    (1 / 2 : ℝ) * Real.log (2 * Real.pi * P / (1 + P) ^ 2)

/-- Upper constant `B̄(P)` in Yavas–Kostina–Effros (2024, Th. 5). -/
def B_bar (P : ℝ) : ℝ :=
  P * (3 + P) / (3 * (1 + P) * (2 + P)) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * V_awgn P)

/-- Cone-bound constant term `U(P, ε) = S(P) z² + B̲(P) + 1`. -/
def U_const (P ε : ℝ) : ℝ :=
  S_skew P * (z_eps ε) ^ 2 + B_underline P + 1

/-- Critical cosine `c_⋆(P) = √(P / (1 + P))`. -/
def c_star (P : ℝ) : ℝ :=
  Real.sqrt (P / (1 + P))

/-- Cap exponent slope `λ(c) = c / (1 - c²)`. -/
def lam (c : ℝ) : ℝ :=
  c / (1 - c ^ 2)

/-- Critical slope `λ_⋆(P) = λ(c_⋆(P)) = √(P(1 + P))`. -/
def lam_star (P : ℝ) : ℝ :=
  lam (c_star P)

/-- Noncentral-`t` scale `B(P) = √(1 + P / 2)`. -/
def B_scale (P : ℝ) : ℝ :=
  Real.sqrt (1 + P / 2)

/-- Cosine fluctuation scale `τ(P) = B(P) (1 + P)^{-3/2}`. -/
def tau_scale (P : ℝ) : ℝ :=
  B_scale P * (1 + P) ^ (-(3 / 2 : ℝ))

/-- Local density limit `κ(P, ε) = φ(z) / √V(P)`. -/
def kappa (P ε : ℝ) : ℝ :=
  phi (z_eps ε) / Real.sqrt (V_awgn P)

/-- Third-order expansion `L_n(P, ε) = n C(P) + √(n V(P)) z + ½ ln n`. -/
def L_n (P ε : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * C_awgn P + Real.sqrt ((n : ℝ) * V_awgn P) * z_eps ε + (1 / 2 : ℝ) * Real.log (n : ℝ)

/-! ### 3. Spherical Cap Density and Normalized Cap Area -/

/-- Normalization constant `k_n = Γ(n/2) / (√π Γ((n-1)/2))`. -/
def k_n (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2))

/-- Density `f_n(s) = k_n (1 - s²)^{(n-3)/2} 1_{|s|<1}` of `⟨x, U⟩` for `U` uniform on `S^{n-1}`. -/
def f_n (n : ℕ) (s : ℝ) : ℝ :=
  if |s| < 1 then k_n n * (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) else 0

/-- Normalized area `v_n(s) = ∫_s^∞ f_n(u) du` of the cap `{θ : ⟨x, θ⟩ ≥ s}`. -/
def v_n (n : ℕ) (s : ℝ) : ℝ :=
  ∫ u in Ioi s, f_n n u

/-- Inverse `v_n⁻¹(y)` of the cap area function on `[0, 1]`. -/
def v_n_inv (n : ℕ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 1
  else if 1 ≤ y then -1
  else sInf {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ v_n n s ≤ y}

/-- Threshold function `r_n(x) = v_n⁻¹(e^{-x})` for `x > 0`. -/
def r_n (n : ℕ) (x : ℝ) : ℝ :=
  v_n_inv n (Real.exp (-x))

/-! ### 4. Exponential Integrals and the Covering-Profile Functional -/

/-- Exponential integral `E_1(x) = ∫_x^∞ (e^{-s} / s) ds`. -/
def E1 (x : ℝ) : ℝ :=
  ∫ s in Ioi x, Real.exp (-s) / s

/-- Complementary exponential integral `Ein(x) = ∫_0^x ((1 - e^{-s}) / s) ds`. -/
def Ein (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, (1 - Real.exp (-s)) / s

/-- Functional `Δ[η] = ∫_0^∞ ([η(t) - (1 - t)_+]_+ / t²) dt` (Definition 1). -/
def Delta_func (η : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), max (η t - max (1 - t) 0) 0 / t ^ 2

/-- The universal constant `Δ = Δ[e^{-2t}]`. -/
def Delta_val : ℝ :=
  Delta_func (fun t => Real.exp (-2 * t))

/-- The auxiliary function `w(t) = e^{-2t} - 1 + t` whose unique root in `(0, 1)` is `t₀`. -/
def w_delta (t : ℝ) : ℝ :=
  Real.exp (-2 * t) - 1 + t

/-! ### 5. Ray Density, Noncentral-`t` Statistic, and Cone Bound -/

/-- Ray-integrated Gaussian directional density `ψ_n(s)` relative to uniform `S^{n-1}`. -/
def psi_n (P : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
    (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
    ∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s + (n : ℝ) * P) / 2)

/-- Chi-square density with `k` degrees of freedom. -/
def chiSqPDF (k : ℕ) (h : ℝ) : ℝ :=
  if 0 < h then
    (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))⁻¹ *
      h ^ ((k : ℝ) / 2 - 1) * Real.exp (-h / 2)
  else 0

/-- Smooth bijection `ς(w) = w / √(1 + w²)` from `ℝ` onto `(-1, 1)`. -/
def varsigma (w : ℝ) : ℝ :=
  w / Real.sqrt (1 + w ^ 2)

/-- Inverse `ς⁻¹(s) = s / √(1 - s²)` from `(-1, 1)` onto `ℝ`. -/
def varsigma_inv (s : ℝ) : ℝ :=
  s / Real.sqrt (1 - s ^ 2)

/-- CDF `F_W(w) = E[Φ(w √H - √(nP))]` of `W = (√(nP) + Z₁) / √H`, `H ~ χ²_{n-1}`. -/
def F_W (P : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ∫ h in Ioi (0 : ℝ), Phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h

/-- Density `f_W(w) = E[√H φ(w √H - √(nP))]` of `W`. -/
def f_W (P : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ∫ h in Ioi (0 : ℝ),
    Real.sqrt h * phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h

/-- CDF `F_S(s) = Pr(S ≤ s) = F_W(ς⁻¹(s))` of the received cosine `S` on `(-1, 1)`. -/
def F_S (P : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  if s ≤ -1 then 0
  else if 1 ≤ s then 1
  else F_W P n (varsigma_inv s)

/-- Density `f_S(s) = f_W(ς⁻¹(s)) (1 - s²)^{-3/2}` of `S` on `(-1, 1)`. -/
def f_S (P : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  if |s| < 1 then f_W P n (varsigma_inv s) * (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) else 0

/-- CDF `F_n(x) = Pr(J ≤ x) = F_S(r_n(x))` of the cone statistic `J = -ln v_n(S)`. -/
def F_n (P : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else F_S P n (r_n n x)

/-- Shannon's cone bound `j_n = F_n⁻¹(ε)`. -/
def j_n (P ε : ℝ) (n : ℕ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ ε ≤ F_n P n x}

/-- Cosine `ε`-quantile `q_n = r_n(j_n)`. -/
def q_n (P ε : ℝ) (n : ℕ) : ℝ :=
  r_n n (j_n P ε n)

/-! ### 6. High-Dimensional Sphere, Partial Coverings, and Equal-Power Codes -/

/-- Euclidean inner product on `ℝⁿ`. -/
def innerProd {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm on `ℝⁿ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Unit sphere `S^{n-1} ⊂ ℝⁿ`. -/
def OnUnitSphere {n : ℕ} (x : Fin n → ℝ) : Prop :=
  sqNorm x = 1

/-- Standard Gaussian product measure `N(0, I_n)` on `ℝⁿ`. -/
def stdGaussN (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- Radial normalization `x ↦ x / ‖x‖` (0 at the origin). -/
def normalizeVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i / Real.sqrt (sqNorm x)

/-- Uniform probability measure on `S^{n-1}`, realized as the pushforward of `N(0, I_n)`
under `x ↦ x / ‖x‖`. -/
def unifSphere (n : ℕ) : Measure (Fin n → ℝ) :=
  (stdGaussN n).map normalizeVec

/-- Uncovered fraction `h(x₁, …, x_m; c) = Pr(max_i ⟨x_i, U⟩ < c)`. -/
def uncoveredFrac {n m : ℕ} (x : Fin m → Fin n → ℝ) (c : ℝ) : ℝ :=
  (unifSphere n).real {θ : Fin n → ℝ | ∀ i : Fin m, innerProd (x i) θ < c}

/-- Covered fraction `A = 1 - h = Pr(max_i ⟨x_i, U⟩ ≥ c)`. -/
def coveredArea {n m : ℕ} (x : Fin m → Fin n → ℝ) (c : ℝ) : ℝ :=
  (unifSphere n).real {θ : Fin n → ℝ | ∃ i : Fin m, c ≤ innerProd (x i) θ}

/-- **Definition 1** (`main.tex`): a continuous function `η : (0, ∞) → [0, 1]` is an
uncovered-fraction profile at angle `c ∈ (0, 1)` if for every `t > 0` and every sequence
of `m_n ≥ 1` unit vectors and thresholds `c_n ∈ (0, 1)` with `c_n → c` and `m_n v_n(c_n) → t`,
we have `liminf_{n→∞} h(x_{n,1}, …, x_{n,m_n}; c_n) ≥ η(t)`. -/
def IsUncoveredProfile (c : ℝ) (η : ℝ → ℝ) : Prop :=
  ContinuousOn η (Ioi 0) ∧
  (∀ t > 0, η t ∈ Icc (0 : ℝ) 1) ∧
  ∀ (t : ℝ), 0 < t →
    ∀ (m : ℕ → ℕ) (x : ∀ n, Fin (m n) → Fin n → ℝ) (cn : ℕ → ℝ),
      (∀ n ≥ 4, 1 ≤ m n) →
      (∀ n ≥ 4, ∀ i : Fin (m n), OnUnitSphere (x n i)) →
      (∀ n ≥ 4, cn n ∈ Ioo (0 : ℝ) 1) →
      Tendsto cn atTop (𝓝 c) →
      Tendsto (fun n => (m n : ℝ) * v_n n (cn n)) atTop (𝓝 t) →
      η t ≤ liminf (fun n => uncoveredFrac (x n) (cn n)) atTop

/-- Maximum-likelihood average error probability `ε_ML` of an equal-power code
with unit codeword directions `u : Fin M → Fin n → ℝ` (`M ≥ 1`), via polar integration
`1 - ε_ML = (1/M) E[ψ_n(max_m ⟨u_m, U⟩)]`. -/
def epsML (P : ℝ) (n M : ℕ) (hM : 0 < M) (u : Fin M → Fin n → ℝ) : ℝ :=
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  1 - (1 / (M : ℝ)) *
    ∫ θ, psi_n P n (Finset.sup' Finset.univ Finset.univ_nonempty (fun i => innerProd (u i) θ))
      ∂(unifSphere n)

/-- Existence of an equal-power code of blocklength `n` and size `M` with average error `≤ ε`. -/
def HasEqualPowerCodeAvg (P ε : ℝ) (n M : ℕ) : Prop :=
  ∃ (hM : 0 < M) (u : Fin M → Fin n → ℝ),
    (∀ i, OnUnitSphere (u i)) ∧ epsML P n M hM u ≤ ε

/-- Largest size `M*_eq(n, ε, P)` of an equal-power code with average error `≤ ε`. -/
def M_eq (P ε : ℝ) (n : ℕ) : ℕ :=
  sSup {M : ℕ | HasEqualPowerCodeAvg P ε n M}

/-- Existence of an equal-power code of blocklength `n` and size `M` with maximal error `≤ ε`:
there exist codeword directions `u_1, …, u_M ∈ S^{n-1}` and measurable decoding weights
`w_1, …, w_M : S^{n-1} → [0, 1]` summing to `1` such that every message `m` has error
`1 - ∫ w_m(θ) ψ_n(⟨u_m, θ⟩) dσ_n(θ) ≤ ε`. -/
def HasEqualPowerCodeMax (P ε : ℝ) (n M : ℕ) : Prop :=
  ∃ (hM : 0 < M) (u : Fin M → Fin n → ℝ) (w : Fin M → (Fin n → ℝ) → ℝ),
    (∀ i, OnUnitSphere (u i)) ∧
    (∀ i θ, 0 ≤ w i θ) ∧
    (∀ θ, ∑ i : Fin M, w i θ ≤ 1) ∧
    (∀ i, 1 - ∫ θ, w i θ * psi_n P n (innerProd (u i) θ) ∂(unifSphere n) ≤ ε) ∧
    (∀ i, Integrable (fun θ => w i θ * psi_n P n (innerProd (u i) θ)) (unifSphere n)) ∧
    Integrable (fun θ =>
      letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      psi_n P n (Finset.sup' Finset.univ Finset.univ_nonempty (fun i => innerProd (u i) θ)))
      (unifSphere n)

/-- Largest size `M^{*,max}_eq(n, ε, P)` of an equal-power code with maximal error `≤ ε`. -/
def M_eq_max (P ε : ℝ) (n : ℕ) : ℕ :=
  sSup {M : ℕ | HasEqualPowerCodeMax P ε n M}

/-- Shannon's exact ensemble-average ML error probability `ē_n` of `M` independent
uniform codewords on the power sphere (Shannon 1959, eq. (18)). -/
def bar_e (P : ℝ) (n M : ℕ) : ℝ :=
  ∫ s in Ioo (-1 : ℝ) 1, (1 - (1 - v_n n s) ^ (M - 1)) * f_S P n s

/-! ### 7. Basic Algebraic Identities -/

lemma V_awgn_pos {P : ℝ} (hP : 0 < P) : 0 < V_awgn P := by
  unfold V_awgn
  positivity

lemma c_star_pos {P : ℝ} (hP : 0 < P) : 0 < c_star P := by
  unfold c_star
  exact Real.sqrt_pos.mpr (div_pos hP (by linarith))

lemma c_star_lt_one {P : ℝ} (hP : 0 < P) : c_star P < 1 := by
  unfold c_star
  rw [Real.sqrt_lt' one_pos]
  rw [one_pow, div_lt_one (by linarith)]
  linarith

lemma c_star_sq {P : ℝ} (hP : 0 < P) : (c_star P) ^ 2 = P / (1 + P) := by
  unfold c_star
  exact Real.sq_sqrt (le_of_lt (div_pos hP (by linarith)))

lemma one_sub_c_star_sq {P : ℝ} (hP : 0 < P) : 1 - (c_star P) ^ 2 = 1 / (1 + P) := by
  rw [c_star_sq hP]
  have h1 : 1 + P ≠ 0 := by linarith
  field_simp
  ring

lemma lam_star_eq {P : ℝ} (hP : 0 < P) : lam_star P = Real.sqrt (P * (1 + P)) := by
  unfold lam_star lam
  rw [one_sub_c_star_sq hP, c_star]
  have h1 : 0 < 1 + P := by linarith
  have hs : Real.sqrt (1 + P) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  rw [div_div_eq_mul_div, div_one, Real.sqrt_div (le_of_lt hP), Real.sqrt_mul (le_of_lt hP)]
  rw [div_mul_eq_mul_div, div_eq_iff hs, mul_assoc, Real.mul_self_sqrt (le_of_lt h1)]

lemma lam_star_pos {P : ℝ} (hP : 0 < P) : 0 < lam_star P := by
  rw [lam_star_eq hP]
  exact Real.sqrt_pos.mpr (by positivity)

lemma B_scale_pos {P : ℝ} (hP : 0 < P) : 0 < B_scale P := by
  unfold B_scale
  exact Real.sqrt_pos.mpr (by linarith)

lemma tau_scale_pos {P : ℝ} (hP : 0 < P) : 0 < tau_scale P := by
  unfold tau_scale
  exact mul_pos (B_scale_pos hP) (Real.rpow_pos_of_pos (by linarith) _)

lemma tau_mul_lam_star {P : ℝ} (hP : 0 < P) :
    tau_scale P * lam_star P = Real.sqrt (V_awgn P) := by
  rw [tau_scale, B_scale, lam_star_eq hP, V_awgn]
  have h1 : 0 < 1 + P := by linarith
  have h2 : 0 < 1 + P / 2 := by linarith
  have h3 : 0 < P * (1 + P) := by positivity
  have h_rpow : (1 + P) ^ (-(3 / 2 : ℝ)) = 1 / ((1 + P) * Real.sqrt (1 + P)) := by
    rw [Real.rpow_neg (le_of_lt h1), one_div]
    congr 1
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add h1, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h_rpow]
  have hsq : Real.sqrt (P * (P + 2) / (2 * (1 + P) ^ 2)) =
      Real.sqrt (P * (P + 2) / 2) / (1 + P) := by
    have heq : P * (P + 2) / (2 * (1 + P) ^ 2) = (P * (P + 2) / 2) / (1 + P) ^ 2 := by
      rw [div_div]
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt h1)]
  rw [hsq, Real.sqrt_mul (le_of_lt hP)]
  have hs : Real.sqrt (1 + P) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have h1ne : 1 + P ≠ 0 := h1.ne'
  have hmul : Real.sqrt (1 + P / 2) * Real.sqrt P = Real.sqrt (P * (P + 2) / 2) := by
    rw [← Real.sqrt_mul (le_of_lt h2)]
    congr 1; ring
  have hcancel : Real.sqrt (1 + P / 2) * (1 / ((1 + P) * Real.sqrt (1 + P))) *
      (Real.sqrt P * Real.sqrt (1 + P)) =
      (Real.sqrt (1 + P / 2) * Real.sqrt P) / (1 + P) := by
    field_simp [hs, h1ne]
  rw [hcancel, hmul]

lemma phi_pos (x : ℝ) : 0 < phi x := by
  unfold phi
  positivity

lemma phi_continuous : Continuous phi := by
  unfold phi
  fun_prop

lemma k_n_pos {n : ℕ} (hn : 2 ≤ n) : 0 < k_n n := by
  unfold k_n
  have h1 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have h2 : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact div_pos (Real.Gamma_pos_of_pos h1)
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos h2))

lemma f_n_nonneg {n : ℕ} (hn : 2 ≤ n) (s : ℝ) : 0 ≤ f_n n s := by
  unfold f_n
  split_ifs with h
  · have h1 : 0 < 1 - s ^ 2 := by
      have := abs_lt.mp h
      nlinarith
    exact mul_nonneg (le_of_lt (k_n_pos hn)) (le_of_lt (Real.rpow_pos_of_pos h1 _))
  · exact le_rfl

lemma f_n_pos {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : |s| < 1) : 0 < f_n n s := by
  unfold f_n
  simp only [hs, ↓reduceIte]
  have h1 : 0 < 1 - s ^ 2 := by
    have := abs_lt.mp hs
    nlinarith
  exact mul_pos (k_n_pos hn) (Real.rpow_pos_of_pos h1 _)

lemma psi_n_pos {P : ℝ} {n : ℕ} (hn : 1 ≤ n) (s : ℝ) : 0 ≤ psi_n P n s := by
  unfold psi_n
  have h1 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 ≤ 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by positivity
  have h3 : 0 ≤ (2 * Real.pi) ^ (-((n : ℝ) / 2)) := by positivity
  have h4 : 0 ≤ ∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s + (n : ℝ) * P) / 2) :=
    setIntegral_nonneg measurableSet_Ioi (fun r hr => by
      have hr' : 0 ≤ r := le_of_lt hr
      positivity)
  positivity

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
