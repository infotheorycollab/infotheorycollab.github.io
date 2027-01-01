import Mathlib

/-!
# Definitions for the Sub-0.900-Bit Wiener Phase-Noise Capacity Bounds

Core scalar constants, analytic auxiliary functions, and channel functional signatures
matching `paper/wiener-phase-noise-sub-bit-gap/main.tex` (Sections II–V and Appendices A–B).
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

/-! ### Fundamental Constants -/

/-- Coherent AWGN capacity in nats: `B = ln(1 + P)`. -/
def B_awgn (P : ℝ) : ℝ := Real.log (1 + P)

/-- Constant `c₀ = ½ ln(2π / e) ≈ 0.418939`. -/
def c0 : ℝ := (1 / 2 : ℝ) * Real.log (2 * Real.pi / Real.exp 1)

/-- Constant `k = 2 / √π ≈ 1.128379`. -/
def k_erfcx : ℝ := 2 / Real.sqrt Real.pi

/-- Euler–Mascheroni constant `γ ≈ 0.57721566`. -/
def gammaEM : ℝ := Real.eulerMascheroniConstant

/-- Complementary error function `erfc(x) = (2/√π) ∫_x^∞ e^{-t²} dt`. -/
def erfc (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi x, Real.exp (-(t ^ 2))

/-- Scaled complementary error function `erfcx(x) = e^{x²} erfc(x)`. -/
def erfcx (x : ℝ) : ℝ := Real.exp (x ^ 2) * erfc x

/-- Binary entropy in nats: `H_b(p) = -p ln p - (1 - p) ln(1 - p)` on `(0, 1)`, `0` outside. -/
def H_bin (p : ℝ) : ℝ :=
  if p ≤ 0 ∨ 1 ≤ p then 0 else -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Entire exponential integral at `1`: `Ein(1) = ∫_0^1 (1 - e^{-u}) / u du`. -/
def Ein1 : ℝ := ∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-u)) / u

/-! ### Toric Riccati–De Bruijn Functions (Section III) -/

/-- Auxiliary Riccati shift `α(u) = √(1 + 2/u) - 1`. -/
def alphaRic (u : ℝ) : ℝ := Real.sqrt (1 + 2 / u) - 1

/-- Closed-form Riccati–De Bruijn penalty `Φ_Ric(r) = ½ ln(1 + r + √(r² + 2r))`. -/
def phiRic (r : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + r + Real.sqrt (r ^ 2 + 2 * r))

/-- Unique positive fixed point `F*(P, v) = P + √(P² + 2P/v)` of `x = 2P + x/(1 + vx)`. -/
def Fstar (P v : ℝ) : ℝ := P + Real.sqrt (P ^ 2 + 2 * P / v)

/-- Unaveraged-endpoint integrand `g(u, x₁, x₂) = (u + (2x₁ + α(u))⁻¹ + (2x₂ + α(u))⁻¹)⁻¹`. -/
def psiIntegrand (u x1 x2 : ℝ) : ℝ :=
  (u + (2 * x1 + alphaRic u)⁻¹ + (2 * x2 + alphaRic u)⁻¹)⁻¹

/-- Lapidoth high-SNR capacity asymptote in nats:
    `C_Lap(P, t) = ½ ln(P/2) + ln(2π) - h(W_t mod 2π)`. -/
def C_Lap (P hW : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (P / 2) + Real.log (2 * Real.pi) - hW

/-! ### Score-Projection and Converse Functions (Section IV) -/

/-- Numerator `(1 - z)²` of `w_t(z)`. -/
def wt_num (z : ℝ) : ℝ := (1 - z) ^ 2

/-- Denominator `2(1 - z)² + z(1 - z²) - z²/t` of `w_t(z)`. -/
def wt_den (t z : ℝ) : ℝ := 2 * (1 - z) ^ 2 + z * (1 - z ^ 2) - z ^ 2 / t

/-- Score-projection rational weight `w_t(z) = (1 - z)² / (2(1 - z)² + z(1 - z²) - z²/t)`. -/
def w_t (t z : ℝ) : ℝ := wt_num z / wt_den t z

/-- Converse parameter `a(u) = 0.382 + 1/(2u)`. -/
def a_param (u : ℝ) : ℝ := (382 / 1000 : ℝ) + 1 / (2 * u)

/-- Converse parameter `b(u) = max(a(u) - 1, (a(u) - 0.571) / 2.25)`. -/
def b_param (u : ℝ) : ℝ :=
  max (a_param u - 1) ((a_param u - 571 / 1000) / (9 / 4))

/-- Auxiliary parameter `d(u) = (1 + 1/u) / 2`. -/
def d_param (u : ℝ) : ℝ := (1 + 1 / u) / 2

/-- Upper integration endpoint `z₀(u) = u / (1 + u)`. -/
def z0_param (u : ℝ) : ℝ := u / (1 + u)

/-- Second branch of `U_sharp`:
    `U₂(P, u) = B + c₀ + ½ ln a(u) - ln(√(1+P) + k √(b(u)/2))`. -/
def U2_branch (P u : ℝ) : ℝ :=
  B_awgn P + c0 + (1 / 2 : ℝ) * Real.log (a_param u) -
    Real.log (Real.sqrt (1 + P) + k_erfcx * Real.sqrt (b_param u / 2))

/-- Third-branch constant `c₃(u)` on `u ∈ [1.7, 2.2]` and `c₀ - γ/2` for `t ≥ 2.2`. -/
def c3_param (t : ℝ) : ℝ :=
  let u := min t (11 / 5 : ℝ)
  if (11 / 5 : ℝ) ≤ t then
    c0 - gammaEM / 2
  else
    c0 - min (gammaEM / 2)
      (-(1 / 2 : ℝ) * Real.log (d_param u) +
        (1 / 2 : ℝ) * ∫ z in Set.Ioc (0 : ℝ) (z0_param u), w_t u z)

/-- Elementary three-branch scalar upper bound `U_sharp(P, t)` in nats (Eq. (27)).
    For `t < 1.7`, the third branch is `+∞` (inactive). -/
def U_sharp (P t : ℝ) : ℝ :=
  let u := min t (11 / 5 : ℝ)
  if t < (17 / 10 : ℝ) then
    min (B_awgn P) (U2_branch P u)
  else
    min (min (B_awgn P) (U2_branch P u)) (B_awgn P / 2 + c3_param t)

/-- Elementary scalar lower bound `L_sharp(P, t) = max(0, U_sharp(P, t) - 0.6238)`. -/
def L_sharp (P t : ℝ) : ℝ := max 0 (U_sharp P t - 6238 / 10000)

/-! ### Möbius-Perspective Functions (Section V) -/

/-- `A_t = t · a(t) = 0.5 + 0.382 t`. -/
def A_mobius (t : ℝ) : ℝ := (1 / 2 : ℝ) + (382 / 1000 : ℝ) * t

/-- `D_t = t · b(t) = max(0.5 - 0.618 t, (0.5 - 0.189 t) / 2.25)`. -/
def D_mobius (t : ℝ) : ℝ :=
  max ((1 / 2 : ℝ) - (618 / 1000 : ℝ) * t)
      (((1 / 2 : ℝ) - (189 / 1000 : ℝ) * t) / (9 / 4))

/-- Crossing point `t_mid = 1250 / 2403` of the two affine branches of `D_t`. -/
def t_mid : ℝ := 1250 / 2403

/-! ### Block-Genie Constant (Section VI) -/

/-- Block-genie additive overhead `D_m = ½ ln(8π(m+1)/e) + Ein(1)`. -/
def D_m (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (8 * Real.pi * ((m : ℝ) + 1) / Real.exp 1) + Ein1

/-! ### Abstract Channel Model Bundle -/

/-- The discrete-time Wiener phase-noise channel functionals appearing in `main.tex`:
    `C_n(P, t)`, `I_Gauss_n(P, t)`, `G_m(P, t)`, `K_t(s)`, `J(s)`, `J_μ(s)`,
    `ℓ_b(s)`, and `h(W_t mod 2π)`.
    Operational limits `C_cap`, `I_Gauss`, and `D_KL_gt` are defined directly below
    (with limit existence proved via Fekete's lemma); `E_1`, `Ψ`, `ℓ_b(0)`, and `E[J(PX)]`
    are defined concretely in `AnalyticCore.lean`, `PsiCore.lean`, and `RayleighAndPolar.lean`. -/
structure WienerChannelData where
  /-- Type of probability laws on the unit circle `S¹` (for Lemma 4). -/
  CircleLaw : Type
  /-- Uniform law on `S¹`. -/
  unifCircle : CircleLaw
  /-- `n`-letter capacity supremum `C_n(P, t)` in nats. -/
  C_n : ℕ → ℝ → ℝ → ℝ
  /-- `n`-letter i.i.d. `CN(0, P)` mutual information in nats. -/
  I_Gauss_n : ℕ → ℝ → ℝ → ℝ
  /-- `m`-symbol genie capacity `G_m(P, t)` in nats. -/
  G_m : ℕ → ℝ → ℝ → ℝ
  /-- Wrapped-Gaussian phase mutual information `K_t(s) = I(e^{jW_t}; √s e^{jW_t} + Z)`. -/
  K_t : ℝ → ℝ → ℝ
  /-- Uniform-phase mutual information `J(s) = I(A; √s A + Z)`. -/
  J : ℝ → ℝ
  /-- Arbitrary-prior phase mutual information `J_μ(s)`. -/
  J_mu : CircleLaw → ℝ → ℝ
  /-- Shifted log-magnitude expectation `ℓ_b(s) = E[ln(|√s + Z|² + b)]`. -/
  ell_b : ℝ → ℝ → ℝ
  /-- Differential entropy `h(W_t mod 2π)` of the wrapped Gaussian. -/
  h_W : ℝ → ℝ

/-- Capacity `C(P, t)` in bits per channel use, defined as the Fekete supremum of `C_n / (n ln 2)`. -/
def WienerChannelData.C_cap (W : WienerChannelData) (P t : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ k : ℕ, 0 < k ∧ r = W.C_n k P t / (k : ℝ) } / Real.log 2

/-- Infinite-memory i.i.d. Gaussian rate `I_Gauss(P, t)` in nats, defined as the Fekete supremum. -/
def WienerChannelData.I_Gauss (W : WienerChannelData) (P t : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ k : ℕ, 0 < k ∧ r = W.I_Gauss_n k P t / (k : ℝ) }

/-- Relative entropy `D_KL(g_t ‖ Unif(𝕋)) = ln(2π) - h(W_t mod 2π)`. -/
def WienerChannelData.D_KL_gt (W : WienerChannelData) (t : ℝ) : ℝ :=
  Real.log (2 * Real.pi) - W.h_W t

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
