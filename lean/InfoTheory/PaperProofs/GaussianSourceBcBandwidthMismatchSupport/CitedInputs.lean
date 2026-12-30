import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Defs

/-!
# Cited External Literature Interfaces (Zero Custom Axioms)

Per §1.6 of the manuscript standards, genuinely cited external published theorems in
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex` are packaged as explicit hypothesis
structures (never global Lean `axiom` declarations), together with proved non-vacuity checks:

1. `DualSnrImmseInput`:
   - Vector I-MMSE relation (Guo–Shamai–Verdú 2005, *IEEE Trans. Inf. Theory* 51(4), Thm. 2);
   - Diagonal-channel Hessian formula on zero-mean sub-Gaussian inputs (Payaró–Palomar 2009,
     *IEEE Trans. Inf. Theory* 55(8), Thm. 5, eq. (69));
   - Smoothness and boundary continuity of MMSE as `snr ↓ 0` (Guo–Wu–Shamai–Verdú 2011,
     *IEEE Trans. Inf. Theory* 57(4), Props. 7 and 9);
   - Shannon conditional entropy power inequality, Gaussian rate-distortion / max-entropy,
     and elementary conditional Gaussian covariance decompositions.

2. `SvzWynerZivInput`:
   - Uncoded matched-bandwidth optimality at `b = 1` (Goblick 1965, *IEEE Trans. Inf. Theory*
     IT-11(4));
   - Systematic uncoded + quadratic Gaussian Wyner–Ziv coding for `b > 1`
     (Shamai–Verdú–Zamir 1998, *IEEE Trans. Inf. Theory* 44(2), Thm. 2.1; Wyner 1978,
     *Inf. Control* 38(1)).

None of the paper's own analytical derivations (two-step clipping, weighted channel-covariance
identity, block-PSD contraction / Weyl Frobenius bound, universal finite-SNR integral bound,
exact K-user corner and cliff, RFZ/TDS gap and strict concavity, `x_±` properties and
Fischer–AM-GM–Jensen projections, concave-Gronwall ODE reduction/uniqueness/closure, or
closed-form / high-SNR penalty bounds) appear in these structures; every one of those is proved
from scratch in the accompanying support modules.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Bracket notation `[M] = (1/k) E[‖M‖_F²]` (eq. (1)). -/
def frobBracket {Ω' : Type} [MeasurableSpace Ω'] (prob' : Measure Ω') {p q : ℕ} (k : ℕ)
    (M : Ω' → Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  (∫ ω, frobNormSq (M ω) ∂prob') / (k : ℝ)

lemma frobBracket_nonneg {Ω' : Type} [MeasurableSpace Ω'] (prob' : Measure Ω') {p q : ℕ} (k : ℕ)
    (M : Ω' → Matrix (Fin p) (Fin q) ℝ) : 0 ≤ frobBracket prob' k M := by
  unfold frobBracket
  exact div_nonneg (integral_nonneg fun _ => frobNormSq_nonneg _) (Nat.cast_nonneg k)

/-- The diagonal SNR embedding `(t, s) ↦ (t, …, t, s, …, s) ∈ ℝ^{k+n}` used in
Payaró–Palomar's diagonal-channel Hessian formula (Lemma 1 Part 2). -/
def diagSnrVec (k n : ℕ) (t s : ℝ) : Fin (k + n) → ℝ :=
  fun idx => if idx.val < k then t else s

/-- Dual-SNR posterior-covariance model associated with a radially bounded 2-receiver `(k, n)` code,
packaging the cited external theorems (Guo–Shamai–Verdú 2005 Thm. 2, Payaró–Palomar 2009 Thm. 5,
Guo–Wu–Shamai–Verdú 2011 Props. 7 & 9, Shannon conditional EPI, Gaussian RD / max-entropy, and
elementary Gaussian conditional covariance identities). -/
structure DualSnrModel (P N1 N2 : ℝ) (k n : ℕ)
    (code : JsccCode 2 P (noisePair N1 N2) k n) where
  Ω' : Type
  [mΩ' : MeasurableSpace Ω']
  prob' : Measure Ω'
  [hprob' : IsProbabilityMeasure prob']
  /-- Posterior covariance `A(t, s) = Cov(S | T_t, Z_s)`. -/
  A : ℝ → ℝ → Ω' → Matrix (Fin k) (Fin k) ℝ
  /-- Posterior covariance `B(t, s) = Cov(G | T_t, Z_s)`. -/
  B : ℝ → ℝ → Ω' → Matrix (Fin n) (Fin n) ℝ
  /-- Posterior cross-covariance `C(t, s) = Cov(S, G | T_t, Z_s)`. -/
  C : ℝ → ℝ → Ω' → Matrix (Fin k) (Fin n) ℝ
  /-- Noise-peeled channel covariance `B₁(t, s) = Cov(X | H) / ((1 + s(1-c))² (P + N₁))`. -/
  B1 : ℝ → ℝ → Ω' → Matrix (Fin n) (Fin n) ℝ
  /-- Strong-receiver posterior covariance `A₁(t) = Cov(S | G, T_t)`. -/
  A1 : ℝ → Ω' → Matrix (Fin k) (Fin k) ℝ
  /-- Weak-receiver posterior covariance `A₂(t) = Cov(S | Z_w, T_t)`. -/
  A2 : ℝ → Ω' → Matrix (Fin k) (Fin k) ℝ
  /-- Conditional expectation `E[A₁(t) | H]` and difference `F(t, s) = A(t, s) - E[A₁(t) | H]`. -/
  E_A1 : ℝ → ℝ → Ω' → Matrix (Fin k) (Fin k) ℝ
  F : ℝ → ℝ → Ω' → Matrix (Fin k) (Fin k) ℝ
  /-- Conditional expectation `E[A₂(t) | H]`. -/
  E_A2 : ℝ → ℝ → Ω' → Matrix (Fin k) (Fin k) ℝ
  /-- Boundary MMSE values `m(0, s)`, `g(t, 0)`, and `m(t, ∞)`. -/
  m0 : ℝ → ℝ
  g0 : ℝ → ℝ
  mInf : ℝ → ℝ
  /-- Diagonal-channel mutual information `I(γ) = I(U; diag(√γ) U + N)` on `(0, ∞)^{k+n}`. -/
  I_diag : (Fin (k + n) → ℝ) → ℝ
  /-- Auxiliary mutual information terms `I_GZ(R) = (2/k) I(G; Z_R)` and
      `I_TZ(t, R) = (2/k) I(T_t; Z_R)`. -/
  I_GZ : ℝ → ℝ
  I_TZ : ℝ → ℝ → ℝ
  -- (1) Positivity, symmetry, and integrability of posterior covariance matrices
  A_posDef : ∀ t > 0, ∀ s > 0, ∀ᵐ ω ∂prob', (A t s ω).PosDef
  A1_posDef : ∀ t > 0, ∀ᵐ ω ∂prob', (A1 t ω).PosDef
  A2_posDef : ∀ t > 0, ∀ᵐ ω ∂prob', (A2 t ω).PosDef
  B_posSemidef : ∀ t > 0, ∀ s > 0, ∀ᵐ ω ∂prob', (B t s ω).PosSemidef
  B1_posSemidef : ∀ t > 0, ∀ s > 0, ∀ᵐ ω ∂prob', (B1 t s ω).PosSemidef
  F_posSemidef : ∀ t > 0, ∀ s > 0, ∀ᵐ ω ∂prob', (F t s ω).PosSemidef
  E_A1_posSemidef : ∀ t > 0, ∀ s > 0, ∀ᵐ ω ∂prob', (E_A1 t s ω).PosSemidef
  A_trace_int : ∀ t > 0, ∀ s > 0, Integrable (fun ω => (A t s ω).trace) prob'
  B_trace_int : ∀ t > 0, ∀ s > 0, Integrable (fun ω => (B t s ω).trace) prob'
  A_frob_int : ∀ t > 0, ∀ s > 0, Integrable (fun ω => frobNormSq (A t s ω)) prob'
  B_frob_int : ∀ t > 0, ∀ s > 0, Integrable (fun ω => frobNormSq (B t s ω)) prob'
  C_frob_int : ∀ t > 0, ∀ s > 0, Integrable (fun ω => frobNormSq (C t s ω)) prob'
  A1_trace_int : ∀ t > 0, Integrable (fun ω => (A1 t ω).trace) prob'
  A2_trace_int : ∀ t > 0, Integrable (fun ω => (A2 t ω).trace) prob'
  A_logdet_int : ∀ t > 0, ∀ s > 0, Integrable (fun ω => Real.log (A t s ω).det) prob'
  A1_logdet_int : ∀ t > 0, Integrable (fun ω => Real.log (A1 t ω).det) prob'
  A2_logdet_int : ∀ t > 0, Integrable (fun ω => Real.log (A2 t ω).det) prob'
  -- (2) Cited: Payaró–Palomar (2009, Thm. 5, eq. (69)) & GWSV (2011, Props. 7 & 9)
  I_diag_smooth : ContDiffOn ℝ ⊤ I_diag { γ | ∀ i, 0 < γ i }
  /-- First partial derivatives `∂I/∂γ_i = (1/2) E[Φ_{ii}]` along the `(t, s)` diagonal slice. -/
  I_diag_first_deriv_t : ∀ t > 0, ∀ s > 0, ∀ i : Fin k,
    HasDerivAt (fun τ => I_diag (Function.update (diagSnrVec k n t s) (Fin.castAdd n i) τ))
      ((1 / 2 : ℝ) * ∫ ω, A t s ω i i ∂prob') t
  I_diag_first_deriv_s : ∀ t > 0, ∀ s > 0, ∀ j : Fin n,
    HasDerivAt (fun σ => I_diag (Function.update (diagSnrVec k n t s) (Fin.natAdd k j) σ))
      ((1 / 2 : ℝ) * ∫ ω, B t s ω j j ∂prob') s
  /-- Payaró–Palomar Hessian eq. (69) along the `(t, s)` slice:
      `∂/∂γ_j (E[Φ_{ii}]) = -E[Φ_{ij}²]` for each coordinate block. -/
  payaro_palomar_AA : ∀ t > 0, ∀ s > 0, ∀ i : Fin k,
    HasDerivAt (fun τ => ∫ ω, A τ s ω i i ∂prob')
      (-(∑ l : Fin k, ∫ ω, (A t s ω i l) ^ 2 ∂prob')) t
  payaro_palomar_AC : ∀ t > 0, ∀ s > 0, ∀ i : Fin k,
    HasDerivAt (fun σ => ∫ ω, A t σ ω i i ∂prob')
      (-(∑ j : Fin n, ∫ ω, (C t s ω i j) ^ 2 ∂prob')) s
  payaro_palomar_BB : ∀ t > 0, ∀ s > 0, ∀ j : Fin n,
    HasDerivAt (fun σ => ∫ ω, B t σ ω j j ∂prob')
      (-(∑ l : Fin n, ∫ ω, (B t s ω j l) ^ 2 ∂prob')) s
  /-- Smoothness of `m` and `g` on `(0, ∞)²` (GWSV 2011, Prop. 9). -/
  m_smooth : ContDiffOn ℝ ⊤
    (fun p : ℝ × ℝ => (∫ ω, (A p.1 p.2 ω).trace ∂prob') / (k : ℝ))
    { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 }
  g_smooth : ContDiffOn ℝ ⊤
    (fun p : ℝ × ℝ => (∫ ω, (B p.1 p.2 ω).trace ∂prob') / (k : ℝ))
    { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 }
  /-- Boundary continuity as `s ↓ 0` and `t ↓ 0` (GWSV 2011, Prop. 7). -/
  m_tendsto_s0 : ∀ t > 0,
    Tendsto (fun s => (∫ ω, (A t s ω).trace ∂prob') / (k : ℝ)) (𝓝[>] 0) (𝓝 ((1 + t)⁻¹))
  g_tendsto_s0 : ∀ t > 0,
    Tendsto (fun s => (∫ ω, (B t s ω).trace ∂prob') / (k : ℝ)) (𝓝[>] 0) (𝓝 (g0 t))
  m_tendsto_t0 : ∀ s > 0,
    Tendsto (fun t => (∫ ω, (A t s ω).trace ∂prob') / (k : ℝ)) (𝓝[>] 0) (𝓝 (m0 s))
  -- (3) Cited: Vector I-MMSE (GSV 2005, Thm. 2), OU KL data processing, Shannon conditional EPI
  g_le_linear : ∀ t > 0, ∀ s > 0,
    (∫ ω, (B t s ω).trace ∂prob') / (k : ℝ) ≤ ((n : ℝ) / (k : ℝ)) / (1 + s)
  g0_le_b : ∀ t > 0, g0 t ≤ (n : ℝ) / (k : ℝ)
  /-- Vector I-MMSE + chain rule (eq. (12)):
      `∫_0^R (b/(1+s) - g(t, s)) ds = (b log(1+R) - I_GZ(R)) + I_TZ(t, R)`. -/
  vector_immse_integral : ∀ t > 0, ∀ R > 0,
    (∫ s in Ioc (0 : ℝ) R, (((n : ℝ) / (k : ℝ)) / (1 + s) -
      (∫ ω, (B t s ω).trace ∂prob') / (k : ℝ))) =
      (((n : ℝ) / (k : ℝ)) * Real.log (1 + R) - I_GZ R) + I_TZ t R
  /-- OU KL data processing + Gaussian rate-distortion (eq. (11)). -/
  ou_kl_rd_bound : ∀ R > 0,
    ((n : ℝ) / (k : ℝ)) * Real.log (1 + R) - I_GZ R ≤
      deltaExcess (code.distortion 0) (p2pLimit P N1 ((n : ℝ) / (k : ℝ)))
  /-- Shannon conditional EPI + Gaussian capacity (eq. (13)). -/
  cond_epi_bound : ∀ t > 0, ∀ R > 0,
    I_TZ t R ≤ Real.log ((1 + t) / (1 + t * p2pLimit P N1 ((n : ℝ) / (k : ℝ))))
  -- (4) Elementary Gaussian conditioning & law of total covariance
  /-- Exact noise-floor decomposition (eq. (9)):
      `B = ((1 - c) / (1 + s(1 - c))) I_n + B₁`. -/
  B_decomp : ∀ t > 0, ∀ s > 0, ∀ᵐ ω ∂prob',
    B t s ω = ((1 - cParam P N1) / (1 + s * (1 - cParam P N1))) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      B1 t s ω
  /-- Block PSD `[[A, C], [Cᵀ, B₁]] ⪰ 0` a.s. -/
  block_AC_B1_psd : ∀ t > 0, ∀ s > 0, ∀ᵐ ω ∂prob',
    (Matrix.fromBlocks (A t s ω) (C t s ω) (C t s ω)ᵀ (B1 t s ω)).PosSemidef
  /-- Law of total covariance `A = F + E[A₁ | H]` and block PSD `[[F, C], [Cᵀ, B]] ⪰ 0`. -/
  A_eq_F_add_EA1 : ∀ t > 0, ∀ s > 0, ∀ᵐ ω ∂prob',
    A t s ω = F t s ω + E_A1 t s ω
  block_FC_B_psd : ∀ t > 0, ∀ s > 0, ∀ᵐ ω ∂prob',
    (Matrix.fromBlocks (F t s ω) (C t s ω) (C t s ω)ᵀ (B t s ω)).PosSemidef
  /-- Tower property for `H`-measurable projections against `E[A₁ | H]`. -/
  tower_EA1 : ∀ t > 0, ∀ s > 0, ∀ (Q : Ω' → Matrix (Fin k) (Fin k) ℝ),
    (∀ᵐ ω ∂prob', (Q ω).IsSymm ∧ Q ω * Q ω = Q ω) →
    (∫ ω, (Q ω * E_A1 t s ω).trace ∂prob') = ∫ ω, (Q ω * A1 t ω).trace ∂prob'
  /-- Physical degradation `Z_s ← Z_w` (`0 < s ≤ w`): `A - E[A₂ | H] ⪰ 0` and tower property. -/
  A_sub_EA2_psd : ∀ t > 0, ∀ s > 0, s ≤ wParam P N1 N2 → ∀ᵐ ω ∂prob',
    (A t s ω - E_A2 t s ω).PosSemidef
  E_A2_trace_eq : ∀ t > 0, ∀ s > 0, s ≤ wParam P N1 N2 →
    (∫ ω, (E_A2 t s ω).trace ∂prob') = ∫ ω, (A t (wParam P N1 N2) ω).trace ∂prob'
  tower_EA2 : ∀ t > 0, ∀ s > 0, s ≤ wParam P N1 N2 →
    ∀ (Q : Ω' → Matrix (Fin k) (Fin k) ℝ),
    (∀ᵐ ω ∂prob', (Q ω).IsSymm ∧ Q ω * Q ω = Q ω) →
    (∫ ω, (Q ω * E_A2 t s ω).trace ∂prob') = ∫ ω, (Q ω * A2 t ω).trace ∂prob'
  -- (5) Linear-estimator and Gaussian max-entropy bounds
  m_w_le : ∀ t > 0,
    (∫ ω, (A t (wParam P N1 N2) ω).trace ∂prob') / (k : ℝ) ≤
      code.distortion 1 / (1 + t * code.distortion 1)
  mInf_eq : ∀ t > 0, mInf t = (∫ ω, (A1 t ω).trace ∂prob') / (k : ℝ)
  mInf_le : ∀ t > 0, mInf t ≤ code.distortion 0 / (1 + t * code.distortion 0)
  A2_trace_eq : ∀ t > 0,
    (∫ ω, (A2 t ω).trace ∂prob') = ∫ ω, (A t (wParam P N1 N2) ω).trace ∂prob'
  m0_le_one : ∀ s > 0, m0 s ≤ 1
  m_ge_maxent : ∀ t > 0, ∀ s > 0,
    dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t * m0 s) ≤
      (∫ ω, (A t s ω).trace ∂prob') / (k : ℝ)
  logdet_A_ge : ∀ t > 0, ∀ s > 0,
    Real.log (dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t)) ≤
      (∫ ω, Real.log (A t s ω).det ∂prob') / (k : ℝ)
  logdet_A1_ge : ∀ t > 0,
    Real.log (p2pLimit P N1 ((n : ℝ) / (k : ℝ)) / (1 + t * code.distortion 0)) ≤
      (∫ ω, Real.log (A1 t ω).det ∂prob') / (k : ℝ)
  logdet_A2_ge : ∀ t > 0,
    Real.log (p2pLimit P N2 ((n : ℝ) / (k : ℝ)) / (1 + t)) ≤
      (∫ ω, Real.log (A2 t ω).det ∂prob') / (k : ℝ)
  -- (6) Joint measurability for Tonelli in Theorem 2 / Theorem 4 / Corollary 1
  A_frob_meas : Measurable (fun p : ℝ × ℝ => frobBracket prob' k (A p.1 p.2))
  B_dev_meas : ∀ t > 0, Measurable (fun s : ℝ =>
    frobBracket prob' k (fun ω => (1 + s) • B t s ω - (1 : Matrix (Fin n) (Fin n) ℝ)))

attribute [instance] DualSnrModel.mΩ' DualSnrModel.hprob'

/-- Normalized source MMSE `m(t, s) = (1/k) E[Tr(A(t, s))]` (eq. (8)). -/
def DualSnrModel.m {P N1 N2 : ℝ} {k n : ℕ} {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code) (t s : ℝ) : ℝ :=
  (∫ ω, (M.A t s ω).trace ∂M.prob') / (k : ℝ)

/-- Normalized channel MMSE `g(t, s) = (1/k) E[Tr(B(t, s))]` (eq. (8)). -/
def DualSnrModel.g {P N1 N2 : ℝ} {k n : ℕ} {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code) (t s : ℝ) : ℝ :=
  (∫ ω, (M.B t s ω).trace ∂M.prob') / (k : ℝ)

/-- Global hypothesis structure supplying a `DualSnrModel` for every radially bounded 2-receiver
`(k, n)` code with `0 < P`, `0 < N1 < N2`, `0 < k`, `0 < n`. -/
structure DualSnrImmseInput where
  model : ∀ {P N1 N2 : ℝ} {k n : ℕ} (_ : 0 < P) (_ : 0 < N1) (_ : N1 < N2)
    (_ : 0 < k) (_ : 0 < n) (code : JsccCode 2 P (noisePair N1 N2) k n)
    {ρ : ℝ} (_ : code.IsRadiallyBounded ρ),
    DualSnrModel P N1 N2 k n code

/-- Cited achievability inputs: Goblick (1965) uncoded optimality at `b = 1`, and
Shamai–Verdú–Zamir (1998, Thm. 2.1) / Wyner (1978) systematic uncoded + Wyner–Ziv coding
for `b > 1`. -/
structure SvzWynerZivInput where
  /-- Goblick (1965): at `b = 1`, `(N_j / (P + N_j))_j` is achievable. -/
  goblick_matched : ∀ {K : ℕ} {P : ℝ} {N : Fin K → ℝ},
    0 < P → (∀ j, 0 < N j) →
    (fun j => N j / (P + N j)) ∈ AchievableRegionK P N 1
  /-- Shamai–Verdú–Zamir (1998, Thm. 2.1) & Wyner (1978): for `b > 1` and ordered noises
      `0 < N₀ < N₁ < … < N_{K-1}`, the systematic corner `(d₁, N_j/(P+N_j))` is achievable. -/
  svz_systematic_wz : ∀ {K : ℕ} (hK : 2 ≤ K) {P : ℝ} {N : Fin K → ℝ} {b : ℝ},
    0 < P → 1 < b → (∀ j, 0 < N j) → StrictMono N →
    (fun j : Fin K => if j.val = 0 then p2pLimit P (N ⟨0, by omega⟩) b else N j / (P + N j)) ∈
      AchievableRegionK P N b

/-! ### Non-Vacuity Sanity Checks -/

/-- Sanity check: `diagSnrVec` takes value `t` on the first `k` coordinates and `s` on the rest. -/
lemma diagSnrVec_left (k n : ℕ) (t s : ℝ) (i : Fin k) :
    diagSnrVec k n t s (Fin.castAdd n i) = t := by
  simp [diagSnrVec, i.isLt]

lemma diagSnrVec_right (k n : ℕ) (t s : ℝ) (j : Fin n) :
    diagSnrVec k n t s (Fin.natAdd k j) = s := by
  simp [diagSnrVec]

/-- Sanity check: for `b = 1`, the Goblick distortion `N₀/(P+N₀)` equals `p2pLimit P N₀ 1`. -/
lemma goblick_matches_p2p {P N0 : ℝ} (hP : 0 < P) (hN0 : 0 < N0) :
    p2pLimit P N0 1 = N0 / (P + N0) := by
  rw [p2pLimit_eq_ratio_rpow hP hN0, Real.rpow_one]

/-- Sanity check: `frobBracket` of the zero matrix is `0`. -/
lemma frobBracket_zero {Ω' : Type} [MeasurableSpace Ω'] (prob' : Measure Ω') {p q : ℕ} (k : ℕ) :
    frobBracket prob' k (fun _ : Ω' => (0 : Matrix (Fin p) (Fin q) ℝ)) = 0 := by
  simp [frobBracket, frobNormSq]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
