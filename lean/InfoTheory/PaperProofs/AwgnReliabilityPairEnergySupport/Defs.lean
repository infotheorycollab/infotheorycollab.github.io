import InfoTheory.Problems.AwgnReliabilityLowRate
import InfoTheory.PaperProofs.AwgnZeroRateConverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Core Definitions for Spherical Pair-Energy Theory of the Low-Rate AWGN Reliability Function

Defines all mathematical objects used in `paper/awgn-reliability-pair-energy/main.tex`
directly on top of the frozen AWGN operational definitions in
`InfoTheory.Problems.AwgnReliabilityLowRate`:

- Finite-block and asymptotic lower/upper reliability functions `Fn`, `Fminus`, `Fplus`
  (with bridge to the frozen `awgnReliability`).
- Spherical codes, Gaussian pair energy `pairEnergy`, `Smin`, `Gn`, `Gminus`, `Gplus`.
- Optimal unit-sphere minimum squared chordal distance `Dn`, `Dminus`, `Dplus`,
  spherical packing cardinality `A_sph`, and SCW distance `dSCW`.
- Standard normal upper tail `Q_tail`, CDF `Phi_cdf`, and quantile inverse `q_inv`.
- Capacity `C_awgn`, critical rate `Rcrit`, expurgated rate limit `Rx`,
  expurgated exponent `Eex`, Shannon sphere-packing exponent `Esp`, cutoff rate `R0_var`,
  and branch threshold `Pmin`.
- Cone-conditioned overlap penalties `sMax`, `muP`, `psiP`, `psiUniv`, `Fstar`, `Rcert`.
- Spherical Delsarte LP primal/dual hard bounds `D_hard`, `D_poly`, and soft pair-energy
  relaxation `S_LP`, `G_LP_n`, `G_LP_minus`, `G_LP_plus`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Problems.AwgnReliabilityLowRate InfoTheory.Known.GaussianChannel

/-! ### Elementary Euclidean Helpers -/

/-- Squared Euclidean norm `‖x‖² = ∑ᵢ xᵢ²` on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, (x i) ^ 2

/-- Euclidean inner product `⟨x, y⟩ = ∑ᵢ xᵢ yᵢ` on `Fin n → ℝ`. -/
def innerProd {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i * y i

/-- Squared Euclidean distance `‖x - y‖² = ∑ᵢ (xᵢ - yᵢ)²` on `Fin n → ℝ`. -/
def sqDist {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i : Fin n, (x i - y i) ^ 2

lemma sqNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma sqDist_nonneg {n : ℕ} (x y : Fin n → ℝ) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma sqDist_comm {n : ℕ} (x y : Fin n → ℝ) : sqDist x y = sqDist y x := by
  unfold sqDist
  refine Finset.sum_congr rfl (fun i _ => by ring)

lemma sqDist_self {n : ℕ} (x : Fin n → ℝ) : sqDist x x = 0 := by
  simp [sqDist]

lemma sqDist_eq_expand {n : ℕ} (x y : Fin n → ℝ) :
    sqDist x y = sqNorm x + sqNorm y - 2 * innerProd x y := by
  unfold sqDist sqNorm innerProd
  have h : ∀ i : Fin n, (x i - y i) ^ 2 = x i ^ 2 + y i ^ 2 - 2 * (x i * y i) := fun i => by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma innerProd_comm {n : ℕ} (x y : Fin n → ℝ) : innerProd x y = innerProd y x := by
  unfold innerProd
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma innerProd_self {n : ℕ} (x : Fin n → ℝ) : innerProd x x = sqNorm x := by
  unfold innerProd sqNorm
  exact Finset.sum_congr rfl (fun i _ => (sq (x i)).symm)

/-! ### Operational AWGN Reliability Functions -/

/-- Exact message count `M_n(R) = ⌈e^{nR}⌉` (nats). -/
def Mn (n : ℕ) (R : ℝ) : ℕ := Nat.ceil (Real.exp ((n : ℝ) * R))

/-- Finite-block AWGN reliability exponent `F_n(R, P) = -(1/n) ln P_e*(n, M_n(R), P)`. -/
def Fn (n : ℕ) (R P : ℝ) : ℝ :=
  -(1 / (n : ℝ)) * Real.log (awgnMinError n (Mn n R) P).toReal

/-- Lower AWGN reliability function `F⁻(R, P) = liminf_{n→∞} F_n(R, P)`. -/
def Fminus (R P : ℝ) : ℝ := liminf (fun n : ℕ => Fn n R P) atTop

/-- Upper AWGN reliability function `F⁺(R, P) = limsup_{n→∞} F_n(R, P)`. -/
def Fplus (R P : ℝ) : ℝ := limsup (fun n : ℕ => Fn n R P) atTop

/-- ML average error probability of an indexed constellation `x : Fin M → Fin n → ℝ`
    under unit-variance AWGN `Z ~ N(0, I_n)`: infimum over all measurable decoders. -/
def PeML {n M : ℕ} (x : Fin M → Fin n → ℝ) : ℝ :=
  (sInf { e : ℝ≥0∞ | ∃ (dec : (Fin n → ℝ) → Fin M) (hdec : Measurable dec),
    e = awgnAvgErrorProb ⟨x, dec, hdec⟩ 1 }).toReal

/-! ### Spherical Codes and Gaussian Pair Energy -/

/-- An indexed tuple `x : Fin M → Fin n → ℝ` lies on the sphere `S^{n-1}(√(nP))`. -/
def IsSphericalCode (n M : ℕ) (P : ℝ) (x : Fin M → Fin n → ℝ) : Prop :=
  ∀ m : Fin M, sqNorm (x m) = (n : ℝ) * P

/-- Unit-sphere membership `v ∈ S^{n-1}`. -/
def OnUnitSphere {n : ℕ} (v : Fin n → ℝ) : Prop := sqNorm v = 1

/-- Spherical Gaussian pair energy `S(C) = (1/M) ∑_{i≠j} exp(-‖x_i - x_j‖² / 8)`. -/
def pairEnergy {n M : ℕ} (x : Fin M → Fin n → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
    Real.exp (-(sqDist (x i) (x j)) / 8)

/-- Infimal spherical Gaussian pair energy `S_min(n, M, P)` over `S^{n-1}(√(nP))`. -/
def Smin (n M : ℕ) (P : ℝ) : ℝ :=
  sInf { s : ℝ | ∃ x : Fin M → Fin n → ℝ, IsSphericalCode n M P x ∧ s = pairEnergy x }

/-- Finite-block pair-energy exponent `G_n(R, P) = -(1/n) ln S_min(n, M_n(R), P)`. -/
def Gn (n : ℕ) (R P : ℝ) : ℝ :=
  -(1 / (n : ℝ)) * Real.log (Smin n (Mn n R) P)

/-- Lower pair-energy exponent `G⁻(R, P) = liminf_{n→∞} G_n(R, P)`. -/
def Gminus (R P : ℝ) : ℝ := liminf (fun n : ℕ => Gn n R P) atTop

/-- Upper pair-energy exponent `G⁺(R, P) = limsup_{n→∞} G_n(R, P)`. -/
def Gplus (R P : ℝ) : ℝ := limsup (fun n : ℕ => Gn n R P) atTop

/-! ### Unit-Sphere Packing Distance and Cardinality -/

/-- Minimum pairwise squared chordal distance of an indexed unit-sphere code (for `M ≥ 2`). -/
def minSqChordalDist {n M : ℕ} (v : Fin M → Fin n → ℝ) : ℝ :=
  sInf { d : ℝ | ∃ i j : Fin M, i ≠ j ∧ d = sqDist (v i) (v j) }

/-- Optimal unit-sphere minimum squared chordal distance `D_n(R)` at message count `M_n(R)`. -/
def Dn (n : ℕ) (R : ℝ) : ℝ :=
  sSup { d : ℝ | ∃ v : Fin (Mn n R) → Fin n → ℝ,
    (∀ m, OnUnitSphere (v m)) ∧ ∀ i j : Fin (Mn n R), i ≠ j → d ≤ sqDist (v i) (v j) }

/-- Lower asymptotic packing distance `D⁻(R) = liminf_{n→∞} D_n(R)`. -/
def Dminus (R : ℝ) : ℝ := liminf (fun n : ℕ => Dn n R) atTop

/-- Upper asymptotic packing distance `D⁺(R) = limsup_{n→∞} D_n(R)`. -/
def Dplus (R : ℝ) : ℝ := limsup (fun n : ℕ => Dn n R) atTop

/-- Maximum cardinality `A(n, θ)` of a spherical code on `S^{n-1}` with pairwise inner
    products at most `cos θ`. -/
def A_sph (n : ℕ) (θ : ℝ) : ℕ :=
  sSup { M : ℕ | ∃ v : Fin M → Fin n → ℝ,
    (∀ m, OnUnitSphere (v m)) ∧ ∀ i j : Fin M, i ≠ j → innerProd (v i) (v j) ≤ Real.cos θ }

/-- Shannon–Chabauty–Wyner chordal distance `d_SCW(R) = 2(1 - √(1 - e^{-2R}))`. -/
def dSCW (R : ℝ) : ℝ := 2 * (1 - Real.sqrt (1 - Real.exp (-2 * R)))

/-! ### Standard Normal Tail and Quantile -/

/-- Standard normal upper tail `Q(t) = P(Z ≥ t)` for `Z ~ N(0, 1)`. -/
def Q_tail (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ici t)

/-- Standard normal CDF `Φ(t) = 1 - Q(t)`. -/
def Phi_cdf (t : ℝ) : ℝ := 1 - Q_tail t

/-- Standard normal upper-tail inverse `q(u) = Q⁻¹(u)` defined as `sSup { t | u ≤ Q(t) }`. -/
def q_inv (u : ℝ) : ℝ := sSup { t : ℝ | u ≤ Q_tail t }

/-! ### Classical AWGN Exponents and Rate Thresholds -/

/-- AWGN capacity `C(P) = ½ ln(1 + P)` (nats). -/
def C_awgn (P : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + P)

/-- Critical rate `R_crit(P) = ½ ln(½ + P/4 + ½√(1 + P²/4))`. -/
def Rcrit (P : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 / 2 + P / 4 + (1 / 2 : ℝ) * Real.sqrt (1 + P ^ 2 / 4))

/-- Expurgated rate limit `R_x(P)` (alias of frozen `awgnExpurgatedRateLimit`). -/
abbrev Rx (P : ℝ) : ℝ := awgnExpurgatedRateLimit P

/-- Gallager's expurgated exponent `E_ex(R, P)` (alias of frozen `awgnExpurgatedExponent`). -/
abbrev Eex (R P : ℝ) : ℝ := awgnExpurgatedExponent R P

/-- Shannon's auxiliary function `G(θ) = ½(√P cos θ + √(P cos² θ + 4))`. -/
def G_theta (P θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt P * Real.cos θ + Real.sqrt (P * (Real.cos θ) ^ 2 + 4))

/-- Shannon's sphere-packing exponent `E_sp(R, P)` for `R ∈ (0, C(P))`. -/
def Esp (R P : ℝ) : ℝ :=
  let θ := Real.arcsin (Real.exp (-R))
  P / 2 - (1 / 2 : ℝ) * Real.sqrt P * G_theta P θ * Real.cos θ -
    Real.log (G_theta P θ * Real.sin θ)

/-- Variational definition of Gallager's cutoff rate
    `R_0(P) = inf_{t ∈ (-1, 1)} { (P/4)(1 - t) - ½ ln(1 - t²) }`. -/
def R0_var (P : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ t ∈ Set.Ioo (-1 : ℝ) 1,
    v = (P / 4) * (1 - t) - (1 / 2 : ℝ) * Real.log (1 - t ^ 2) }

/-- Minimum SNR `P_min(R) = 4√(e^{4R} - e^{2R})` solving `R_x(P_min(R)) = R`. -/
def Pmin (R : ℝ) : ℝ := 4 * Real.sqrt (Real.exp (4 * R) - Real.exp (2 * R))

/-! ### Cone-Conditioned Pair-Energy Penalties (Theorem 1 & Corollary 1) -/

/-- `s_max(F, R, P)` from eq. (eq:smax-muP). -/
def sMax (F R P : ℝ) : ℝ :=
  if 4 * (F + R) ≤ P then
    (4 * (F + R) / P) * (2 - 4 * (F + R) / P)
  else
    1

/-- Curvature-aware overlap parameter `μ_P(F, R) = F s_max / (2 s_max - 4F/P)`. -/
def muP (F R P : ℝ) : ℝ :=
  F * sMax F R P / (2 * sMax F R P - 4 * F / P)

/-- Universal overlap parameter `μ_univ(F, R) = 2 F (F + R) / (3 F + 4 R)`. -/
def muUniv (F R : ℝ) : ℝ :=
  2 * F * (F + R) / (3 * F + 4 * R)

/-- Curvature-aware cone penalty `ψ_P(F, R) ∈ EReal` (`+∞` when `μ_P ≥ 1`). -/
def psiP (F R P : ℝ) : EReal :=
  if muP F R P < 1 then
    ((-(1 / 2 : ℝ) * Real.log (1 - muP F R P)) : ℝ)
  else
    ⊤

/-- Universal cone penalty `ψ(F, R) ∈ EReal` (`+∞` when `2F(F+R)/(3F+4R) ≥ 1`). -/
def psiUniv (F R : ℝ) : EReal :=
  if muUniv F R < 1 then
    ((-(1 / 2 : ℝ) * Real.log (1 - muUniv F R)) : ℝ)
  else
    ⊤

/-- Real-valued gap `(R - ψ_P(F, R))_+` (equals `0` when `ψ_P = ⊤` or `ψ_P ≥ R`). -/
def coneGapP (F R P : ℝ) : ℝ :=
  if muP F R P < 1 then
    max (R + (1 / 2 : ℝ) * Real.log (1 - muP F R P)) 0
  else
    0

/-- Real-valued universal gap `(R - ψ(F, R))_+`. -/
def coneGapUniv (F R : ℝ) : ℝ :=
  if muUniv F R < 1 then
    max (R + (1 / 2 : ℝ) * Real.log (1 - muUniv F R)) 0
  else
    0

/-- Exact universal threshold `F_*(R)` solving `ψ(F, R) = R`. -/
def Fstar (R : ℝ) : ℝ :=
  let η := 1 - Real.exp (-2 * R)
  (3 * η - 2 * R + Real.sqrt ((3 * η - 2 * R) ^ 2 + 32 * R * η)) / 4

/-- Certified expurgated-branch rate threshold
    `R_cert(P) = sup { R ∈ (0, R_x(P)] | ψ_P(E_ex(R, P), R) ≥ R }`. -/
def Rcert (P : ℝ) : ℝ :=
  sSup { R : ℝ | 0 < R ∧ R ≤ Rx P ∧ (R : EReal) ≤ psiP (Eex R P) R P }

/-! ### Spherical Cap Measure Density and Beta Integral -/

/-- Exact normalized spherical cap measure `σ_n(arccos t)` on `S^{n-1}` for `t ∈ [-1, 1]`,
    expressed via the Beta integral `B(1/2, (n-1)/2)⁻¹ ∫_t^1 (1 - u²)^{(n-3)/2} du`. -/
def sphereCapBeta (n : ℕ) (t : ℝ) : ℝ :=
  (∫ u in Set.Icc t 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) /
  (∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2))

/-- Spherical pair-energy expectation `E[e^{-β(1-T)}]` where `T = ⟨U, V⟩` for independent
    uniform `U, V ∈ S^{n-1}` has density proportional to `(1 - t²)^{(n-3)/2}` on `[-1, 1]`. -/
def sphereExpTilt (n : ℕ) (β : ℝ) : ℝ :=
  (∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-β * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) /
  (∫ t in Set.Icc (-1 : ℝ) 1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))

/-! ### Spherical Delsarte Linear Programming Objects (Lemma 4 & Theorem 5) -/

/-- Kabatiansky–Levenshtein (1978) first spherical LP exponent `U(s)` for `s ∈ (0, 1)`. -/
def U_KL (s : ℝ) : ℝ :=
  let σ := Real.sqrt (1 - s ^ 2)
  let v := (1 - σ) / (2 * σ)
  (1 + v) * Real.log (1 + v) - v * Real.log v

/-- Shannon–Chabauty–Wyner spherical packing exponent `J(s) = -½ ln(1 - s²)` for `s ∈ (0, 1)`. -/
def J_SCW (s : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log (1 - s ^ 2)

/-- Small-rate scaling parameter `u_R = √(R / ln(1/R))` for `R ∈ (0, 1/e)`. -/
def uScale (R : ℝ) : ℝ := Real.sqrt (R / Real.log (1 / R))

/-- A finite nonnegative Borel measure on `[-1, 1]` is represented as a `Measure ℝ`
    supported on `[-1, 1]` (or `[-1, s]`) with finite total mass. -/
def IsHardFeasible (p : ℕ → ℝ → ℝ) (s : ℝ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧
  ν (Set.Icc (-1 : ℝ) s)ᶜ = 0 ∧
  ∀ j : ℕ, 1 ≤ j → 0 ≤ 1 + ∫ t in Set.Icc (-1 : ℝ) s, p j t ∂ν

/-- A soft-feasible pair spectrum of total mass `M - 1` on `[-1, 1]`. -/
def IsSoftFeasible (p : ℕ → ℝ → ℝ) (M : ℕ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧
  ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
  ν.real (Set.Icc (-1 : ℝ) 1) = (M : ℝ) - 1 ∧
  ∀ j : ℕ, 1 ≤ j → 0 ≤ 1 + ∫ t in Set.Icc (-1 : ℝ) 1, p j t ∂ν

/-- Primal (measure-side) hard spherical Delsarte bound `D(n, s)`. -/
def D_hard (p : ℕ → ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ ν : Measure ℝ, IsHardFeasible p s ν ∧ v = 1 + ν.real (Set.Icc (-1 : ℝ) s) }

/-- Dual (polynomial-side) hard spherical Delsarte bound `D_poly(n, s)`. -/
def D_poly (p : ℕ → ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ (k : ℕ) (b : Fin k → ℝ), 1 ≤ k ∧ (∀ j, 0 ≤ b j) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) s, 1 + ∑ j : Fin k, b j * p (j.1 + 1) t ≤ 0) ∧
    v = 1 + ∑ j : Fin k, b j }

/-- Relaxed soft Gaussian pair-energy minimum `S_LP(n, M, P)`. -/
def S_LP (p : ℕ → ℝ → ℝ) (n M : ℕ) (P : ℝ) : ℝ :=
  sInf { e : ℝ | ∃ ν : Measure ℝ, IsSoftFeasible p M ν ∧
    e = ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν }

/-- Finite-block Delsarte LP exponent `G_{LP, n}(R, P)`. -/
def G_LP_n (p : ℕ → ℕ → ℝ → ℝ) (n : ℕ) (R P : ℝ) : ℝ :=
  -(1 / (n : ℝ)) * Real.log (S_LP (p n) n (Mn n R) P)

/-- Lower asymptotic Delsarte LP exponent `G_LP⁻(R, P)`. -/
def G_LP_minus (p : ℕ → ℕ → ℝ → ℝ) (R P : ℝ) : ℝ :=
  liminf (fun n : ℕ => G_LP_n p n R P) atTop

/-- Upper asymptotic Delsarte LP exponent `G_LP⁺(R, P)`. -/
def G_LP_plus (p : ℕ → ℕ → ℝ → ℝ) (R P : ℝ) : ℝ :=
  limsup (fun n : ℕ => G_LP_n p n R P) atTop

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
