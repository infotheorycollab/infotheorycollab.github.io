import Mathlib
import InfoTheory.Core.GaussianOperational

/-!
# Core Definitions for Dual-SNR I-MMSE Converses for Gaussian Source Broadcast with Bandwidth Mismatch

Defines all model parameters, distortion regions, auxiliary functions (`μ`, `d`, `T_max`, `Φ_0`,
RFZ/TDS dual objective `h(τ; D₁)`, variance-entropy extremizers `x_±(M, d)`, compression drift
`Ψ_0(s, M)`), and `(k, n)` JSCC codes matching Section II of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-! ### 1. Vector and Matrix Norms -/

/-- Squared Euclidean norm `‖v‖² = ∑_i v_i²` on `ℝ^d`. -/
def vecNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (v i) ^ 2

/-- Euclidean norm `‖v‖ = √(∑_i v_i²)` on `ℝ^d`. -/
def vecNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (vecNormSq v)

/-- Squared Frobenius norm `‖M‖_F² = ∑_{i,j} M_{ij}²`. -/
def frobNormSq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin q, (M i j) ^ 2

/-- Frobenius norm `‖M‖_F = √(‖M‖_F²)`. -/
def frobNorm {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  Real.sqrt (frobNormSq M)

lemma vecNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_sq {d : ℕ} (v : Fin d → ℝ) : (vecNorm v) ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

lemma frobNormSq_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : 0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : (frobNorm M) ^ 2 = frobNormSq M :=
  Real.sq_sqrt (frobNormSq_nonneg M)

lemma vecNormSq_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    vecNormSq (u - v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  unfold vecNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : (u i - v i) ^ 2 ≤ 2 * (u i) ^ 2 + 2 * (v i) ^ 2 := by
    nlinarith [sq_nonneg (u i + v i)]
  simpa [Pi.sub_apply] using h

lemma vecNormSq_smul {d : ℕ} (a : ℝ) (v : Fin d → ℝ) :
    vecNormSq (a • v) = a ^ 2 * vecNormSq v := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.smul_apply, smul_eq_mul, mul_pow]

lemma vecNormSq_zero {d : ℕ} : vecNormSq (0 : Fin d → ℝ) = 0 := by
  simp [vecNormSq]

lemma frobNormSq_eq_trace_transpose_mul {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    frobNormSq M = (Mᵀ * M).trace := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobNormSq_eq_trace_mul_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    frobNormSq M = (M * Mᵀ).trace := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobNormSq_symm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) :
    frobNormSq M = (M * M).trace := by
  rw [frobNormSq_eq_trace_mul_transpose, hM.eq]

/-! ### 2. Normalized Broadcast Parameters (eqs. (2), (4)–(6)) -/

/-- Point-to-point optimal distortion `d_j = (1 + P / N_j)^{-b}` (eq. (2)). -/
def p2pLimit (P N b : ℝ) : ℝ :=
  (1 + P / N) ^ (-b)

/-- Normalized power fraction `c = P / (P + N₁) ∈ (0, 1)` (eq. (4)). -/
def cParam (P N1 : ℝ) : ℝ :=
  P / (P + N1)

/-- Weak-receiver SNR coordinate `w = (P + N₁) / (N₂ - N₁) > 0` (eq. (4)). -/
def wParam (P N1 N2 : ℝ) : ℝ :=
  (P + N1) / (N2 - N1)

/-- Integrating factor `μ(s) = (1 + s) / (1 + s (1 - c))` (eq. (5)). -/
def muFn (c s : ℝ) : ℝ :=
  (1 + s) / (1 + s * (1 - c))

/-- Degraded-channel distortion curve `d(s) = μ(s)^{-b}` (eq. (5)). -/
def dFn (b c s : ℝ) : ℝ :=
  (muFn c s) ^ (-b)

/-- Strong-user distortion excess `δ = log(D₁ / d₁)` in nats (eq. (6)). -/
def deltaExcess (D1 d1 : ℝ) : ℝ :=
  Real.log (D1 / d1)

/-- Cutoff `T_max = (1 - μ(w) D₂) / (D₂ (μ(w) - 1))` in Theorem 2. -/
def Tmax (μw D2 : ℝ) : ℝ :=
  (1 - μw * D2) / (D2 * (μw - 1))

/-- Exact closed-form integral `Φ₀(w) = ∫₀^w (1+s)/(1+s(1-c))² ds` (eq. (19)). -/
def Phi0 (c w : ℝ) : ℝ :=
  (1 / (1 - c) ^ 2) * Real.log (1 + w * (1 - c)) -
    (c / (1 - c)) * (w / (1 + w * (1 - c)))

lemma p2pLimit_eq_ratio_rpow {P N b : ℝ} (hP : 0 < P) (hN : 0 < N) :
    p2pLimit P N b = (N / (P + N)) ^ b := by
  unfold p2pLimit
  have h1 : 1 + P / N = (P + N) / N := by field_simp; ring
  rw [h1, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

lemma p2pLimit_pos {P N b : ℝ} (hP : 0 < P) (hN : 0 < N) : 0 < p2pLimit P N b := by
  unfold p2pLimit
  exact Real.rpow_pos_of_pos (by positivity) _

lemma p2pLimit_lt_one {P N b : ℝ} (hP : 0 < P) (hN : 0 < N) (hb : 0 < b) :
    p2pLimit P N b < 1 := by
  rw [p2pLimit_eq_ratio_rpow hP hN]
  have hlt : N / (P + N) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact Real.rpow_lt_one (by positivity) hlt hb

lemma cParam_pos {P N1 : ℝ} (hP : 0 < P) (hN1 : 0 < N1) : 0 < cParam P N1 := by
  unfold cParam; positivity

lemma cParam_lt_one {P N1 : ℝ} (hP : 0 < P) (hN1 : 0 < N1) : cParam P N1 < 1 := by
  unfold cParam; rw [div_lt_one (by linarith)]; linarith

lemma one_sub_cParam {P N1 : ℝ} (hP : 0 < P) (hN1 : 0 < N1) :
    1 - cParam P N1 = N1 / (P + N1) := by
  unfold cParam; field_simp; ring

lemma wParam_pos {P N1 N2 : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) :
    0 < wParam P N1 N2 := by
  unfold wParam; exact div_pos (by linarith) (by linarith)

lemma muFn_zero (c : ℝ) : muFn c 0 = 1 := by
  simp [muFn]

lemma muFn_wParam {P N1 N2 : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) :
    muFn (cParam P N1) (wParam P N1 N2) = 1 + P / N2 := by
  unfold muFn cParam wParam
  have h1 : P + N1 ≠ 0 := by linarith
  have h2 : N2 - N1 ≠ 0 := by linarith
  have h3 : N2 ≠ 0 := by linarith
  have h4 : 1 + (P + N1) / (N2 - N1) * (1 - P / (P + N1)) = N2 / (N2 - N1) := by
    field_simp; ring
  rw [h4]
  field_simp
  ring

lemma muFn_wParam_inv {P N1 N2 : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) :
    (muFn (cParam P N1) (wParam P N1 N2))⁻¹ = N2 / (P + N2) := by
  rw [muFn_wParam hP hN1 hN12]
  have hN2 : N2 ≠ 0 := by linarith
  have h1 : 1 + P / N2 = (P + N2) / N2 := by field_simp; ring
  rw [h1, inv_div]

lemma muFn_pos {c s : ℝ} (hc1 : c < 1) (hs : 0 ≤ s) : 0 < muFn c s := by
  unfold muFn
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 1 + s * (1 - c) := by nlinarith
  exact div_pos h1 h2

lemma muFn_ge_one {c s : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hs : 0 ≤ s) : 1 ≤ muFn c s := by
  unfold muFn
  have h2 : 0 < 1 + s * (1 - c) := by nlinarith
  rw [one_le_div h2]
  nlinarith

lemma muFn_gt_one {c s : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hs : 0 < s) : 1 < muFn c s := by
  unfold muFn
  have h2 : 0 < 1 + s * (1 - c) := by nlinarith
  rw [one_lt_div h2]
  nlinarith

lemma dFn_zero (b c : ℝ) : dFn b c 0 = 1 := by
  simp [dFn, muFn]

lemma dFn_wParam {P N1 N2 b : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) :
    dFn b (cParam P N1) (wParam P N1 N2) = p2pLimit P N2 b := by
  unfold dFn p2pLimit
  rw [muFn_wParam hP hN1 hN12]

lemma dFn_eq_ratio_rpow {b c s : ℝ} (hc1 : c < 1) (hs : 0 ≤ s) :
    dFn b c s = ((1 + s * (1 - c)) / (1 + s)) ^ b := by
  unfold dFn muFn
  have hpos : 0 < (1 + s) / (1 + s * (1 - c)) := div_pos (by linarith) (by nlinarith)
  rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div]

lemma dFn_pos {b c s : ℝ} (hc1 : c < 1) (hs : 0 ≤ s) : 0 < dFn b c s := by
  unfold dFn
  exact Real.rpow_pos_of_pos (muFn_pos hc1 hs) _

lemma dFn_le_one {b c s : ℝ} (hb : 0 < b) (hc0 : 0 < c) (hc1 : c < 1) (hs : 0 ≤ s) :
    dFn b c s ≤ 1 := by
  rw [dFn_eq_ratio_rpow hc1 hs]
  have h1 : 0 < (1 + s * (1 - c)) / (1 + s) := div_pos (by nlinarith) (by linarith)
  have h2 : (1 + s * (1 - c)) / (1 + s) ≤ 1 := by
    rw [div_le_one (by linarith)]; nlinarith
  exact Real.rpow_le_one h1.le h2 hb.le

lemma dFn_gt_d1 {P N1 b s : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hb : 0 < b) (hs : 0 ≤ s) :
    p2pLimit P N1 b < dFn b (cParam P N1) s := by
  have hc1 := cParam_lt_one hP hN1
  rw [p2pLimit_eq_ratio_rpow hP hN1, dFn_eq_ratio_rpow hc1 hs, one_sub_cParam hP hN1]
  have hbase : N1 / (P + N1) < (1 + s * (N1 / (P + N1))) / (1 + s) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hPN : P + N1 ≠ 0 := by linarith
    have : N1 * (1 + s) < (1 + s * (N1 / (P + N1))) * (P + N1) := by
      have hmul : (1 + s * (N1 / (P + N1))) * (P + N1) = P + N1 + s * N1 := by
        field_simp
      rw [hmul]; linarith
    exact this
  exact Real.rpow_lt_rpow (by positivity) hbase hb

lemma Tmax_pos {μw D2 : ℝ} (hμ : 1 < μw) (hD2 : 0 < D2) (hμD2 : μw * D2 < 1) :
    0 < Tmax μw D2 := by
  unfold Tmax
  exact div_pos (by linarith) (mul_pos hD2 (by linarith))

/-! ### 3. RFZ/TDS Outer Bound Functions (eq. (22)) -/

/-- Coefficient `a(D₁) = (N₁ / (P + N₂)) D₁^{-1/b}` in eq. (22). -/
def rfzA (P N1 N2 b D1 : ℝ) : ℝ :=
  (N1 / (P + N2)) * D1 ^ (-1 / b)

/-- Coefficient `c₂ = (N₂ - N₁) / (P + N₂)` in eq. (22). -/
def rfzC2 (P N1 N2 : ℝ) : ℝ :=
  (N2 - N1) / (P + N2)

/-- RFZ/TDS dual objective `h(τ; D₁) = [a(D₁)(D₁ + τ)^{1/b} + c₂(1 + τ)^{1/b}]^b - τ` (eq. (22)). -/
def rfzH (P N1 N2 b D1 τ : ℝ) : ℝ :=
  (rfzA P N1 N2 b D1 * (D1 + τ) ^ (1 / b) + rfzC2 P N1 N2 * (1 + τ) ^ (1 / b)) ^ b - τ

/-- RFZ/TDS lower bound `D₂^{RFZ}(D₁) = sup_{τ ≥ 0} h(τ; D₁)` (eq. (22)). -/
def D2_RFZ (P N1 N2 b D1 : ℝ) : ℝ :=
  sSup (rfzH P N1 N2 b D1 '' Ici (0 : ℝ))

/-! ### 4. Variance-Entropy Extremizers `x_±(M, d)` and Compression Drift `Ψ₀` (eqs. (27), (31)) -/

/-- Feasible set for `x_±(M, d)`: `{x > 0 | ∃ y > 0, b x + (1-b) y ≤ M ∧ x^b y^{1-b} ≥ d}` (eq. (27)). -/
def xFeasible (b M d : ℝ) : Set ℝ :=
  { x : ℝ | 0 < x ∧ ∃ y : ℝ, 0 < y ∧ b * x + (1 - b) * y ≤ M ∧ d ≤ x ^ b * y ^ (1 - b) }

/-- Upper variance-entropy extremizer `x_+(M, d)`. -/
def xPlus (b M d : ℝ) : ℝ :=
  sSup (xFeasible b M d)

/-- Lower variance-entropy extremizer `x_-(M, d)`. -/
def xMinus (b M d : ℝ) : ℝ :=
  sInf (xFeasible b M d)

/-- Compression drift function `Ψ₀(s, M)` (eq. (31)). -/
def Psi0 (b c d1 D1 s M : ℝ) : ℝ :=
  min (b * (xPlus b M (dFn b c s) - xMinus b D1 d1))
      ((c / (1 + s * (1 - c))) * (b * xPlus b M (dFn b c s)))

/-! ### 5. JSCC Codes and Achievable Distortion Region (Definition 1) -/

/-- A (possibly randomized) `(k, n)` JSCC code for a `K`-receiver scalar Gaussian broadcast channel
with average transmit power at most `P > 0` and noise variances `N : Fin K → ℝ`. -/
structure JsccCode (K : ℕ) (P : ℝ) (N : Fin K → ℝ) (k n : ℕ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  prob : Measure Ω
  [hprob : IsProbabilityMeasure prob]
  S : Ω → (Fin k → ℝ)
  X : Ω → (Fin n → ℝ)
  Z : Fin K → Ω → (Fin n → ℝ)
  g : Fin K → (Fin n → ℝ) → (Fin k → ℝ)
  S_meas : Measurable S
  X_meas : Measurable X
  Z_meas : ∀ j, Measurable (Z j)
  g_meas : ∀ j, Measurable (g j)
  S_law : Measure.map S prob = awgnNoise k 1
  Z_law : ∀ j, Measure.map (Z j) prob = awgnNoise n (N j)
  S_sq_int : Integrable (fun ω => vecNormSq (S ω)) prob
  X_sq_int : Integrable (fun ω => vecNormSq (X ω)) prob
  power_le : (∫ ω, vecNormSq (X ω) ∂prob) / (n : ℝ) ≤ P
  dist_sq_int : ∀ j, Integrable (fun ω => vecNormSq (S ω - g j (X ω + Z j ω))) prob
  indep_Z : ∀ j, IndepFun (fun ω => (S ω, X ω)) (Z j) prob

attribute [instance] JsccCode.mΩ JsccCode.hprob

/-- MSE distortion `D_j = (1/k) E‖S - g_j(X + Z_j)‖²` at receiver `j`. -/
def JsccCode.distortion {K : ℕ} {P : ℝ} {N : Fin K → ℝ} {k n : ℕ}
    (code : JsccCode K P N k n) (j : Fin K) : ℝ :=
  (∫ ω, vecNormSq (code.S ω - code.g j (code.X ω + code.Z j ω)) ∂code.prob) / (k : ℝ)

lemma JsccCode.distortion_nonneg {K : ℕ} {P : ℝ} {N : Fin K → ℝ} {k n : ℕ}
    (code : JsccCode K P N k n) (j : Fin K) : 0 ≤ code.distortion j := by
  unfold JsccCode.distortion
  exact div_nonneg (integral_nonneg fun _ => vecNormSq_nonneg _) (Nat.cast_nonneg k)

/-- A `(k, n)` code is radially bounded by `ρ > 0` if `‖X‖ ≤ ρ` almost surely. -/
def JsccCode.IsRadiallyBounded {K : ℕ} {P : ℝ} {N : Fin K → ℝ} {k n : ℕ}
    (code : JsccCode K P N k n) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ᵐ ω ∂code.prob, vecNorm (code.X ω) ≤ ρ

/-- Two-receiver noise variance vector `![N₁, N₂]`. -/
def noisePair (N1 N2 : ℝ) : Fin 2 → ℝ :=
  ![N1, N2]

/-- Two-receiver distortion vector `![D₁, D₂]`. -/
def distPair (D1 D2 : ℝ) : Fin 2 → ℝ :=
  ![D1, D2]

/-- Achievable distortion region `D_K(P, N₁, …, N_K, b)` (Definition 1).
A tuple `D ∈ (0, ∞)^K` is achievable at bandwidth ratio `b > 0` if for every `ε > 0` there exists
a `(k, n)` code of power `≤ P` with `|n/k - b| < ε` and distortions `≤ D_j + ε` for all `j`. -/
def AchievableRegionK {K : ℕ} (P : ℝ) (N : Fin K → ℝ) (b : ℝ) : Set (Fin K → ℝ) :=
  { D | (∀ j, 0 < D j) ∧ ∀ ε > 0,
      ∃ (k n : ℕ) (_ : 0 < k) (_ : 0 < n) (code : JsccCode K P N k n),
        |(n : ℝ) / (k : ℝ) - b| < ε ∧ ∀ j, code.distortion j ≤ D j + ε }

/-- Two-receiver achievable distortion region `D(P, N₁, N₂, b)` (Definition 1). -/
def AchievableRegion2 (P N1 N2 b : ℝ) : Set (ℝ × ℝ) :=
  { p | distPair p.1 p.2 ∈ AchievableRegionK P (noisePair N1 N2) b }

/-- Projecting a `K`-receiver code onto any two distinct receivers `(i, j)`. -/
def JsccCode.projPair {K : ℕ} {P : ℝ} {N : Fin K → ℝ} {k n : ℕ}
    (code : JsccCode K P N k n) (i j : Fin K) :
    JsccCode 2 P (noisePair (N i) (N j)) k n where
  Ω := code.Ω
  prob := code.prob
  S := code.S
  X := code.X
  Z := fun idx => if idx = 0 then code.Z i else code.Z j
  g := fun idx => if idx = 0 then code.g i else code.g j
  S_meas := code.S_meas
  X_meas := code.X_meas
  Z_meas := fun idx => by fin_cases idx <;> simp [code.Z_meas]
  g_meas := fun idx => by fin_cases idx <;> simp [code.g_meas]
  S_law := code.S_law
  Z_law := by
    intro idx
    fin_cases idx
    · simpa [noisePair] using code.Z_law i
    · simpa [noisePair] using code.Z_law j
  S_sq_int := code.S_sq_int
  X_sq_int := code.X_sq_int
  power_le := code.power_le
  dist_sq_int := fun idx => by fin_cases idx <;> simp [code.dist_sq_int]
  indep_Z := by
    intro idx
    fin_cases idx
    · exact code.indep_Z i
    · exact code.indep_Z j


/-- If `D ∈ D_K(P, N, b)`, then `(D i, D j) ∈ D(P, N i, N j, b)` for any `i, j`. -/
lemma achievableRegionK_projPair {K : ℕ} {P : ℝ} {N : Fin K → ℝ} {b : ℝ}
    {D : Fin K → ℝ} (hD : D ∈ AchievableRegionK P N b) (i j : Fin K) :
    (D i, D j) ∈ AchievableRegion2 P (N i) (N j) b := by
  refine ⟨fun idx => ?_, fun ε hε => ?_⟩
  · fin_cases idx <;> simp [distPair, hD.1]
  · obtain ⟨k, n, hk, hn, code, hratio, hdist⟩ := hD.2 ε hε
    refine ⟨k, n, hk, hn, code.projPair i j, hratio, fun idx => ?_⟩
    fin_cases idx
    · exact hdist i
    · exact hdist j

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
