import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Core Definitions for Binary-Input Gaussian ISI Channel Capacity Bounds

Faithful Lean 4 definitions of the mathematical objects in
`paper/binary-isi-capacity-bounds/main.tex`:
- Two-tap binary-input Gaussian ISI channel `Y_t = X_t + α X_{t-1} + Z_t` and dicode `α = -1`;
- Block laws, Gaussian output densities, finite-block mutual information `I(X_0^n; Y_1^n)`,
  and `B_n(α, σ²)`;
- Stationary binary processes, order-`r` homogeneous Markov chains, finite-state HMMs,
  information rate `J_α(P)`, unrestricted capacity `C_α(σ²)`, order-`r` Markov capacity
  `C_{α,r}(σ²)`, and i.u.d. rate `I_iud(σ²)`;
- Low-SNR Szegő functional `G(λ, s)`, exact Erlang-`K` constant `C_Erlang(K)`,
  symmetric Toeplitz matrices, and high-SNR quantities `h(t)`, `calE a`, and `V_k = 6 - 2^{2-k}`.
-/

noncomputable section

open scoped BigOperators Matrix
open MeasureTheory Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. SNR Parameters and Binary Signs -/

/-- Low-SNR amplitude parameter `s = 1 / √(σ²)`. -/
def snrS (σsq : ℝ) : ℝ := 1 / Real.sqrt σsq

/-- High-SNR inverse-variance parameter `t = 1 / σ² = s²`. -/
def snrT (σsq : ℝ) : ℝ := 1 / σsq

/-- Binary sign value in `{-1, +1}`: `true ↦ +1`, `false ↦ -1`. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma signVal_true : signVal true = 1 := rfl
@[simp] lemma signVal_false : signVal false = -1 := rfl

lemma signVal_sq (b : Bool) : (signVal b) ^ 2 = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_abs (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_neg_bool (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> norm_num [signVal]

/-- Noiseless two-tap output `D_j(x) = X_j + α X_{j-1}` for `x ∈ {-1,+1}^{n+1}`. -/
def twoTapOut (α : ℝ) {n : ℕ} (x : Fin (n + 1) → Bool) (j : Fin n) : ℝ :=
  signVal (x j.succ) + α * signVal (x j.castSucc)

/-- Noiseless dicode output `D_j(x) = X_j - X_{j-1}` (`α = -1`). -/
def dicodeOut {n : ℕ} (x : Fin (n + 1) → Bool) (j : Fin n) : ℝ :=
  twoTapOut (-1) x j

lemma twoTapOut_abs_le (α : ℝ) {n : ℕ} (x : Fin (n + 1) → Bool) (j : Fin n) :
    |twoTapOut α x j| ≤ 1 + |α| := by
  unfold twoTapOut
  calc |signVal (x j.succ) + α * signVal (x j.castSucc)|
      ≤ |signVal (x j.succ)| + |α * signVal (x j.castSucc)| := abs_add_le _ _
    _ = 1 + |α| * 1 := by rw [signVal_abs, abs_mul, signVal_abs]
    _ = 1 + |α| := by ring

lemma dicodeOut_eq {n : ℕ} (x : Fin (n + 1) → Bool) (j : Fin n) :
    dicodeOut x j = signVal (x j.succ) - signVal (x j.castSucc) := by
  unfold dicodeOut twoTapOut; ring

lemma dicodeOut_abs_le {n : ℕ} (x : Fin (n + 1) → Bool) (j : Fin n) :
    |dicodeOut x j| ≤ 2 := by
  have h := twoTapOut_abs_le (-1) x j
  have h2 : (1 : ℝ) + |(-1 : ℝ)| = 2 := by norm_num
  unfold dicodeOut
  linarith

/-! ### 2. Block Laws, Gaussian Densities, and Mutual Information -/

/-- Probability distribution on binary words `x_0^n ∈ {-1,+1}^{n+1}`. -/
structure BlockLaw (n : ℕ) where
  prob : (Fin (n + 1) → Bool) → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : ∑ x : Fin (n + 1) → Bool, prob x = 1

/-- Uniform (i.u.d.) block law on `{-1,+1}^{n+1}`. -/
def unifBlockLaw (n : ℕ) : BlockLaw n where
  prob := fun _ => ((2 : ℝ) ^ (n + 1))⁻¹
  nonneg := fun _ => by positivity
  sum_one := by
    simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]

/-- Standard 1D Gaussian PDF `φ(g) = (2π)^{-1/2} exp(-g² / 2)`. -/
def stdGaussPDF (g : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(g ^ 2) / 2)

/-- `n`-dimensional Gaussian channel density `p_{Y|X}(y | x)` for variance `σ² > 0`. -/
def condOutDensity (α σsq : ℝ) {n : ℕ} (x : Fin (n + 1) → Bool) (y : Fin n → ℝ) : ℝ :=
  (2 * Real.pi * σsq) ^ (-(n : ℝ) / 2) *
    Real.exp (-(∑ j : Fin n, (y j - twoTapOut α x j) ^ 2) / (2 * σsq))

/-- Marginal output density `P_Y(y) = ∑_x P(x) p_{Y|X}(y | x)`. -/
def outDensity (α σsq : ℝ) {n : ℕ} (p : BlockLaw n) (y : Fin n → ℝ) : ℝ :=
  ∑ x : Fin (n + 1) → Bool, p.prob x * condOutDensity α σsq x y

/-- Output differential entropy `h(Y_1^n) = -∫ P_Y(y) log P_Y(y) dy`. -/
def outDiffEntropy (α σsq : ℝ) {n : ℕ} (p : BlockLaw n) : ℝ :=
  -(∫ y : Fin n → ℝ, outDensity α σsq p y * Real.log (outDensity α σsq p y))

/-- Block mutual information `I_P(X_0^n; Y_1^n) = h(Y_1^n) - (n/2) log(2π e σ²)`. -/
def blockMI (α σsq : ℝ) {n : ℕ} (p : BlockLaw n) : ℝ :=
  outDiffEntropy α σsq p - ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * σsq)

/-- Conditioned block law with `X_0 = +1` (`true`). -/
def IsInitPlus {n : ℕ} (p : BlockLaw n) : Prop :=
  ∀ x : Fin (n + 1) → Bool, x 0 = false → p.prob x = 0

/-- Maximum free-initial-state block mutual information `B_n(α, σ²)`. -/
def B_n (α σsq : ℝ) (n : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ p : BlockLaw n, blockMI α σsq p = v }

/-- Maximum conditioned block mutual information `max_{P_{X_1^n}} I(X_1^n; Y_1^n | X_0 = +1)`. -/
def B_n_cond (α σsq : ℝ) (n : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ p : BlockLaw n, IsInitPlus p ∧ blockMI α σsq p = v }

/-! ### 3. Stationary Processes, Markov Chains, HMMs, and Capacities -/

/-- A stationary binary process on `{-1,+1}^ℤ`, specified by its consistent family of
shift-invariant finite-dimensional block marginals `X_0^n`. -/
structure StationaryProcess where
  marginal : ∀ n : ℕ, BlockLaw n
  /-- Right-projection consistency: marginalizing out `X_{n+1}` recovers `marginal n`. -/
  consistent_right : ∀ (n : ℕ) (x : Fin (n + 1) → Bool),
    (marginal n).prob x =
      (marginal (n + 1)).prob (Fin.snoc x false) + (marginal (n + 1)).prob (Fin.snoc x true)
  /-- Shift invariance (left-projection consistency): marginalizing out `X_0` recovers `marginal n`. -/
  shift_invariant : ∀ (n : ℕ) (x : Fin (n + 1) → Bool),
    (marginal n).prob x =
      (marginal (n + 1)).prob (Fin.cons false x) + (marginal (n + 1)).prob (Fin.cons true x)

/-- The i.u.d. (fair i.i.d.) stationary binary process `U`. -/
def iudProcess : StationaryProcess where
  marginal := unifBlockLaw
  consistent_right := fun n _ => by
    simp [unifBlockLaw, pow_succ]
    ring
  shift_invariant := fun n _ => by
    simp [unifBlockLaw, pow_succ]
    ring

/-- Stationary expectation of a function of `X_0^n`. -/
def statExp (P : StationaryProcess) {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) : ℝ :=
  ∑ x : Fin (n + 1) → Bool, (P.marginal n).prob x * f x

/-- Dicode defect probability `p = Pr(X_1 = X_0) = Pr(U_1 ≠ U_0)`. -/
def defectProb (P : StationaryProcess) : ℝ :=
  statExp P (n := 1) (fun x => if x 0 = x 1 then 1 else 0)

/-- Sign-flip probability `p_+ = Pr(X_1 ≠ X_0)` (used for `α > 0`). -/
def flipProbPos (P : StationaryProcess) : ℝ :=
  statExp P (n := 1) (fun x => if x 0 ≠ x 1 then 1 else 0)

/-- Stationary mean `μ = E[X_0]`. -/
def statMean (P : StationaryProcess) : ℝ :=
  statExp P (n := 0) (fun x => signVal (x 0))

theorem statMean_variance_mem (P : StationaryProcess) : 1 - statMean P ^ 2 ∈ Icc (0 : ℝ) 1 := by
  have habs : |statMean P| ≤ 1 := by
    unfold statMean statExp
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    rw [← (P.marginal 0).sum_one]
    exact Finset.sum_congr rfl fun x _ => by
      rw [abs_mul, signVal_abs, mul_one, abs_of_nonneg ((P.marginal 0).nonneg x)]
  have hsq := (sq_le_sq₀ (abs_nonneg (statMean P)) (by norm_num : (0 : ℝ) ≤ 1)).mpr habs
  rw [sq_abs] at hsq
  constructor <;> linarith only [hsq, sq_nonneg (statMean P)]

/-- The raw second moment or covariance of the two-tap output, optionally modulated
by alternating signs. Both choices are uniform across the matrix. -/
def IsTwoTapMomentMatrix (α : ℝ) (P : StationaryProcess) {m : ℕ}
    (K : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ modulated centered : Bool,
    let D := fun x (i : Fin m) =>
      (if modulated then (-1 : ℝ) ^ (i.val + 1) else 1) * twoTapOut α x i
    let V := fun x (i : Fin m) =>
      if centered then D x i - statExp P (fun y => D y i) else D x i
    ∀ i j, K i j = statExp P fun x => V x i * V x j

/-- Raw autocorrelation `E[X_0 X_k]`. -/
def rawAutocorr (P : StationaryProcess) (k : ℕ) : ℝ :=
  statExp P (n := k) (fun x => signVal (x 0) * signVal (x (Fin.last k)))

/-- Alternating-modulated autocorrelation `R_k = (-1)^k E[X_0 X_k]`. -/
def modAutocorr (P : StationaryProcess) (k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k) * rawAutocorr P k

/-- Modulated dicode output correlation `b_k = (2 R_k + R_{k-1} + R_{k+1}) / 4` for `k ≥ 1`,
and `b_0 = 1 - p`. -/
def modOutCorr (P : StationaryProcess) : ℕ → ℝ
  | 0 => 1 - defectProb P
  | k + 1 => (2 * modAutocorr P (k + 1) + modAutocorr P k + modAutocorr P (k + 2)) / 4

/-- Stationary information rate `J_α(P) = inf_{n ≥ 1} (1/n) I_P(X_0^n; Y_1^n)`. -/
def infoRate (α σsq : ℝ) (P : StationaryProcess) : ℝ :=
  ⨅ n : ℕ, blockMI α σsq (P.marginal (n + 1)) / ((n + 1) : ℝ)

/-- Dicode stationary information rate `J(P) = J_{-1}(P)`. -/
def dicodeInfoRate (σsq : ℝ) (P : StationaryProcess) : ℝ :=
  infoRate (-1) σsq P

/-- Time-homogeneous binary Markov transition kernel of order `r ≥ 1`. -/
structure MarkovKernel (r : ℕ) where
  /-- `trans s b = Pr(X_{t+1} = b | X_{t-r+1}^t = s)`. -/
  trans : (Fin r → Bool) → Bool → ℝ
  nonneg : ∀ s b, 0 ≤ trans s b
  sum_one : ∀ s, trans s false + trans s true = 1

/-- Shift-append a new symbol `b` onto a length-`r` context `s`. -/
def shiftCtx {r : ℕ} (_hr : 1 ≤ r) (s : Fin r → Bool) (b : Bool) : Fin r → Bool :=
  fun i => if h : i.val + 1 < r then s ⟨i.val + 1, h⟩ else b

/-- Invariance of a context distribution `π` under a Markov kernel `K`. -/
def IsInvariant {r : ℕ} (hr : 1 ≤ r) (K : MarkovKernel r) (π : (Fin r → Bool) → ℝ) : Prop :=
  (∀ s, 0 ≤ π s) ∧ (∑ s, π s = 1) ∧
    ∀ t : Fin r → Bool, (∑ s : Fin r → Bool,
      (π s * (if shiftCtx hr s false = t then K.trans s false else 0) +
       π s * (if shiftCtx hr s true = t then K.trans s true else 0))) = π t

/-- A stationary time-homogeneous binary Markov chain of order `r ≥ 1`. -/
structure StationaryMarkov (r : ℕ) where
  hr : 1 ≤ r
  kernel : MarkovKernel r
  statDist : (Fin r → Bool) → ℝ
  is_inv : IsInvariant hr kernel statDist
  process : StationaryProcess
  /-- The process's `r`-tuple marginal matches `statDist`, and transitions follow `kernel`. -/
  factorizes : ∀ (n : ℕ) (x : Fin (n + r + 1) → Bool),
    (process.marginal (n + r)).prob x =
      statDist (fun i : Fin r => x ⟨i.val, by omega⟩) *
        ∏ j : Fin (n + 1),
          kernel.trans (fun i : Fin r => x ⟨j.val + i.val, by omega⟩)
            (x ⟨j.val + r, by omega⟩)

/-- A (possibly non-stationary) time-homogeneous binary Markov chain of order `r ≥ 1`
initialized with `X_0 = +1` and arbitrary distribution on `X_1^r`. -/
structure HomogMarkov (r : ℕ) where
  hr : 1 ≤ r
  kernel : MarkovKernel r
  initLaw : (Fin r → Bool) → ℝ
  init_nonneg : ∀ s, 0 ≤ initLaw s
  init_sum_one : ∑ s, initLaw s = 1
  /-- Block laws `X_0^n` with `X_0 = true` induced by `(initLaw, kernel)`. -/
  blockLaw : ∀ n : ℕ, BlockLaw n
  blockLaw_initPlus : ∀ n, IsInitPlus (blockLaw n)
  consistent_right : ∀ (n : ℕ) (x : Fin (n + 1) → Bool),
    (blockLaw n).prob x =
      (blockLaw (n + 1)).prob (Fin.snoc x false) + (blockLaw (n + 1)).prob (Fin.snoc x true)
  factorizes : ∀ (n : ℕ) (x : Fin (n + r + 1) → Bool),
    (blockLaw (n + r)).prob x =
      if x 0 = true then
        initLaw (fun i : Fin r => x ⟨i.val + 1, by omega⟩) *
          ∏ j : Fin n,
            kernel.trans (fun i : Fin r => x ⟨j.val + i.val + 1, by omega⟩)
              (x ⟨j.val + r + 1, by omega⟩)
      else 0

private def allPlusMass (m : ℕ) (x : Fin m → Bool) : ℝ :=
  if x = fun _ => true then 1 else 0

private lemma allPlusMass_nonneg {m : ℕ} (x : Fin m → Bool) : 0 ≤ allPlusMass m x := by
  unfold allPlusMass
  split <;> norm_num

private lemma allPlusMass_sum (m : ℕ) : ∑ x : Fin m → Bool, allPlusMass m x = 1 := by
  simp [allPlusMass]

/-- The deterministic sequence of plus signs is a valid initialized chain at every order. -/
def allPlusHomogMarkov {r : ℕ} (hr : 1 ≤ r) : HomogMarkov r where
  hr := hr
  kernel := {
    trans := fun _ b => if b = true then 1 else 0
    nonneg := by intro _ b; cases b <;> norm_num
    sum_one := by intro _; norm_num }
  initLaw := allPlusMass r
  init_nonneg := allPlusMass_nonneg
  init_sum_one := allPlusMass_sum r
  blockLaw := fun n => ⟨allPlusMass (n + 1), allPlusMass_nonneg, allPlusMass_sum (n + 1)⟩
  blockLaw_initPlus := by
    intro n x hx
    have h : x ≠ fun _ => true := by
      intro he
      subst x
      simp at hx
    simp [allPlusMass, h]
  consistent_right := by
    intro n x
    have hfalse : Fin.snoc x false ≠ fun _ => true := by
      intro h
      have := congrFun h (Fin.last (n + 1))
      simp at this
    have htrue : (Fin.snoc x true = fun _ => true) ↔ (x = fun _ => true) := by
      constructor
      · intro h
        funext i
        simpa using congrFun h i.castSucc
      · intro h
        subst x
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    simp [allPlusMass, hfalse, htrue]
  factorizes := by
    intro n x
    classical
    change (if x = (fun _ => true) then (1 : ℝ) else 0) =
      if x 0 = true then
        (if (fun i : Fin r => x ⟨i.val + 1, by omega⟩) = (fun _ => true) then 1 else 0) *
          ∏ j : Fin n, (if x ⟨j.val + r + 1, by omega⟩ = true then 1 else 0)
      else 0
    by_cases hfull : x = fun _ => true
    · subst x
      simp
    by_cases hzero : x 0 = true
    · by_cases hinit : (fun i : Fin r => x ⟨i.val + 1, by omega⟩) = fun _ => true
      · have htail : ∃ j : Fin n, x ⟨j.val + r + 1, by omega⟩ ≠ true := by
          by_contra! ht
          apply hfull
          funext i
          by_cases h_first : i.val = 0
          · have he : i = 0 := Fin.ext h_first
            simpa only [he] using hzero
          by_cases h_init : i.val ≤ r
          · have hi := congrFun hinit ⟨i.val - 1, by omega⟩
            change x ⟨i.val - 1 + 1, _⟩ = true at hi
            simpa [show (⟨i.val - 1 + 1, by omega⟩ : Fin (n + r + 1)) = i from
              Fin.ext (by dsimp; omega)] using hi
          · have hi := ht ⟨i.val - r - 1, by omega⟩
            simpa [show (⟨i.val - r - 1 + r + 1, by omega⟩ : Fin (n + r + 1)) = i from
              Fin.ext (by dsimp; omega)] using hi
        obtain ⟨j, hj⟩ := htail
        simp only [if_neg hfull, if_pos hzero, if_pos hinit, one_mul]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      · simp [hfull, hzero, hinit]
    · simp [hfull, hzero]

/-- Asymptotic limsup information rate of a homogeneous order-`r` Markov chain. -/
def markovLimsupRate (α σsq : ℝ) {r : ℕ} (M : HomogMarkov r) : ℝ :=
  Filter.limsup (fun n : ℕ => blockMI α σsq (M.blockLaw (n + 1)) / ((n + 1) : ℝ)) Filter.atTop

/-- Channel capacity `C_α(σ²) = lim_{n → ∞} (1/n) B_n_cond(α, σ²)`. -/
def C_alpha (α σsq : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => B_n_cond α σsq (n + 1) / ((n + 1) : ℝ))

/-- Dicode channel capacity `C_dicode(σ²) = C_{-1}(σ²)`. -/
def C_dicode (σsq : ℝ) : ℝ := C_alpha (-1) σsq

/-- Order-`r` Markov capacity `C_{α,r}(σ²)`. -/
def C_alpha_r (α : ℝ) (r : ℕ) (σsq : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ M : HomogMarkov r, markovLimsupRate α σsq M = v }

/-- Order-`r` dicode Markov capacity `C_r(σ²) = C_{-1,r}(σ²)`. -/
def C_r (r : ℕ) (σsq : ℝ) : ℝ := C_alpha_r (-1) r σsq

/-- I.u.d. information rate `I_iud(σ²) = J(U)` on the dicode channel. -/
def I_iud (σsq : ℝ) : ℝ := dicodeInfoRate σsq iudProcess

/-! ### 4. Finite-State Hidden Markov Models -/

/-- A stationary time-homogeneous finite-state HMM on `Fin N` emitting `X_t = ψ(S_t)`. -/
structure FiniteStateHMM (N : ℕ) where
  hN : 1 ≤ N
  P : Matrix (Fin N) (Fin N) ℝ
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_row_sum : ∀ i, ∑ j, P i j = 1
  π : Fin N → ℝ
  π_nonneg : ∀ i, 0 ≤ π i
  π_sum_one : ∑ i, π i = 1
  π_inv : ∀ j, ∑ i, π i * P i j = π j
  ψ : Fin N → Bool
  process : StationaryProcess
  /-- Each binary word has the marginal probability induced by the hidden-state path law. -/
  emits : ∀ (n : ℕ) (x : Fin (n + 1) → Bool),
    (process.marginal n).prob x =
      ∑ z : Fin (n + 1) → Fin N,
        if (fun i => ψ (z i)) = x then
          π (z 0) * ∏ j : Fin n, P (z j.castSucc) (z j.succ)
        else 0

/-! ### 5. Low-SNR Analytic Objects: Toeplitz, Szegő, Erlang-K -/

/-- Symmetric `m × m` Toeplitz matrix `(W_m)_{ij} = w_{|i - j|}`. -/
def toeplitzMat (m : ℕ) (w : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => w (Int.natAbs ((i : ℤ) - (j : ℤ)))

lemma toeplitzMat_isSymm (m : ℕ) (w : ℕ → ℝ) : (toeplitzMat m w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, toeplitzMat, Matrix.of_apply]
  congr 1
  rw [← Int.natAbs_neg]
  ring_nf

/-- Szegő order-1 upper-bound functional `G(λ, s)` from Proposition 1. -/
def G_szego (lam s : ℝ) : ℝ :=
  let a := 1 + lam ^ 2 + 2 * s ^ 2 * (1 - lam ^ 2)
  let b := 2 * lam + 2 * s ^ 2 * (1 - lam ^ 2)
  (1 / 2) * Real.log ((a + Real.sqrt (a ^ 2 - b ^ 2)) / 2)

/-- Exact closed-form Erlang-`K` constant `C_Erlang(K)` from Theorem 4(2). -/
def C_erlang (K : ℕ) : ℝ :=
  1 / 6 + ((2 * (K : ℝ) + 1) / (6 * (K : ℝ) ^ 2)) *
    ((Nat.choose (2 * K) K : ℝ) / (4 : ℝ) ^ K) - 1 / (6 * (K : ℝ) ^ 2)

/-! ### 6. High-SNR Objects: `h(t)`, `calE a`, `V_k` -/

/-- Scalar binary error-event log-loss `h(t) = E[log(1 + exp(-4t + √(8t) G))]`. -/
def h_loss (t : ℝ) : ℝ :=
  ∫ g : ℝ, Real.log (1 + Real.exp (-4 * t + Real.sqrt (8 * t) * g)) * stdGaussPDF g

/-- Exponential-order remainder class `calE a f`: `|f t| ≤ C (1 + t)^d e^{-a t}` eventually. -/
def calE (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ) (T0 : ℝ), 0 < C ∧ ∀ t ≥ T0, |f t| ≤ C * (1 + t) ^ d * Real.exp (-a * t)

/-- Uniform exponential-order remainder class over an index family `ι` with predicate `P t i`. -/
def calE_unif {ι : Type*} (a : ℝ) (P : ℝ → ι → Prop) (f : ℝ → ι → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ) (T0 : ℝ), 0 < C ∧
    ∀ t ≥ T0, ∀ i, P t i → |f t i| ≤ C * (1 + t) ^ d * Real.exp (-a * t)

/-- Exact run-length projection second moment `V_k = 6 - 2^{2 - k}` for `k ≥ 1`. -/
def V_run (k : ℕ) : ℝ := 6 - (2 : ℝ) ^ (2 - (k : ℤ))

/-- Capped constant prefix length `R_i(x)` starting at index `i` (capped at `L`). -/
def capPrefixLen {n : ℕ} (L : ℕ) (x : Fin (n + 1) → Bool) (i : Fin (n + 1)) : ℕ :=
  (Finset.Icc 1 L).sup (fun m =>
    if ∀ d : ℕ, d < m → (h : i.val + d < n + 1) → x ⟨i.val + d, h⟩ = x i then
      if i.val + m ≤ n + 1 then m else 0
    else 0)

/-- Capped constant suffix length `A_j(x)` ending at index `j` (capped at `L`). -/
def capSuffixLen {n : ℕ} (L : ℕ) (x : Fin (n + 1) → Bool) (j : Fin (n + 1)) : ℕ :=
  (Finset.Icc 1 L).sup (fun m =>
    if ∀ d : ℕ, d < m → (h : d ≤ j.val) → x ⟨j.val - d, by omega⟩ = x j then
      if m ≤ j.val + 1 then m else 0
    else 0)

/-- Projected run-length coefficient `B_{k,j}` from Lemma 8. -/
def B_proj (k A_prev : ℕ) : ℝ :=
  if A_prev < k then (A_prev : ℝ) else ((k + 1 : ℕ) : ℝ)

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
