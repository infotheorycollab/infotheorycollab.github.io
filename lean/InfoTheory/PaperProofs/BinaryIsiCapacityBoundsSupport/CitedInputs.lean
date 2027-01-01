import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.GaussianMoments
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.SpectralIntegral
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# External Theorem Interfaces and Outstanding Channel Reductions

These explicit hypotheses are used by the checkpoint proofs. In addition to the classical
ingredients, the first two interfaces contain channel-specific consequences that still need proof.

1. `GallagerBlockInput`: Gallager (1968, Sec. 4.6) and Soriaga–Pfister–Siegel (2003)
   finite-state block sandwich `B_n/(n+1) ≤ C_α ≤ B_n/n`, Gaussian maximum-entropy bound,
   and standard block-MI/Markov-attainment properties.
2. `SzegoToeplitzInput`: the first-order dicode rate bound before evaluating the spectral integral.
   It depends on the channel covariance formula and the Grenander–Szegő (1958) limit theorem.
3. `GuoShamaiVerduInput`: Guo, Shamai & Verdú (2005) raw I-MMSE identity
   `I(D_1^n; s D_1^n + G_1^n) = (1/2) ∫_0^{s²} ∑_t mmse(D_t | √γ D_1^n + G_1^n) dγ`.
4. `BarbourHallRawInput`: Barbour & Hall (1984, Thm. 1) raw Poisson approximation bound
   `d_TV(Bin(k, λ), Pois(k λ)) ≤ λ`.
-/

noncomputable section

open scoped BigOperators Matrix
open Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Gallager (1968, Sec. 4.6) & Soriaga–Pfister–Siegel (2003) Block Sandwich -/

/-- Classical finite-state block sandwich and standard Gaussian-channel MI properties
(Gallager 1968, Sec. 4.6; Soriaga–Pfister–Siegel 2003; Cover & Thomas). -/
structure GallagerBlockInput where
  /-- Lower block sandwich `B_n(α, σ²) / (n + 1) ≤ C_α(σ²)`. -/
  sandwich_lower : ∀ (α σsq : ℝ) (n : ℕ), α ≠ 0 → 0 < σsq → 1 ≤ n →
    B_n α σsq n / ((n : ℝ) + 1) ≤ C_alpha α σsq
  /-- Upper block sandwich `C_α(σ²) ≤ B_n(α, σ²) / n`. -/
  sandwich_upper : ∀ (α σsq : ℝ) (n : ℕ), α ≠ 0 → 0 < σsq → 1 ≤ n →
    C_alpha α σsq ≤ B_n α σsq n / (n : ℝ)
  /-- `B_n(α, σ²) ≤ n * log 2` (binary input entropy bound). -/
  B_n_le_log2 : ∀ (α σsq : ℝ) (n : ℕ), α ≠ 0 → 0 < σsq →
    B_n α σsq n ≤ (n : ℝ) * Real.log 2
  /-- `blockMI α σsq p ≤ B_n α σsq n` for every block law `p`. -/
  blockMI_le_B_n : ∀ (α σsq : ℝ) {n : ℕ} (p : BlockLaw n), α ≠ 0 → 0 < σsq →
    blockMI α σsq p ≤ B_n α σsq n
  /-- `blockMI α σsq p ≥ 0` for every block law `p`. -/
  blockMI_nonneg : ∀ (α σsq : ℝ) {n : ℕ} (p : BlockLaw n), 0 < σsq →
    0 ≤ blockMI α σsq p
  /-- Phase-averaged i.i.d.-block stationary process achieves `B_n / (n + 1)`. -/
  exists_phase_avg_stationary : ∀ (α σsq : ℝ) (n : ℕ), α ≠ 0 → 0 < σsq → 1 ≤ n →
    ∃ P : StationaryProcess, B_n α σsq n / ((n : ℝ) + 1) ≤ infoRate α σsq P
  /-- For any stationary order-`r` Markov chain, `J_α(P) ≤ C_{α,r}(σ²)`. -/
  stationary_markov_le_C_r : ∀ (α σsq : ℝ) {r : ℕ} (M : StationaryMarkov r),
    α ≠ 0 → 0 < σsq → infoRate α σsq M.process ≤ C_alpha_r α r σsq
  /-- Phase-averaged disjoint-block Cesàro upper bound for non-stationary order-`r` chains:
  every homogeneous order-`r` Markov chain `M` has some stationary order-`r` chain `M_stat`
  with `markovLimsupRate α σsq M ≤ infoRate α σsq M_stat.process`. -/
  homog_markov_le_stationary : ∀ (α σsq : ℝ) {r : ℕ} (M : HomogMarkov r),
    α ≠ 0 → 0 < σsq →
    ∃ M_stat : StationaryMarkov r, markovLimsupRate α σsq M ≤ infoRate α σsq M_stat.process
  /-- Compactness & upper semicontinuity attainment on the stationary order-`r` simplex `𝓜_r`. -/
  exists_stationary_markov_maximizer : ∀ (α σsq : ℝ) (r : ℕ), α ≠ 0 → 0 < σsq → 1 ≤ r →
    ∃ M_star : StationaryMarkov r,
      ∀ M : StationaryMarkov r, infoRate α σsq M.process ≤ infoRate α σsq M_star.process
  /-- Gaussian maximum-entropy upper bound: for any stationary `P`, block length `m ≥ 1`,
  and positive semidefinite second-moment or covariance matrix `K_m` of `D̃_1^m`,
  `J_α(P) ≤ (1 / (2m)) ∑_i log(1 + s² λ_i(K_m))`. -/
  gaussian_max_entropy : ∀ (α σsq : ℝ) (P : StationaryProcess) (m : ℕ)
    (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.IsHermitian),
    α ≠ 0 → 0 < σsq → 1 ≤ m →
    (∀ i, 0 ≤ hK.eigenvalues i) →
    IsTwoTapMomentMatrix α P K →
    infoRate α σsq P ≤
      (1 / (2 * (m : ℝ))) * ∑ i : Fin m, Real.log (1 + (snrS σsq) ^ 2 * hK.eigenvalues i)
  /-- Entropy bound for discrete-support inputs: if `p` puts all mass on at most `2` words,
  then `blockMI α σsq p ≤ log 2`. -/
  blockMI_le_log2_of_two_words : ∀ (α σsq : ℝ) {n : ℕ} (p : BlockLaw n)
    (w1 w2 : Fin (n + 1) → Bool), 0 < σsq →
    (∀ x, x ≠ w1 → x ≠ w2 → p.prob x = 0) →
    blockMI α σsq p ≤ Real.log 2

/-! ### 2. Grenander & Szegő (1958) Toeplitz Spectral Limit Theorem -/

/-- Pending channel-specific consequence of Gaussian maximum entropy, the binary Markov
covariance formula and the Grenander–Szegő limit theorem. -/
structure SzegoToeplitzInput where
  /-- Reducible and periodic sources have rate zero. For other chains, this is the spectral
  converse at their transition eigenvalue and symbol variance. -/
  order1_le_spectralRate : ∀ (σsq : ℝ) (M : StationaryMarkov 1), 0 < σsq →
    dicodeInfoRate σsq M.process = 0 ∨
      ∃ lam : ℝ, |lam| < 1 ∧
        dicodeInfoRate σsq M.process ≤
          orderOneSpectralRate lam (1 - statMean M.process ^ 2) (snrS σsq)

/-! ### 3. Guo, Shamai & Verdú (2005) Raw I-MMSE Identity -/

/-- Exponential-mixing condition for a finite-state HMM on the `1/s` timescale (Lemma 5). -/
def IsExpMixingHMM {N : ℕ} (H : FiniteStateHMM N) (s C1 c1 : ℝ) : Prop :=
  0 < C1 ∧ 0 < c1 ∧
  (∀ k : ℕ, ∀ x y : Fin N, |(H.P ^ k) x y - H.π y| ≤ C1 * Real.exp (-c1 * s * (k : ℝ)))

/-- Sign-flip symmetry condition for a finite-state HMM (Lemma 5). -/
def IsSignFlipSymmetric {N : ℕ} (H : FiniteStateHMM N) : Prop :=
  ∃ inv : Fin N ≃ Fin N,
    (∀ x, H.ψ (inv x) = !(H.ψ x)) ∧
    (∀ x, H.π (inv x) = H.π x) ∧
    (∀ x y, H.P (inv x) (inv y) = H.P x y)

/-- Output autocovariance `c_k = E[D_0 D_k]` for a two-tap channel with tap `α`. -/
def outCov (α : ℝ) (P : StationaryProcess) (k : ℕ) : ℝ :=
  statExp P (n := k + 1) (fun x =>
    twoTapOut α x ⟨0, by omega⟩ * twoTapOut α x ⟨k, by omega⟩)

/-- Raw Guo–Shamai–Verdú (2005) I-MMSE identity for the finite output law. -/
structure GuoShamaiVerduInput where
  /-- Guo–Shamai–Verdú (2005, Thm. 2) I-MMSE integral identity for Gaussian vector channels. -/
  immse_identity : ∀ (α σsq : ℝ) {n : ℕ} (p : BlockLaw n),
    0 < σsq →
    blockMI α σsq p =
      (1 / 2 : ℝ) * ∫ γ in (0 : ℝ)..(snrS σsq) ^ 2, ∑ t : Fin n, coordMMSE α γ p t

/-! ### 4. Barbour & Hall (1984, Thm. 1) Raw Poisson Approximation Bound -/

/-- Binomial PMF `Pr(Bin(k, λ) = j)` for `j ≤ k`. -/
def binomPMF (k : ℕ) (lam : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose k j : ℝ) * lam ^ j * (1 - lam) ^ (k - j)

/-- Poisson PMF `Pr(Pois(μ) = j) = e^{-μ} μ^j / j!`. -/
def poisPMF (μ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-μ) * μ ^ j / (Nat.factorial j : ℝ)

/-- Raw Barbour–Hall (1984, Thm. 1) total-variation bound between `Bin(k, λ)` and `Pois(k λ)`:
for any function `f : ℕ → ℝ` with `0 ≤ f j ≤ 1`,
`|E[f(Bin(k, λ))] - E[f(Pois(k λ))]| ≤ λ`. -/
structure BarbourHallRawInput where
  /-- Barbour–Hall (1984, Thm. 1) Poisson approximation bound `d_TV(Bin(k, λ), Pois(k λ)) ≤ λ`. -/
  binom_pois_tv : ∀ (k : ℕ) (lam : ℝ) (f : ℕ → ℝ),
    0 ≤ lam → lam ≤ 1 → (∀ j, 0 ≤ f j ∧ f j ≤ 1) →
    |(∑ j ∈ Finset.range (k + 1), binomPMF k lam j * f j) -
      (∑' j : ℕ, poisPMF ((k : ℝ) * lam) j * f j)| ≤ lam

/-! ### 5. Non-Vacuity Sanity Checks -/

/-- Non-vacuity check: `snrS` and `snrT` satisfy `snrS(σ²)² = snrT(σ²)` for `σ² > 0`. -/
lemma snrS_sq_eq_snrT {σsq : ℝ} (h : 0 < σsq) : (snrS σsq) ^ 2 = snrT σsq := by
  unfold snrS snrT
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt h)]

/-- Non-vacuity check: `iudProcess` has `statMean = 0`. -/
lemma iudProcess_statMean : statMean iudProcess = 0 := by
  unfold statMean statExp iudProcess unifBlockLaw
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b : Bool => ((2 : ℝ) ^ 1)⁻¹ * signVal b)
      (fun x => by simp)]
  simp [signVal]

/-- Non-vacuity check: `V_run 1 = 4` and `V_run 2 = 5`. -/
lemma V_run_small : V_run 1 = 4 ∧ V_run 2 = 5 := by
  unfold V_run
  norm_num

/-- Non-vacuity check for `BarbourHallRawInput`: at `lam = 0`, `binomPMF k 0 j = poisPMF 0 j`. -/
lemma binomPMF_zero_eq_poisPMF (k j : ℕ) : binomPMF k 0 j = poisPMF 0 j := by
  unfold binomPMF poisPMF
  cases j with
  | zero => simp
  | succ m => simp

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
