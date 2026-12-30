import Mathlib

/-!
# Shared Definitions for One-Inner-Code Scaled AG Concatenation

Core definitions for binary linear inner maps, dual weight sums, Walsh/tilting parameters,
binary entropy, binomial tail probabilities, and the abstract one-point AG code / tower interface.
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators

noncomputable section

/-- Hamming weight of a vector over any type with `0` and decidable equality. -/
def hammingWt {α : Type*} [Zero α] [DecidableEq α] {n : ℕ} (v : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

lemma hammingWt_le {α : Type*} [Zero α] [DecidableEq α] {n : ℕ} (v : Fin n → α) :
    hammingWt v ≤ n := by
  simpa [hammingWt] using Finset.card_le_univ (Finset.univ.filter (fun i => v i ≠ 0))

lemma hammingWt_zero {α : Type*} [Zero α] [DecidableEq α] {n : ℕ} :
    hammingWt (0 : Fin n → α) = 0 := by
  simp [hammingWt]

lemma hammingWt_eq_zero_iff {α : Type*} [Zero α] [DecidableEq α] {n : ℕ} (v : Fin n → α) :
    hammingWt v = 0 ↔ v = 0 := by
  simp only [hammingWt, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_not, funext_iff, Pi.zero_apply]

lemma hammingWt_pos_iff {α : Type*} [Zero α] [DecidableEq α] {n : ℕ} (v : Fin n → α) :
    0 < hammingWt v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, hammingWt_eq_zero_iff]

/-- Inner linear encoding `F(a) = a G` over `𝔽₂`. -/
def innerEncode {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (a : Fin k → ZMod 2) : Fin m → ZMod 2 :=
  Matrix.vecMul a G

/-- Dual code `C_in^⊥ = {v ∈ 𝔽₂^m : G v^T = 0}`. -/
def dualCode {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Submodule (ZMod 2) (Fin m → ZMod 2) :=
  LinearMap.ker (Matrix.mulVecLin G)

lemma mem_dualCode_iff {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (v : Fin m → ZMod 2) :
    v ∈ dualCode G ↔ G.mulVec v = 0 :=
  Iff.rfl

/-- Tilt parameter `z(s) = (1 - s) / (1 + s)`. -/
def zParam (s : ℝ) : ℝ := (1 - s) / (1 + s)

/-- Log-tilt parameter `θ(s) = ln(1 / z(s))`. -/
def thetaParam (s : ℝ) : ℝ := Real.log (1 / zParam s)

/-- Normalization factor `U(s) = (1 + s)^{-m}`. -/
def UParam (m : ℕ) (s : ℝ) : ℝ := ((1 + s) ^ m)⁻¹

/-- Inner weight moment generating function `Z(s) = Q^{-1} ∑_a z^{wt(aG)}`. -/
def ZVal {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (s : ℝ) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ a : Fin k → ZMod 2, (zParam s) ^ hammingWt (innerEncode G a)

/-- Complemented inner weight MGF `Z̄(s) = Q^{-1} ∑_a z^{m - wt(aG)}`. -/
def ZBarVal {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (s : ℝ) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ a : Fin k → ZMod 2, (zParam s) ^ (m - hammingWt (innerEncode G a))

/-- Dual weight sum `E_s(G) = ∑_{0 ≠ v ∈ C_in^⊥} s^{wt(v)}`. -/
def EsVal {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (s : ℝ) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0 ∧ v ≠ 0),
    s ^ hammingWt v

/-- Undetected error probability `P_ue(C_in^⊥, p) = ∑_{0 ≠ v ∈ C_in^⊥} p^{wt(v)} (1 - p)^{m - wt(v)}`. -/
def PueVal {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (p : ℝ) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod 2 => G.mulVec v = 0 ∧ v ≠ 0),
    p ^ hammingWt v * (1 - p) ^ (m - hammingWt v)

/-- Base-2 logarithm. -/
def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- Binary entropy function `h(u)` in bits. -/
def binEnt (u : ℝ) : ℝ :=
  if u ≤ 0 ∨ 1 ≤ u then 0 else -u * log2 u - (1 - u) * log2 (1 - u)

/-- Binary Kullback--Leibler divergence `D(p ‖ q)` in bits. -/
def binKL (p q : ℝ) : ℝ :=
  p * log2 (p / q) + (1 - p) * log2 ((1 - p) / (1 - q))

/-- Gilbert--Varshamov rate `R_GV(δ) = 1 - h(δ)`. -/
def RGV (δ : ℝ) : ℝ := 1 - binEnt δ

/-- Critical inner rate `r_crit(δ) = 1 + log₂(1 - δ)`. -/
def rCrit (δ : ℝ) : ℝ := 1 + log2 (1 - δ)

/-- Tilt exponent function `B_δ(t) = -(1 - δ) log₂(1 + t) - δ log₂(1 - t)`. -/
def Bdelta (δ t : ℝ) : ℝ := -(1 - δ) * log2 (1 + t) - δ * log2 (1 - t)

/-- Binomial point mass `Pr[Bin(n, p) = j]`. -/
def binProb (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- Binomial upper tail `Pr[Bin(n, p) ≥ L]`. -/
def binTailGe (n : ℕ) (p : ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc L n, binProb n p j

/-- Binomial lower tail `Pr[Bin(n, p) ≤ j₁]`. -/
def binTailLe (n : ℕ) (p : ℝ) (j₁ : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 0 j₁, binProb n p j

/-- Binomial strict upper tail `Pr[Bin(n, p) > k₀]`. -/
def binTailGt (n : ℕ) (p : ℝ) (k₀ : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (k₀ + 1) n, binProb n p j

/-- Abstract linear outer code satisfying the Riemann--Roch primal and dual distance bounds
    of Lemma 2. -/
structure AbstractAGCode (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n K g : ℕ) where
  code : Submodule F (Fin n → F)
  finrank_eq : Module.finrank F code = K
  hK_pos : 1 ≤ K
  hKg : g ≤ K
  hmu_lt : K + g - 1 < n
  primal_dist : ∀ f ∈ code, f ≠ 0 → n - (K + g - 1) ≤ hammingWt f
  dual_dist : ∀ u : Fin n → F, (∀ f ∈ code, ∑ i, u i * f i = 0) → u ≠ 0 →
    K - g + 1 ≤ hammingWt u

/-- Abstract Garcia--Stichtenoth-type tower of one-point AG codes over a finite field `F`
    with genus-to-length ratio tending to `(√|F| - 1)⁻¹`. -/
structure AbstractAGTower (F : Type*) [Field F] [Fintype F] [DecidableEq F] where
  n : ℕ → ℕ
  g : ℕ → ℕ
  n_tendsto : Filter.Tendsto (fun i => (n i : ℝ)) Filter.atTop Filter.atTop
  g_ratio : Filter.Tendsto (fun i => (g i : ℝ) / (n i : ℝ)) Filter.atTop
    (nhds ((Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹))
  onePointCode : ∀ (i μ : ℕ), 2 * g i - 1 ≤ μ → μ < n i →
    AbstractAGCode F (n i) (μ - g i + 1) (g i)

/-- Binary weight of the scaled concatenated encoding of `f ∈ F^n` under multipliers `α ∈ F^n`
    and inner map `F_in : F → 𝔽₂^m`. -/
def concatWt {F : Type*} [Mul F] {n m : ℕ} (FinMap : F → Fin m → ZMod 2)
    (α f : Fin n → F) : ℕ :=
  ∑ i : Fin n, hammingWt (FinMap (α i * f i))

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation
