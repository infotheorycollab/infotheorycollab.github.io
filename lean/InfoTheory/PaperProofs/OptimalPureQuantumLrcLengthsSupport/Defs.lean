import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Singleton-Optimal Pure Quantum `(r, δ)`-LRCs

Shared parameter definitions and mathematical structures matching Sections I–II of
*Maximum Lengths of Singleton-Optimal Pure Quantum `(r, δ)`-Locally Recoverable Codes*:
- Parameter conventions (`t = δ - 1`, `b = r + t`, `D = d - 1`, `g = D - t`, `s = ⌊D/δ⌋`, `h = ⌊D/(2δ)⌋`).
- Pure quantum Singleton-like bound (`qSingletonBound`) and equality (`IsSingletonOptimal`).
- `(D, δ)`-dependency-free `b`-uniform hypergraphs (Definition 1).
- Pure quantum `(r, δ)`-LRCs on `ℂ^(q^n)` (`PureQLRC`).
- Hermitian stabilizer `(r, δ)`-qLRCs over `F_{q^2}` (`HermitianStabilizerQLRC`).
- `𝔽_p`-additive pure CSS `(r, δ)`-qLRCs over `𝔽_{p^f}` (`AdditivePureCSS`).
- Classical `Q`-ary Singleton-optimal `(r, δ)`-LRCs (`ClassicalLRC`).
-/

namespace InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths

/-- Admissible parameter triple `(δ, d, r)`: `δ ≥ 2` and `2δ + 1 ≤ d ≤ r + 1`. -/
structure AdmissibleParams (r δ d : ℕ) : Prop where
  hδ : 2 ≤ δ
  hd_lo : 2 * δ + 1 ≤ d
  hd_hi : d ≤ r + 1

/-- Local erasure budget `t = δ - 1`. -/
def paramT (δ : ℕ) : ℕ := δ - 1

/-- Local block size `b = r + t`. -/
def paramB (r δ : ℕ) : ℕ := r + paramT δ

/-- `D = d - 1`. -/
def paramD (d : ℕ) : ℕ := d - 1

/-- Shared-check count `g = D - t`. -/
def paramG (δ d : ℕ) : ℕ := paramD d - paramT δ

/-- Regime parameter `s = ⌊D / δ⌋`. -/
def paramS (δ d : ℕ) : ℕ := paramD d / δ

/-- Regime parameter `h = ⌊D / (2δ)⌋`. -/
def paramH (δ d : ℕ) : ℕ := paramD d / (2 * δ)

/-- Ceiling division `⌈a / b⌉` for natural numbers (`b > 0`). -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Pure quantum Singleton-like bound:
`k + 2 D + 2 t (⌈(n + k) / (2 r)⌉ - 1) ≤ n`. -/
def qSingletonLHS (n k r δ d : ℕ) : ℕ :=
  k + 2 * paramD d + 2 * paramT δ * (ceilDiv (n + k) (2 * r) - 1)

/-- Exact equality in the pure quantum Singleton-like bound. -/
def IsSingletonOptimal (n k r δ d : ℕ) : Prop :=
  qSingletonLHS n k r δ d = n

/-- Definition 1: A `b`-uniform hypergraph `H` on vertex set `V` is `(D, δ)`-dependency-free
if there do not exist `u ≥ 2` distinct hyperedges `S₁, ..., S_u ∈ H` and subsets `U_a ⊆ S_a`
with `|U_a| ≥ δ`, `∑ |U_a| ≤ D`, such that every vertex in `⋃ U_a` belongs to at least two `U_a`. -/
def IsDepFree {V : Type*} [DecidableEq V] (D δ : ℕ) (H : Finset (Finset V)) : Prop :=
  ¬ ∃ (u : ℕ) (_ : 2 ≤ u) (S : Fin u → Finset V) (U : Fin u → Finset V),
      Function.Injective S ∧
      (∀ a, S a ∈ H) ∧
      (∀ a, U a ⊆ S a) ∧
      (∀ a, δ ≤ (U a).card) ∧
      (∑ a : Fin u, (U a).card) ≤ D ∧
      (∀ v, (∃ a, v ∈ U a) → 2 ≤ (Finset.univ.filter (fun a => v ∈ U a)).card)

/-- Hamming weight of a vector `c : Fin n → α`. -/
def hammingWeight {α : Type*} [Zero α] [DecidableEq α] {n : ℕ} (c : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

/-- Frobenius conjugate transpose `H^*` over a field `F` with parameter `q`:
`(H^*) j i = (H i j)^q`. -/
def frobConjTranspose {F : Type*} [CommRing F] {m n : ℕ} (q : ℕ)
    (H : Matrix (Fin m) (Fin n) F) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun j i => (H i j) ^ q

/-- Entrywise `q`-th power of a vector `v : Fin n → F`. -/
def entrywisePow {F : Type*} [Monoid F] {n : ℕ} (q : ℕ) (v : Fin n → F) : Fin n → F :=
  fun i => (v i) ^ q

/-- Row space of a matrix `H : Matrix (Fin m) (Fin n) F` as a submodule of `Fin n → F`. -/
def rowSpace {F : Type*} [Field F] {m n : ℕ} (H : Matrix (Fin m) (Fin n) F) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i : Fin m => fun j : Fin n => H i j))

/-- Kernel (right nullspace) of a matrix `H : Matrix (Fin m) (Fin n) F`. -/
def kerSpace {F : Type*} [Field F] {m n : ℕ} (H : Matrix (Fin m) (Fin n) F) :
    Submodule F (Fin n → F) :=
  LinearMap.ker (Matrix.mulVecLin H)

/-- A Singleton-optimal pure Hermitian stabilizer `(r, δ)`-qLRC of length `n`, dimension `q^k`,
and exact distance `d` over `F` (`|F| = q^2`). -/
structure HermitianStabilizerQLRC (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (q n k r δ d : ℕ) where
  hcard : Fintype.card F = q ^ 2
  hk_pos : 1 ≤ k
  hn_gt : paramB r δ < n
  mH : ℕ
  H : Matrix (Fin mH) (Fin n) F
  hselfOrth : H * frobConjTranspose q H = 0
  hdim : k + 2 * Matrix.rank H = n
  hdist : ∀ c ∈ kerSpace H, c ≠ 0 → d ≤ hammingWeight c
  hexact : ∃ z ∈ kerSpace H, hammingWeight z = d ∧ entrywisePow q z ∉ rowSpace H
  cover : Finset (Finset (Fin n))
  hcover_union : cover.biUnion id = Finset.univ
  hcover_size : ∀ B ∈ cover, B.card ≤ paramB r δ
  hlocal : ∀ B ∈ cover, ∃ (tB : ℕ) (LB : Matrix (Fin tB) (Fin n) F),
    (∀ i : Fin tB, (fun j => LB i j) ∈ rowSpace H) ∧
    (∀ i j, j ∉ B → LB i j = 0) ∧
    (∀ c : Fin n → F, (∀ j, j ∉ B → c j = 0) → Matrix.mulVec LB c = 0 →
      c ≠ 0 → δ ≤ hammingWeight c)
  hsingleton : IsSingletonOptimal n k r δ d

/-- An `𝔽_p`-additive pure CSS `(r, δ)`-qLRC over `𝔽_{p^f}` (`q = p^f`) with arbitrary
overlapping cover. -/
structure AdditivePureCSS (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (p f n k r δ d : ℕ) [Fact (Nat.Prime p)] [Algebra (ZMod p) Fq] where
  hf_pos : 1 ≤ f
  hcard : Fintype.card Fq = p ^ f
  hk_pos : 1 ≤ k
  hn_gt : paramB r δ < n
  C1 : Submodule (ZMod p) (Fin n → Fq)
  C2perp : Submodule (ZMod p) (Fin n → Fq)
  hdim_sum : Module.finrank (ZMod p) C1 + Module.finrank (ZMod p) C2perp = f * (n + k)
  hdist1 : ∀ c ∈ C1, c ≠ 0 → d ≤ hammingWeight c
  hdist2 : ∀ c ∈ C2perp, c ≠ 0 → d ≤ hammingWeight c
  cover : Finset (Finset (Fin n))
  hcover_union : cover.biUnion id = Finset.univ
  hcover_size : ∀ B ∈ cover, B.card ≤ paramB r δ
  hlocal1 : ∀ B ∈ cover, ∀ c ∈ C1, (∃ j ∈ B, c j ≠ 0) →
    δ ≤ (B.filter (fun j => c j ≠ 0)).card
  hlocal2 : ∀ B ∈ cover, ∀ c ∈ C2perp, (∃ j ∈ B, c j ≠ 0) →
    δ ≤ (B.filter (fun j => c j ≠ 0)).card
  hsingleton : IsSingletonOptimal n k r δ d

/-- A classical `Q`-ary Singleton-optimal `(r, δ)`-LRC of length `n`, dimension `k`,
and distance `≥ d`. -/
structure ClassicalLRC (FQ : Type*) [Field FQ] [Fintype FQ] [DecidableEq FQ]
    (Q n k r δ d : ℕ) where
  hcard : Fintype.card FQ = Q
  hk_pos : 1 ≤ k
  hn_gt : paramB r δ < n
  mH : ℕ
  H : Matrix (Fin mH) (Fin n) FQ
  hdim : k + Matrix.rank H = n
  hdist : ∀ c ∈ kerSpace H, c ≠ 0 → d ≤ hammingWeight c
  cover : Finset (Finset (Fin n))
  hcover_union : cover.biUnion id = Finset.univ
  hcover_size : ∀ B ∈ cover, B.card ≤ paramB r δ
  hlocal : ∀ B ∈ cover, ∃ (tB : ℕ) (LB : Matrix (Fin tB) (Fin n) FQ),
    (∀ i : Fin tB, (fun j => LB i j) ∈ rowSpace H) ∧
    (∀ i j, j ∉ B → LB i j = 0) ∧
    (∀ c : Fin n → FQ, (∀ j, j ∉ B → c j = 0) → Matrix.mulVec LB c = 0 →
      c ≠ 0 → δ ≤ hammingWeight c)
  hsingleton : k + paramD d + paramT δ * (ceilDiv k r - 1) = n

/-- A pure quantum `((n, q^k, d))_q` `(r, δ)`-locally recoverable code over an arbitrary
(possibly overlapping) repair cover, carrying the Ma–Shi (2026) pure Singleton-like equality
and local-erasure decoupling premises. -/
structure PureQLRC (q n k r δ d : ℕ) where
  hq : 2 ≤ q
  hk_pos : 1 ≤ k
  hn_gt : paramB r δ < n
  cover : Finset (Finset (Fin n))
  hcover_union : cover.biUnion id = Finset.univ
  hcover_size : ∀ B ∈ cover, B.card ≤ paramB r δ
  hsingleton : IsSingletonOptimal n k r δ d

end InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths
