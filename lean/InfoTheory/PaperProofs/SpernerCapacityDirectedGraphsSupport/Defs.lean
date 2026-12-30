import InfoTheory.Problems.SpernerCapacityDirectedGraphs
import InfoTheory.Known.Certificates.SpernerCapacityDirectedGraphs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Core Definitions for Sperner Capacity of Random Tournaments

Shared definitions aligned with `InfoTheory.Core.ZeroError` (`DiGraph`, `IsSpernerCode`,
`spernerCapacity`) and `InfoTheory.Problems.SpernerCapacityDirectedGraphs.tournamentOfBits`.
-/

noncomputable section

open scoped BigOperators Classical Matrix

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### Digraph operations and tournament predicates -/

/-- Arc reversal `D^rev` of a digraph `D`. -/
def revDiGraph {V : Type*} (D : DiGraph V) : DiGraph V where
  edge u v := D.edge v u
  irrefl := D.irrefl

/-- Co-normal product `D₁ · D₂` on `V₁ × V₂`: arc `((u₁, u₂), (v₁, v₂))` iff
    `u₁ → v₁` in `D₁` or `u₂ → v₂` in `D₂`. -/
def coNormalProd {V₁ V₂ : Type*} (D₁ : DiGraph V₁) (D₂ : DiGraph V₂) : DiGraph (V₁ × V₂) where
  edge p q := D₁.edge p.1 q.1 ∨ D₂.edge p.2 q.2
  irrefl p h := h.elim (D₁.irrefl p.1) (D₂.irrefl p.2)

/-- `k`-fold co-normal power `D^k` on `Fin k → V`. -/
def coNormalPow {V : Type*} (D : DiGraph V) (k : ℕ) : DiGraph (Fin k → V) where
  edge x y := ∃ i : Fin k, D.edge (x i) (y i)
  irrefl x := fun ⟨i, hi⟩ => D.irrefl (x i) hi

/-- Complete bidirected join `D₁ ⊕ D₂` on `V₁ ⊕ V₂`. -/
def bidirectedJoin {V₁ V₂ : Type*} (D₁ : DiGraph V₁) (D₂ : DiGraph V₂) : DiGraph (V₁ ⊕ V₂) where
  edge p q := match p, q with
    | Sum.inl u, Sum.inl v => D₁.edge u v
    | Sum.inr u, Sum.inr v => D₂.edge u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  irrefl p := by cases p with
    | inl u => exact D₁.irrefl u
    | inr u => exact D₂.irrefl u

/-- Complete bidirected digraph `K↔_m` on `Fin m`. -/
def completeBidirected (m : ℕ) : DiGraph (Fin m) where
  edge u v := u ≠ v
  irrefl _ h := h rfl

/-- Digraph obtained by deleting vertex `v`. -/
def deleteVertex {V : Type*} (D : DiGraph V) (v : V) : DiGraph { u : V // u ≠ v } where
  edge x y := D.edge x.1 y.1
  irrefl x := D.irrefl x.1

/-- Induced subdigraph on a subset `S : Finset V`. -/
def inducedSubdigraph {V : Type*} (D : DiGraph V) (S : Finset V) : DiGraph S where
  edge x y := D.edge x.1 y.1
  irrefl x := D.irrefl x.1

/-- Digraph homomorphism `D₁ → D₂` (arc-preserving map). -/
def IsDiGraphHom {V₁ V₂ : Type*} (D₁ : DiGraph V₁) (D₂ : DiGraph V₂) (φ : V₁ → V₂) : Prop :=
  ∀ u v, D₁.edge u v → D₂.edge (φ u) (φ v)

/-- Digraph homomorphism preorder `D₁ ≤ D₂`. -/
def DiGraphLe {V₁ V₂ : Type*} (D₁ : DiGraph V₁) (D₂ : DiGraph V₂) : Prop :=
  ∃ φ : V₁ → V₂, IsDiGraphHom D₁ D₂ φ

/-- Digraph isomorphism `D₁ ≃ D₂`. -/
def IsDiGraphIso {V₁ V₂ : Type*} (D₁ : DiGraph V₁) (D₂ : DiGraph V₂) (e : V₁ ≃ V₂) : Prop :=
  ∀ u v, D₁.edge u v ↔ D₂.edge (e u) (e v)

/-- An oriented graph has no bidirected edges. -/
def IsOriented {V : Type*} (D : DiGraph V) : Prop :=
  ∀ u v, D.edge u v → ¬ D.edge v u

/-- A tournament is an orientation of the complete graph. -/
def IsTournament {V : Type*} (D : DiGraph V) : Prop :=
  IsOriented D ∧ ∀ u v, u ≠ v → D.edge u v ∨ D.edge v u

/-- Every `tournamentOfBits n ori` is a tournament. -/
theorem isTournament_tournamentOfBits (n : ℕ)
    (ori : { p : Fin n × Fin n // p.1 < p.2 } → Bool) :
    IsTournament (tournamentOfBits n ori) := by
  refine ⟨?_, ?_⟩
  · intro u v huv hvu
    simp only [tournamentOfBits] at huv hvu
    by_cases h1 : u < v
    · have h2 : ¬ v < u := not_lt.mpr h1.le
      simp [h1, h2] at huv hvu
      rw [huv] at hvu
      exact Bool.noConfusion hvu
    · by_cases h2 : v < u
      · simp [h1, h2] at huv hvu
        rw [huv] at hvu
        exact Bool.noConfusion hvu
      · simp [h1, h2] at huv
  · intro u v hne
    rcases lt_or_gt_of_ne hne with h | h
    · cases hb : ori ⟨(u, v), h⟩
      · right
        simp only [tournamentOfBits, not_lt.mpr h.le, dite_false, h, dite_true, hb]
      · left
        simp only [tournamentOfBits, h, dite_true, hb]
    · cases hb : ori ⟨(v, u), h⟩
      · left
        simp only [tournamentOfBits, not_lt.mpr h.le, dite_false, h, dite_true, hb]
      · right
        simp only [tournamentOfBits, h, dite_true, hb]

/-- Out-degree of vertex `v` in `D`. -/
def outDeg {V : Type*} [Fintype V] (D : DiGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (D.edge v)).card

/-- In-degree of vertex `v` in `D`. -/
def inDeg {V : Type*} [Fintype V] (D : DiGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun u => D.edge u v)).card

/-- Maximum out-degree `Δ⁺(D)`. -/
def maxOutDeg {V : Type*} [Fintype V] (D : DiGraph V) : ℕ :=
  Finset.univ.sup (outDeg D)

/-- Maximum in-degree `Δ⁻(D)`. -/
def maxInDeg {V : Type*} [Fintype V] (D : DiGraph V) : ℕ :=
  Finset.univ.sup (inDeg D)

/-! ### Sperner code quantities: `W_k`, `Z_k`, `F_m`, `F_∞`, `A_k`, `d_k`, `s(D)`, `S(T)` -/

/-- Maximum cardinality `W_k(D)` of a length-`k` `D`-Sperner code (`W_0(D) = 1`). -/
def spernerMaxCode {V : Type*} [Fintype V] (D : DiGraph V) (k : ℕ) : ℕ :=
  if k = 0 then 1
  else Finset.univ.sup (fun C : Finset (Fin k → V) => if IsSpernerCode D k C then C.card else 0)

/-- Per-letter natural-logarithm rate `Z_k(D) = (1/k) ln W_k(D)`. -/
def spernerLogRate {V : Type*} [Fintype V] (D : DiGraph V) (k : ℕ) : ℝ :=
  Real.log (spernerMaxCode D k : ℝ) / (k : ℝ)

/-- Finite-length envelope `F_m(D) = max_{1 ≤ k ≤ m} W_k(D)^{1/k}`. -/
def spernerEnvelope {V : Type*} [Fintype V] (D : DiGraph V) (m : ℕ) : ℝ :=
  if hm : m = 0 then 1
  else Finset.sup' (Finset.Icc 1 m) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hm⟩⟩
    (fun k => (spernerMaxCode D k : ℝ) ^ ((1 : ℝ) / (k : ℝ)))

/-- Exponential Sperner capacity `F_∞(D) = 2^{Σ(D)}`. -/
def expSpernerCapacity {V : Type*} [Fintype V] (D : DiGraph V) : ℝ :=
  (2 : ℝ) ^ spernerCapacity D

/-- A length-`k` `D`-Sperner code whose `k` coordinate projections are all injective. -/
def IsInjectiveSpernerCode {V : Type*} (D : DiGraph V) (k : ℕ) (C : Finset (Fin k → V)) : Prop :=
  IsSpernerCode D k C ∧ ∀ (i : Fin k) (x : Fin k → V), x ∈ C → ∀ (y : Fin k → V), y ∈ C → x i = y i → x = y

/-- Maximum size `A_k(D)` of a length-`k` injective-projection `D`-Sperner code. -/
def injectiveSpernerMax {V : Type*} [Fintype V] (D : DiGraph V) (k : ℕ) : ℕ :=
  Finset.univ.sup (fun C : Finset (Fin k → V) => if IsInjectiveSpernerCode D k C then C.card else 0)

/-- An injective-projection `D`-Sperner code whose coordinate alphabets are pairwise disjoint. -/
def IsDisjointInjectiveSpernerCode {V : Type*} (D : DiGraph V) (k : ℕ)
    (C : Finset (Fin k → V)) : Prop :=
  IsInjectiveSpernerCode D k C ∧
    ∀ (i j : Fin k), i ≠ j → ∀ x ∈ C, ∀ y ∈ C, x i ≠ y j

/-- Maximum size `d_k(D)` of a length-`k` disjoint-alphabet injective `D`-Sperner code. -/
def disjointInjectiveSpernerMax {V : Type*} [Fintype V] (D : DiGraph V) (k : ℕ) : ℕ :=
  Finset.univ.sup (fun C : Finset (Fin k → V) =>
    if IsDisjointInjectiveSpernerCode D k C then C.card else 0)

/-- Least blocklength `s(D) ∈ ℕ∞` admitting a full-alphabet injective code (`A_k(D) = |V|`). -/
def fullAlphabetLength {V : Type*} [Fintype V] (D : DiGraph V) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ m : ℕ, 1 ≤ m ∧ k = (m : ℕ∞) ∧ injectiveSpernerMax D m = Fintype.card V }

/-- Maximum order `S(D)` of a self-converse induced subdigraph of `D`. -/
def maxSelfConverseOrder {V : Type*} [Fintype V] (D : DiGraph V) : ℕ :=
  Finset.univ.sup (fun S : Finset V =>
    if ∃ e : S ≃ S, IsDiGraphIso (inducedSubdigraph D S) (revDiGraph (inducedSubdigraph D S)) e
    then S.card else 0)

/-! ### Fitting matrices, fooling matrices, weights, and acyclic subdigraphs -/

/-- `M` fits `D` over field `F`: nonzero diagonal and `M u v = 0` whenever `u → v`. -/
def IsFittingMatrix {V F : Type*} [Zero F] (D : DiGraph V) (M : Matrix V V F) : Prop :=
  (∀ v, M v v ≠ 0) ∧ (∀ u v, D.edge u v → M u v = 0)

/-- Fitting rank `fr_F(D)` (minimum rank of a matrix over `F` fitting `D`). -/
def fittingRank {V F : Type*} [Fintype V] [Field F] (D : DiGraph V) : ℕ :=
  sInf { r : ℕ | ∃ M : Matrix V V F, IsFittingMatrix D M ∧ M.rank = r }

/-- A fooling matrix over `F`: nonzero diagonal and `M u v * M v u = 0` for `u ≠ v`. -/
def IsFoolingMatrix {V F : Type*} [MulZeroClass F] (M : Matrix V V F) : Prop :=
  (∀ v, M v v ≠ 0) ∧ (∀ u v, u ≠ v → M u v * M v u = 0)

/-- Row weight of row `u` in `M`. -/
def rowWeight {V F : Type*} [Fintype V] [Zero F] (M : Matrix V V F) (u : V) : ℕ :=
  (Finset.univ.filter (fun v => M u v ≠ 0)).card

/-- Column weight of column `v` in `M`. -/
def colWeight {V F : Type*} [Fintype V] [Zero F] (M : Matrix V V F) (v : V) : ℕ :=
  (Finset.univ.filter (fun u => M u v ≠ 0)).card

/-- Maximum row weight `W_+(M)`. -/
def maxRowWeight {V F : Type*} [Fintype V] [Zero F] (M : Matrix V V F) : ℕ :=
  Finset.univ.sup (rowWeight M)

/-- Maximum column weight `W_-(M)`. -/
def maxColWeight {V F : Type*} [Fintype V] [Zero F] (M : Matrix V V F) : ℕ :=
  Finset.univ.sup (colWeight M)

/-- Sparse-packing exponent `θ_M = 2 ln(m / r) / ln(W_+ W_-)`. -/
def packingExponent {V F : Type*} [Fintype V] [Field F] (M : Matrix V V F) : ℝ :=
  (2 * Real.log ((Fintype.card V : ℝ) / (M.rank : ℝ))) /
    Real.log ((maxRowWeight M : ℝ) * (maxColWeight M : ℝ))

/-- Support oriented graph `G(M)` of a fooling matrix `M`: `u → v` iff `u ≠ v` and `M u v ≠ 0`. -/
def supportDiGraph {V F : Type*} [Zero F] (M : Matrix V V F) : DiGraph V where
  edge u v := u ≠ v ∧ M u v ≠ 0
  irrefl _ h := h.1 rfl

/-- A digraph `D` is acyclic iff it admits a topological ordering into `ℕ`. -/
def IsAcyclic {V : Type*} (D : DiGraph V) : Prop :=
  ∃ ord : V → ℕ, ∀ u v, D.edge u v → ord u < ord v

/-- Maximum order `α_acyc(D)` of an acyclic induced subdigraph of `D`. -/
def alphaAcyc {V : Type*} [Fintype V] (D : DiGraph V) : ℕ :=
  Finset.univ.sup (fun S : Finset V => if IsAcyclic (inducedSubdigraph D S) then S.card else 0)

/-- A `k`-dicoloring of `D`: every color class induces an acyclic subdigraph. -/
def IsDicoloring {V : Type*} [Fintype V] (D : DiGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ col : Fin k, IsAcyclic (inducedSubdigraph D (Finset.univ.filter (fun v => c v = col)))

/-- Dichromatic number `χ→(D)`. -/
def dichromaticNumber {V : Type*} [Fintype V] (D : DiGraph V) : ℕ :=
  sInf { k : ℕ | ∃ c : V → Fin k, IsDicoloring D k c }

/-! ### Information-theoretic functions and uniform random tournament probability -/

/-- Binary entropy in nats `h(p) = -p ln p - (1-p) ln(1-p)`. -/
def binaryEntropyNat (p : ℝ) : ℝ :=
  -(p * Real.log p) - ((1 - p) * Real.log (1 - p))

/-- Binary KL divergence `ψ(δ) = D(Bern(1/2 + δ) ‖ Bern(1/2))` in nats. -/
def psiKL (δ : ℝ) : ℝ :=
  Real.log 2 + (1 / 2 + δ) * Real.log (1 / 2 + δ) + (1 / 2 - δ) * Real.log (1 / 2 - δ)

/-- Type of orientation bit-vectors on `n` vertices (matching `Problems.SpernerCapacityDirectedGraphs`). -/
abbrev TournamentBits (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 } → Bool

/-- Exact probability of an event `P` under the uniform random tournament `T_n`. -/
def randomTournamentProb (n : ℕ) (P : TournamentBits n → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card (TournamentBits n) : ℝ)

/-- Exact expectation of `f` under the uniform random tournament `T_n`. -/
def randomTournamentExpect (n : ℕ) (f : TournamentBits n → ℝ) : ℝ :=
  (∑ ori : TournamentBits n, f ori) / (Fintype.card (TournamentBits n) : ℝ)

/-- Exact variance of `f` under the uniform random tournament `T_n`. -/
def randomTournamentVar (n : ℕ) (f : TournamentBits n → ℝ) : ℝ :=
  randomTournamentExpect n (fun ori => (f ori - randomTournamentExpect n f) ^ 2)

/-- Exact Hamming distance between two orientation bit-vectors. -/
def tournamentHammingDist {n : ℕ} (x y : TournamentBits n) : ℕ :=
  (Finset.univ.filter (fun e => x e ≠ y e)).card

/-- Bitwise complement of an orientation vector (corresponds to `T^rev`). -/
def revBits {n : ℕ} (ori : TournamentBits n) : TournamentBits n :=
  fun e => !(ori e)

theorem tournamentOfBits_revBits (n : ℕ) (ori : TournamentBits n) :
    tournamentOfBits n (revBits ori) = revDiGraph (tournamentOfBits n ori) := by
  cases h1 : tournamentOfBits n (revBits ori)
  cases h2 : revDiGraph (tournamentOfBits n ori)
  congr 1
  funext u v
  have hu : (tournamentOfBits n (revBits ori)).edge u v = (revDiGraph (tournamentOfBits n ori)).edge u v := by
    simp only [tournamentOfBits, revDiGraph, revBits]
    by_cases hlt : u < v
    · have hgt : ¬ v < u := not_lt.mpr hlt.le
      simp [hlt, hgt]
    · by_cases hgt : v < u
      · simp [hlt, hgt]
      · simp [hlt, hgt]
  rw [h1, h2] at hu
  exact hu

/-! ### Schatten-`p` fitting number and `d`-block fitting matrices -/

/-- Singular values of a complex square matrix `M` as `√(λ_i(Mᴴ M))`. -/
def singularValues {V : Type*} [Fintype V] (M : Matrix V V ℂ) : V → ℝ :=
  fun i => Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- Schatten-`p` quasi-norm sum `∑_i σ_i(M)^p`. -/
def schattenSum {V : Type*} [Fintype V] (p : ℝ) (M : Matrix V V ℂ) : ℝ :=
  ∑ i : V, (singularValues M i) ^ p

/-- Admissible complex matrix for `sf_p(D)`: `‖M v v‖ ≥ 1` and `M u v = 0` on arcs `u → v`. -/
def IsSchattenAdmissible {V : Type*} (D : DiGraph V) (M : Matrix V V ℂ) : Prop :=
  (∀ v, 1 ≤ ‖M v v‖) ∧ (∀ u v, D.edge u v → M u v = 0)

/-- Schatten-`p` fitting number `sf_p(D)`. -/
def schattenFittingNumber {V : Type*} [Fintype V] (D : DiGraph V) (p : ℝ) : ℝ :=
  sInf { s : ℝ | ∃ M : Matrix V V ℂ, IsSchattenAdmissible D M ∧ s = schattenSum p M }

/-- A `d`-block fitting matrix of `D` over field `F`: diagonal blocks are `I_d`,
    and `(x, y)`-block vanishes whenever `D.edge x y`. -/
def IsBlockFittingMatrix {V F : Type*} [Zero F] [One F] (D : DiGraph V) (d : ℕ)
    (M : Matrix (V × Fin d) (V × Fin d) F) : Prop :=
  (∀ x (a b : Fin d), M (x, a) (x, b) = if a = b then 1 else 0) ∧
  (∀ x y, D.edge x y → ∀ a b : Fin d, M (x, a) (y, b) = 0)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
