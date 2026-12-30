import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Cited External Literature Inputs (Zero Custom Axioms)

Per §1.6 of the Manuscript Protocol, published external textbook theorems cited in
`main.tex` are packaged here as explicit hypothesis structures (never `axiom`s),
so that every exported theorem depends solely on `[propext, Classical.choice, Quot.sound]`.

External sources represented:
- Lovász (1979), *IEEE Trans. Inf. Theory* 25(1), Thms. 3, 4, 8 (primal/dual SDP
  and vertex-transitivity `ϑ(G) ϑ(Gᶜ) = |V|`).
- Delsarte (1973), *Philips Res. Rep. Suppl.* No. 10, §4.2 (Johnson and Hamming
  Bose–Mesner eigenspace diagonalizations).
- Haemers (1979) & Bukh–Cox (2019) (scalar and block-fitting rank bounds on `Θ(G)`).
- Prime Number Theorem (existence of primes in short relative intervals `(1 ± ε) x`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory

/-- Lovász (1979, Thm. 8) vertex-transitivity identity `ϑ(G) ϑ(Gᶜ) = |V|` for
generalized Johnson and Hamming graphs, and general bound `ϑ(G) ϑ(Gᶜ) ≥ |V|`. -/
structure LovaszComplementBounds : Prop where
  general_prod : ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (Fintype.card V : ℝ) ≤ lovaszTheta G * lovaszTheta Gᶜ
  johnson_vt : ∀ (r k : ℕ) (D : Finset ℕ),
    lovaszTheta (johnsonGraph r k D) * lovaszTheta (johnsonGraph r k D)ᶜ =
      (Nat.choose r k : ℝ)
  hamming_vt : ∀ (k q : ℕ) (D : Finset ℕ),
    lovaszTheta (hammingGraph k q D) * lovaszTheta (hammingGraph k q D)ᶜ =
      ((q : ℝ) ^ k)

/-- Delsarte (1973, §4.1.1) + Lovász (1979, Thms. 3–4) primal/dual SDP certificates
in the Hamming scheme `H(k, q, D)` and binary Krawtchouk scheme `H(k, 2, D)`. -/
structure HammingSchemeSDP : Prop where
  /-- Binary Krawtchouk primal certificate: if `d ∈ D` is positive and
  `1 + c P_d(t) ≥ 0` for all `0 ≤ t ≤ k`,
  then `ϑ(H(k,2,D)ᶜ) ≥ 1 + c`. -/
  binary_krawtchouk_primal :
    ∀ (k d : ℕ) (D : Finset ℕ) (c : ℝ),
      d ∈ D → 0 < d → d ≤ k → 0 ≤ c →
      (∀ t ≤ k, 0 ≤ 1 + c * krawtchouk k d t) →
      1 + c ≤ lovaszTheta (hammingGraph k 2 D)ᶜ
  /-- General Hamming primal PSD certificate with `b_0 = 1`, `d_0 = 0`,
  positive `d_i ∈ D` for `i ≥ 1`, and `∑ b_i F_{d_i}(s) ≥ 0` for all `0 ≤ s ≤ k`.
  Only the initial term contributes to the trace, so
  `ϑ(H(k,q,D)ᶜ) ≥ ∑ b_i choose k d_i`. -/
  hamming_primal_psd :
    ∀ (k q m : ℕ) (D : Finset ℕ) (d : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℝ),
      2 ≤ q →
      d 0 = 0 → b 0 = 1 →
      (∀ i : Fin (m + 1), i ≠ 0 → d i ∈ D) →
      (∀ i : Fin (m + 1), i ≠ 0 → 0 < d i) →
      (∀ i : Fin (m + 1), d i ≤ k) →
      (∀ s ≤ k, 0 ≤ ∑ i : Fin (m + 1), b i * hammingEig k ((q : ℝ) - 1) (d i) s) →
      (∑ i : Fin (m + 1), b i * (Nat.choose k (d i) : ℝ)) ≤
        lovaszTheta (hammingGraph k q D)ᶜ
  /-- General Hamming dual PSD certificate: if `γ_0 = 1`, `γ_j ≥ 0`, and
  `∑ γ_j F_{t_j}(k - d) = 0` for every `d ∈ D`, then `ϑ(H(k,q,D)ᶜ) ≤ ∑ γ_j choose k t_j`. -/
  hamming_dual_psd :
    ∀ (k q m : ℕ) (D : Finset ℕ) (t : Fin (m + 1) → ℕ) (γ : Fin (m + 1) → ℝ),
      2 ≤ q →
      t 0 = 0 → γ 0 = 1 →
      (∀ j : Fin (m + 1), 0 ≤ γ j ∧ t j ≤ k) →
      (∀ d ∈ D, d ≤ k →
        ∑ j : Fin (m + 1), γ j * hammingEig k ((q : ℝ) - 1) (t j) (k - d) = 0) →
      lovaszTheta (hammingGraph k q D)ᶜ ≤
        ∑ j : Fin (m + 1), γ j * (Nat.choose k (t j) : ℝ)
  /-- Random `S_r`-embedding Jensen transfer from `H(k, q, D)` to `J(kq, k, D)`. -/
  random_embedding_transfer :
    ∀ (k q : ℕ) (D : Finset ℕ), 1 ≤ k → 2 ≤ q →
      lovaszTheta (johnsonGraph (k * q) k D)ᶜ ≤
        ((Nat.choose (k * q) k : ℝ) / ((q : ℝ) ^ k)) * lovaszTheta (hammingGraph k q D)ᶜ

/-- Delsarte (1973, §4.2) + Lovász (1979, Thms. 3–4) primal/dual SDP certificates
in the Johnson scheme `G(r, k, p) = J(r, k, D_p)` for `k = (m + 1)p - 1`. -/
structure JohnsonSchemeSDP : Prop where
  /-- Dual certificate: `y ≥ 0` solving `∑_i P_{t_i, s_j} y_i = -1` gives
  `ϑ(G(r,k,p)ᶜ) ≤ 1 + ∑ y_i`. -/
  johnson_dual :
    ∀ (r p m : ℕ) (y : Fin m → ℝ),
      let k := (m + 1) * p - 1
      2 ≤ p → 1 ≤ m → 2 * k ≤ r →
      (∀ i : Fin m, 0 ≤ y i) →
      (∀ j : Fin m,
        ∑ i : Fin m, normEberlein r k ((i.1 + 1) * p) ((m - j.1) * p) * y i = -1) →
      lovaszTheta (modIntGraph r k p)ᶜ ≤ 1 + ∑ i : Fin m, y i
  /-- Primal certificate: `a` solving `∑_j a_j P_{t, s_j} + 1 ≥ 0` for all `0 ≤ t ≤ k`
  gives `ϑ(G(r,k,p)ᶜ) ≥ 1 + ∑ a_j`. -/
  johnson_primal :
    ∀ (r p m : ℕ) (a : Fin m → ℝ),
      let k := (m + 1) * p - 1
      2 ≤ p → 1 ≤ m → 2 * k ≤ r →
      (∀ t ≤ k, 0 ≤ 1 + ∑ j : Fin m, a j * normEberlein r k t ((m - j.1) * p)) →
      1 + ∑ j : Fin m, a j ≤ lovaszTheta (modIntGraph r k p)ᶜ

/-- Haemers (1979) and Bukh–Cox (2019) fitting-matrix upper bounds on Shannon capacity,
together with Alon's (1998) standard polynomial/binomial rank upper bounds. -/
structure HaemersAlonBounds : Prop where
  /-- Scalar fitting bound: `Θ(G) ≤ minrank_F(G)` (Haemers 1979). -/
  shannon_le_minrank :
    ∀ {V : Type} [Fintype V] (F : Type) [Field F] (G : SimpleGraph V),
      shannonCapacity G ≤ (minrank F G : ℝ)
  /-- Block-fitting bound: `Θ(G) ≤ rank_F(M) / b` (Bukh–Cox 2019). -/
  shannon_le_block_rank :
    ∀ {V : Type} [Fintype V] (F : Type) [Field F] (G : SimpleGraph V)
      (b : ℕ) (hb : 0 < b) (M : Matrix (V × Fin b) (V × Fin b) F),
      IsBlockFittingMatrix G F b M →
      shannonCapacity G ≤ (M.rank : ℝ) / (b : ℝ)
  /-- Induced-subgraph monotonicity of `minrank`. -/
  minrank_induced_le :
    ∀ {V : Type} [Fintype V] (F : Type) [Field F] (G : SimpleGraph V) (W : Finset V),
      minrank F (inducedSubgraph G W) ≤ minrank F G
  /-- Inclusion-matrix rank bound for binomial fitting matrices: if `M_{U,V} = choose |U∩V| d`
  fits `G` over `F`, then `minrank_F(G) ≤ choose r d` (Alon 1998, §3). -/
  binomial_fitting_minrank_le :
    ∀ (r k p d : ℕ) (F : Type) [Field F],
      d ≤ k → 2 * k ≤ r →
      (∀ t ≤ k, t < k → ¬ p ∣ (k - t) → ((Nat.choose t d : ℕ) : F) = 0) →
      ((Nat.choose k d : ℕ) : F) ≠ 0 →
      minrank F (modIntGraph r k p) ≤ Nat.choose r d
  /-- Hamming restriction of binomial fitting matrix: `minrank_{F_p}(H(k, q, D_p)) ≤ choose (k*q) (p-1)`. -/
  hamming_binomial_minrank_le :
    ∀ (k q p : ℕ) [Fact (Nat.Prime p)], 1 ≤ k → 2 ≤ q → p ∣ (k + 1) →
      minrank (ZMod p) (hammingGraph k q (modDistSet k p)) ≤ Nat.choose (k * q) (p - 1)
  /-- Alon's rational polynomial fitting bound for `G(r, k, p)ᶜ` (Alon 1998, §3):
  for `k = p*q - 1`, `minrank_ℚ(G(r,k,p)ᶜ) ≤ ∑_{i=0}^{q-1} choose r i`. -/
  alon_complement_minrank_le :
    ∀ (r p q : ℕ), 2 ≤ p → 1 ≤ q → 2 * (p * q - 1) ≤ r →
      minrank ℚ (modIntGraph r (p * q - 1) p)ᶜ ≤
        ∑ i ∈ Finset.range q, Nat.choose r i

/-- Prime Number Theorem in short relative intervals: for every `ε > 0`, for all sufficiently
large real `x`, there exists a prime `p` with `(1 - ε) x ≤ p ≤ (1 + ε) x`. -/
structure PNTPrimeChoice : Prop where
  exists_prime_near :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ (1 - ε) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ (1 + ε) * x

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct
