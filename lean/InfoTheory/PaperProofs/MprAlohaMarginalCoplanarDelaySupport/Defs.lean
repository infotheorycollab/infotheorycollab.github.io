import Mathlib
import Lean.Util.CollectAxioms

/-!
# Core Definitions for Multipacket-Reception Slotted ALOHA

This module defines the fundamental mathematical objects of the paper
*"When Is Slotted ALOHA With Multipacket Reception Optimal?"*:
- $N$-user MPR channels `{q_{R | S}}` on `Fin N`,
- Marginal success probabilities `q_{i | S}` and throughput vertices `v(S)`,
- The centralized MAC capacity region `C = conv {v(S) : S ⊆ M}`,
- Interference monotonicity and full sample-path stochastic dominance,
- The pairwise MPR parameter `D_{ij}`,
- The linear forms `L_i(λ) = ∑_j a_{ij} λ_j` and conditions **(A)** and **(B)**,
- The set `V_N` of MAC-optimal marginal vectors,
- The discrete-time queue evolution and ALOHA stability region interface.
-/

noncomputable section

open scoped BigOperators
open Set Finset

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 1. MPR Channels, Marginals, and Capacity Region -/

/-- An $N$-user multipacket reception (MPR) channel specifies, for each transmitting set
    `S : Finset (Fin N)`, a probability distribution `q S` over reception subsets `R ⊆ S`. -/
structure MprChannel (N : ℕ) where
  /-- `q S R` is the probability `q_{R | S}` that `R` is decoded when `S` transmits. -/
  q : Finset (Fin N) → Finset (Fin N) → ℝ
  /-- Nonnegativity of reception probabilities. -/
  nonneg : ∀ S R, 0 ≤ q S R
  /-- Support contained in `S`: if `¬ R ⊆ S` then `q S R = 0`. -/
  support : ∀ S R, ¬ R ⊆ S → q S R = 0
  /-- Normalization: `∑_{R ⊆ S} q_{R | S} = 1`. -/
  sum_one : ∀ S, ∑ R ∈ S.powerset, q S R = 1

namespace MprChannel

variable {N : ℕ} (C : MprChannel N)

/-- Marginal success probability `q_{i | S} = ∑_{R ⊆ S, i ∈ R} q_{R | S}`. -/
def marginal (S : Finset (Fin N)) (i : Fin N) : ℝ :=
  ∑ R ∈ S.powerset.filter (fun R => i ∈ R), C.q S R

lemma marginal_nonneg (S : Finset (Fin N)) (i : Fin N) : 0 ≤ C.marginal S i :=
  Finset.sum_nonneg fun R _ => C.nonneg S R

lemma marginal_le_one (S : Finset (Fin N)) (i : Fin N) : C.marginal S i ≤ 1 := by
  calc C.marginal S i
      ≤ ∑ R ∈ S.powerset, C.q S R :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun R _ _ => C.nonneg S R)
    _ = 1 := C.sum_one S

lemma marginal_eq_zero_of_not_mem {S : Finset (Fin N)} {i : Fin N} (hi : i ∉ S) :
    C.marginal S i = 0 := by
  apply Finset.sum_eq_zero
  intro R hR
  simp only [Finset.mem_filter, Finset.mem_powerset] at hR
  exact absurd (hR.1 hR.2) hi

/-- Throughput vertex `v(S) ∈ ℝ^N` with `v(S)_i = q_{i | S}` for `i ∈ S` and `0` otherwise. -/
def vertex (S : Finset (Fin N)) : Fin N → ℝ :=
  fun i => if i ∈ S then C.marginal S i else 0

lemma vertex_eq_marginal (S : Finset (Fin N)) (i : Fin N) :
    C.vertex S i = C.marginal S i := by
  unfold vertex
  split_ifs with h
  · rfl
  · exact (C.marginal_eq_zero_of_not_mem h).symm

lemma vertex_nonneg (S : Finset (Fin N)) (i : Fin N) : 0 ≤ C.vertex S i := by
  rw [vertex_eq_marginal]
  exact C.marginal_nonneg S i

lemma vertex_empty : C.vertex ∅ = 0 := by
  ext i
  simp [vertex]

/-- Centralized MAC capacity region `C = conv {v(S) : S ⊆ M}`. -/
def capacityRegion : Set (Fin N → ℝ) :=
  convexHull ℝ (Set.range C.vertex)

/-- Capacity region restricted to a subset `U ⊆ M`. -/
def subCapacityRegion (U : Finset (Fin N)) : Set (Fin N → ℝ) :=
  convexHull ℝ (C.vertex '' {T : Finset (Fin N) | T ⊆ U})

/-- Strictly positive marginals: `q_{i | S} > 0` for all `i ∈ S`. -/
def StrictlyPositiveMarginals : Prop :=
  ∀ S : Finset (Fin N), ∀ i ∈ S, 0 < C.marginal S i

/-- Interference monotonicity (Definition 1): `q_{i | S'} ≤ q_{i | S}` whenever `i ∈ S ⊆ S'`. -/
def InterferenceMonotone : Prop :=
  ∀ ⦃S S' : Finset (Fin N)⦄, S ⊆ S' → ∀ i ∈ S, C.marginal S' i ≤ C.marginal S i

/-- Strict interference monotonicity: `q_{i | S'} < q_{i | S}` whenever `i ∈ S ⊂ S'`. -/
def StrictlyInterferenceMonotone : Prop :=
  ∀ ⦃S S' : Finset (Fin N)⦄, S ⊂ S' → ∀ i ∈ S, C.marginal S' i < C.marginal S i

/-- An upper set `I` on the Boolean lattice `2^S`: closed under supersets within `S`. -/
def IsUpperSetOn (S : Finset (Fin N)) (I : Finset (Finset (Fin N))) : Prop :=
  (∀ R ∈ I, R ⊆ S) ∧ (∀ R ∈ I, ∀ R', R ⊆ R' → R' ⊆ S → R' ∈ I)

/-- Probability that the restricted reception `R_{S'} ∩ S` lies in `I`. -/
def restrictedProb (S' S : Finset (Fin N)) (I : Finset (Finset (Fin N))) : ℝ :=
  ∑ R ∈ S'.powerset.filter (fun R => R ∩ S ∈ I), C.q S' R

/-- Stochastic dominance on `2^S`: `R'_{S'} ∩ S ≤_st R_S`. -/
def StochDomRestricted (C' : MprChannel N) (S' S : Finset (Fin N)) : Prop :=
  ∀ I : Finset (Finset (Fin N)), IsUpperSetOn S I →
    C'.restrictedProb S' S I ≤ C.restrictedProb S S I

/-- Stochastic dominance `R'_S ≤_st R_S` for two channels on the same transmitting set `S`. -/
def StochDom (C' C : MprChannel N) : Prop :=
  ∀ S : Finset (Fin N), StochDomRestricted C C' S S

/-- Full sample-path stochastic dominance (Definition 1):
    `R_{S'} ∩ S ≤_st R_S` for all `S ⊆ S'`. -/
def FullStochDom : Prop :=
  ∀ ⦃S S' : Finset (Fin N)⦄, S ⊆ S' → StochDomRestricted C C S' S

lemma fullStochDom_imp_interferenceMonotone (h : C.FullStochDom) :
    C.InterferenceMonotone := by
  intro S S' hSS' i hi
  let I : Finset (Finset (Fin N)) := S.powerset.filter (fun R => i ∈ R)
  have hI : IsUpperSetOn S I := by
    refine ⟨?_, ?_⟩
    · intro R hR
      simp only [I, Finset.mem_filter, Finset.mem_powerset] at hR
      exact hR.1
    · intro R hR R' hRR' hR'S
      simp only [I, Finset.mem_filter, Finset.mem_powerset] at hR ⊢
      exact ⟨hR'S, hRR' hR.2⟩
  have hle := h hSS' I hI
  have hLHS : C.restrictedProb S' S I = C.marginal S' i := by
    unfold restrictedProb marginal
    congr 1
    ext R
    simp only [I, Finset.mem_filter, Finset.mem_powerset, Finset.mem_inter]
    constructor
    · rintro ⟨hRS', _, hiR, _⟩
      exact ⟨hRS', hiR⟩
    · rintro ⟨hRS', hiR⟩
      exact ⟨hRS', Finset.inter_subset_right, hiR, hi⟩
  have hRHS : C.restrictedProb S S I = C.marginal S i := by
    unfold restrictedProb marginal
    congr 1
    ext R
    simp only [I, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hRS, hmem⟩
      rw [Finset.inter_eq_left.mpr hRS] at hmem
      exact hmem
    · rintro ⟨hRS, hiR⟩
      rw [Finset.inter_eq_left.mpr hRS]
      exact ⟨hRS, hRS, hiR⟩
  linarith

end MprChannel

/-! ### 2. Marginal Vectors, Matrix `A = (a_{ij})`, Linear Forms `L_i`, and `V_N` -/

/-- A marginal-only reception profile `q_{i | S}` indexed by `(S, i)` with `i ∈ S`.
    This is used in Theorems 4–5 where only marginals enter. -/
structure MarginalProfile (N : ℕ) where
  /-- Marginal success probability `q_{i | S}`. -/
  q : Finset (Fin N) → Fin N → ℝ
  /-- Strictly positive on `i ∈ S`. -/
  pos : ∀ S : Finset (Fin N), ∀ i ∈ S, 0 < q S i
  /-- Upper bound `≤ 1`. -/
  le_one : ∀ S : Finset (Fin N), ∀ i ∈ S, q S i ≤ 1
  /-- Zero outside `S`. -/
  zero_of_not_mem : ∀ S : Finset (Fin N), ∀ i, i ∉ S → q S i = 0
  /-- Interference monotonicity: `q_{i | S'} ≤ q_{i | S}` for `i ∈ S ⊆ S'`. -/
  mono : ∀ ⦃S S' : Finset (Fin N)⦄, S ⊆ S' → ∀ i ∈ S, q S' i ≤ q S i

namespace MarginalProfile

variable {N : ℕ} (P : MarginalProfile N)

/-- Extract the `MarginalProfile` from an `MprChannel` with strictly positive
    monotone marginals. -/
def ofChannel (C : MprChannel N) (hpos : C.StrictlyPositiveMarginals)
    (hmono : C.InterferenceMonotone) : MarginalProfile N where
  q := C.marginal
  pos := hpos
  le_one := fun S i _ => C.marginal_le_one S i
  zero_of_not_mem := fun _ _ hi => C.marginal_eq_zero_of_not_mem hi
  mono := hmono

/-- Throughput vertex `v(S) ∈ ℝ^N`. -/
def vertex (S : Finset (Fin N)) : Fin N → ℝ :=
  fun i => P.q S i

/-- Centralized capacity region `C^{(U)} = conv {v(T) : T ⊆ U}`. -/
def subCapacityRegion (U : Finset (Fin N)) : Set (Fin N → ℝ) :=
  convexHull ℝ (P.vertex '' {T : Finset (Fin N) | T ⊆ U})

/-- Full capacity region `C = conv {v(S) : S ⊆ M}`. -/
def capacityRegion : Set (Fin N → ℝ) :=
  convexHull ℝ (Set.range P.vertex)

/-- Pairwise MPR parameter `D_{ij} = q_{i|{i,j}}/q_{i|{i}} + q_{j|{i,j}}/q_{j|{j}}`. -/
def D_pair (i j : Fin N) : ℝ :=
  P.q {i, j} i / P.q {i} i + P.q {i, j} j / P.q {j} j

/-- The `N × N` matrix `A = (a_{ij})` from eq. (eq:aij-def). -/
def aMat (i j : Fin N) : ℝ :=
  if i = j then
    1 / P.q {i} i
  else
    (P.q {i} i - P.q {i, j} i) / (P.q {i} i * P.q {i, j} j)

lemma aMat_diag (i : Fin N) : P.aMat i i = 1 / P.q {i} i := by
  simp [aMat]

lemma aMat_offdiag {i j : Fin N} (hij : i ≠ j) :
    P.aMat i j = (P.q {i} i - P.q {i, j} i) / (P.q {i} i * P.q {i, j} j) := by
  simp [aMat, hij]

lemma aMat_diag_pos (i : Fin N) : 0 < P.aMat i i := by
  rw [aMat_diag]
  exact div_pos one_pos (P.pos {i} i (Finset.mem_singleton_self i))

lemma aMat_diag_ge_one (i : Fin N) : 1 ≤ P.aMat i i := by
  rw [aMat_diag, one_le_div (P.pos {i} i (Finset.mem_singleton_self i))]
  exact P.le_one {i} i (Finset.mem_singleton_self i)

lemma aMat_nonneg (i j : Fin N) : 0 ≤ P.aMat i j := by
  by_cases hij : i = j
  · subst hij; exact le_of_lt (P.aMat_diag_pos i)
  · rw [aMat_offdiag P hij]
    apply div_nonneg
    · have hsub : ({i} : Finset (Fin N)) ⊆ {i, j} := by
        intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
      linarith [P.mono hsub i (Finset.mem_singleton_self i)]
    · exact mul_nonneg (le_of_lt (P.pos {i} i (Finset.mem_singleton_self i)))
        (le_of_lt (P.pos {i, j} j (by simp)))

/-- The linear form `L_i(λ) = ∑_j a_{ij} λ_j`. -/
def L (i : Fin N) (lam : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, P.aMat i j * lam j

lemma L_vertex (i : Fin N) (S : Finset (Fin N)) :
    P.L i (P.vertex S) = ∑ j ∈ S, P.aMat i j * P.q S j := by
  unfold L vertex
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  intro j _ hj
  rw [P.zero_of_not_mem S j hj, mul_zero]

lemma L_singleton_self (i : Fin N) : P.L i (P.vertex {i}) = 1 := by
  rw [L_vertex, Finset.sum_singleton, aMat_diag]
  have hpos := ne_of_gt (P.pos {i} i (Finset.mem_singleton_self i))
  field_simp

lemma L_pair_self {i j : Fin N} (hij : i ≠ j) : P.L i (P.vertex {i, j}) = 1 := by
  rw [L_vertex, Finset.sum_pair hij, aMat_diag, aMat_offdiag P hij]
  have h1 := ne_of_gt (P.pos {i} i (Finset.mem_singleton_self i))
  have h2 := ne_of_gt (P.pos {i, j} j (by simp))
  field_simp
  ring

lemma L_singleton_other_le_one_iff {i j : Fin N} (hij : i ≠ j) :
    P.L i (P.vertex {j}) ≤ 1 ↔ 1 ≤ P.D_pair i j := by
  rw [L_vertex, Finset.sum_singleton, aMat_offdiag P hij, D_pair]
  have hpi : 0 < P.q {i} i := P.pos {i} i (Finset.mem_singleton_self i)
  have hpj : 0 < P.q {j} j := P.pos {j} j (Finset.mem_singleton_self j)
  have hpij : 0 < P.q {i, j} j := P.pos {i, j} j (by simp)
  rw [div_mul_eq_mul_div, div_le_one (mul_pos hpi hpij)]
  constructor <;> intro h
  · have h1 : P.q {i} i * P.q {j} j ≤
        P.q {i, j} i * P.q {j} j + P.q {i} i * P.q {i, j} j := by nlinarith
    have h2 : (P.q {i, j} i * P.q {j} j + P.q {i} i * P.q {i, j} j) /
        (P.q {i} i * P.q {j} j) =
        P.q {i, j} i / P.q {i} i + P.q {i, j} j / P.q {j} j := by
      field_simp
    rw [← h2, one_le_div (mul_pos hpi hpj)]
    exact h1
  · have h2 : (P.q {i, j} i * P.q {j} j + P.q {i} i * P.q {i, j} j) /
        (P.q {i} i * P.q {j} j) =
        P.q {i, j} i / P.q {i} i + P.q {i, j} j / P.q {j} j := by
      field_simp
    rw [← h2, one_le_div (mul_pos hpi hpj)] at h
    nlinarith

lemma L_singleton_other_eq_one_iff {i j : Fin N} (hij : i ≠ j) :
    P.L i (P.vertex {j}) = 1 ↔ P.D_pair i j = 1 := by
  rw [L_vertex, Finset.sum_singleton, aMat_offdiag P hij, D_pair]
  have hpi : 0 < P.q {i} i := P.pos {i} i (Finset.mem_singleton_self i)
  have hpj : 0 < P.q {j} j := P.pos {j} j (Finset.mem_singleton_self j)
  have hpij : 0 < P.q {i, j} j := P.pos {i, j} j (by simp)
  have hpi' := ne_of_gt hpi
  have hpj' := ne_of_gt hpj
  have hpij' := ne_of_gt hpij
  constructor <;> intro h
  · have h1 : (P.q {i} i - P.q {i, j} i) * P.q {j} j = P.q {i} i * P.q {i, j} j := by
      have := (div_eq_one_iff_eq (ne_of_gt (mul_pos hpi hpij))).mp
        (by rwa [← div_mul_eq_mul_div])
      exact this
    field_simp
    linarith
  · have h1 : P.q {i, j} i * P.q {j} j + P.q {i, j} j * P.q {i} i = P.q {i} i * P.q {j} j := by
      have := h
      field_simp at this
      linarith
    field_simp
    linarith

/-- Condition **(A)** (Coplanarity): `L_i(v(S)) = 1` for all `i ∈ S`. -/
def CondA : Prop :=
  ∀ S : Finset (Fin N), ∀ i ∈ S, P.L i (P.vertex S) = 1

/-- Condition **(B)** (Non-Violation): `L_i(v(S)) ≤ 1` for all `i ∉ S`. -/
def CondB : Prop :=
  ∀ S : Finset (Fin N), ∀ i, i ∉ S → P.L i (P.vertex S) ≤ 1

/-- The polytope `P^{(U)} = {x ∈ ℝ_+^N : x_j = 0 for j ∉ U, L_j(x) ≤ 1 for j ∈ U}`. -/
def polytope (U : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ (∀ j, j ∉ U → x j = 0) ∧ (∀ j ∈ U, P.L j x ≤ 1)}

/-- The Lyapunov function `V(q) = max_i L_i(q)` (for `N ≥ 1`). -/
def lyapV [NeZero N] (q : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => P.L i q)

end MarginalProfile

/-! ### 3. Abstract Polyhedron Definition -/

/-- A set `S ⊆ ℝ^N` is a (finite) polyhedron if it is the intersection of finitely many
    closed half-spaces `{x : ∑_j c_{k,j} x_j ≤ b_k}`. -/
def IsPolyhedron {N : ℕ} (S : Set (Fin N → ℝ)) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin N → ℝ) (b : Fin m → ℝ),
    S = {x | ∀ k : Fin m, (∑ j : Fin N, c k j * x j) ≤ b k}

/-- Every convex hull of finitely many points in `ℝ^N` is convex. -/
lemma convex_capacityRegion {N : ℕ} (C : MprChannel N) :
    Convex ℝ C.capacityRegion :=
  convex_convexHull ℝ _

/-! ### 4. Queue Evolution (Sample-Path Recursion) -/

/-- One-step sample-path queue evolution `Q_i(t+1) = Q_i(t) - D_i(t) + A_i(t)`
    where `D_i(t) = 1` iff `i ∈ R(t)`. -/
def queueStep {N : ℕ} (Q : Fin N → ℕ) (R : Finset (Fin N)) (A : Fin N → ℕ) : Fin N → ℕ :=
  fun i => Q i - (if i ∈ R then 1 else 0) + A i

open Lean Elab Command in
run_cmd do
  for declaration in #[
      ``MprChannel.marginal_nonneg, ``MprChannel.marginal_le_one,
      ``MprChannel.marginal_eq_zero_of_not_mem, ``MprChannel.vertex_eq_marginal,
      ``MprChannel.vertex_nonneg, ``MprChannel.vertex_empty,
      ``MprChannel.fullStochDom_imp_interferenceMonotone,
      ``MarginalProfile.aMat_diag, ``MarginalProfile.aMat_offdiag,
      ``MarginalProfile.aMat_diag_pos, ``MarginalProfile.aMat_diag_ge_one,
      ``MarginalProfile.aMat_nonneg, ``MarginalProfile.L_vertex,
      ``MarginalProfile.L_singleton_self, ``MarginalProfile.L_pair_self,
      ``MarginalProfile.L_singleton_other_le_one_iff,
      ``MarginalProfile.L_singleton_other_eq_one_iff, ``convex_capacityRegion] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
