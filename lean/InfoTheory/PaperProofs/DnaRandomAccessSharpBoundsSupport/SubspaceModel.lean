import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Projective Random-Access Model, Möbius Identity, Innovation Chains, and Projection Residual

Formalizes:
- Core finite-field projective space `ProjLine F k`, full-rank column laws `ProjDist F k`,
  occupation times `occTime P V` (`S_V`), and expected recovery time `expTau P i` (`E[τ_i(P)]`).
- **Theorem 2(1) (`thm:A4-upper`)**: General-`k` subspace-lattice Möbius identity (eq. (11)),
  via Cauchy's `q`-binomial theorem and subspace counting.
- **Theorem 3(1) (`thm:A4-lower`)**: Positive-term ordered-basis innovation-chain identity
  (eqs. (14)--(15)).
- **Proposition 1 (`prop:proj-residual`)**: Simultaneous-recovery event equivalence on a common
  clock, `R_avg(P)` identities (eq. (22)), universal bound `R_avg(P) ≥ 2(1 - W_1)/(k(k-1))`,
  two-line proof of `A_2 ≥ 2√2 - 1`, and asymptotic upper bound `R_avg(G_k) ≤ (1 - W_1) T*_avg + o(1)`
  with equality characterization (eq. (23)).
-/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset BigOperators

section QBinomial

/-- Gaussian `q`-binomial coefficient `[n choose k]_q` defined by Pascal's `q`-recurrence. -/
def qBinom (q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k

lemma qBinom_self (q : ℝ) : ∀ n, qBinom q n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [qBinom, qBinom_self q n]
    have h0 : ∀ m k, m < k → qBinom q m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k' => rfl
      | succ m ih =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
          simp only [qBinom, ih (k' + 1) (by omega), ih k' (by omega), mul_zero, add_zero]
    rw [h0 n (n + 1) (by omega), mul_zero, zero_add]

lemma qBinom_eq_zero_of_lt (q : ℝ) : ∀ {n k}, n < k → qBinom q n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [qBinom, qBinom_eq_zero_of_lt q (by omega : n < k + 1),
      qBinom_eq_zero_of_lt q (by omega : n < k), mul_zero, add_zero]

/-- Cauchy's `q`-binomial theorem:
`∏_{r=0}^{n-1} (1 + X q^r) = ∑_{j=0}^n [n choose j]_q q^{j(j-1)/2} X^j`. -/
theorem qBinom_cauchy (q X : ℝ) : ∀ n : ℕ,
    ∏ r ∈ range n, (1 + X * q ^ r) =
      ∑ j ∈ range (n + 1), qBinom q n j * q ^ (j.choose 2) * X ^ j
  | 0 => by simp [qBinom]
  | n + 1 => by
    rw [prod_range_succ, qBinom_cauchy q X n]
    have h_split :
        (∑ j ∈ range (n + 1), qBinom q n j * q ^ (j.choose 2) * X ^ j) * (1 + X * q ^ n) =
        (∑ j ∈ range (n + 1), qBinom q n j * q ^ (j.choose 2) * X ^ j) +
        (∑ j ∈ range (n + 1), qBinom q n j * q ^ (j.choose 2) * q ^ n * X ^ (j + 1)) := by
      rw [mul_add, mul_one, sum_mul]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    rw [h_split]
    -- Also write the RHS by peeling j = 0
    conv_rhs => rw [sum_range_succ']
    have hq0_succ : qBinom q (n + 1) 0 = 1 := rfl
    simp only [hq0_succ, pow_zero, mul_one, one_mul]
    -- Peel j = 0 from the first sum on the LHS as well
    conv_lhs => arg 1; rw [sum_range_succ']
    have hq0 : qBinom q n 0 = 1 := by cases n <;> rfl
    simp only [hq0, pow_zero, mul_one, one_mul]
    have halt : ∀ m k, k ≤ m →
        qBinom q (m + 1) (k + 1) = qBinom q m (k + 1) + q ^ (m - k) * qBinom q m k := by
      intro m
      induction m with
      | zero =>
        intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp [qBinom]
      | succ m ih =>
        intro k hk
        cases k with
        | zero =>
          have h1 : qBinom q (m + 1) 1 = qBinom q m 1 + q ^ m := by
            have := ih 0 (Nat.zero_le m)
            have hq0' : qBinom q m 0 = 1 := by cases m <;> rfl
            rw [hq0', mul_one, Nat.sub_zero] at this
            exact this
          have hq0' : qBinom q (m + 1) 0 = 1 := rfl
          have h2 : qBinom q (m + 2) 1 = q * qBinom q (m + 1) 1 + 1 := by
            change q ^ 1 * qBinom q (m + 1) 1 + qBinom q (m + 1) 0 = _
            rw [pow_one, hq0']
          have h3 : qBinom q (m + 1) 1 = q * qBinom q m 1 + 1 := by
            change q ^ 1 * qBinom q m 1 + qBinom q m 0 = _
            have hq0m : qBinom q m 0 = 1 := by cases m <;> rfl
            rw [pow_one, hq0m]
          rw [h2, Nat.sub_zero, hq0', mul_one]
          have hpow : q * q ^ m = q ^ (m + 1) := by rw [pow_succ']
          linear_combination q * h1 - h3 + hpow
        | succ k' =>
          have hle : k' ≤ m := by omega
          by_cases hlt : k' + 1 ≤ m
          · have ih1 := ih (k' + 1) hlt
            have ih2 := ih k' hle
            have hexp3 : m + 1 - (k' + 1) = m - k' := by omega
            have hpow : q ^ (k' + 2) * q ^ (m - (k' + 1)) = q ^ (m - k') * q ^ (k' + 1) := by
              rw [← pow_add, ← pow_add]
              congr 1; omega
            change q ^ (k' + 2) * qBinom q (m + 1) (k' + 2) + qBinom q (m + 1) (k' + 1) =
              qBinom q (m + 1) (k' + 2) + q ^ (m + 1 - (k' + 1)) * qBinom q (m + 1) (k' + 1)
            rw [hexp3]
            conv_lhs => rw [ih1, ih2]
            have hrec1 : qBinom q (m + 1) (k' + 2) = q ^ (k' + 2) * qBinom q m (k' + 2) + qBinom q m (k' + 1) := rfl
            have hrec2 : qBinom q (m + 1) (k' + 1) = q ^ (k' + 1) * qBinom q m (k' + 1) + qBinom q m k' := rfl
            rw [hrec1, hrec2]
            linear_combination qBinom q m (k' + 1) * hpow
          · have heq : k' = m := by omega
            rw [heq]
            change qBinom q (m + 2) (m + 2) =
              qBinom q (m + 1) (m + 2) + q ^ (m + 1 - (m + 1)) * qBinom q (m + 1) (m + 1)
            simp only [Nat.sub_self, pow_zero, one_mul, qBinom_self]
            rw [qBinom_eq_zero_of_lt q (by omega : m + 1 < m + 2), zero_add]
    -- Now combine the two sums on LHS using halt
    have hsum1 :
        ∑ j ∈ range n, qBinom q n (j + 1) * q ^ ((j + 1).choose 2) * X ^ (j + 1) =
        ∑ j ∈ range (n + 1), qBinom q n (j + 1) * q ^ ((j + 1).choose 2) * X ^ (j + 1) := by
      rw [sum_range_succ, qBinom_eq_zero_of_lt q (by omega : n < n + 1)]
      simp
    rw [hsum1]
    have hrearr :
        (∑ j ∈ range (n + 1), qBinom q n (j + 1) * q ^ ((j + 1).choose 2) * X ^ (j + 1)) +
          q ^ Nat.choose 0 2 +
          ∑ j ∈ range (n + 1), qBinom q n j * q ^ j.choose 2 * q ^ n * X ^ (j + 1) =
        (∑ j ∈ range (n + 1), (qBinom q n (j + 1) * q ^ ((j + 1).choose 2) * X ^ (j + 1) +
          qBinom q n j * q ^ j.choose 2 * q ^ n * X ^ (j + 1))) + q ^ Nat.choose 0 2 := by
      rw [sum_add_distrib]; ring
    rw [hrearr]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [halt n j hjle]
    have hch : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hpow : q ^ (n - j) * q ^ ((j + 1).choose 2) = q ^ (j.choose 2) * q ^ n := by
      rw [hch, ← pow_add, ← pow_add]
      congr 1; omega
    calc
      qBinom q n (j + 1) * q ^ ((j + 1).choose 2) * X ^ (j + 1) +
          qBinom q n j * q ^ (j.choose 2) * q ^ n * X ^ (j + 1)
        = (qBinom q n (j + 1) + q ^ (n - j) * qBinom q n j) *
            q ^ ((j + 1).choose 2) * X ^ (j + 1) := by
            linear_combination -qBinom q n j * X ^ (j + 1) * hpow

/-- Alternating `q`-binomial sum (Möbius inversion on the subspace lattice). -/
theorem qBinom_alt_sum (q : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * qBinom q n j * q ^ (j.choose 2) =
      if n = 0 then 1 else 0 := by
  have h := qBinom_cauchy q (-1) n
  have hrew : ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * qBinom q n j * q ^ (j.choose 2) =
      ∑ j ∈ range (n + 1), qBinom q n j * q ^ (j.choose 2) * (-1 : ℝ) ^ j := by
    apply sum_congr rfl; intro j _; ring
  rw [hrew, ← h]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact prod_eq_zero (mem_range.mpr (Nat.zero_lt_succ m)) (by simp)

/-- Cauchy's `q`-binomial identity evaluated at `X = -q`, giving the Möbius coefficient
`∏_{r=1}^{m-1} (1 - q^r)` in Theorem 2(1). -/
theorem qBinom_mobius_coeff (q : ℝ) (m : ℕ) :
    ∑ j ∈ range m, (-1 : ℝ) ^ j * qBinom q (m - 1) j * q ^ (j.choose 2) * q ^ j =
      if m = 0 then 0 else ∏ r ∈ Ico 1 m, (1 - q ^ r) := by
  cases m with
  | zero => simp
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h := qBinom_cauchy q (-q) m'
    have hrew :
        ∑ j ∈ range (m' + 1), (-1 : ℝ) ^ j * qBinom q m' j * q ^ (j.choose 2) * q ^ j =
        ∑ j ∈ range (m' + 1), qBinom q m' j * q ^ (j.choose 2) * (-q) ^ j := by
      apply sum_congr rfl
      intro j _
      rw [neg_pow]
      ring
    rw [hrew, ← h]
    have hprod : ∏ r ∈ Ico 1 (m' + 1), (1 - q ^ r) = ∏ r ∈ range m', (1 - q ^ (r + 1)) := by
      rw [Finset.prod_Ico_eq_prod_range]
      simp only [Nat.add_sub_cancel]
      apply prod_congr rfl
      intro r _
      ring_nf
    rw [hprod]
    apply prod_congr rfl
    intro r _
    rw [pow_succ']
    ring

end QBinomial

section ProjectiveModel

open Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable instance instFiniteSubmodule {k : ℕ} : Finite (Submodule F (Fin k → F)) :=
  Finite.of_injective (SetLike.coe : Submodule F (Fin k → F) → Set (Fin k → F)) SetLike.coe_injective

noncomputable instance instFintypeSubmodule {k : ℕ} : Fintype (Submodule F (Fin k → F)) :=
  Fintype.ofFinite _

/-- Projective lines in `F^k`: 1-dimensional subspaces of `Fin k → F`. -/
abbrev ProjLine (F : Type*) [Field F] (k : ℕ) :=
  {L : Submodule F (Fin k → F) // Module.finrank F L = 1}

noncomputable instance instFintypeProjLine {k : ℕ} : Fintype (ProjLine F k) :=
  Fintype.ofFinite _

/-- Standard basis vector `e_i` in `Fin k → F`. -/
def stdBasisVec (F : Type*) [Field F] {k : ℕ} (i : Fin k) : Fin k → F :=
  Pi.single i (1 : F)

/-- The `i`-th standard basis line `⟨e_i⟩` in `PP(F^k)`. -/
def stdBasisLine (F : Type*) [Field F] {k : ℕ} (i : Fin k) : ProjLine F k :=
  ⟨Submodule.span F {stdBasisVec F i}, by
    have hne : stdBasisVec F i ≠ 0 := by
      intro h; have := congr_fun h i; simp [stdBasisVec] at this
    exact finrank_span_singleton hne⟩

/-- A full-rank probability distribution `P` on `PP(F^k)`. -/
structure ProjDist (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) where
  prob : ProjLine F k → ℝ
  nonneg : ∀ L, 0 ≤ prob L
  sum_one : ∑ L : ProjLine F k, prob L = 1
  fullRank : ∀ V : Submodule F (Fin k → F), V ≠ ⊤ →
    ∑ L : ProjLine F k with L.1 ≤ V, prob L < 1

/-- Probability mass of a subspace `V ⊆ F^k` under `P`: `P(V) = ∑_{L ≤ V} P(L)`. -/
def subProb {k : ℕ} (P : ProjDist F k) (V : Submodule F (Fin k → F)) : ℝ :=
  ∑ L : ProjLine F k with L.1 ≤ V, P.prob L

lemma subProb_bot {k : ℕ} (P : ProjDist F k) : subProb P ⊥ = 0 := by
  unfold subProb
  apply sum_eq_zero
  intro L hL
  exfalso
  have hle : L.1 ≤ ⊥ := (mem_filter.mp hL).2
  have hbot : L.1 = ⊥ := le_bot_iff.mp hle
  have h1 := L.2
  rw [hbot, finrank_bot] at h1
  exact zero_ne_one h1

lemma subProb_top {k : ℕ} (P : ProjDist F k) : subProb P ⊤ = 1 := by
  unfold subProb
  have : (univ.filter fun L : ProjLine F k => L.1 ≤ ⊤) = univ := by
    ext L; simp
  rw [this]
  exact P.sum_one

lemma subProb_nonneg {k : ℕ} (P : ProjDist F k) (V : Submodule F (Fin k → F)) :
    0 ≤ subProb P V :=
  sum_nonneg fun L _ => P.nonneg L

lemma subProb_mono {k : ℕ} (P : ProjDist F k) {U V : Submodule F (Fin k → F)} (h : U ≤ V) :
    subProb P U ≤ subProb P V := by
  unfold subProb
  apply sum_le_sum_of_subset_of_nonneg
  · intro L hL
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hL).2.trans h⟩
  · intro L _ _; exact P.nonneg L

lemma subProb_lt_one {k : ℕ} (P : ProjDist F k) {V : Submodule F (Fin k → F)} (hV : V ≠ ⊤) :
    subProb P V < 1 :=
  P.fullRank V hV

lemma subProb_line {k : ℕ} (P : ProjDist F k) (L : ProjLine F k) :
    subProb P L.1 = P.prob L := by
  unfold subProb
  rw [sum_eq_single L]
  · intro L' hL' hne
    exfalso
    have hle : L'.1 ≤ L.1 := (mem_filter.mp hL').2
    have heq : L'.1 = L.1 := Submodule.eq_of_le_of_finrank_eq hle (L'.2.trans L.2.symm)
    exact hne (Subtype.ext heq)
  · intro hnot
    exfalso
    exact hnot (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)

/-- Covering relation in the subspace lattice: `W ⋖ V` iff `W ≤ V` and `finrank W + 1 = finrank V`. -/
def isSubspaceCover {k : ℕ} (W V : Submodule F (Fin k → F)) : Prop :=
  W ≤ V ∧ Module.finrank F W + 1 = Module.finrank F V

omit [Fintype F] [DecidableEq F] in
/-- For any subspace `W < V` and any line `L ≤ V` with `L ≰ W`, `W ⊔ L` is the unique
cover `W ⋖ U ≤ V` containing `L`. -/
lemma sup_line_isSubspaceCover {k : ℕ} {W V : Submodule F (Fin k → F)} {L : ProjLine F k}
    (hWV : W ≤ V) (hLV : L.1 ≤ V) (hLW : ¬ L.1 ≤ W) :
    isSubspaceCover W (W ⊔ L.1) ∧ W ⊔ L.1 ≤ V := by
  have hinf : W ⊓ L.1 = ⊥ := by
    by_contra hne
    have hpos : 0 < Module.finrank F (W ⊓ L.1 : Submodule F (Fin k → F)) :=
      Nat.pos_of_ne_zero (fun h0 => hne (Submodule.finrank_eq_zero.mp h0))
    have hle1 : Module.finrank F (W ⊓ L.1 : Submodule F (Fin k → F)) ≤ Module.finrank F L.1 :=
      Submodule.finrank_mono inf_le_right
    have heq : Module.finrank F (W ⊓ L.1 : Submodule F (Fin k → F)) = Module.finrank F L.1 := by
      rw [L.2] at hle1 ⊢; omega
    have hL : (W ⊓ L.1) = L.1 := Submodule.eq_of_le_of_finrank_eq inf_le_right heq
    exact hLW (hL ▸ inf_le_left)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W L.1
  rw [hinf, finrank_bot, add_zero, L.2] at hdim
  exact ⟨⟨le_sup_left, hdim.symm⟩, sup_le hWV hLV⟩

/-- Sum of `P(U) - P(W)` over all covers `W ⋖ U ≤ V` equals `P(V) - P(W)`. -/
lemma sum_cover_subProb_sub {k : ℕ} (P : ProjDist F k) {W V : Submodule F (Fin k → F)}
    (hWV : W ≤ V) :
    ∑ U ∈ univ.filter (fun U => isSubspaceCover W U ∧ U ≤ V), (subProb P U - subProb P W) =
      subProb P V - subProb P W := by
  have hdiff : ∀ U, W ≤ U →
      subProb P U - subProb P W = ∑ L ∈ univ.filter (fun L : ProjLine F k => L.1 ≤ U ∧ ¬ L.1 ≤ W), P.prob L := by
    intro U hWU
    unfold subProb
    have hsub : (univ.filter fun L : ProjLine F k => L.1 ≤ W) ⊆
        (univ.filter fun L : ProjLine F k => L.1 ≤ U) := by
      intro L hL; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hL).2.trans hWU⟩
    rw [← sum_sdiff hsub]
    have hsdiff : (univ.filter fun L : ProjLine F k => L.1 ≤ U) \
        (univ.filter fun L : ProjLine F k => L.1 ≤ W) =
        univ.filter (fun L : ProjLine F k => L.1 ≤ U ∧ ¬ L.1 ≤ W) := by
      ext L; simp [and_comm]
    rw [hsdiff, add_sub_cancel_right]
  rw [hdiff V hWV]
  have hrew : ∑ U ∈ univ.filter (fun U => isSubspaceCover W U ∧ U ≤ V), (subProb P U - subProb P W) =
      ∑ U ∈ univ.filter (fun U => isSubspaceCover W U ∧ U ≤ V),
        ∑ L ∈ univ.filter (fun L : ProjLine F k => L.1 ≤ U ∧ ¬ L.1 ≤ W), P.prob L := by
    apply sum_congr rfl
    intro U hU
    exact hdiff U (mem_filter.mp hU).2.1.1
  rw [hrew]
  -- Partition `{L : L ≤ V ∧ ¬ L ≤ W}` by the map `L ↦ W ⊔ L`
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun L : ProjLine F k => W ⊔ L.1)
    (t := univ.filter (fun U => isSubspaceCover W U ∧ U ≤ V))]
  · apply sum_congr rfl
    intro U hU
    apply sum_congr _ (fun _ _ => rfl)
    ext L
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hLV, hLW⟩, hsup⟩
      exact ⟨hsup ▸ le_sup_right, hLW⟩
    · rintro ⟨hLU, hLW⟩
      have hcov := (mem_filter.mp hU).2
      have hLV : L.1 ≤ V := hLU.trans hcov.2
      have hsup_cov := sup_line_isSubspaceCover hWV hLV hLW
      have hle : W ⊔ L.1 ≤ U := sup_le hcov.1.1 hLU
      have heq : W ⊔ L.1 = U :=
        Submodule.eq_of_le_of_finrank_eq hle (hsup_cov.1.2.symm.trans hcov.1.2)
      exact ⟨⟨hLV, hLW⟩, heq⟩
  · intro L hL
    have ⟨hLV, hLW⟩ := (mem_filter.mp hL).2
    exact mem_filter.mpr ⟨mem_univ _, sup_line_isSubspaceCover hWV hLV hLW⟩

/-- Occupation time `S_V` defined by well-founded recursion on `finrank F V`:
`S_⊥ = 1` and `S_V = (1 - P(V))⁻¹ * ∑_{W ⋖ V} S_W * (P(V) - P(W))` for `V ≠ ⊥`. -/
def occTime {k : ℕ} (P : ProjDist F k) (V : Submodule F (Fin k → F)) : ℝ :=
  if V = ⊥ then 1
  else (1 - subProb P V)⁻¹ *
    ∑ W ∈ (univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover W V)).attach,
      occTime P W.1 * (subProb P V - subProb P W.1)
  termination_by Module.finrank F V
  decreasing_by
    have hW := (mem_filter.mp W.2).2
    have hdim := hW.2
    omega

lemma occTime_bot {k : ℕ} (P : ProjDist F k) : occTime P ⊥ = 1 := by
  rw [occTime]; simp

lemma occTime_of_ne_bot {k : ℕ} (P : ProjDist F k) {V : Submodule F (Fin k → F)} (hV : V ≠ ⊥) :
    occTime P V = (1 - subProb P V)⁻¹ *
      ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover W V),
        occTime P W * (subProb P V - subProb P W) := by
  rw [occTime, ite_eq_right hV]
  congr 1
  exact Finset.sum_attach (univ.filter (fun W => isSubspaceCover W V))
    (fun W => occTime P W * (subProb P V - subProb P W))

lemma occTime_nonneg {k : ℕ} (P : ProjDist F k) (V : Submodule F (Fin k → F)) (hV : V ≠ ⊤) :
    0 ≤ occTime P V := by
  induction hd : Module.finrank F V using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    by_cases hbot : V = ⊥
    · rw [hbot, occTime_bot]; positivity
    · rw [occTime_of_ne_bot P hbot]
      apply mul_nonneg
      · exact inv_nonneg.mpr (by linarith [subProb_lt_one P hV])
      · apply sum_nonneg
        intro W hW
        have hcov := (mem_filter.mp hW).2
        have hWtop : W ≠ ⊤ := fun h => hV (top_unique (h ▸ hcov.1))
        have hWnn : 0 ≤ occTime P W := ih (Module.finrank F W) (by have := hcov.2; omega) W hWtop rfl
        have hdiff : 0 ≤ subProb P V - subProb P W := sub_nonneg.mpr (subProb_mono P hcov.1)
        exact mul_nonneg hWnn hdiff

lemma occTime_line {k : ℕ} (P : ProjDist F k) (L : ProjLine F k) (_hL : L.1 ≠ ⊤) :
    occTime P L.1 = P.prob L / (1 - P.prob L) := by
  have hne : L.1 ≠ ⊥ := by
    intro h; have := L.2; rw [h, finrank_bot] at this; exact zero_ne_one this
  rw [occTime_of_ne_bot P hne, subProb_line]
  have hfilt : univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover W L.1) = {⊥} := by
    ext W
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hcov
      have h0 : Module.finrank F W = 0 := by have := hcov.2; rw [L.2] at this; omega
      exact Submodule.finrank_eq_zero.mp h0
    · intro h; subst h
      exact ⟨bot_le, by rw [finrank_bot, L.2]⟩
  rw [hfilt, sum_singleton, occTime_bot, subProb_bot, sub_zero, one_mul, div_eq_inv_mul]

/-- Fundamental cumulative occupation-time identity:
`∑_{U ≤ V} S_U = (1 - P(V))⁻¹` for every proper subspace `V < ⊤`. -/
theorem sum_occTime_le_eq_inv {k : ℕ} (P : ProjDist F k) {V : Submodule F (Fin k → F)} (hV : V ≠ ⊤) :
    ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V), occTime P U =
      (1 - subProb P V)⁻¹ := by
  have hpos : 0 < 1 - subProb P V := sub_pos.mpr (subProb_lt_one P hV)
  apply eq_inv_of_mul_eq_one_left
  -- Compute ∑_{U ≤ V} S_U * (1 - P(U)) in two ways
  have h1 : ∑ U ∈ univ.filter (fun U => U ≤ V), occTime P U * (1 - subProb P U) =
      1 + ∑ W ∈ univ.filter (fun W => W < V), occTime P W * (subProb P V - subProb P W) := by
    have hbot_mem : (⊥ : Submodule F (Fin k → F)) ∈ univ.filter (fun U => U ≤ V) :=
      mem_filter.mpr ⟨mem_univ _, bot_le⟩
    rw [← Finset.add_sum_erase _ _ hbot_mem, occTime_bot, subProb_bot, sub_zero, mul_one]
    congr 1
    have hrewrite :
        ∑ U ∈ (univ.filter (fun U => U ≤ V)).erase ⊥, occTime P U * (1 - subProb P U) =
        ∑ U ∈ (univ.filter (fun U => U ≤ V)).erase ⊥,
          ∑ W ∈ univ.filter (fun W => isSubspaceCover W U), occTime P W * (subProb P U - subProb P W) := by
      apply sum_congr rfl
      intro U hU
      have hUmem := mem_erase.mp hU
      have hUne : U ≠ ⊥ := hUmem.1
      have hUle : U ≤ V := (mem_filter.mp hUmem.2).2
      have hUtop : U ≠ ⊤ := fun h => hV (top_unique (h ▸ hUle))
      have hUpos : 1 - subProb P U ≠ 0 := ne_of_gt (sub_pos.mpr (subProb_lt_one P hUtop))
      rw [occTime_of_ne_bot P hUne, mul_comm, ← mul_assoc, mul_inv_cancel₀ hUpos, one_mul]
    rw [hrewrite]
    -- Swap sums over (U, W) with W ⋖ U ≤ V
    have hswap :
        ∑ U ∈ (univ.filter (fun U => U ≤ V)).erase ⊥,
          ∑ W ∈ univ.filter (fun W => isSubspaceCover W U), occTime P W * (subProb P U - subProb P W) =
        ∑ W ∈ univ.filter (fun W => W < V),
          ∑ U ∈ univ.filter (fun U => isSubspaceCover W U ∧ U ≤ V), occTime P W * (subProb P U - subProb P W) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro W _
      by_cases hWV : W < V
      · rw [ite_eq_left hWV]
        rw [← Finset.sum_filter (s := (univ.filter (fun U => U ≤ V)).erase ⊥)]
        rw [← Finset.sum_filter (s := univ)]
        apply sum_congr _ (fun _ _ => rfl)
        ext U
        simp only [mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, hUV⟩, hcov⟩; exact ⟨hcov, hUV⟩
        · rintro ⟨hcov, hUV⟩
          refine ⟨⟨?_, hUV⟩, hcov⟩
          intro hbot; subst hbot; have := hcov.2; rw [finrank_bot] at this; omega
      · rw [ite_eq_right hWV]
        apply sum_eq_zero
        intro U hU
        split_ifs with hcov
        · exfalso
          have hUV : U ≤ V := (mem_filter.mp (mem_erase.mp hU).2).2
          have hWltU : W < U := lt_of_le_of_ne hcov.1 (fun h => by rw [h] at hcov; have := hcov.2; omega)
          exact hWV (lt_of_lt_of_le hWltU hUV)
        · rfl
    rw [hswap]
    apply sum_congr rfl
    intro W hW
    have hWV : W ≤ V := le_of_lt (mem_filter.mp hW).2
    rw [← mul_sum, sum_cover_subProb_sub P hWV]
  -- Now algebraically simplify h1
  have hV_mem : V ∈ univ.filter (fun U => U ≤ V) := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have hsplit_le : (univ.filter (fun U => U ≤ V)).erase V = univ.filter (fun W => W < V) := by
    ext W; simp [lt_iff_le_and_ne, and_comm]
  have h2 : ∑ U ∈ univ.filter (fun U => U ≤ V), occTime P U * (1 - subProb P U) =
      (∑ U ∈ univ.filter (fun U => U ≤ V), occTime P U) -
      occTime P V * subProb P V -
      ∑ W ∈ univ.filter (fun W => W < V), occTime P W * subProb P W := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib]
    have hsplit2 : ∑ U ∈ univ.filter (fun U => U ≤ V), occTime P U * subProb P U =
        occTime P V * subProb P V + ∑ W ∈ univ.filter (fun W => W < V), occTime P W * subProb P W := by
      rw [← Finset.add_sum_erase _ _ hV_mem, hsplit_le]
    linarith
  have h3 : ∑ W ∈ univ.filter (fun W => W < V), occTime P W * (subProb P V - subProb P W) =
      (∑ W ∈ univ.filter (fun W => W < V), occTime P W) * subProb P V -
      ∑ W ∈ univ.filter (fun W => W < V), occTime P W * subProb P W := by
    simp_rw [mul_sub, sum_sub_distrib, sum_mul]
  have h4 : ∑ U ∈ univ.filter (fun U => U ≤ V), occTime P U =
      occTime P V + ∑ W ∈ univ.filter (fun W => W < V), occTime P W := by
    rw [← Finset.add_sum_erase _ _ hV_mem, hsplit_le]
  have h5 : (1 - subProb P V) * (∑ U ∈ univ.filter (fun U => U ≤ V), occTime P U) =
      (∑ U ∈ univ.filter (fun U => U ≤ V), occTime P U) -
      occTime P V * subProb P V -
      (∑ W ∈ univ.filter (fun W => W < V), occTime P W) * subProb P V := by
    rw [h4]; ring
  linarith

/-- Expected random-access recovery time `E[τ_i(P)] = ∑_{V < ⊤, e_i ∉ V} S_V`. -/
def expTau {k : ℕ} (P : ProjDist F k) (i : Fin k) : ℝ :=
  ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V), occTime P V

/-- Average random-access expectation `T_avg(P) = (1/k) ∑_i E[τ_i(P)]`. -/
def Tavg {k : ℕ} (P : ProjDist F k) : ℝ :=
  (1 / (k : ℝ)) * ∑ i : Fin k, expTau P i

/-- Maximum random-access expectation `T_max(P) = max_i E[τ_i(P)]` (for `k ≥ 1`). -/
def Tmax {k : ℕ} [NeZero k] (P : ProjDist F k) : ℝ :=
  (univ.image (expTau P)).max' (univ_nonempty.image _)

lemma Tavg_le_Tmax {k : ℕ} [NeZero k] (P : ProjDist F k) : Tavg P ≤ Tmax P := by
  unfold Tavg Tmax
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hsum : ∑ i : Fin k, expTau P i ≤ ∑ _i : Fin k, (univ.image (expTau P)).max' (univ_nonempty.image _) :=
    sum_le_sum fun i _ => le_max' _ _ (mem_image_of_mem _ (mem_univ i))
  rw [sum_const, card_fin, nsmul_eq_mul] at hsum
  calc
    1 / (k : ℝ) * ∑ i : Fin k, expTau P i ≤ 1 / (k : ℝ) * ((k : ℝ) * _) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

/-- Number of standard basis vectors omitted by `V`: `N(V) = |{i : e_i ∉ V}|`. -/
def numOmitted {k : ℕ} (V : Submodule F (Fin k → F)) : ℕ :=
  (univ.filter (fun i : Fin k => stdBasisVec F i ∉ V)).card

lemma sum_expTau_eq_sum_numOmitted {k : ℕ} (P : ProjDist F k) :
    ∑ i : Fin k, expTau P i =
      ∑ V : Submodule F (Fin k → F), (numOmitted V : ℝ) * occTime P V := by
  unfold expTau numOmitted
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro V _
  simp [Finset.sum_ite]

/-! ### Theorem 3(1) (`thm:A4-lower` part 1): Positive-Term Innovation-Chain Identity -/

/-- Ordered bases of a `d`-dimensional subspace `V` as `d`-tuples of projective lines. -/
def orderedBases {k : ℕ} (V : Submodule F (Fin k → F)) (d : ℕ) :
    Finset (Fin d → ProjLine F k) :=
  univ.filter (fun L => (⨆ r : Fin d, (L r).1) = V)

/-- Prefix span `L_0 + ... + L_r` for a tuple of lines `L : Fin d → ProjLine F k`. -/
def prefixSpan {k d : ℕ} (L : Fin d → ProjLine F k) (r : Fin d) : Submodule F (Fin k → F) :=
  ⨆ (i : Fin d) (_ : i ≤ r), (L i).1

/-- **Theorem 3(1) (`thm:A4-lower`, eq. (14)):**
Positive-term ordered-basis innovation-chain identity for `S_V`. -/
theorem thm_A4_lower_part1_SV {k : ℕ} (P : ProjDist F k) (d : ℕ) (hd : 1 ≤ d)
    (V : Submodule F (Fin k → F)) (hdim : Module.finrank F V = d) (hV : V ≠ ⊤) :
    occTime P V = (1 - subProb P V)⁻¹ *
      ∑ L ∈ orderedBases V d,
        (∏ r : Fin d, P.prob (L r)) /
          (∏ r : Fin (d - 1), (1 - subProb P (prefixSpan L ⟨r.1, by omega⟩))) := by
  induction d generalizing V with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- d = 1: V is a line
      have hL : V ≠ ⊥ := by
        intro h; rw [h, finrank_bot] at hdim; omega
      let LV : ProjLine F k := ⟨V, hdim⟩
      have hLV : occTime P V = P.prob LV / (1 - P.prob LV) := occTime_line P LV hV
      rw [hLV, div_eq_inv_mul, subProb_line P LV]
      congr 1
      have hob : orderedBases V 1 = {fun _ => LV} := by
        ext L
        simp only [orderedBases, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          funext r
          have hr : r = 0 := Fin.eq_zero r
          subst hr
          have : (⨆ i : Fin 1, (L i).1) = (L 0).1 := by
            apply le_antisymm
            · exact iSup_le fun i => by rw [Fin.eq_zero i]
            · exact le_iSup (fun i : Fin 1 => (L i).1) 0
          rw [this] at h
          exact Subtype.ext h
        · intro h; subst h
          apply le_antisymm
          · exact iSup_le fun _ => le_rfl
          · exact le_iSup (fun _ : Fin 1 => LV.1) 0
      rw [hob, sum_singleton]
      simp
    | succ m' =>
      -- d = m' + 2 ≥ 2
      have hne : V ≠ ⊥ := by
        intro h; rw [h, finrank_bot] at hdim; omega
      rw [occTime_of_ne_bot P hne]
      congr 1
      -- Rewrite each P(V) - P(W) as ∑_{L ≤ V, L ≰ W} P(L)
      have hdiff : ∀ W, isSubspaceCover W V →
          subProb P V - subProb P W =
            ∑ L ∈ univ.filter (fun L : ProjLine F k => L.1 ≤ V ∧ ¬ L.1 ≤ W), P.prob L := by
        intro W hcov
        unfold subProb
        have hsub : (univ.filter fun L : ProjLine F k => L.1 ≤ W) ⊆
            (univ.filter fun L : ProjLine F k => L.1 ≤ V) := fun L hL =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hL).2.trans hcov.1⟩
        rw [← sum_sdiff hsub]
        have hsdiff : (univ.filter fun L : ProjLine F k => L.1 ≤ V) \
            (univ.filter fun L : ProjLine F k => L.1 ≤ W) =
            univ.filter (fun L : ProjLine F k => L.1 ≤ V ∧ ¬ L.1 ≤ W) := by
          ext L; simp
        rw [hsdiff, add_sub_cancel_right]
      -- Expand LHS using IH on each cover W ⋖ V
      have hlhs :
          ∑ W ∈ univ.filter (fun W => isSubspaceCover W V),
            occTime P W * (subProb P V - subProb P W) =
          ∑ W ∈ univ.filter (fun W => isSubspaceCover W V),
            ∑ L' ∈ orderedBases W (m' + 1),
              ∑ Llast ∈ univ.filter (fun L : ProjLine F k => L.1 ≤ V ∧ ¬ L.1 ≤ W),
                ((∏ r : Fin (m' + 1), P.prob (L' r)) * P.prob Llast) /
                  ((∏ r : Fin m', (1 - subProb P (prefixSpan L' ⟨r.1, by omega⟩))) *
                    (1 - subProb P W)) := by
        apply sum_congr rfl
        intro W hW
        have hcov := (mem_filter.mp hW).2
        have hWdim : Module.finrank F W = m' + 1 := by have := hcov.2; omega
        have hWtop : W ≠ ⊤ := fun h => hV (top_unique (h ▸ hcov.1))
        rw [ih (by omega) W hWdim hWtop, hdiff W hcov]
        have halg : ∀ (c : ℝ) (s : Finset (Fin (m' + 1) → ProjLine F k))
            (t : Finset (ProjLine F k)) (f : (Fin (m' + 1) → ProjLine F k) → ℝ)
            (g : ProjLine F k → ℝ),
            (c * ∑ a ∈ s, f a) * (∑ b ∈ t, g b) = ∑ a ∈ s, ∑ b ∈ t, c * f a * g b := by
          intro c s t f g
          rw [mul_sum (s := s), sum_mul]
          apply sum_congr rfl
          intro a _
          rw [mul_sum]
        rw [halg]
        apply sum_congr rfl; intro L' _
        apply sum_congr rfl; intro Llast _
        simp only [div_eq_mul_inv, mul_inv]
        set A := ∏ r : Fin (m' + 1), P.prob (L' r)
        set B := (∏ r : Fin m', (1 - subProb P (prefixSpan L' ⟨r.1, by omega⟩)))⁻¹
        set C := (1 - subProb P W)⁻¹
        set D := P.prob Llast
        change C * (A * B) * D = A * D * (B * C)
        ring
      rw [hlhs]
      -- Now establish bijection between orderedBases V (m'+2) and {(W, L', Llast)}
      -- Every L ∈ orderedBases V (m'+2) has W = prefixSpan L (last - 1) = ⨆_{i < m'+1} L i,
      -- L' = Fin.init L, Llast = L (Fin.last (m'+1)).
      -- Conversely, given W ⋖ V, L' ∈ orderedBases W (m'+1), Llast ≤ V with Llast ≰ W,
      -- Fin.snoc L' Llast ∈ orderedBases V (m'+2)!
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun L : Fin (m' + 2) → ProjLine F k =>
          ⨆ r : Fin (m' + 1), (Fin.init L r).1)
        (t := univ.filter (fun W => isSubspaceCover W V))]
      · apply sum_congr rfl
        intro W hW
        have hcov := (mem_filter.mp hW).2
        have hWdim : Module.finrank F W = m' + 1 := by have := hcov.2; omega
        rw [← Finset.sum_product']
        apply Finset.sum_bij (fun L _ => (Fin.init L, L (Fin.last (m' + 1))))
        · intro L hL
          have ⟨hLV, hLW⟩ := mem_filter.mp hL
          have hLspan : (⨆ r : Fin (m' + 2), (L r).1) = V := (mem_filter.mp hLV).2
          rw [mem_product]
          refine ⟨mem_filter.mpr ⟨mem_univ _, hLW⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
          · exact hLspan ▸ le_iSup (fun r : Fin (m' + 2) => (L r).1) (Fin.last (m' + 1))
          · intro hle
            have hsup : (⨆ r : Fin (m' + 2), (L r).1) ≤ W := by
              apply iSup_le
              intro r
              rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
              · exact hLW ▸ le_iSup (fun i : Fin (m' + 1) => (Fin.init L i).1) j
              · exact hle
            rw [hLspan] at hsup
            have := Submodule.finrank_mono hsup
            omega
        · intro L₁ _ L₂ _ heq
          have h1 : Fin.init L₁ = Fin.init L₂ := congr_arg Prod.fst heq
          have h2 : L₁ (Fin.last (m' + 1)) = L₂ (Fin.last (m' + 1)) := congr_arg Prod.snd heq
          funext r
          rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
          · exact congr_fun h1 j
          · exact h2
        · intro ⟨L', Llast⟩ hpair
          rw [mem_product] at hpair
          have hL' : (⨆ r : Fin (m' + 1), (L' r).1) = W := (mem_filter.mp hpair.1).2
          have ⟨hLV, hLW⟩ := (mem_filter.mp hpair.2).2
          refine ⟨Fin.snoc (α := fun _ => ProjLine F k) L' Llast, ?_, ?_⟩
          · rw [mem_filter]
            have hinit : Fin.init (Fin.snoc (α := fun _ => ProjLine F k) L' Llast) = L' := by
              funext j; simp [Fin.init, Fin.snoc_castSucc]
            refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, by rw [hinit, hL']⟩
            have hsup : (⨆ r : Fin (m' + 2), (Fin.snoc (α := fun _ => ProjLine F k) L' Llast r).1) = W ⊔ Llast.1 := by
              apply le_antisymm
              · apply iSup_le
                intro r
                rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
                · rw [Fin.snoc_castSucc]
                  exact (hL' ▸ le_iSup (fun i : Fin (m' + 1) => (L' i).1) j).trans le_sup_left
                · rw [Fin.snoc_last]; exact le_sup_right
              · apply sup_le
                · rw [← hL']; apply iSup_le; intro j
                  have := le_iSup (fun r : Fin (m' + 2) => (Fin.snoc (α := fun _ => ProjLine F k) L' Llast r).1) j.castSucc
                  simpa using this
                · have := le_iSup (fun r : Fin (m' + 2) => (Fin.snoc (α := fun _ => ProjLine F k) L' Llast r).1) (Fin.last (m' + 1))
                  simpa using this
            rw [hsup]
            have hsc := sup_line_isSubspaceCover hcov.1 hLV hLW
            exact Submodule.eq_of_le_of_finrank_eq hsc.2 (by dsimp only at hsc; have := hsc.1.2; have := hcov.2; omega)
          · ext <;> simp [Fin.init, Fin.snoc_castSucc, Fin.snoc_last]
        · intro L hL
          have ⟨_, hLW⟩ := mem_filter.mp hL
          congr 1
          · exact Fin.prod_univ_castSucc (fun r => P.prob (L r))
          · have hden : ∏ r : Fin (m' + 1), (1 - subProb P (prefixSpan L ⟨r.1, by omega⟩)) =
                (∏ r : Fin m', (1 - subProb P (prefixSpan (Fin.init L) ⟨r.1, by omega⟩))) * (1 - subProb P W) := by
              rw [Fin.prod_univ_castSucc]
              congr 1
              · apply prod_congr rfl
                intro r _
                have hpref : prefixSpan L ⟨r.1, by omega⟩ = prefixSpan (Fin.init L) ⟨r.1, by omega⟩ := by
                  unfold prefixSpan
                  apply le_antisymm
                  · refine iSup₂_le fun i hi => ?_
                    have hil : i.1 ≤ r.1 := hi
                    have hi' : i = Fin.castSucc ⟨i.1, by omega⟩ := by ext; rfl
                    rw [hi']
                    exact le_iSup₂_of_le ⟨i.1, by omega⟩ hil le_rfl
                  · refine iSup₂_le fun j hj => ?_
                    have hjl : j.1 ≤ r.1 := hj
                    exact le_iSup₂_of_le j.castSucc hjl le_rfl
                simp only [Fin.val_castSucc]
                rw [hpref]
              · have hlast : prefixSpan L ⟨m', by omega⟩ = W := by
                  rw [← hLW]
                  unfold prefixSpan
                  apply le_antisymm
                  · refine iSup₂_le fun i hi => ?_
                    have hil : i.1 ≤ m' := hi
                    have hi' : i = Fin.castSucc ⟨i.1, by omega⟩ := by ext; rfl
                    rw [hi']
                    exact le_iSup (fun j : Fin (m' + 1) => (Fin.init L j).1) ⟨i.1, by omega⟩
                  · refine iSup_le fun j => ?_
                    exact le_iSup₂_of_le j.castSucc (Nat.lt_succ_iff.mp j.2) le_rfl
                simp only [Fin.val_last]
                rw [hlast]
            exact hden
      · -- Maps to covers W ⋖ V
        intro L hL
        have hLspan : (⨆ r : Fin (m' + 2), (L r).1) = V := (mem_filter.mp hL).2
        set W := ⨆ r : Fin (m' + 1), (Fin.init L r).1
        have hWV : W ≤ V := by
          rw [← hLspan]; apply iSup_le; intro r
          exact le_iSup (fun i : Fin (m' + 2) => (L i).1) r.castSucc
        have hVeq : V = W ⊔ (L (Fin.last (m' + 1))).1 := by
          apply le_antisymm
          · rw [← hLspan]; apply iSup_le; intro r
            rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
            · exact (le_iSup (fun i : Fin (m' + 1) => (Fin.init L i).1) j).trans le_sup_left
            · exact le_sup_right
          · exact sup_le hWV (hLspan ▸ le_iSup (fun i : Fin (m' + 2) => (L i).1) (Fin.last (m' + 1)))
        have hdimW_le : Module.finrank F W ≤ m' + 1 := by
          have : ∀ n (f : Fin n → ProjLine F k),
              Module.finrank F (⨆ r : Fin n, (f r).1 : Submodule F (Fin k → F)) ≤ n := by
            intro n; induction n with
            | zero => intro f; simp
            | succ n' ihn =>
              intro f
              have hsup : (⨆ r : Fin (n' + 1), (f r).1) =
                  (⨆ r : Fin n', (Fin.init f r).1) ⊔ (f (Fin.last n')).1 := by
                apply le_antisymm
                · apply iSup_le; intro r
                  rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
                  · exact (le_iSup (fun i : Fin n' => (Fin.init f i).1) j).trans le_sup_left
                  · exact le_sup_right
                · apply sup_le
                  · apply iSup_le; intro j; exact le_iSup (fun i : Fin (n' + 1) => (f i).1) j.castSucc
                  · exact le_iSup (fun i : Fin (n' + 1) => (f i).1) (Fin.last n')
              rw [hsup]
              have hle := Submodule.finrank_sup_add_finrank_inf_eq
                (⨆ r : Fin n', (Fin.init f r).1) (f (Fin.last n')).1
              have h1 := ihn (Fin.init f)
              have h2 := (f (Fin.last n')).2
              omega
          exact this (m' + 1) (Fin.init L)
        have hdimV_le := Submodule.finrank_sup_add_finrank_inf_eq W (L (Fin.last (m' + 1))).1
        rw [← hVeq, hdim, (L (Fin.last (m' + 1))).2] at hdimV_le
        exact mem_filter.mpr ⟨mem_univ _, hWV, by omega⟩

end ProjectiveModel

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
