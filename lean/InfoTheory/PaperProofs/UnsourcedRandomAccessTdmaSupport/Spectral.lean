import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! A dual matrix for a Gram matrix: `+1` on the kernel, `-1` on the eigenvalues above `L`. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open Real InnerProductSpace
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

/-- Orthonormal eigenbasis data of a Gram matrix. -/
structure EigenData (x : J → EuclideanSpace ℝ (Fin n)) where
  v : J → J → ℝ
  lam : J → ℝ
  nonneg : ∀ k, 0 ≤ lam k
  rows : ∀ k l, ∑ i, v k i * v l i = if k = l then 1 else 0
  cols : ∀ i j, ∑ k, v k i * v k j = if i = j then 1 else 0
  gram : ∀ i j, ⟪x i, x j⟫ = ∑ k, lam k * (v k i * v k j)
  count : (Fintype.card J : ℝ) - n ≤ ((Finset.univ.filter fun k => lam k = 0).card : ℝ)

theorem exists_eigenData (x : J → EuclideanSpace ℝ (Fin n)) : Nonempty (EigenData x) := by
  let X : Matrix (Fin n) J ℝ := Matrix.of fun a i => x i a
  let G : Matrix J J ℝ := X.transpose * X
  have hGe : ∀ i j, G i j = ⟪x i, x j⟫ := fun i j => by
    show (X.transpose * X) i j = _
    rw [Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ => by simp [X, mul_comm]
  have hG : G.PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self X
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  let b := hG.1.eigenvectorBasis
  have hcols : ∀ i j, ∑ k, b k i * b k j = if i = j then (1:ℝ) else 0 := fun i j => by
    have h := b.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at h
    simp only [map_one, one_mul, conj_trivial] at h
    rw [h]
    simp [eq_comm]
  have hmul : ∀ k i, ∑ j, G i j * b k j = hG.1.eigenvalues k * b k i := fun k i => by
    have := congrFun (hG.1.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mulVec, dotProduct] using this
  refine ⟨⟨fun k i => b k i, hG.1.eigenvalues, hG.eigenvalues_nonneg, fun k l => ?_, hcols, fun i j => ?_, ?_⟩⟩
  · have := orthonormal_iff_ite.1 b.orthonormal k l
    rw [PiLp.inner_apply] at this
    simpa [mul_comm] using this
  · rw [← hGe]
    calc G i j = ∑ j', G i j' * ∑ k, b k j' * b k j := by simp [hcols]
      _ = ∑ k, (∑ j', G i j' * b k j') * b k j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp_rw [hmul]; exact Finset.sum_congr rfl fun _ _ => by ring
  · have h1 := hG.1.rank_eq_card_non_zero_eigs
    have h2 : G.rank ≤ n := (Matrix.rank_mul_le_right _ _).trans (by simpa using X.rank_le_card_height)
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset J)) (fun k => hG.1.eigenvalues k = 0)
    rw [Fintype.card_subtype] at h1
    rw [Finset.card_univ] at h3
    have : Fintype.card J ≤ (Finset.univ.filter fun k => hG.1.eigenvalues k = 0).card + n := by
      simp only [ne_eq] at h1; omega
    have : (Fintype.card J : ℝ) ≤ (Finset.univ.filter fun k => hG.1.eigenvalues k = 0).card + n := by exact_mod_cast this
    linarith

/-- Entrywise powers of a Gram matrix are Gram matrices. -/
lemma gram_pow (x : J → EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (y : I → J → ℝ), ∀ i j, ⟪x i, x j⟫ ^ p = ∑ κ, y κ i * y κ j := by
  induction p with
  | zero => exact ⟨Unit, inferInstance, fun _ _ => 1, fun i j => by simp⟩
  | succ p ih =>
    obtain ⟨I, _, y, hy⟩ := ih
    refine ⟨I × Fin n, inferInstance, fun κ i => y κ.1 i * x i κ.2, fun i j => ?_⟩
    rw [pow_succ, hy, PiLp.inner_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp; ring

namespace EigenData
variable {x : J → EuclideanSpace ℝ (Fin n)} (E : EigenData x) (L : ℝ)

/-- Signs: kernel, middle, large eigenvalues. -/
noncomputable def sg (k : J) : ℝ := if E.lam k = 0 then 1 else if L < E.lam k then -1 else 0
/-- The dual matrix. -/
noncomputable def Q (i j : J) : ℝ := ∑ k, E.sg L k * (E.v k i * E.v k j)
/-- Its square. -/
noncomputable def R (i j : J) : ℝ := ∑ k, E.sg L k ^ 2 * (E.v k i * E.v k j)
/-- Nullity. -/
noncomputable def q : ℝ := ((Finset.univ.filter fun k => E.lam k = 0).card : ℝ)
/-- Mass of the large eigenvalues. -/
noncomputable def t : ℝ := ∑ k, if L < E.lam k then E.lam k else 0

lemma q_nonneg : 0 ≤ E.q := Nat.cast_nonneg _
lemma t_nonneg : 0 ≤ E.t L := Finset.sum_nonneg fun k _ => by split_ifs <;> [exact E.nonneg k; exact le_rfl]

lemma sum_QQ (j j' : J) : ∑ i, E.Q L i j * E.Q L i j' = E.R L j j' := by
  unfold Q R
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have : ∀ l, ∑ i, E.sg L k * (E.v k i * E.v k j) * (E.sg L l * (E.v l i * E.v l j')) =
      E.sg L k * E.sg L l * (E.v k j * E.v l j') * if k = l then 1 else 0 := fun l => by
    rw [← E.rows k l, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [this]
  simp [sq]

lemma sg_abs (k : J) : |E.sg L k| = E.sg L k ^ 2 := by unfold sg; split_ifs <;> norm_num

variable {L}

lemma sum_sq (hL : 0 < L) : ∑ k, E.sg L k ^ 2 ≤ E.q + E.t L / L := by
  rw [q, t, Finset.card_filter, Nat.cast_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold sg
  by_cases h : E.lam k = 0
  · have : ¬ L < E.lam k := by rw [h]; exact not_lt.2 hL.le
    rw [if_pos h, if_pos h, if_neg this]; norm_num
  · rw [if_neg h, if_neg h]
    by_cases h' : L < E.lam k
    · rw [if_pos h', if_pos h']
      have : 1 ≤ E.lam k / L := (one_le_div hL).2 h'.le
      push_cast; linarith
    · rw [if_neg h', if_neg h']; norm_num

lemma sum_diag (d : J → ℝ) (φ : J → ℝ) : ∑ i, (∑ k, φ k * (E.v k i * E.v k i)) * d i =
    ∑ k, φ k * ∑ i, E.v k i ^ 2 * d i := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma norm_row (k : J) : ∑ i, E.v k i ^ 2 = 1 := by simpa [sq] using E.rows k k

lemma row_le {d : J → ℝ} {D : ℝ} (h : ∀ i, d i ≤ D) (k : J) : ∑ i, E.v k i ^ 2 * d i ≤ D := by
  calc _ ≤ ∑ i, E.v k i ^ 2 * D := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
    _ = D := by rw [← Finset.sum_mul, norm_row, one_mul]

lemma le_row {d : J → ℝ} {D : ℝ} (h : ∀ i, D ≤ d i) (k : J) : D ≤ ∑ i, E.v k i ^ 2 * d i := by
  calc D = ∑ i, E.v k i ^ 2 * D := by rw [← Finset.sum_mul, norm_row, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)

lemma R_diag (hL : 0 < L) {d : J → ℝ} {D : ℝ} (h0 : ∀ i, 0 ≤ d i) (h : ∀ i, d i ≤ D) (hD : 0 ≤ D) :
    ∑ i, E.R L i i * d i ≤ D * (E.q + E.t L / L) := by
  unfold R
  rw [E.sum_diag]
  calc _ ≤ ∑ k, E.sg L k ^ 2 * D := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (E.row_le h k) (sq_nonneg _)
    _ = D * ∑ k, E.sg L k ^ 2 := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (E.sum_sq hL) hD

lemma Q_diag (hL : 0 < L) {d : J → ℝ} {D m : ℝ} (h0 : ∀ i, m ≤ d i) (h : ∀ i, d i ≤ D) (hD : 0 ≤ D) :
    m * E.q - D * (E.t L / L) ≤ ∑ i, E.Q L i i * d i := by
  unfold Q
  rw [E.sum_diag, q, t, Finset.card_filter, Nat.cast_sum, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := E.row_le h k
  have h2 := E.le_row h0 k
  unfold sg
  by_cases hk : E.lam k = 0
  · have : ¬ L < E.lam k := by rw [hk]; exact not_lt.2 hL.le
    rw [if_pos hk, if_pos hk, if_neg this]; norm_num; exact h2
  · rw [if_neg hk, if_neg hk]
    by_cases h' : L < E.lam k
    · rw [if_pos h', if_pos h']
      have : 1 ≤ E.lam k / L := (one_le_div hL).2 h'.le
      push_cast; nlinarith
    · rw [if_neg h', if_neg h']; norm_num

lemma Q_gram (hL : 0 < L) : ∑ i, ∑ j, E.Q L i j * ⟪x i, x j⟫ = -E.t L := by
  have h1 : ∀ i j, E.Q L i j * ⟪x i, x j⟫ = ∑ k, ∑ l, E.sg L k * E.lam l * ((E.v k i * E.v l i) * (E.v k j * E.v l j)) := by
    intro i j
    rw [Q, E.gram, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ i, ∑ j, E.Q L i j * ⟪x i, x j⟫ = ∑ k, ∑ l, E.sg L k * E.lam l * (if k = l then 1 else 0) := by
    simp_rw [h1]
    calc _ = ∑ i, ∑ k, ∑ l, ∑ j, E.sg L k * E.lam l * ((E.v k i * E.v l i) * (E.v k j * E.v l j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, E.sg L k * E.lam l * ((E.v k i * E.v l i) * (E.v k j * E.v l j)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [E.rows k l]
          split_ifs <;> simp
  rw [h2, t, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold sg
  by_cases hk : E.lam k = 0
  · simp [hk]
  · rw [if_neg hk]; split_ifs <;> ring

/-- Key estimate for one rank-one factor. -/
lemma key (hL : 0 < L) (y : J → ℝ) (k : J) : 0 ≤ ∑ i, ∑ j, E.v k i * E.v k j * (⟪x i, x j⟫ * (y i * y j)) := by
  have : ∑ i, ∑ j, E.v k i * E.v k j * (⟪x i, x j⟫ * (y i * y j)) = ‖∑ i, (E.v k i * y i) • x i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]; positivity

lemma key_sum (hL : 0 < L) (y : J → ℝ) :
    ∑ k, E.sg L k ^ 2 * ∑ i, ∑ j, E.v k i * E.v k j * (⟪x i, x j⟫ * (y i * y j)) ≤
      L * ∑ k, E.sg L k ^ 2 * ∑ i, E.v k i ^ 2 * y i ^ 2 +
        ∑ l, (if L < E.lam l then E.lam l else 0) * ∑ i, E.v l i ^ 2 * y i ^ 2 := by
  let w : J → J → ℝ := fun k l => (∑ i, E.v k i * E.v l i * y i) ^ 2
  have h1 : ∀ k, ∑ i, ∑ j, E.v k i * E.v k j * (⟪x i, x j⟫ * (y i * y j)) = ∑ l, E.lam l * w k l := by
    intro k
    simp_rw [E.gram, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ l, ∑ i, ∑ j, E.v k i * E.v k j * (E.lam l * (E.v l i * E.v l j) * (y i * y j)) := by
          exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          show _ = E.lam l * (∑ i, E.v k i * E.v l i * y i) ^ 2
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  have hpars : ∀ k, ∑ l, w k l = ∑ i, E.v k i ^ 2 * y i ^ 2 := by
    intro k
    simp only [w, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have : ∀ j, ∑ l, E.v k i * E.v l i * y i * (E.v k j * E.v l j * y j) =
        E.v k i * y i * (E.v k j * y j) * if i = j then 1 else 0 := fun j => by
      rw [← E.cols i j, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [this]; simp; ring
  have hsym : ∀ k l, w k l = w l k := fun k l => by
    simp only [w]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hw : ∀ k l, 0 ≤ w k l := fun k l => sq_nonneg _
  have hs1 : ∀ k, E.sg L k ^ 2 ≤ 1 := fun k => by unfold sg; split_ifs <;> norm_num
  simp_rw [h1]
  calc _ ≤ ∑ k, ∑ l, (L * (E.sg L k ^ 2 * w k l) + (if L < E.lam l then E.lam l else 0) * w k l) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        have a1 := mul_nonneg (sq_nonneg (E.sg L k)) (hw k l)
        split_ifs with h
        · have a2 := mul_nonneg (E.nonneg l) (hw k l)
          have a3 : E.sg L k ^ 2 * (E.lam l * w k l) ≤ 1 * (E.lam l * w k l) := mul_le_mul_of_nonneg_right (hs1 k) a2
          have a4 := mul_nonneg hL.le a1
          linarith
        · have := mul_le_mul_of_nonneg_right (not_lt.1 h) a1
          linarith
    _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpars]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum]; congr 1
        simp_rw [fun k => hsym k l]; exact hpars l

/-- Entrywise powers against the dual matrix and its square. -/
theorem pow_bound (hL : 0 < L) {A : ℝ} (hA : ∀ i, ‖x i‖ ^ 2 ≤ A) (hA0 : 0 ≤ A) (p : ℕ) :
    (∑ i, ∑ j, E.R L i j * ⟪x i, x j⟫ ^ (p + 1) ≤ A ^ p * (L * E.q + 2 * E.t L)) ∧
      |∑ i, ∑ j, E.Q L i j * ⟪x i, x j⟫ ^ (p + 1)| ≤ A ^ p * (L * E.q + 2 * E.t L) := by
  obtain ⟨I, _, y, hy⟩ := gram_pow x p
  let B : J → ℝ := fun k => ∑ κ, ∑ i, ∑ j, E.v k i * E.v k j * (⟪x i, x j⟫ * (y κ i * y κ j))
  have hB : ∀ k, 0 ≤ B k := fun k => Finset.sum_nonneg fun κ _ => E.key hL _ k
  have hrep : ∀ φ : J → ℝ, ∑ i, ∑ j, (∑ k, φ k * (E.v k i * E.v k j)) * ⟪x i, x j⟫ ^ (p + 1) = ∑ k, φ k * B k := by
    intro φ
    have e : ∀ k, B k = ∑ i, ∑ j, E.v k i * E.v k j * ⟪x i, x j⟫ ^ (p + 1) := fun k => by
      simp only [B]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', hy, Finset.mul_sum, Finset.mul_sum]
    simp_rw [e, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ i, ∑ k, ∑ j, φ k * (E.v k i * E.v k j) * ⟪x i, x j⟫ ^ (p + 1) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hdiag : ∀ i, ∑ κ, y κ i ^ 2 ≤ A ^ p := fun i => by
    have := hy i i
    rw [real_inner_self_eq_norm_sq] at this
    simp_rw [sq (y _ i)]
    rw [← this]; exact pow_le_pow_left₀ (sq_nonneg _) (hA i) p
  have hrow : ∀ k, ∑ κ, ∑ i, E.v k i ^ 2 * y κ i ^ 2 ≤ A ^ p := fun k => by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact E.row_le hdiag k
  have hmain : ∑ k, E.sg L k ^ 2 * B k ≤ A ^ p * (L * E.q + 2 * E.t L) := by
    have h1 := Finset.sum_le_sum fun κ (_ : κ ∈ (Finset.univ : Finset I)) => E.key_sum hL (y κ)
    have e1 : ∑ κ, ∑ k, E.sg L k ^ 2 * ∑ i, ∑ j, E.v k i * E.v k j * (⟪x i, x j⟫ * (y κ i * y κ j)) =
        ∑ k, E.sg L k ^ 2 * B k := by
      rw [Finset.sum_comm]; simp only [B, Finset.mul_sum]
    rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    refine h1.trans ?_
    have h2 : ∑ κ, ∑ k, E.sg L k ^ 2 * ∑ i, E.v k i ^ 2 * y κ i ^ 2 ≤ A ^ p * (E.q + E.t L / L) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      calc _ ≤ ∑ k, E.sg L k ^ 2 * A ^ p := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) (sq_nonneg _)
        _ = A ^ p * ∑ k, E.sg L k ^ 2 := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (E.sum_sq hL) (by positivity)
    have h3 : ∑ κ, ∑ l, (if L < E.lam l then E.lam l else 0) * ∑ i, E.v l i ^ 2 * y κ i ^ 2 ≤ A ^ p * E.t L := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      rw [t, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_comm (A ^ p)]
      exact mul_le_mul_of_nonneg_left (hrow k) (by split_ifs <;> [exact E.nonneg k; exact le_rfl])
    have h4 := mul_le_mul_of_nonneg_left h2 hL.le
    have h5 : L * (A ^ p * (E.q + E.t L / L)) = A ^ p * (L * E.q + E.t L) := by field_simp
    linarith
  refine ⟨?_, ?_⟩
  · unfold R; rw [hrep]; exact hmain
  · unfold Q; rw [hrep]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) hmain)
    exact Finset.sum_congr rfl fun k _ => by rw [abs_mul, sg_abs, abs_of_nonneg (hB k)]

/-- Entrywise odd power series against the dual matrix. -/
theorem series_bound (hL : 0 < L) {A : ℝ} (hA : ∀ i, ‖x i‖ ^ 2 ≤ A) (hA0 : 0 ≤ A) {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ s, HasSum (fun m => a m * s ^ (2 * m + 1)) (f s)) {F : ℝ} (hF : HasSum (fun m => |a m| * A ^ (2 * m)) F) :
    |∑ i, ∑ j, E.Q L i j * f ⟪x i, x j⟫| ≤ F * (L * E.q + 2 * E.t L) ∧
      ((∀ m, 0 ≤ a m) → ∑ i, ∑ j, E.R L i j * f ⟪x i, x j⟫ ≤ F * (L * E.q + 2 * E.t L)) := by
  have hs : ∀ W : J → J → ℝ, HasSum (fun m => a m * ∑ i, ∑ j, W i j * ⟪x i, x j⟫ ^ (2 * m + 1))
      (∑ i, ∑ j, W i j * f ⟪x i, x j⟫) := fun W => by
    have := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset J)) => hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset J)) =>
      (hf ⟪x i, x j⟫).mul_left (W i j)
    convert this using 2 with m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hF' := hF.mul_right (L * E.q + 2 * E.t L)
  refine ⟨?_, fun ha => ?_⟩
  · have hb : ∀ m, ‖a m * ∑ i, ∑ j, E.Q L i j * ⟪x i, x j⟫ ^ (2 * m + 1)‖ ≤
        |a m| * A ^ (2 * m) * (L * E.q + 2 * E.t L) := fun m => by
      rw [Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (E.pow_bound hL hA hA0 (2 * m)).2 (abs_nonneg _)
    rw [← (hs (E.Q L)).tsum_eq, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hF' hb
  · refine hasSum_le (fun m => ?_) (hs (E.R L)) hF'
    rw [mul_assoc, abs_of_nonneg (ha m)]
    exact mul_le_mul_of_nonneg_left (E.pow_bound hL hA hA0 (2 * m)).1 (ha m)

end EigenData
end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
