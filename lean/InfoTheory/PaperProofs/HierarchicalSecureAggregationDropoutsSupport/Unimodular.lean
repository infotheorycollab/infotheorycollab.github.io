import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Unimodular Subset Matrices (Lemma 2 and Switching Matrix for Theorem 4)

Formalizes:
- Lemma 2 (`lem_unimod_matrix`): for all `n ≥ 2` and `1 ≤ m ≤ n - 1`, there exist `n` subsets
  `S_1, ..., S_n ⊆ Fin n`, each of cardinality `m` or `m + 1`, whose `n × n` `{0, 1}`-incidence
  matrix has determinant `±1` over `ℤ` (and is hence invertible over every commutative ring / field).
- Switching unimodular matrix (`switching_unimod_matrix`): for `n ≥ 2`, `1 ≤ m ≤ n - 1`, and
  `a ≥ 1`, the `(n + a) × (n + a)` `{0, 1}`-incidence matrix of Theorem 4 has determinant `±1`
  over `ℤ` (and is hence invertible over every finite field `Fq`).
-/

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

open Matrix Finset

section UnimodularSubset

variable {n : ℕ} {R : Type*} [CommRing R]

def unimodRows (s : Finset (Fin n)) (p i : Fin n) : Finset (Fin n) :=
  if i ∈ s then insert p (s.erase i) else insert i s

def incidence (S : Fin n → Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j ∈ S i then 1 else 0

def unimodBack (s : Finset (Fin n)) (p : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i ∈ s then
      (if j = p then 1 else 0) - (if j = i then 1 else 0)
    else
      (if j = i then 1 else 0) - ∑ k ∈ s, ((if j = p then (1 : R) else 0) - (if j = k then 1 else 0))

theorem unimodRows_card (s : Finset (Fin n)) {p : Fin n} (hp : p ∉ s) (i : Fin n) :
    (unimodRows s p i).card = s.card ∨ (unimodRows s p i).card = s.card + 1 := by
  unfold unimodRows
  by_cases hi : i ∈ s
  · left
    have he : p ∉ s.erase i := fun h => hp (mem_erase.mp h).2
    rw [ite_eq_left hi, card_insert_of_notMem he, card_erase_add_one hi]
  · right
    rw [ite_eq_right hi, card_insert_of_notMem hi]

theorem unimod_diff (s : Finset (Fin n)) {p : Fin n} (hp : p ∉ s) {i : Fin n} (hi : i ∈ s)
    (j : Fin n) :
    (incidence (R := R) (unimodRows s p) p j - incidence (R := R) (unimodRows s p) i j) =
      if i = j then 1 else 0 := by
  have hip : i ≠ p := by rintro rfl; exact hp hi
  by_cases hij : i = j
  · subst j
    simp [incidence, unimodRows, hp, hi, hip]
  · simp [incidence, unimodRows, hp, hi, hij, Ne.symm hij]

theorem unimodBack_mul_incidence (s : Finset (Fin n)) {p : Fin n} (hp : p ∉ s) :
    unimodBack (R := R) s p * incidence (unimodRows s p) = 1 := by
  let A : Matrix (Fin n) (Fin n) R := incidence (unimodRows s p)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i ∈ s
  · have h1 : ∑ x : Fin n, unimodBack (R := R) s p i x * A x j =
        A p j - A i j := by
      simp only [unimodBack, Matrix.of_apply, ite_eq_left hi, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1]
    exact unimod_diff s hp hi j
  · have hsum : ∑ k ∈ s, (A p j - A k j) = if j ∈ s then 1 else 0 := by
      calc
        ∑ k ∈ s, (A p j - A k j) = ∑ k ∈ s, if k = j then (1 : R) else 0 :=
          sum_congr rfl fun k hk => unimod_diff s hp hk j
        _ = if j ∈ s then 1 else 0 := by simp
    have h1 : ∑ x : Fin n, unimodBack (R := R) s p i x * A x j =
        A i j - ∑ k ∈ s, (A p j - A k j) := by
      have hstep : ∑ x : Fin n, unimodBack (R := R) s p i x * A x j =
          (∑ x : Fin n, (if x = i then (1 : R) else 0) * A x j) -
          (∑ x : Fin n, (∑ k ∈ s, ((if x = p then (1 : R) else 0) - if x = k then 1 else 0)) * A x j) := by
        simp only [unimodBack, Matrix.of_apply, ite_eq_right hi, sub_mul, Finset.sum_sub_distrib]
      rw [hstep]
      have hleft : (∑ x : Fin n, (if x = i then (1 : R) else 0) * A x j) = A i j := by
        simp
      rw [hleft]
      congr 1
      calc
        ∑ x : Fin n, (∑ k ∈ s, ((if x = p then (1 : R) else 0) - if x = k then 1 else 0)) * A x j
          = ∑ x : Fin n, ∑ k ∈ s, (((if x = p then (1 : R) else 0) - if x = k then 1 else 0) * A x j) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_mul ..
        _ = ∑ k ∈ s, ∑ x : Fin n, (((if x = p then (1 : R) else 0) - if x = k then 1 else 0) * A x j) :=
              Finset.sum_comm
        _ = ∑ k ∈ s, (A p j - A k j) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [sub_mul, Finset.sum_sub_distrib]
    rw [h1, hsum]
    by_cases hij : i = j
    · subst j
      simp [A, incidence, unimodRows, hi]
    · simp [A, incidence, unimodRows, hi, hij, Ne.symm hij]

/-- **Lemma 2 (Unimodular Subset Matrix)**: For all integers `n ≥ 2` and `1 ≤ m ≤ n - 1`,
    there exist `n` subsets `S_1, ..., S_n ⊆ Fin n`, each of cardinality `m` or `m + 1`,
    whose `n × n` `{0, 1}`-incidence matrix has determinant `±1` over `ℤ` (and is therefore
    invertible over every commutative ring `K`, in particular every finite field `Fq`). -/
theorem lem_unimod_matrix {n m : ℕ} (hn : 2 ≤ n) (_hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    ∃ S : Fin n → Finset (Fin n),
      (∀ i, (S i).card = m ∨ (S i).card = m + 1) ∧
      ((incidence (R := ℤ) S).det = 1 ∨ (incidence (R := ℤ) S).det = -1) ∧
      ∀ (K : Type*) [CommRing K], IsUnit (incidence (R := K) S).det := by
  have hm : m < n := by omega
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := m) (by simpa using hm.le)
  have hex : ∃ p : Fin n, p ∉ s := by
    by_contra h
    have hall : ∀ p : Fin n, p ∈ s := fun p => by
      by_contra hn'
      exact h ⟨p, hn'⟩
    have he : s = univ := Finset.eq_univ_of_forall hall
    rw [he, card_univ, Fintype.card_fin] at hs
    omega
  obtain ⟨p, hp⟩ := hex
  refine ⟨unimodRows s p, fun i => ?_, ?_, fun K _ => ?_⟩
  · simpa only [hs] using unimodRows_card s hp i
  · apply Int.eq_one_or_neg_one_of_mul_eq_one (v := (unimodBack (R := ℤ) s p).det)
    rw [mul_comm, ← Matrix.det_mul, unimodBack_mul_incidence s hp, Matrix.det_one]
  · have hmul : (incidence (R := K) (unimodRows s p)).det * (unimodBack (R := K) s p).det = 1 := by
      rw [mul_comm, ← Matrix.det_mul, unimodBack_mul_incidence s hp, Matrix.det_one]
    exact ⟨⟨_, _, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

/-- Block-extension unimodularity for Theorem 4 (Colluder-Switching):
    Given a `n × n` unimodular matrix `A` (with left inverse `B`), a fixed base row `r₀ : Fin n`,
    an arbitrary `v : Fin n → Fin a → R` on row `r_omit` (represented by `w : Fin a → R` on row `r₀`),
    if we construct the `(Fin n ⊕ Fin a) × (Fin n ⊕ Fin a)` matrix where:
    - the top-left `n × n` block is `A`
    - the top-right `n × a` block has `v` (specifically: row `r_omit` has entries `c_j`, all other
      top rows have `0`)
    - the bottom-left `a × n` block repeats row `r₀` of `A`
    - the bottom-right `a × a` block is `1` (identity `I_a`)
    then the resulting block matrix is unimodular (has a left inverse over every `CommRing R`,
    and determinant `±1` over `ℤ`). -/
def switchingMatrix {n a : ℕ} (A : Matrix (Fin n) (Fin n) R) (r₀ : Fin n)
    (topRight : Matrix (Fin n) (Fin a) R) :
    Matrix (Fin n ⊕ Fin a) (Fin n ⊕ Fin a) R :=
  Matrix.fromBlocks A topRight (Matrix.of fun _ j => A r₀ j) 1

def switchingInv {n a : ℕ} (B : Matrix (Fin n) (Fin n) R) (r₀ : Fin n)
    (topRight : Matrix (Fin n) (Fin a) R) :
    Matrix (Fin n ⊕ Fin a) (Fin n ⊕ Fin a) R :=
  let E : Matrix (Fin a) (Fin n) R := Matrix.of fun _ j => if j = r₀ then 1 else 0
  let P : Matrix (Fin n) (Fin n) R := 1 + topRight * E
  Matrix.fromBlocks (B * P) (-(B * topRight))
    (Matrix.of fun _ j => if j = r₀ then (-1 : R) else 0) 1

theorem switchingInv_mul_switchingMatrix {n a : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hBA : B * A = 1) (r₀ : Fin n) (topRight : Matrix (Fin n) (Fin a) R)
    (htop : ∀ j, topRight r₀ j = 0) :
    switchingInv B r₀ topRight * switchingMatrix A r₀ topRight = 1 := by
  unfold switchingInv switchingMatrix
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  set E : Matrix (Fin a) (Fin n) R := Matrix.of fun _ j => if j = r₀ then 1 else 0
  set R0 : Matrix (Fin a) (Fin n) R := Matrix.of fun _ j => A r₀ j
  have hEA : E * A = R0 := by
    ext i j
    simp [E, R0, Matrix.mul_apply]
  have hET : E * topRight = 0 := by
    ext i j
    simp [E, Matrix.mul_apply, htop j]
  have hnegE : (Matrix.of fun (_ : Fin a) (j : Fin n) => if j = r₀ then (-1 : R) else 0) = -E := by
    ext i j; by_cases h : j = r₀ <;> simp [E, h]
  congr 1
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.neg_mul, hBA, hEA, add_neg_cancel_right]
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.neg_mul, hET, Matrix.mul_zero, add_zero, add_neg_cancel]
  · rw [hnegE, Matrix.neg_mul, hEA, Matrix.one_mul, neg_add_cancel]
  · rw [hnegE, Matrix.neg_mul, hET, neg_zero, zero_add, Matrix.one_mul]

theorem switchingMatrix_det_eq_pm_one {n a : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hBA : B * A = 1) (r₀ : Fin n) (topRight : Matrix (Fin n) (Fin a) ℤ)
    (htop : ∀ j, topRight r₀ j = 0) :
    (switchingMatrix A r₀ topRight).det = 1 ∨ (switchingMatrix A r₀ topRight).det = -1 := by
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := (switchingInv B r₀ topRight).det)
  rw [mul_comm, ← Matrix.det_mul, switchingInv_mul_switchingMatrix hBA r₀ topRight htop,
    Matrix.det_one]

theorem switchingMatrix_isUnit_det {n a : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hBA : B * A = 1) (r₀ : Fin n) (topRight : Matrix (Fin n) (Fin a) R)
    (htop : ∀ j, topRight r₀ j = 0) :
    IsUnit (switchingMatrix A r₀ topRight).det := by
  have hmul : (switchingMatrix A r₀ topRight).det * (switchingInv B r₀ topRight).det = 1 := by
    rw [mul_comm, ← Matrix.det_mul, switchingInv_mul_switchingMatrix hBA r₀ topRight htop,
      Matrix.det_one]
  exact ⟨⟨_, _, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

end UnimodularSubset

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
