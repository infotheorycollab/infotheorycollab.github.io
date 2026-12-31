module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.Delsarte
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.BigOperators.Field

/-!
# Discrete Racah Scheme, Krein Positivity, and Discrete Carré-du-Champ (Theorem 1, Parts 3–4)

Formalizes Section II and Theorem 1, Parts 3 and 4 of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*:
- Discrete Racah parameters `racahX`, `racahA`, `racahW`, three-term recurrence `racahP`,
  Racah--MacWilliams matrix `racahC`, and discrete Racah transform `racahHat`.
- Self-adjointness of the discrete Racah difference operator `racahD`, eigenvalue equation
  `racahD P_a = x_a P_a`, and the pointwise Carré-du-Champ identity
  `2 Γ(f, f) = 2 f (D f) - D (f^2) ≥ 0`.
- `thm_cdc_part3_krein_nonneg`: Racah Krein positivity `⟨P_a P_b, P_L⟩_w ≥ 0` via Choi-matrix
  orthogonality and complete positivity of `SU(2)`-covariant channels `Φ_L`.
- `thm_cdc_part3_krein_triangle`: triangle vanishing `⟨P_a P_b, P_L⟩_w = 0` for `L > a + b`
  or `L < |a - b|`.
- `thm_cdc_part3_cdc_identity`: exact Racah coefficient formula `eq:cdc_identity`.
- `thm_cdc_part4_zero_tail`: exact algebraic zero-tail nonpositivity for
  `F = G₀^2 + λ Γ(G₁, G₁)`.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset
open scoped Matrix

/-- Normalized Racah grid point `x_{L'} = L'(L'+1) / (n(n+1))`. -/
def racahX (n L : ℕ) : ℝ :=
  (L : ℝ) * ((L : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1))

/-- Tridiagonal recurrence weight `a_k = k((n+1)^2 - k^2) / (2n(n+1))`. -/
def racahA (n k : ℕ) : ℝ :=
  (k : ℝ) * (((n : ℝ) + 1) ^ 2 - (k : ℝ) ^ 2) / (2 * (n : ℝ) * ((n : ℝ) + 1))

/-- Orthogonality weight `w(L') = (2L' + 1) / (n + 1)^2`. -/
def racahW (n L : ℕ) : ℝ :=
  (2 * (L : ℝ) + 1) / ((n : ℝ) + 1) ^ 2

lemma racahA_zero (n : ℕ) : racahA n 0 = 0 := by simp [racahA]

lemma racahA_succ_n (n : ℕ) : racahA n (n + 1) = 0 := by
  simp [racahA]

lemma racahA_pos {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < racahA n k := by
  unfold racahA
  have h1 : (0 : ℝ) < (k : ℝ) := by positivity
  have h2 : (0 : ℝ) < 2 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have h3 : (k : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (show k < n + 1 by omega)
  have h4 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
  exact div_pos (mul_pos h1 h4) h2

lemma racahA_nonneg {n k : ℕ} (hk : k ≤ n + 1) : 0 ≤ racahA n k := by
  unfold racahA
  have h1 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ 2 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have h3 : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
  have h4 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
  exact div_nonneg (mul_nonneg h1 h4) h2

lemma racahW_pos (n L : ℕ) : 0 < racahW n L := by
  unfold racahW; positivity

/-- Normalized discrete Racah polynomials `P_k(x)` defined by the three-term recurrence
`a_{k+1}(P_{k+1}(x) - P_k(x)) - a_k(P_k(x) - P_{k-1}(x)) + (2k+1) x P_k(x) = 0`. -/
def racahP (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 1 - x / racahA n 1
  | k + 2, x =>
      let p1 := racahP n (k + 1) x
      let p0 := racahP n k x
      p1 + (racahA n (k + 1) * (p1 - p0) - (2 * ((k + 1 : ℕ) : ℝ) + 1) * x * p1) /
        racahA n (k + 2)

lemma racahP_zero (n : ℕ) (x : ℝ) : racahP n 0 x = 1 := rfl

lemma racahP_one (n : ℕ) (x : ℝ) : racahP n 1 x = 1 - x / racahA n 1 := rfl

/-- Three-term recurrence `eq:racah_rec` at `k = 0`. -/
lemma racahP_rec_zero {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    racahA n 1 * (racahP n 1 x - racahP n 0 x) + x * racahP n 0 x = 0 := by
  rw [racahP_zero, racahP_one]
  have ha1 : racahA n 1 ≠ 0 := (racahA_pos hn le_rfl hn).ne'
  field_simp
  ring

/-- Three-term recurrence `eq:racah_rec` for `1 ≤ k < n`. -/
lemma racahP_rec_succ {n k : ℕ} (hn : 1 ≤ n) (hk : k + 1 < n) (x : ℝ) :
    racahA n (k + 2) * (racahP n (k + 2) x - racahP n (k + 1) x) -
      racahA n (k + 1) * (racahP n (k + 1) x - racahP n k x) +
      (2 * ((k + 1 : ℕ) : ℝ) + 1) * x * racahP n (k + 1) x = 0 := by
  have ha2 : racahA n (k + 2) ≠ 0 := (racahA_pos hn (by omega) (by omega)).ne'
  simp only [racahP]
  field_simp
  ring

/-- Polynomial version of `racahP n k`, showing `racahP n k` is a polynomial of degree `≤ k`. -/
def racahPoly (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 1 - Polynomial.C (1 / racahA n 1) * Polynomial.X
  | k + 2 =>
      let p1 := racahPoly n (k + 1)
      let p0 := racahPoly n k
      p1 + Polynomial.C (1 / racahA n (k + 2)) *
        (Polynomial.C (racahA n (k + 1)) * (p1 - p0) -
          Polynomial.C (2 * ((k + 1 : ℕ) : ℝ) + 1) * Polynomial.X * p1)

lemma racahPoly_eval (n : ℕ) : ∀ k x, (racahPoly n k).eval x = racahP n k x
  | 0, x => by simp [racahPoly, racahP]
  | 1, x => by
    simp only [racahPoly, racahP, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  | k + 2, x => by
    simp only [racahPoly, racahP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, racahPoly_eval n (k + 1) x, racahPoly_eval n k x]
    ring

lemma racahPoly_natDegree_le (n : ℕ) : ∀ k, (racahPoly n k).natDegree ≤ k
  | 0 => by simp [racahPoly]
  | 1 => by
    simp only [racahPoly]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  | k + 2 => by
    have ih1 := racahPoly_natDegree_le n (k + 1)
    have ih0 := racahPoly_natDegree_le n k
    simp only [racahPoly]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (ih1.trans (by omega)) ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (ih1.trans (by omega)) (ih0.trans (by omega)))
    · have hX : (Polynomial.C (2 * ((k + 1 : ℕ) : ℝ) + 1) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_X_le
      exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- Leading coefficient of `racahPoly n k` is nonzero for `k ≤ n`, so `natDegree = k`. -/
lemma racahPoly_coeff_top_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ∀ k ≤ n, (racahPoly n k).coeff k ≠ 0
  | 0, _ => by simp [racahPoly]
  | 1, h1 => by
    have ha1 : racahA n 1 ≠ 0 := (racahA_pos hn le_rfl h1).ne'
    simp only [racahPoly, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X]
    simp [ha1]
  | k + 2, hk2 => by
    have ha2 : racahA n (k + 2) ≠ 0 := (racahA_pos hn (by omega) hk2).ne'
    have ih1 : (racahPoly n (k + 1)).coeff (k + 1) ≠ 0 :=
      racahPoly_coeff_top_ne_zero hn (k + 1) (by omega)
    have hdeg1 : (racahPoly n (k + 1)).natDegree ≤ k + 1 := racahPoly_natDegree_le n (k + 1)
    have hdeg0 : (racahPoly n k).natDegree ≤ k := racahPoly_natDegree_le n k
    have hc1 : (racahPoly n (k + 1)).coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc0 : (racahPoly n k).coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [racahPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      hc1, hc0, sub_zero, mul_zero, zero_add, zero_sub]
    have hX : (Polynomial.C (2 * ((k + 1 : ℕ) : ℝ) + 1) * Polynomial.X *
        racahPoly n (k + 1)).coeff (k + 2) =
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * (racahPoly n (k + 1)).coeff (k + 1) := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    rw [hX]
    have hpos : (2 * ((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    exact mul_ne_zero (one_div_ne_zero ha2) (neg_ne_zero.mpr (mul_ne_zero hpos ih1))

/-- Every polynomial of degree `≤ m ≤ n` is a linear combination of `racahPoly n 0, ..., racahPoly n m`. -/
lemma poly_eq_sum_racahPoly {n : ℕ} (hn : 1 ≤ n) :
    ∀ m ≤ n, ∀ q : Polynomial ℝ, q.natDegree ≤ m →
      ∃ c : Fin (m + 1) → ℝ, q = ∑ j : Fin (m + 1), Polynomial.C (c j) * racahPoly n j.val
  | 0, _, q, hq => by
    refine ⟨fun _ => q.coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [racahPoly, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
  | m + 1, hm, q, hq => by
    have htop : (racahPoly n (m + 1)).coeff (m + 1) ≠ 0 :=
      racahPoly_coeff_top_ne_zero hn (m + 1) hm
    let α : ℝ := q.coeff (m + 1) / (racahPoly n (m + 1)).coeff (m + 1)
    let q' : Polynomial ℝ := q - Polynomial.C α * racahPoly n (m + 1)
    have hdeg_q' : q'.natDegree ≤ m := by
      have hle : q'.natDegree ≤ m + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le hq ?_)
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact racahPoly_natDegree_le n (m + 1)
      have hcoeff : q'.coeff (m + 1) = 0 := by
        simp only [q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, α]
        rw [div_mul_cancel₀ _ htop, sub_self]
      by_contra hgt
      push Not at hgt
      have heq : q'.natDegree = m + 1 := by omega
      have hne : q' ≠ 0 := by
        intro h0; simp [h0] at heq
      have hlc : q'.coeff q'.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      rw [heq] at hlc
      exact hlc hcoeff
    obtain ⟨c', hc'⟩ := poly_eq_sum_racahPoly hn m (by omega) q' hdeg_q'
    refine ⟨Fin.snoc c' α, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [← hc']
    simp [q']

/-- Racah--MacWilliams matrix `C_{L, L'} = ((2L + 1) / (n + 1)) P_L(x_{L'})`. -/
def racahC (n : ℕ) (L L' : Fin (n + 1)) : ℝ :=
  (2 * (L.val : ℝ) + 1) / ((n : ℝ) + 1) * racahP n L.val (racahX n L'.val)

/-- Weighted `w`-inner product `⟨f, g⟩_w = ∑_{L'=0}^n w(L') f(L') g(L')`. -/
def racahInner (n : ℕ) (f g : Row n) : ℝ :=
  ∑ L' : Fin (n + 1), racahW n L'.val * f L' * g L'

/-- Discrete Racah coefficient `Fhat_L = ⟨F, P_L⟩_w`. -/
def racahHat (n : ℕ) (F : Row n) (L : Fin (n + 1)) : ℝ :=
  racahInner n F (fun L' => racahP n L.val (racahX n L'.val))

/-- Racah linearization (Krein) coefficient `⟨P_a P_b, P_L⟩_w`. -/
def racahKrein (n : ℕ) (a b L : Fin (n + 1)) : ℝ :=
  ∑ L' : Fin (n + 1),
    racahW n L'.val * racahP n a.val (racahX n L'.val) *
      racahP n b.val (racahX n L'.val) * racahP n L.val (racahX n L'.val)

lemma racahKrein_symm_ab (n : ℕ) (a b L : Fin (n + 1)) :
    racahKrein n a b L = racahKrein n b a L := by
  unfold racahKrein
  refine sum_congr rfl fun L' _ => by ring

lemma racahKrein_symm_bL (n : ℕ) (a b L : Fin (n + 1)) :
    racahKrein n a b L = racahKrein n a L b := by
  unfold racahKrein
  refine sum_congr rfl fun L' _ => by ring

/-- Discrete Racah difference operator `D` (`eq:D_op_def`). -/
def racahD (n : ℕ) (f : Row n) (L : Fin (n + 1)) : ℝ :=
  let nextTerm :=
    if h : L.val + 1 ≤ n then racahA n (L.val + 1) * (f L - f ⟨L.val + 1, by omega⟩) else 0
  let prevTerm :=
    if h : 1 ≤ L.val then racahA n L.val * (f L - f ⟨L.val - 1, by omega⟩) else 0
  (nextTerm + prevTerm) / (2 * (L.val : ℝ) + 1)

/-- Discrete Carré-du-Champ quadratic form `Γ(f, f)` (`eq:gamma_def`). -/
def racahGamma (n : ℕ) (f : Row n) (L : Fin (n + 1)) : ℝ :=
  let nextTerm :=
    if h : L.val + 1 ≤ n then racahA n (L.val + 1) * (f ⟨L.val + 1, by omega⟩ - f L) ^ 2 else 0
  let prevTerm :=
    if h : 1 ≤ L.val then racahA n L.val * (f L - f ⟨L.val - 1, by omega⟩) ^ 2 else 0
  (nextTerm + prevTerm) / (2 * (2 * (L.val : ℝ) + 1))

lemma racahGamma_nonneg (n : ℕ) (f : Row n) (L : Fin (n + 1)) :
    0 ≤ racahGamma n f L := by
  unfold racahGamma
  apply div_nonneg
  · apply add_nonneg
    · split_ifs with h
      · exact mul_nonneg (racahA_nonneg (by omega)) (sq_nonneg _)
      · exact le_rfl
    · split_ifs with h
      · exact mul_nonneg (racahA_nonneg (by omega)) (sq_nonneg _)
      · exact le_rfl
  · positivity

/-- Pointwise discrete Carré-du-Champ identity:
`2 Γ(f, f)(L') = 2 f(L') (D f)(L') - D(f^2)(L')`. -/
lemma racahGamma_pointwise (n : ℕ) (f : Row n) (L : Fin (n + 1)) :
    2 * racahGamma n f L =
      2 * f L * racahD n f L - racahD n (fun i => f i ^ 2) L := by
  unfold racahGamma racahD
  have hden : (2 * (L.val : ℝ) + 1) ≠ 0 := by positivity
  split_ifs <;> field_simp <;> ring

/-- Self-adjointness of `racahD` with respect to `racahInner` (summation by parts). -/
lemma racahD_selfAdjoint (n : ℕ) (f g : Row n) :
    racahInner n (racahD n f) g = racahInner n f (racahD n g) := by
  have hinner_symm : ∀ u v : Row n, racahInner n u v = racahInner n v u := by
    intro u v; unfold racahInner; refine sum_congr rfl fun L _ => by ring
  have hdir : ∀ u v : Row n,
      racahInner n (racahD n u) v =
        (1 / ((n : ℝ) + 1) ^ 2) *
          ∑ k : Fin n,
            racahA n (k.val + 1) *
              (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) *
              (v ⟨k.val, by omega⟩ - v ⟨k.val + 1, by omega⟩) := by
    intro u v
    unfold racahInner racahD racahW
    have hrewrite :
        ∑ L : Fin (n + 1),
          (2 * (L.val : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 *
            (((if h : L.val + 1 ≤ n then racahA n (L.val + 1) * (u L - u ⟨L.val + 1, by omega⟩) else 0) +
              (if h : 1 ≤ L.val then racahA n L.val * (u L - u ⟨L.val - 1, by omega⟩) else 0)) /
              (2 * (L.val : ℝ) + 1)) * v L =
        (1 / ((n : ℝ) + 1) ^ 2) *
          ((∑ L : Fin (n + 1),
              if h : L.val + 1 ≤ n then racahA n (L.val + 1) * (u L - u ⟨L.val + 1, by omega⟩) * v L else 0) +
           (∑ L : Fin (n + 1),
              if h : 1 ≤ L.val then racahA n L.val * (u L - u ⟨L.val - 1, by omega⟩) * v L else 0)) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun L _ => ?_
      have h2L : (2 * (L.val : ℝ) + 1) ≠ 0 := by positivity
      split_ifs <;> field_simp <;> ring
    rw [hrewrite]
    congr 1
    have hsum1 :
        (∑ L : Fin (n + 1),
          if h : L.val + 1 ≤ n then racahA n (L.val + 1) * (u L - u ⟨L.val + 1, by omega⟩) * v L else 0) =
        ∑ k : Fin n,
          racahA n (k.val + 1) * (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) * v ⟨k.val, by omega⟩ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hlast : ¬ (n + 1 ≤ n) := by omega
      simp only [hlast, dite_false, add_zero]
      refine sum_congr rfl fun k _ => ?_
      have hk : k.val + 1 ≤ n := k.isLt
      simp only [hk, dite_true]
      rfl
    have hsum2 :
        (∑ L : Fin (n + 1),
          if h : 1 ≤ L.val then racahA n L.val * (u L - u ⟨L.val - 1, by omega⟩) * v L else 0) =
        ∑ k : Fin n,
          racahA n (k.val + 1) * (u ⟨k.val + 1, by omega⟩ - u ⟨k.val, by omega⟩) * v ⟨k.val + 1, by omega⟩ := by
      rw [Fin.sum_univ_succ]
      have hnot0 : (if h : 1 ≤ (0 : Fin (n + 1)).val then
          racahA n (0 : Fin (n + 1)).val * (u 0 - u ⟨(0 : Fin (n + 1)).val - 1, by omega⟩) * v 0 else 0) = 0 :=
        dite_eq_right (by simp)
      rw [hnot0, zero_add]
      refine sum_congr rfl fun k _ => ?_
      have hk : 1 ≤ (Fin.succ k).val := by simp
      rw [dite_eq_left hk]
      simp only [Fin.val_succ, Nat.add_sub_cancel]
      rfl
    rw [hsum1, hsum2, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => by ring
  rw [hdir f g, hinner_symm f (racahD n g), hdir g f]
  congr 1
  refine sum_congr rfl fun k _ => by ring

/-- Eigenvalue equation `D P_a = x_a P_a` (assuming self-duality `P_a(x_{L'}) = P_{L'}(x_a)`
and the boundary recurrence at `L' = n`). -/
lemma racahD_eigen {n : ℕ} (hn : 1 ≤ n)
    (hselfDual : ∀ a L' : Fin (n + 1),
      racahP n a.val (racahX n L'.val) = racahP n L'.val (racahX n a.val))
    (hbdry : ∀ a : Fin (n + 1),
      racahA n n * (racahP n n (racahX n a.val) - racahP n (n - 1) (racahX n a.val)) =
        (2 * (n : ℝ) + 1) * racahX n a.val * racahP n n (racahX n a.val))
    (a L' : Fin (n + 1)) :
    racahD n (fun j => racahP n a.val (racahX n j.val)) L' =
      racahX n a.val * racahP n a.val (racahX n L'.val) := by
  unfold racahD
  have hden : (2 * (L'.val : ℝ) + 1) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  by_cases h0 : L'.val = 0
  · have h1 : L'.val + 1 ≤ n := by omega
    have hnot1 : ¬ (1 ≤ L'.val) := by omega
    simp only [h1, hnot1, dite_true, dite_false, add_zero]
    rw [hselfDual a L', hselfDual a ⟨L'.val + 1, by omega⟩]
    simp only [h0, Nat.cast_zero, mul_zero, zero_add, mul_one]
    have hrec := racahP_rec_zero hn (racahX n a.val)
    linarith
  · by_cases hlast : L'.val = n
    · have hnot : ¬ (L'.val + 1 ≤ n) := by omega
      have h1 : 1 ≤ L'.val := by omega
      simp only [hnot, h1, dite_false, dite_true, zero_add]
      rw [hselfDual a L', hselfDual a ⟨L'.val - 1, by omega⟩]
      simp only [hlast]
      have hb := hbdry a
      linarith
    · have h1 : L'.val + 1 ≤ n := by omega
      have h2 : 1 ≤ L'.val := by omega
      simp only [h1, h2, dite_true]
      rw [hselfDual a L', hselfDual a ⟨L'.val + 1, by omega⟩,
        hselfDual a ⟨L'.val - 1, by omega⟩]
      obtain ⟨k, hk⟩ : ∃ k, L'.val = k + 1 := ⟨L'.val - 1, by omega⟩
      have hkn : k + 1 < n := by omega
      have hrec := racahP_rec_succ hn hkn (racahX n a.val)
      have hsub : L'.val - 1 = k := by omega
      have hadd : L'.val + 1 = k + 2 := by omega
      change racahA n (L'.val + 1) * (racahP n L'.val (racahX n a.val) - racahP n (L'.val + 1) (racahX n a.val)) +
        racahA n L'.val * (racahP n L'.val (racahX n a.val) - racahP n (L'.val - 1) (racahX n a.val)) =
        racahX n a.val * racahP n L'.val (racahX n a.val) * (2 * (L'.val : ℝ) + 1)
      rw [hadd, hsub, hk]
      linarith

/-- Structure packaging the cited spin-`L` spherical-tensor decomposition of `End(Sym^n(ℂ^2))`
(Teixeira 2026 / Barg 2026, Section II of the paper): an orthonormal basis `{T^{(L)}_M}` of
`Mat_{n+1}(ℂ)` on which `Φ_L(X) = ∑_M (T^{(L)}_M)ᴴ X T^{(L)}_M` acts diagonally with eigenvalue
`C_{L, L'} = ((2L+1)/(n+1)) P_L(x_{L'})`, together with the Racah orthogonality and self-duality
relations `eq:racah_orth`. -/
structure SphericalTensorSystem (n : ℕ) where
  hn : 1 ≤ n
  T : (L : Fin (n + 1)) → Fin (2 * L.val + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  ortho : ∀ L M L' M',
    ((T L M)ᴴ * T L' M').trace =
      if L = L' ∧ M.val = M'.val then 1 else 0
  span : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
    X = ∑ L : Fin (n + 1), ∑ M : Fin (2 * L.val + 1),
      (((T L M)ᴴ * X).trace) • T L M
  eigen : ∀ (L L' : Fin (n + 1)) (M' : Fin (2 * L'.val + 1)),
    (∑ M : Fin (2 * L.val + 1), (T L M)ᴴ * T L' M' * T L M) =
      (racahC n L L' : ℂ) • T L' M'
  selfDual : ∀ a L' : Fin (n + 1),
    racahP n a.val (racahX n L'.val) = racahP n L'.val (racahX n a.val)
  orth : ∀ a b : Fin (n + 1),
    racahInner n (fun L' => racahP n a.val (racahX n L'.val))
      (fun L' => racahP n b.val (racahX n L'.val)) =
      if a = b then 1 / (2 * (a.val : ℝ) + 1) else 0
  bdry : ∀ a : Fin (n + 1),
    racahA n n * (racahP n n (racahX n a.val) - racahP n (n - 1) (racahX n a.val)) =
      (2 * (n : ℝ) + 1) * racahX n a.val * racahP n n (racahX n a.val)

/-- The `SU(2)`-covariant completely positive map `Φ_L(X) = ∑_M (T^{(L)}_M)ᴴ X T^{(L)}_M`. -/
def spinMap {n : ℕ} (S : SphericalTensorSystem n) (L : Fin (n + 1))
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ∑ M : Fin (2 * L.val + 1), (S.T L M)ᴴ * X * S.T L M

/-- Normalized trace-preserving channel `Ψ_L = ((n+1)/(2L+1)) Φ_L`. -/
def spinChannel {n : ℕ} (S : SphericalTensorSystem n) (L : Fin (n + 1))
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ((((n : ℝ) + 1) / (2 * (L.val : ℝ) + 1)) : ℂ) • spinMap S L X

lemma spinChannel_eigen {n : ℕ} (S : SphericalTensorSystem n)
    (L L' : Fin (n + 1)) (M' : Fin (2 * L'.val + 1)) :
    spinChannel S L (S.T L' M') = (racahP n L.val (racahX n L'.val) : ℂ) • S.T L' M' := by
  unfold spinChannel spinMap
  rw [S.eigen L L' M', smul_smul]
  congr 1
  unfold racahC
  have h1 : (2 * (L.val : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  norm_cast
  field_simp

/-- Racah inversion: `f(L') = ∑_L (2L+1) racahHat n f L * P_L(x_{L'})`. -/
lemma racah_inversion {n : ℕ} (S : SphericalTensorSystem n) (f : Row n) (L' : Fin (n + 1)) :
    f L' = ∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * racahHat n f L *
      racahP n L.val (racahX n L'.val) := by
  -- Use orthogonality of `racahC`: `∑_L C_{L, i} C_{L, j} = δ_{i, j}` via self-duality.
  have hinv : ∀ i j : Fin (n + 1),
      ∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * racahW n j.val *
        racahP n L.val (racahX n j.val) * racahP n L.val (racahX n i.val) =
      if i = j then 1 else 0 := by
    intro i j
    have horth := S.orth i j
    unfold racahInner at horth
    unfold racahW at horth ⊢
    have heq :
        ∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * ((2 * (j.val : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) *
          racahP n L.val (racahX n j.val) * racahP n L.val (racahX n i.val) =
        (2 * (j.val : ℝ) + 1) *
          ∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 *
            racahP n i.val (racahX n L.val) * racahP n j.val (racahX n L.val) := by
      rw [mul_sum]
      refine sum_congr rfl fun L _ => ?_
      rw [S.selfDual L j, S.selfDual L i]
      ring
    rw [heq, horth]
    split_ifs with h
    · subst h
      have hpos : (2 * (i.val : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    · ring
  have hRHS :
      ∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * racahHat n f L *
        racahP n L.val (racahX n L'.val) =
      ∑ j : Fin (n + 1), f j *
        (∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * racahW n j.val *
          racahP n L.val (racahX n j.val) * racahP n L.val (racahX n L'.val)) := by
    simp only [racahHat, racahInner, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun L _ => by ring
  rw [hRHS]
  simp only [hinv L']
  simp

/-- Linearization expansion: `P_a(x_{L'}) P_b(x_{L'}) = ∑_L (2L+1) ⟨P_a P_b, P_L⟩_w P_L(x_{L'})`. -/
lemma racah_linearization {n : ℕ} (S : SphericalTensorSystem n) (a b L' : Fin (n + 1)) :
    racahP n a.val (racahX n L'.val) * racahP n b.val (racahX n L'.val) =
      ∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * racahKrein n a b L *
        racahP n L.val (racahX n L'.val) := by
  have h := racah_inversion S (fun j => racahP n a.val (racahX n j.val) * racahP n b.val (racahX n j.val)) L'
  rw [h]
  refine sum_congr rfl fun L _ => ?_
  have hk : racahHat n (fun j => racahP n a.val (racahX n j.val) * racahP n b.val (racahX n j.val)) L =
      racahKrein n a b L := by
    unfold racahHat racahInner racahKrein
    refine sum_congr rfl fun j _ => by ring
  rw [hk]

/-- Choi-matrix quadratic form `⟨(A ⊗ I)Ω, (Φ ⊗ I)(|Ω⟩⟨Ω|)(A ⊗ I)Ω⟩` for a linear map `Φ`
on `Mat_{n+1}(ℂ)`. For any Kraus term `X ↦ Kᴴ * X * K`, this equals `‖Tr(K * A)‖² ≥ 0`. -/
def choiEval {n : ℕ}
    (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℂ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ i' : Fin (n + 1), ∑ j' : Fin (n + 1),
    star (A i j) * (Φ (Matrix.single j j' 1) i i') * A i' j'

lemma choiEval_kraus {n : ℕ} (K A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    choiEval (fun X => Kᴴ * X * K) A = star ((K * A).trace) * (K * A).trace := by
  unfold choiEval
  have hentry : ∀ i j i' j' : Fin (n + 1),
      (Kᴴ * Matrix.single j j' (1 : ℂ) * K) i i' = star (K j i) * K j' i' := by
    intro i j i' j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      have : (∑ x : Fin (n + 1), star (K x i) * (if j = x ∧ j' = k then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [hk.symm]
      rw [this, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hentry]
  have htr : (K * A).trace = ∑ i' : Fin (n + 1), ∑ j' : Fin (n + 1), K j' i' * A i' j' := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
  rw [htr, star_sum]
  simp_rw [star_sum, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => by ring

lemma choiEval_smul {n : ℕ} (c : ℂ)
    (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    choiEval (fun X => c • Φ X) A = c * choiEval Φ A := by
  unfold choiEval
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring

lemma choiEval_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (Φ : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    choiEval (fun X => ∑ k ∈ s, Φ k X) A = ∑ k ∈ s, choiEval (Φ k) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [choiEval]
  | @insert k t hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    unfold choiEval
    simp only [Finset.sum_insert hk, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma spinMap_add {n : ℕ} (S : SphericalTensorSystem n) (L : Fin (n + 1))
    (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    spinMap S L (X + Y) = spinMap S L X + spinMap S L Y := by
  unfold spinMap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => by simp [Matrix.mul_add, Matrix.add_mul]

lemma spinMap_smul {n : ℕ} (S : SphericalTensorSystem n) (L : Fin (n + 1))
    (c : ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    spinMap S L (c • X) = c • spinMap S L X := by
  unfold spinMap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun M _ => by simp

lemma spinMap_sum {n : ℕ} {ι : Type*} (S : SphericalTensorSystem n) (L : Fin (n + 1))
    (s : Finset ι) (f : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    spinMap S L (∑ k ∈ s, f k) = ∑ k ∈ s, spinMap S L (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spinMap]
  | @insert k t hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, spinMap_add, ih]

lemma spinChannel_smul {n : ℕ} (S : SphericalTensorSystem n) (L : Fin (n + 1))
    (c : ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    spinChannel S L (c • X) = c • spinChannel S L X := by
  unfold spinChannel
  rw [spinMap_smul, smul_comm]

lemma spinChannel_sum {n : ℕ} {ι : Type*} (S : SphericalTensorSystem n) (L : Fin (n + 1))
    (s : Finset ι) (f : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    spinChannel S L (∑ k ∈ s, f k) = ∑ k ∈ s, spinChannel S L (f k) := by
  unfold spinChannel
  rw [spinMap_sum, Finset.smul_sum]

/-- **Theorem 1, Part 3 (Racah Krein Positivity):**
`⟨P_a P_b, P_L⟩_w ≥ 0` for all `0 ≤ a, b, L ≤ n`, proved via Choi-matrix orthogonality and
complete positivity of the `SU(2)`-covariant channels `Ψ_a ∘ Ψ_b`. -/
theorem thm_cdc_part3_krein_nonneg {n : ℕ} (S : SphericalTensorSystem n)
    (a b L₀ : Fin (n + 1)) :
    0 ≤ racahKrein n a b L₀ := by
  -- Step 1: `Ψ_a ∘ Ψ_b = ∑_L ((n+1) * racahKrein n a b L) • Φ_L` on all matrices `X`.
  have hbasis : ∀ L' M',
      spinChannel S a (spinChannel S b (S.T L' M')) =
        ∑ L : Fin (n + 1), ((((n : ℝ) + 1) * racahKrein n a b L) : ℂ) • spinMap S L (S.T L' M') := by
    intro L' M'
    rw [spinChannel_eigen, spinChannel_smul, spinChannel_eigen, smul_smul]
    have hlin := racah_linearization S a b L'
    have hRHS :
        (∑ L : Fin (n + 1), ((((n : ℝ) + 1) * racahKrein n a b L) : ℂ) • spinMap S L (S.T L' M')) =
        ((∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * racahKrein n a b L *
            racahP n L.val (racahX n L'.val)) : ℂ) • S.T L' M' := by
      have hterm : ∀ L : Fin (n + 1),
          ((((n : ℝ) + 1) * racahKrein n a b L) : ℂ) • spinMap S L (S.T L' M') =
          (((2 * (L.val : ℝ) + 1) * racahKrein n a b L * racahP n L.val (racahX n L'.val)) : ℂ) •
            S.T L' M' := by
        intro L
        unfold spinMap
        rw [S.eigen L L' M', smul_smul]
        congr 1
        unfold racahC
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hr : ((n : ℝ) + 1) * racahKrein n a b L *
            ((2 * (L.val : ℝ) + 1) / ((n : ℝ) + 1) * racahP n L.val (racahX n L'.val)) =
            (2 * (L.val : ℝ) + 1) * racahKrein n a b L * racahP n L.val (racahX n L'.val) := by
          field_simp
        exact_mod_cast hr
      simp_rw [hterm, ← Finset.sum_smul]
    rw [hRHS]
    congr 1
    rw [mul_comm, ← Complex.ofReal_mul, hlin]
    change Complex.ofRealHom (∑ L, _) = _
    rw [map_sum Complex.ofRealHom]
    refine Finset.sum_congr rfl fun L _ => by simp [Complex.ofRealHom_eq_coe]
  have hcomp : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      spinChannel S a (spinChannel S b X) =
        ∑ L : Fin (n + 1), ((((n : ℝ) + 1) * racahKrein n a b L) : ℂ) • spinMap S L X := by
    intro X
    conv_lhs => rw [S.span X]
    conv_rhs => rw [S.span X]
    rw [spinChannel_sum, spinChannel_sum]
    simp_rw [spinChannel_sum, spinChannel_smul, hbasis, Finset.smul_sum]
    have hRHS_exp :
        (∑ L : Fin (n + 1), ((((n : ℝ) + 1) * racahKrein n a b L) : ℂ) •
          spinMap S L (∑ L' : Fin (n + 1), ∑ M' : Fin (2 * L'.val + 1),
            ((S.T L' M')ᴴ * X).trace • S.T L' M')) =
        ∑ L' : Fin (n + 1), ∑ M' : Fin (2 * L'.val + 1), ∑ L : Fin (n + 1),
          ((S.T L' M')ᴴ * X).trace • ((((n : ℝ) + 1) * racahKrein n a b L) : ℂ) •
            spinMap S L (S.T L' M') := by
      simp_rw [spinMap_sum, spinMap_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M' _ => Finset.sum_congr rfl fun L _ => ?_
      rw [smul_comm]
    rw [hRHS_exp]
  -- Step 2: Evaluate `choiEval` on `A = (S.T L₀ 0)ᴴ`.
  let M₀ : Fin (2 * L₀.val + 1) := ⟨0, by omega⟩
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (S.T L₀ M₀)ᴴ
  have hchoi_eq :
      choiEval (fun X => spinChannel S a (spinChannel S b X)) A =
        choiEval (fun X => ∑ L : Fin (n + 1),
          ((((n : ℝ) + 1) * racahKrein n a b L) : ℂ) • spinMap S L X) A := by
    unfold choiEval
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by
        dsimp only; rw [hcomp]
  -- RHS equals `((n + 1) * racahKrein n a b L₀ : ℂ)` by Choi orthogonality
  have hRHS_val :
      choiEval (fun X => ∑ L : Fin (n + 1),
        ((((n : ℝ) + 1) * racahKrein n a b L) : ℂ) • spinMap S L X) A =
      (((n : ℝ) + 1) * racahKrein n a b L₀ : ℂ) := by
    rw [choiEval_sum]
    have hL : ∀ L : Fin (n + 1),
        choiEval (fun X => ((((n : ℝ) + 1) * racahKrein n a b L) : ℂ) • spinMap S L X) A =
        if L = L₀ then ((((n : ℝ) + 1) * racahKrein n a b L) : ℂ) else 0 := by
      intro L
      rw [choiEval_smul]
      have hspin : choiEval (spinMap S L) A = if L = L₀ then 1 else 0 := by
        unfold spinMap
        rw [choiEval_sum]
        have hM : ∀ M : Fin (2 * L.val + 1),
            choiEval (fun X => (S.T L M)ᴴ * X * S.T L M) A =
              if L = L₀ ∧ M.val = M₀.val then 1 else 0 := by
          intro M
          rw [choiEval_kraus]
          have htr : (S.T L M * A).trace = if L = L₀ ∧ M.val = M₀.val then 1 else 0 := by
            dsimp [A]
            rw [Matrix.trace_mul_comm]
            have ho := S.ortho L₀ M₀ L M
            by_cases h1 : L = L₀ ∧ M.val = M₀.val
            · have h2 : L₀ = L ∧ M₀.val = M.val := ⟨h1.1.symm, h1.2.symm⟩
              rw [ite_eq_left h1]
              rw [ite_eq_left h2] at ho
              exact ho
            · have h2 : ¬ (L₀ = L ∧ M₀.val = M.val) := fun ⟨p, q⟩ => h1 ⟨p.symm, q.symm⟩
              rw [ite_eq_right h1]
              rw [ite_eq_right h2] at ho
              exact ho
          rw [htr]
          split_ifs <;> simp
        simp_rw [hM]
        by_cases hLL : L = L₀
        · subst hLL
          simp only [true_and]
          rw [Finset.sum_eq_single M₀]
          · simp
          · intro M _ hne
            have : M.val ≠ M₀.val := fun h => hne (Fin.ext h)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp [hLL]
      rw [hspin]
      split_ifs <;> simp
    simp_rw [hL]
    simp
  -- LHS has nonnegative real part since `Ψ_a ∘ Ψ_b` is a positive scalar times a sum of Kraus maps
  have hLHS_nonneg :
      0 ≤ (choiEval (fun X => spinChannel S a (spinChannel S b X)) A).re := by
    let c_ab : ℝ := (((n : ℝ) + 1) / (2 * (a.val : ℝ) + 1)) * (((n : ℝ) + 1) / (2 * (b.val : ℝ) + 1))
    have hc_ab : 0 ≤ c_ab := by unfold c_ab; positivity
    have hkraus : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        spinChannel S a (spinChannel S b X) =
          (c_ab : ℂ) • ∑ M_a : Fin (2 * a.val + 1), ∑ M_b : Fin (2 * b.val + 1),
            (S.T b M_b * S.T a M_a)ᴴ * X * (S.T b M_b * S.T a M_a) := by
      intro X
      unfold spinChannel
      rw [spinMap_smul, smul_smul]
      congr 1
      · dsimp [c_ab]; push_cast; ring
      · unfold spinMap
        simp_rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun M_a _ => Finset.sum_congr rfl fun M_b _ => ?_
        rw [Matrix.conjTranspose_mul]
        simp [Matrix.mul_assoc]
    have hrew :
        choiEval (fun X => spinChannel S a (spinChannel S b X)) A =
          (c_ab : ℂ) * ∑ M_a : Fin (2 * a.val + 1), ∑ M_b : Fin (2 * b.val + 1),
            star (((S.T b M_b * S.T a M_a) * A).trace) * (((S.T b M_b * S.T a M_a) * A).trace) := by
      have h1 :
          choiEval (fun X => spinChannel S a (spinChannel S b X)) A =
            choiEval (fun X => (c_ab : ℂ) • ∑ M_a : Fin (2 * a.val + 1), ∑ M_b : Fin (2 * b.val + 1),
              (S.T b M_b * S.T a M_a)ᴴ * X * (S.T b M_b * S.T a M_a)) A := by
        unfold choiEval
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by
            dsimp only; rw [hkraus]
      rw [h1, choiEval_smul, choiEval_sum]
      congr 1
      refine Finset.sum_congr rfl fun M_a _ => ?_
      rw [choiEval_sum]
      refine Finset.sum_congr rfl fun M_b _ => choiEval_kraus _ A
    rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_nonneg hc_ab ?_
    rw [show (∑ M_a : Fin (2 * a.val + 1), ∑ M_b : Fin (2 * b.val + 1),
        star ((S.T b M_b * S.T a M_a * A).trace) * (S.T b M_b * S.T a M_a * A).trace).re =
        ∑ M_a : Fin (2 * a.val + 1), ∑ M_b : Fin (2 * b.val + 1),
          (star ((S.T b M_b * S.T a M_a * A).trace) * (S.T b M_b * S.T a M_a * A).trace).re by
      change Complex.reAddGroupHom (∑ M_a, _) = _
      rw [map_sum Complex.reAddGroupHom]
      refine Finset.sum_congr rfl fun M_a _ => map_sum Complex.reAddGroupHom _ _]
    refine Finset.sum_nonneg fun M_a _ => Finset.sum_nonneg fun M_b _ => ?_
    have hsq : ∀ z : ℂ, 0 ≤ (star z * z).re := fun z => by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact hsq _
  rw [hchoi_eq, hRHS_val] at hLHS_nonneg
  have hre : ((((n : ℝ) + 1) * racahKrein n a b L₀ : ℂ)).re = ((n : ℝ) + 1) * racahKrein n a b L₀ := by
    exact_mod_cast Complex.ofReal_re (((n : ℝ) + 1) * racahKrein n a b L₀)
  rw [hre] at hLHS_nonneg
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact nonneg_of_mul_nonneg_right hLHS_nonneg hn1

/-- **Theorem 1, Part 3 (Triangle Vanishing):**
`⟨P_a P_b, P_L⟩_w = 0` whenever `L > a + b` or `L < |a - b|`. -/
theorem thm_cdc_part3_krein_triangle {n : ℕ} (S : SphericalTensorSystem n)
    (a b L : Fin (n + 1))
    (h : a.val + b.val < L.val ∨ L.val + a.val < b.val ∨ L.val + b.val < a.val) :
    racahKrein n a b L = 0 := by
  have hgt : ∀ u v w : Fin (n + 1), u.val + v.val < w.val → racahKrein n u v w = 0 := by
    intro u v w huv
    let q : Polynomial ℝ := racahPoly n u.val * racahPoly n v.val
    have hdeg : q.natDegree ≤ u.val + v.val :=
      (Polynomial.natDegree_mul_le).trans
        (Nat.add_le_add (racahPoly_natDegree_le n u.val) (racahPoly_natDegree_le n v.val))
    have huv_le : u.val + v.val ≤ n := by omega
    obtain ⟨c, hc⟩ := poly_eq_sum_racahPoly S.hn (u.val + v.val) huv_le q hdeg
    have hval : ∀ L' : Fin (n + 1),
        racahP n u.val (racahX n L'.val) * racahP n v.val (racahX n L'.val) =
          ∑ j : Fin (u.val + v.val + 1), c j * racahP n j.val (racahX n L'.val) := by
      intro L'
      have h1 : q.eval (racahX n L'.val) =
          racahP n u.val (racahX n L'.val) * racahP n v.val (racahX n L'.val) := by
        simp [q, racahPoly_eval]
      rw [← h1, hc, show (∑ j : Fin (u.val + v.val + 1), Polynomial.C (c j) * racahPoly n j.val).eval (racahX n L'.val) =
          ∑ j : Fin (u.val + v.val + 1), (Polynomial.C (c j) * racahPoly n j.val).eval (racahX n L'.val) from
          map_sum (Polynomial.evalRingHom (racahX n L'.val)) _ _]
      refine sum_congr rfl fun j _ => ?_
      simp [racahPoly_eval]
    unfold racahKrein
    have hsum :
        ∑ L' : Fin (n + 1), racahW n L'.val * racahP n u.val (racahX n L'.val) *
            racahP n v.val (racahX n L'.val) * racahP n w.val (racahX n L'.val) =
        ∑ j : Fin (u.val + v.val + 1), c j *
            racahInner n (fun L' => racahP n j.val (racahX n L'.val))
              (fun L' => racahP n w.val (racahX n L'.val)) := by
      simp_rw [mul_assoc (racahW n _)]
      have : ∀ L' : Fin (n + 1),
          racahW n L'.val * (racahP n u.val (racahX n L'.val) *
            (racahP n v.val (racahX n L'.val) * racahP n w.val (racahX n L'.val))) =
          ∑ j : Fin (u.val + v.val + 1),
            c j * (racahW n L'.val * racahP n j.val (racahX n L'.val) *
              racahP n w.val (racahX n L'.val)) := by
        intro L'
        have h := hval L'
        calc racahW n L'.val * (racahP n u.val (racahX n L'.val) *
                (racahP n v.val (racahX n L'.val) * racahP n w.val (racahX n L'.val)))
            = racahW n L'.val * (racahP n u.val (racahX n L'.val) *
                racahP n v.val (racahX n L'.val)) * racahP n w.val (racahX n L'.val) := by ring
          _ = racahW n L'.val * (∑ j : Fin (u.val + v.val + 1),
                c j * racahP n j.val (racahX n L'.val)) * racahP n w.val (racahX n L'.val) := by rw [h]
          _ = _ := by
                rw [mul_sum, sum_mul]
                refine sum_congr rfl fun j _ => by ring
      have hsum' :
          (∑ L' : Fin (n + 1), racahW n L'.val * (racahP n u.val (racahX n L'.val) *
              racahP n v.val (racahX n L'.val) * racahP n w.val (racahX n L'.val))) =
          ∑ L' : Fin (n + 1), ∑ j : Fin (u.val + v.val + 1),
            c j * (racahW n L'.val * racahP n j.val (racahX n L'.val) *
              racahP n w.val (racahX n L'.val)) := by
        refine sum_congr rfl fun L' _ => ?_
        rw [mul_assoc (racahP n u.val _)]
        exact this L'
      rw [hsum', sum_comm]
      refine sum_congr rfl fun j _ => ?_
      unfold racahInner
      rw [mul_sum]
    rw [hsum]
    refine sum_eq_zero fun j _ => ?_
    let jFin : Fin (n + 1) := ⟨j.val, by omega⟩
    have hne : jFin ≠ w := by
      intro heq
      have := congrArg Fin.val heq
      dsimp [jFin] at this
      omega
    have horth := S.orth jFin w
    rw [ite_eq_right hne] at horth
    rw [show racahInner n (fun L' => racahP n j.val (racahX n L'.val))
        (fun L' => racahP n w.val (racahX n L'.val)) = 0 from horth, mul_zero]
  rcases h with h1 | h2 | h3
  · exact hgt a b L h1
  · rw [racahKrein_symm_bL, racahKrein_symm_ab]; exact hgt L a b h2
  · rw [racahKrein_symm_ab, racahKrein_symm_bL, racahKrein_symm_ab]; exact hgt L b a h3

/-- **Theorem 1, Part 3 (Discrete Carré-du-Champ Racah Coefficient Identity `eq:cdc_identity`):**
For `G₁(L') = ∑_a (2a+1) β_a P_a(x_{L'})`,
`racahHat n (racahGamma n G₁) L = ∑_{a,b} (2a+1)(2b+1) β_a β_b ((a(a+1)+b(b+1)-L(L+1))/(2n(n+1))) ⟨P_a P_b, P_L⟩_w`. -/
theorem thm_cdc_part3_cdc_identity {n : ℕ} (S : SphericalTensorSystem n)
    (β : Row n) (L : Fin (n + 1)) :
    let G₁ : Row n := fun L' => ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * β a * racahP n a.val (racahX n L'.val)
    racahHat n (racahGamma n G₁) L =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * β a * β b *
          (((a.val : ℝ) * ((a.val : ℝ) + 1) + (b.val : ℝ) * ((b.val : ℝ) + 1) -
            (L.val : ℝ) * ((L.val : ℝ) + 1)) / (2 * (n : ℝ) * ((n : ℝ) + 1))) *
          racahKrein n a b L := by
  intro G₁
  -- By pointwise identity `racahGamma G₁ = G₁ * D G₁ - (1/2) D (G₁^2)`
  have hG₁_D : ∀ L' : Fin (n + 1),
      racahD n G₁ L' = ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * β a * racahX n a.val *
        racahP n a.val (racahX n L'.val) := by
    intro L'
    have hlin : ∀ (s : Finset (Fin (n + 1))) (c : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → Row n),
        racahD n (fun j => ∑ a ∈ s, c a * φ a j) L' = ∑ a ∈ s, c a * racahD n (φ a) L' := by
      intro s c φ
      unfold racahD
      dsimp only
      have hdiv : ∀ (g : Fin (n + 1) → ℝ) (d : ℝ), (∑ a ∈ s, c a * (g a / d)) = (∑ a ∈ s, c a * g a) / d := by
        intro g d
        rw [Finset.sum_div]
        refine sum_congr rfl fun a _ => by ring
      rw [hdiv]
      congr 1
      have h1 : (if h : L'.val + 1 ≤ n then
          racahA n (L'.val + 1) * (∑ a ∈ s, c a * φ a L' - ∑ a ∈ s, c a * φ a ⟨L'.val + 1, by omega⟩) else 0) =
        ∑ a ∈ s, c a * (if h : L'.val + 1 ≤ n then
          racahA n (L'.val + 1) * (φ a L' - φ a ⟨L'.val + 1, by omega⟩) else 0) := by
        split_ifs with h
        · rw [← sum_sub_distrib, mul_sum]
          refine sum_congr rfl fun a _ => by ring
        · simp
      have h2 : (if h : 1 ≤ L'.val then
          racahA n L'.val * (∑ a ∈ s, c a * φ a L' - ∑ a ∈ s, c a * φ a ⟨L'.val - 1, by omega⟩) else 0) =
        ∑ a ∈ s, c a * (if h : 1 ≤ L'.val then
          racahA n L'.val * (φ a L' - φ a ⟨L'.val - 1, by omega⟩) else 0) := by
        split_ifs with h
        · rw [← sum_sub_distrib, mul_sum]
          refine sum_congr rfl fun a _ => by ring
        · simp
      rw [h1, h2, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => by ring
    rw [hlin Finset.univ (fun a => (2 * (a.val : ℝ) + 1) * β a)
      (fun a j => racahP n a.val (racahX n j.val))]
    refine sum_congr rfl fun a _ => ?_
    rw [racahD_eigen S.hn S.selfDual S.bdry a L']
    ring
  have hhat_eq : racahHat n (racahGamma n G₁) L =
      racahInner n (fun L' => G₁ L' * racahD n G₁ L') (fun L' => racahP n L.val (racahX n L'.val)) -
        (1 / 2) * racahX n L.val *
          racahInner n (fun L' => G₁ L' ^ 2) (fun L' => racahP n L.val (racahX n L'.val)) := by
    have hpt : ∀ L', racahGamma n G₁ L' =
        G₁ L' * racahD n G₁ L' - (1 / 2) * racahD n (fun i => G₁ i ^ 2) L' := by
      intro L'
      have := racahGamma_pointwise n G₁ L'
      linarith
    have hD2 : racahInner n (racahD n (fun i => G₁ i ^ 2)) (fun L' => racahP n L.val (racahX n L'.val)) =
        racahX n L.val * racahInner n (fun i => G₁ i ^ 2) (fun L' => racahP n L.val (racahX n L'.val)) := by
      rw [racahD_selfAdjoint]
      unfold racahInner
      rw [mul_sum]
      refine sum_congr rfl fun L' _ => ?_
      rw [racahD_eigen S.hn S.selfDual S.bdry L L']
      ring
    unfold racahHat racahInner at hD2 ⊢
    simp_rw [hpt]
    have hsplit :
        ∑ L' : Fin (n + 1), racahW n L'.val * (G₁ L' * racahD n G₁ L' -
          1 / 2 * racahD n (fun i => G₁ i ^ 2) L') * racahP n L.val (racahX n L'.val) =
        (∑ L' : Fin (n + 1), racahW n L'.val * (G₁ L' * racahD n G₁ L') *
          racahP n L.val (racahX n L'.val)) -
        (1 / 2) * (∑ L' : Fin (n + 1), racahW n L'.val * racahD n (fun i => G₁ i ^ 2) L' *
          racahP n L.val (racahX n L'.val)) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun L' _ => by ring
    rw [hsplit, hD2]
    ring
  rw [hhat_eq]
  -- Expand both inner products into double sums over `a, b`
  have hexp1 :
      racahInner n (fun L' => G₁ L' * racahD n G₁ L') (fun L' => racahP n L.val (racahX n L'.val)) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * β a * β b *
          ((racahX n a.val + racahX n b.val) / 2) * racahKrein n a b L := by
    have hraw :
        racahInner n (fun L' => G₁ L' * racahD n G₁ L') (fun L' => racahP n L.val (racahX n L'.val)) =
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * β a * β b *
            racahX n b.val * racahKrein n a b L := by
      unfold racahInner racahKrein
      simp_rw [hG₁_D]
      simp only [G₁, sum_mul, mul_sum]
      rw [sum_comm]
      conv_lhs => arg 2; ext x; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun L' _ => by ring
    have hsym :
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * β a * β b *
            racahX n b.val * racahKrein n a b L) =
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * β a * β b *
            racahX n a.val * racahKrein n a b L) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [racahKrein_symm_ab]
      ring
    rw [hraw]
    have havg :
        ∀ (S1 S2 : ℝ), S1 = S2 →
          S1 = (S1 + S2) / 2 := fun S1 S2 h => by linarith
    rw [havg _ _ hsym, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun b _ => by ring
  have hexp2 :
      racahInner n (fun L' => G₁ L' ^ 2) (fun L' => racahP n L.val (racahX n L'.val)) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * β a * β b * racahKrein n a b L := by
    unfold racahInner racahKrein
    simp only [G₁, sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun L' _ => by ring
  rw [hexp1, hexp2, mul_sum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold racahX
  have hn_pos : (n : ℝ) ≠ 0 := by
    have := S.hn; positivity
  have hn1_pos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Theorem 1, Part 4 (Exact Algebraic Zero-Tail Nonpositivity):**
If `G₀` has degree `≤ a_max`, `G₁` has degree `≤ R₁` with `β_a ≥ 0`, `λ > 0`, and
`(2 a_max)(2 a_max + 1) ≤ 2 R₁(R₁ + 1)`, then `F = G₀^2 + λ Γ(G₁, G₁)` satisfies:
1. `F(L') ≥ 0` for all `L'`;
2. `Fhat_L ≤ 0` for all `L` with `L(L+1) > 2 R₁(R₁ + 1)`;
3. `Fhat_L = 0` for all `L > 2 R₁`. -/
theorem thm_cdc_part4_zero_tail {n : ℕ} (S : SphericalTensorSystem n)
    (α β : Row n) (a_max R₁ : ℕ) (lam : ℝ)
    (hlam : 0 < lam)
    (hα_supp : ∀ a : Fin (n + 1), a_max < a.val → α a = 0)
    (hβ_supp : ∀ a : Fin (n + 1), R₁ < a.val → β a = 0)
    (hβ_nonneg : ∀ a : Fin (n + 1), 0 ≤ β a)
    (hcutoff : (2 * a_max) * (2 * a_max + 1) ≤ 2 * R₁ * (R₁ + 1)) :
    let G₀ : Row n := fun L' => ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * α a * racahP n a.val (racahX n L'.val)
    let G₁ : Row n := fun L' => ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * β a * racahP n a.val (racahX n L'.val)
    let F : Row n := fun L' => G₀ L' ^ 2 + lam * racahGamma n G₁ L'
    (∀ L' : Fin (n + 1), 0 ≤ F L') ∧
    (∀ L : Fin (n + 1), 2 * R₁ * (R₁ + 1) < L.val * (L.val + 1) → racahHat n F L ≤ 0) ∧
    (∀ L : Fin (n + 1), 2 * R₁ < L.val → racahHat n F L = 0) := by
  intro G₀ G₁ F
  have hF_hat : ∀ L : Fin (n + 1),
      racahHat n F L =
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * α a * α b * racahKrein n a b L) +
        lam * racahHat n (racahGamma n G₁) L := by
    intro L
    have hG0sq : racahHat n (fun L' => G₀ L' ^ 2) L =
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * α a * α b * racahKrein n a b L := by
      unfold racahHat racahInner racahKrein
      simp only [G₀, sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun L' _ => by ring
    rw [← hG0sq]
    unfold racahHat racahInner
    simp only [F, mul_add, add_mul, sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun L' _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · intro L'
    exact add_nonneg (sq_nonneg _) (mul_nonneg hlam.le (racahGamma_nonneg n G₁ L'))
  · intro L hL
    have hL_gt_2amax : 2 * a_max < L.val := by
      by_contra hle
      push Not at hle
      have : L.val * (L.val + 1) ≤ (2 * a_max) * (2 * a_max + 1) :=
        Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
      omega
    rw [hF_hat L, thm_cdc_part3_cdc_identity S β L]
    have hG0_zero :
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * α a * α b * racahKrein n a b L) = 0 := by
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      by_cases ha : a_max < a.val
      · simp [hα_supp a ha]
      · by_cases hb : a_max < b.val
        · simp [hα_supp b hb]
        · have hab : a.val + b.val < L.val := by omega
          rw [thm_cdc_part3_krein_triangle S a b L (Or.inl hab), mul_zero]
    rw [hG0_zero, zero_add]
    refine mul_nonpos_of_nonneg_of_nonpos hlam.le ?_
    refine sum_nonpos fun a _ => sum_nonpos fun b _ => ?_
    by_cases ha : R₁ < a.val
    · simp [hβ_supp a ha]
    · by_cases hb : R₁ < b.val
      · simp [hβ_supp b hb]
      · have hnum :
            (a.val : ℝ) * ((a.val : ℝ) + 1) + (b.val : ℝ) * ((b.val : ℝ) + 1) -
              (L.val : ℝ) * ((L.val : ℝ) + 1) ≤ 0 := by
          have h1 : a.val * (a.val + 1) ≤ R₁ * (R₁ + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : b.val * (b.val + 1) ≤ R₁ * (R₁ + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hnat : a.val * (a.val + 1) + b.val * (b.val + 1) ≤ L.val * (L.val + 1) := by nlinarith
          have hreal : ((a.val * (a.val + 1) + b.val * (b.val + 1) : ℕ) : ℝ) ≤
              ((L.val * (L.val + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          push_cast at hreal
          linarith
        have hden : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
        have hfrac : ((a.val : ℝ) * ((a.val : ℝ) + 1) + (b.val : ℝ) * ((b.val : ℝ) + 1) -
            (L.val : ℝ) * ((L.val : ℝ) + 1)) / (2 * (n : ℝ) * ((n : ℝ) + 1)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum hden
        have hpre : 0 ≤ (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * β a * β b := by
          have := hβ_nonneg a; have := hβ_nonneg b; positivity
        have hk : 0 ≤ racahKrein n a b L := thm_cdc_part3_krein_nonneg S a b L
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpre hfrac) hk
  · intro L hL
    have hL_gt_2amax : 2 * a_max < L.val := by
      have hsq : 2 * R₁ * (R₁ + 1) < (2 * R₁ + 1) * (2 * R₁ + 2) := by nlinarith
      have hle : (2 * a_max) * (2 * a_max + 1) < L.val * (L.val + 1) := by
        have : (2 * R₁ + 1) * (2 * R₁ + 2) ≤ L.val * (L.val + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      by_contra h
      push Not at h
      have : L.val * (L.val + 1) ≤ (2 * a_max) * (2 * a_max + 1) :=
        Nat.mul_le_mul h (by omega)
      omega
    rw [hF_hat L, thm_cdc_part3_cdc_identity S β L]
    have hG0_zero :
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * α a * α b * racahKrein n a b L) = 0 := by
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      by_cases ha : a_max < a.val
      · simp [hα_supp a ha]
      · by_cases hb : a_max < b.val
        · simp [hα_supp b hb]
        · rw [thm_cdc_part3_krein_triangle S a b L (Or.inl (by omega)), mul_zero]
    have hG1_zero :
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * (2 * (b.val : ℝ) + 1) * β a * β b *
            (((a.val : ℝ) * ((a.val : ℝ) + 1) + (b.val : ℝ) * ((b.val : ℝ) + 1) -
              (L.val : ℝ) * ((L.val : ℝ) + 1)) / (2 * (n : ℝ) * ((n : ℝ) + 1))) *
            racahKrein n a b L) = 0 := by
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      by_cases ha : R₁ < a.val
      · simp [hβ_supp a ha]
      · by_cases hb : R₁ < b.val
        · simp [hβ_supp b hb]
        · rw [thm_cdc_part3_krein_triangle S a b L (Or.inl (by omega)), mul_zero]
    rw [hG0_zero, hG1_zero, mul_zero, add_zero]

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
