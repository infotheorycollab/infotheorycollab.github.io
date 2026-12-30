import InfoTheory.PaperProofs.RisConnectivitySupport.BinaryRank
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Lemma 2: Uniform Determinant Comparison Through Derivatives

Proves Lemma 2 (`lem:derivative`): for a fixed binary circuit `(G, ch)`, there exists
`c₀ ≥ 0` independent of `l ≤ D`, `A ∈ ℂ^{l × l}`, `L ∈ ℂ^{l × N}`, `W ∈ ℂ^{N × l}`
such that for `f(Z) = det (A + L Z W)`,
`∀ Z, opNorm Z ≤ 1 → ‖f(Z)‖ ≤ c₀ * max_{B binary, |α| ≤ δ(G, D)} ‖(∂^α f)(R(B))‖`.
-/

namespace InfoTheory.PaperProofs.RisConnectivity

open Matrix Complex SimpleGraph MvPolynomial
open scoped BigOperators Matrix.Norms.Elementwise

/-! ### Part 1: Symbolic determinant polynomials and multi-index partial derivatives -/

/-- Symbolic `N × N` matrix of indeterminates `Z_{i, j}`. -/
noncomputable def ZVar (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ) :=
  fun i j => MvPolynomial.X (i, j)

/-- Determinant polynomial `f(Z) = det(A + L * Z * W)` in the entries of `Z`. -/
noncomputable def detPoly {N l : ℕ} (A : Matrix (Fin l) (Fin l) ℂ)
    (L : Matrix (Fin l) (Fin N) ℂ) (W : Matrix (Fin N) (Fin l) ℂ) :
    MvPolynomial (Fin N × Fin N) ℂ :=
  (A.map MvPolynomial.C + L.map MvPolynomial.C * ZVar N * W.map MvPolynomial.C).det

/-- Evaluate a polynomial in the entries of `Z` at a complex matrix `Z`. -/
noncomputable def evalMat {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ)
    (P : MvPolynomial (Fin N × Fin N) ℂ) : ℂ :=
  MvPolynomial.eval (fun rc => Z rc.1 rc.2) P

/-- Order (total degree) of a multi-index `α : Fin N × Fin N → ℕ`. -/
def multiOrder {N : ℕ} (α : Fin N × Fin N → ℕ) : ℕ :=
  ∑ rc : Fin N × Fin N, α rc

/-- Multi-index partial derivative `∂^α P` on `MvPolynomial (Fin N × Fin N) ℂ`. -/
noncomputable def pderivMulti {N : ℕ} (α : Fin N × Fin N → ℕ)
    (P : MvPolynomial (Fin N × Fin N) ℂ) : MvPolynomial (Fin N × Fin N) ℂ :=
  (List.finRange (N * N)).foldl
    (fun Q idx =>
      let rc : Fin N × Fin N := finProdFinEquiv.symm idx
      (MvPolynomial.pderiv rc)^[α rc] Q)
    P

lemma evalMat_detPoly {N l : ℕ} (A : Matrix (Fin l) (Fin l) ℂ)
    (L : Matrix (Fin l) (Fin N) ℂ) (W : Matrix (Fin N) (Fin l) ℂ)
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    evalMat Z (detPoly A L W) = (A + L * Z * W).det := by
  unfold evalMat detPoly
  rw [← det_map_eq]
  congr 1
  ext i j
  simp [Matrix.mul_apply, ZVar]

/-- Partial derivatives on `MvPolynomial` commute. -/
lemma pderiv_comm {σ R : Type*} [CommRing R] (a b : σ) (P : MvPolynomial σ R) :
    MvPolynomial.pderiv a (MvPolynomial.pderiv b P) =
      MvPolynomial.pderiv b (MvPolynomial.pderiv a P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    classical
    simp only [MvPolynomial.pderiv_monomial]
    by_cases hab : a = b
    · subst hab; rfl
    · simp only [Finsupp.tsub_apply, Finsupp.single_apply,
        hab, Ne.symm hab, ↓reduceIte, Nat.sub_zero]
      have hsub : d - Finsupp.single b 1 - Finsupp.single a 1 =
          d - Finsupp.single a 1 - Finsupp.single b 1 := by
        ext x; simp [Nat.sub_right_comm]
      rw [hsub]
      congr 1
      ring
  | add p q hp hq =>
    simp only [map_add, hp, hq]

lemma pderiv_iterate_comm {σ R : Type*} [CommRing R] (a b : σ) (k : ℕ) (P : MvPolynomial σ R) :
    (MvPolynomial.pderiv a)^[k] (MvPolynomial.pderiv b P) =
      MvPolynomial.pderiv b ((MvPolynomial.pderiv a)^[k] P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, pderiv_comm]

lemma pderiv_iterate_add {σ R : Type*} [CommRing R] (a : σ) (k : ℕ) (P Q : MvPolynomial σ R) :
    (MvPolynomial.pderiv a)^[k] (P + Q) =
      (MvPolynomial.pderiv a)^[k] P + (MvPolynomial.pderiv a)^[k] Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, map_add]

lemma pderiv_iterate_smul {σ R : Type*} [CommRing R] (a : σ) (k : ℕ) (c : R)
    (P : MvPolynomial σ R) :
    (MvPolynomial.pderiv a)^[k] (c • P) = c • (MvPolynomial.pderiv a)^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, (MvPolynomial.pderiv a).map_smul]

lemma pderivMulti_zero {N : ℕ} (P : MvPolynomial (Fin N × Fin N) ℂ) :
    pderivMulti (0 : Fin N × Fin N → ℕ) P = P := by
  unfold pderivMulti
  suffices ∀ (L : List (Fin (N * N))) (Q : MvPolynomial (Fin N × Fin N) ℂ),
      L.foldl (fun Q idx => (MvPolynomial.pderiv (finProdFinEquiv.symm idx))^[0] Q) Q = Q by
    exact this _ P
  intro L
  induction L with
  | nil => intro Q; rfl
  | cons x xs ih => intro Q; exact ih Q

lemma pderivMulti_smul {N : ℕ} (α : Fin N × Fin N → ℕ) (c : ℂ)
    (P : MvPolynomial (Fin N × Fin N) ℂ) :
    pderivMulti α (c • P) = c • pderivMulti α P := by
  unfold pderivMulti
  suffices ∀ (L : List (Fin (N * N))) (Q : MvPolynomial (Fin N × Fin N) ℂ),
      L.foldl (fun Q idx =>
        (MvPolynomial.pderiv (finProdFinEquiv.symm idx))^[α (finProdFinEquiv.symm idx)] Q) (c • Q) =
      c • L.foldl (fun Q idx =>
        (MvPolynomial.pderiv (finProdFinEquiv.symm idx))^[α (finProdFinEquiv.symm idx)] Q) Q by
    exact this _ P
  intro L
  induction L with
  | nil => intro Q; rfl
  | cons x xs ih =>
    intro Q
    simp only [List.foldl_cons, pderiv_iterate_smul]
    exact ih _

lemma pderivMulti_add {N : ℕ} (α : Fin N × Fin N → ℕ)
    (P₁ P₂ : MvPolynomial (Fin N × Fin N) ℂ) :
    pderivMulti α (P₁ + P₂) = pderivMulti α P₁ + pderivMulti α P₂ := by
  unfold pderivMulti
  suffices ∀ (L : List (Fin (N * N))) (Q₁ Q₂ : MvPolynomial (Fin N × Fin N) ℂ),
      L.foldl (fun Q idx =>
        (MvPolynomial.pderiv (finProdFinEquiv.symm idx))^[α (finProdFinEquiv.symm idx)] Q) (Q₁ + Q₂) =
      L.foldl (fun Q idx =>
        (MvPolynomial.pderiv (finProdFinEquiv.symm idx))^[α (finProdFinEquiv.symm idx)] Q) Q₁ +
      L.foldl (fun Q idx =>
        (MvPolynomial.pderiv (finProdFinEquiv.symm idx))^[α (finProdFinEquiv.symm idx)] Q) Q₂ by
    exact this _ P₁ P₂
  intro L
  induction L with
  | nil => intro Q₁ Q₂; rfl
  | cons x xs ih =>
    intro Q₁ Q₂
    simp only [List.foldl_cons, pderiv_iterate_add]
    exact ih _ _

lemma pderivMulti_update_succ {N : ℕ} (α : Fin N × Fin N → ℕ) (rc₀ : Fin N × Fin N)
    (P : MvPolynomial (Fin N × Fin N) ℂ) :
    pderivMulti (Function.update α rc₀ (α rc₀ + 1)) P =
      MvPolynomial.pderiv rc₀ (pderivMulti α P) := by
  unfold pderivMulti
  let idx₀ := finProdFinEquiv rc₀
  have hmem : idx₀ ∈ List.finRange (N * N) := List.mem_finRange idx₀
  have hnodup : (List.finRange (N * N)).Nodup := List.nodup_finRange (N * N)
  -- Helper: if `idx₀ ∉ L`, foldl with updated `α` equals foldl with `α`, and commutes with `pderiv rc₀`.
  have hnotmem : ∀ (L : List (Fin (N * N))) (Q : MvPolynomial (Fin N × Fin N) ℂ),
      idx₀ ∉ L →
      L.foldl (fun Q idx =>
        (MvPolynomial.pderiv (finProdFinEquiv.symm idx))^[Function.update α rc₀ (α rc₀ + 1)
          (finProdFinEquiv.symm idx)] Q) Q =
      L.foldl (fun Q idx =>
        (MvPolynomial.pderiv (finProdFinEquiv.symm idx))^[α (finProdFinEquiv.symm idx)] Q) Q := by
    intro L
    induction L with
    | nil => intro Q _; rfl
    | cons x xs ih =>
      intro Q hni
      have hx : x ≠ idx₀ := fun h => hni (h ▸ List.mem_cons_self ..)
      have hxs : idx₀ ∉ xs := fun h => hni (List.mem_cons_of_mem x h)
      have hne : finProdFinEquiv.symm x ≠ rc₀ := fun h =>
        hx (by dsimp [idx₀]; rw [← h]; exact (Equiv.apply_symm_apply _ _).symm)
      simp only [List.foldl_cons, Function.update_of_ne hne]
      exact ih _ hxs
  have hcomm_fold : ∀ (L : List (Fin (N * N))) (Q : MvPolynomial (Fin N × Fin N) ℂ),
      L.foldl (fun Q idx =>
        (MvPolynomial.pderiv (finProdFinEquiv.symm idx))^[α (finProdFinEquiv.symm idx)] Q)
        (MvPolynomial.pderiv rc₀ Q) =
      MvPolynomial.pderiv rc₀ (L.foldl (fun Q idx =>
        (MvPolynomial.pderiv (finProdFinEquiv.symm idx))^[α (finProdFinEquiv.symm idx)] Q) Q) := by
    intro L
    induction L with
    | nil => intro Q; rfl
    | cons x xs ih =>
      intro Q
      simp only [List.foldl_cons, pderiv_iterate_comm]
      exact ih _
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hmem
  rw [hsplit] at hnodup ⊢
  have hni1 : idx₀ ∉ L₁ := by
    intro h
    have := List.nodup_append.mp hnodup
    exact this.2.2 idx₀ h idx₀ (List.mem_cons_self ..) rfl
  have hni2 : idx₀ ∉ L₂ := by
    have := (List.nodup_append.mp hnodup).2.1
    exact (List.nodup_cons.mp this).1
  simp only [List.foldl_append, List.foldl_cons]
  rw [hnotmem L₁ P hni1]
  have hsym : finProdFinEquiv.symm idx₀ = rc₀ := Equiv.symm_apply_apply _ _
  rw [hsym, Function.update_self, Function.iterate_succ_apply']
  rw [hnotmem L₂ _ hni2, hcomm_fold L₂]

/-- Leibniz rule for a derivation applied to a matrix determinant (column-wise). -/
lemma pderiv_det {σ R : Type*} [CommRing R] {n : ℕ} (v : σ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) :
    MvPolynomial.pderiv v M.det =
      ∑ j : Fin n, (M.updateCol j (fun i => MvPolynomial.pderiv v (M i j))).det := by
  classical
  -- First, for any `f : Fin n → MvPolynomial σ R`, `pderiv v (∏ j, f j) = ∑ j, (∏ k ≠ j, f k) * pderiv v (f j)`.
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial σ R),
      MvPolynomial.pderiv v (∏ j ∈ s, f j) =
        ∑ j ∈ s, (∏ k ∈ s, if k = j then MvPolynomial.pderiv v (f k) else f k) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
        Finset.sum_insert ha, Finset.mul_sum, Finset.prod_insert ha, if_pos rfl, add_comm]
      congr 1
      · rw [mul_comm]; congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [if_neg (by rintro rfl; exact ha hk)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.prod_insert ha, if_neg (by rintro rfl; exact ha hj)]
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ τ : Equiv.Perm (Fin n),
      MvPolynomial.pderiv v ((Equiv.Perm.sign τ : ℤˣ) • ∏ j : Fin n, M (τ j) j) =
        ∑ j : Fin n, (Equiv.Perm.sign τ : ℤˣ) •
          ∏ k : Fin n, (M.updateCol j (fun i => MvPolynomial.pderiv v (M i j))) (τ k) k := by
    intro τ
    have hsmul : ∀ (u : ℤˣ) (Q : MvPolynomial σ R),
        MvPolynomial.pderiv v (u • Q) = u • MvPolynomial.pderiv v Q := by
      intro u Q
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    rw [hsmul, hprod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.det_apply]

lemma evalMat_det {N n : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin N × Fin N) ℂ)) :
    evalMat Z M.det = (M.map (evalMat Z)).det := by
  unfold evalMat
  simp only [Matrix.det_apply, map_sum, Matrix.map_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Column-replacement formula for `pderivMulti` applied to `det (U + V * Z)`.
Differentiating once in `(r_map c, c)` for each `c ∈ s` replaces column `c` by `V.col (r_map c)`
and leaves all other columns as `(U + V * Z).col c`. -/
lemma evalMat_pderivMulti_det_add_mul {N : ℕ}
    (U V Z : Matrix (Fin N) (Fin N) ℂ) (s : Finset (Fin N)) (r_map : Fin N → Fin N) :
    let α : Fin N × Fin N → ℕ := fun rc => if rc.2 ∈ s ∧ rc.1 = r_map rc.2 then 1 else 0
    evalMat Z (pderivMulti α (U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N).det) =
      Matrix.det (fun i j => if j ∈ s then V i (r_map j) else (U + V * Z) i j) := by
  classical
  suffices hpoly : ∀ (t : Finset (Fin N)),
      let α : Fin N × Fin N → ℕ := fun rc => if rc.2 ∈ t ∧ rc.1 = r_map rc.2 then 1 else 0
      pderivMulti α (U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N).det =
        Matrix.det (fun i j => if j ∈ t then MvPolynomial.C (V i (r_map j))
          else ((U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N :
            Matrix (Fin N) (Fin N) _) i j)) by
    intro α
    rw [hpoly s]
    set M_s : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ) :=
      fun i j => if j ∈ s then MvPolynomial.C (V i (r_map j))
        else ((U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N :
          Matrix (Fin N) (Fin N) _) i j)
    rw [evalMat_det Z M_s]
    congr 1
    ext i j
    by_cases hj : j ∈ s
    · rw [Matrix.map_apply]
      dsimp only [M_s]
      rw [if_pos hj, if_pos hj]
      simp [evalMat]
    · rw [Matrix.map_apply]
      dsimp only [M_s]
      rw [if_neg hj, if_neg hj]
      simp [evalMat, Matrix.mul_apply, ZVar]
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have hα0 : (fun rc : Fin N × Fin N => if rc.2 ∈ (∅ : Finset (Fin N)) ∧ rc.1 = r_map rc.2 then 1 else 0) = 0 := by
      ext rc; simp
    have hM0 : (fun i j : Fin N => if j ∈ (∅ : Finset (Fin N)) then MvPolynomial.C (V i (r_map j))
        else ((U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N : Matrix (Fin N) (Fin N) _) i j)) =
        U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N := by
      apply Matrix.ext; intro i j; exact if_neg (Finset.notMem_empty j)
    change pderivMulti _ _ = _
    rw [hα0, pderivMulti_zero, hM0]
    rfl
  | @insert c t hc ih =>
    let α_t : Fin N × Fin N → ℕ := fun rc => if rc.2 ∈ t ∧ rc.1 = r_map rc.2 then 1 else 0
    let α_ins : Fin N × Fin N → ℕ := fun rc => if rc.2 ∈ insert c t ∧ rc.1 = r_map rc.2 then 1 else 0
    have hα_upd : α_ins = Function.update α_t (r_map c, c) (α_t (r_map c, c) + 1) := by
      ext ⟨r, col⟩
      by_cases hrc : (r, col) = (r_map c, c)
      · rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
        simp [α_ins, α_t, hc]
      · rw [Function.update_of_ne hrc]
        simp only [α_ins, α_t, Finset.mem_insert]
        by_cases hcol : col = c
        · subst hcol
          have hr : r ≠ r_map col := fun h => hrc (Prod.ext h rfl)
          simp [hr]
        · simp [hcol]
    change pderivMulti α_ins _ = _
    rw [hα_upd, pderivMulti_update_succ, ih]
    set M_t : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ) :=
      fun i j => if j ∈ t then MvPolynomial.C (V i (r_map j))
        else ((U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N :
          Matrix (Fin N) (Fin N) _) i j)
    rw [pderiv_det (M := M_t)]
    rw [Finset.sum_eq_single c]
    · congr 1
      ext i j
      by_cases hjc : j = c
      · subst hjc
        rw [Matrix.updateCol_self, if_pos (Finset.mem_insert_self j t)]
        simp only [M_t, hc, ↓reduceIte, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, ZVar,
          map_add, MvPolynomial.pderiv_C, zero_add, map_sum, Derivation.leibniz,
          MvPolynomial.pderiv_X, smul_eq_mul, mul_zero, add_zero]
        rw [Finset.sum_eq_single (r_map j)]
        · simp
        · intro k _ hk
          simp [Prod.mk.injEq, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Matrix.updateCol_ne hjc]
        simp [M_t, hjc]
    · intro j _ hjc
      refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
      rw [Matrix.updateCol_self]
      dsimp only [M_t]
      by_cases hjt : j ∈ t
      · rw [if_pos hjt]; simp
      · rw [if_neg hjt]
        simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, ZVar,
          map_add, MvPolynomial.pderiv_C, zero_add, map_sum, Derivation.leibniz,
          MvPolynomial.pderiv_X, smul_eq_mul, mul_zero, add_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Prod.mk.injEq, hjc]
    · intro h; exact absurd (Finset.mem_univ c) h

/-! ### Part 2: Compactness of orthonormal row pairs `(U, V)` with `rank V ≤ D` -/

/-- The compact set of pairs `(U, V)` with `U Uᴴ + V Vᴴ = I_N` and `rank V ≤ D`. -/
def OrthonormalPairSet (N D : ℕ) :
    Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :=
  { p | p.1 * p.1ᴴ + p.2 * p.2ᴴ = 1 ∧ p.2.rank ≤ D }

lemma one_zero_mem_orthonormalPairSet (N D : ℕ) :
    ((1 : Matrix (Fin N) (Fin N) ℂ), (0 : Matrix (Fin N) (Fin N) ℂ)) ∈ OrthonormalPairSet N D := by
  simp [OrthonormalPairSet]

lemma isCompact_orthonormalPairSet (N D : ℕ) :
    IsCompact (OrthonormalPairSet N D) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · -- Closedness: `U * Uᴴ + V * Vᴴ = 1` is closed, and `V.rank ≤ D` is closed
    have h1 : IsClosed { p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ |
        p.1 * p.1ᴴ + p.2 * p.2ᴴ = 1 } := by
      refine isClosed_eq ?_ continuous_const
      fun_prop
    have h2 : IsClosed { p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ |
        p.2.rank ≤ D } := by
      have heq : { p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ | p.2.rank ≤ D } =
          ⋂ (e : (Fin (D + 1) ↪ Fin N) × (Fin (D + 1) ↪ Fin N)),
            { p | (p.2.submatrix e.1 e.2).det = 0 } := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iInter, Prod.forall]
        constructor
        · intro hle e₁ e₂
          by_contra hne
          have := (rank_ge_iff_exists_submatrix_det_ne_zero p.2 (D + 1)).mpr ⟨e₁, e₂, hne⟩
          omega
        · intro hall
          by_contra hgt
          push Not at hgt
          obtain ⟨e₁, e₂, hne⟩ := (rank_ge_iff_exists_submatrix_det_ne_zero p.2 (D + 1)).mp hgt
          exact hne (hall e₁ e₂)
      rw [heq]
      refine isClosed_iInter fun e => isClosed_eq ?_ continuous_const
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply_apply (e.1 i) (e.2 j)).comp continuous_snd)
    exact h1.inter h2
  · -- Boundedness: `‖U i j‖ ≤ 1` and `‖V i j‖ ≤ 1`!
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ)]
    refine ⟨1, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hp with ⟨hUV, _⟩
    have hdiag : ∀ i : Fin N,
        (∑ j : Fin N, ‖p.1 i j‖ ^ 2) + (∑ j : Fin N, ‖p.2 i j‖ ^ 2) = 1 := by
      intro i
      have hi := congrArg Complex.re (congrFun (congrFun hUV i) i)
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.add_re, Complex.re_sum, Complex.one_re, star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re] at hi
      simpa [Complex.normSq_eq_norm_sq] using hi
    have hU_le : ∀ i j : Fin N, ‖p.1 i j‖ ≤ 1 := by
      intro i j
      have h1 := hdiag i
      have hsq : ‖p.1 i j‖ ^ 2 ≤ 1 := by
        have hle1 : ‖p.1 i j‖ ^ 2 ≤ ∑ k : Fin N, ‖p.1 i k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖p.1 i k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        have hle2 : 0 ≤ ∑ k : Fin N, ‖p.2 i k‖ ^ 2 :=
          Finset.sum_nonneg fun k _ => sq_nonneg _
        linarith
      nlinarith [norm_nonneg (p.1 i j)]
    have hV_le : ∀ i j : Fin N, ‖p.2 i j‖ ≤ 1 := by
      intro i j
      have h1 := hdiag i
      have hsq : ‖p.2 i j‖ ^ 2 ≤ 1 := by
        have hle1 : ‖p.2 i j‖ ^ 2 ≤ ∑ k : Fin N, ‖p.2 i k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖p.2 i k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        have hle2 : 0 ≤ ∑ k : Fin N, ‖p.1 i k‖ ^ 2 :=
          Finset.sum_nonneg fun k _ => sq_nonneg _
        linarith
      nlinarith [norm_nonneg (p.2 i j)]
    rw [Prod.norm_def, max_le_iff]
    constructor
    · rw [Matrix.norm_le_iff zero_le_one]
      intro i j
      exact hU_le i j
    · rw [Matrix.norm_le_iff zero_le_one]
      intro i j
      exact hV_le i j

/-- For `(U, V) ∈ OrthonormalPairSet N D`, `[U V]` has full row rank `N`. -/
lemma hcat_rank_eq_of_orthonormalPair {N : ℕ}
    {U V : Matrix (Fin N) (Fin N) ℂ} (hUV : U * Uᴴ + V * Vᴴ = 1) :
    (hcatMat U V).rank = N := by
  have hmul : hcatMat U V * (hcatMat U V)ᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      hcatMat_apply_inl, hcatMat_apply_inr]
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hUV i) j
  have hge : N ≤ (hcatMat U V).rank := by
    have h1 : (hcatMat U V * (hcatMat U V)ᴴ).rank = N := by
      rw [hmul, Matrix.rank_one, Fintype.card_fin]
    calc N = (hcatMat U V * (hcatMat U V)ᴴ).rank := h1.symm
      _ ≤ (hcatMat U V).rank := Matrix.rank_mul_le_left _ _
  have hle : (hcatMat U V).rank ≤ N := by
    simpa using Matrix.rank_le_card_height (hcatMat U V)
  omega

/-- Key non-vanishing step: for any `(U, V) ∈ OrthonormalPairSet N D`, there exists a binary
setting `t` and multi-index `α` of order `≤ δ(G, D)` such that
`evalMat (resolvent (physicalB t)) (pderivMulti α (det (U + V * Z))) ≠ 0`. -/
lemma exists_nonzero_pderiv_on_orthonormalPair {N D : ℕ} (G : SimpleGraph (Fin N))
    (ch : BinaryChoices G) {U V : Matrix (Fin N) (Fin N) ℂ}
    (hp : (U, V) ∈ OrthonormalPairSet N D) :
    ∃ (t : PhysicalIndex G → ℝ) (α : Fin N × Fin N → ℕ),
      IsBinarySetting ch t ∧
      multiOrder α ≤ cutPrelog G D ∧
      evalMat (resolvent (physicalB t))
        (pderivMulti α (U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N).det) ≠ 0 := by
  classical
  have hUV_rank : (hcatMat U V).rank = N := hcat_rank_eq_of_orthonormalPair hp.1
  obtain ⟨t, ht_bin, hrank⟩ := lemma1_binary_rank G ch U V hUV_rank hp.2
  set R := resolvent (physicalB t)
  set M := U + V * R
  -- Step 1: `[M, V]` also has full row rank `N` (same column space as `[U, V]`).
  have hMV_top : Submodule.span ℂ (Set.range M.col ∪ Set.range V.col) = ⊤ := by
    have hUV_top : LinearMap.range (hcatMat U V).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin]; exact hUV_rank)
    rw [eq_top_iff, ← hUV_top]
    rintro _ ⟨x, rfl⟩
    have hsplit : (hcatMat U V).mulVecLin x =
        M.mulVecLin (x ∘ Sum.inl) + V.mulVecLin (x ∘ Sum.inr - R.mulVecLin (x ∘ Sum.inl)) := by
      ext i
      simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        hcatMat_apply_inl, hcatMat_apply_inr, Matrix.add_apply, Matrix.mul_apply,
        Pi.add_apply, Pi.sub_apply, Function.comp_apply, add_mul, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      have hswap : ∑ x_1 : Fin N, ∑ x_2 : Fin N, V i x_2 * R x_2 x_1 * x (Sum.inl x_1) =
          ∑ x_2 : Fin N, ∑ x_1 : Fin N, V i x_2 * (R x_2 x_1 * x (Sum.inl x_1)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hswap]
      ring
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · have hM : M.mulVecLin (x ∘ Sum.inl) ∈ Submodule.span ℂ (Set.range M.col) := by
        rw [← Matrix.range_mulVecLin]; exact LinearMap.mem_range_self _ _
      exact Submodule.span_mono Set.subset_union_left hM
    · have hV : V.mulVecLin (x ∘ Sum.inr - R.mulVecLin (x ∘ Sum.inl)) ∈
          Submodule.span ℂ (Set.range V.col) := by
        rw [← Matrix.range_mulVecLin]; exact LinearMap.mem_range_self _ _
      exact Submodule.span_mono Set.subset_union_right hV
  -- Step 2: Pick a subset `keep ⊆ Fin N` of `r = M.rank` linearly independent columns of `M`.
  set r := M.rank
  obtain ⟨e₁, e₂, hdet_sub⟩ := (rank_ge_iff_exists_submatrix_det_ne_zero M r).mp le_rfl
  let keep : Finset (Fin N) := Finset.univ.image e₂
  have hkeep_card : keep.card = r := by
    rw [Finset.card_image_of_injective _ e₂.injective, Finset.card_fin]
  have hkeep_ind : LinearIndependent ℂ (fun j : keep => M.col j.1) := by
    -- Columns `e₂` of `M` are linearly independent because `M.submatrix e₁ e₂` is invertible!
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Restrict to `e₁`: `(M.submatrix e₁ e₂) *ᵥ (g ∘ e₂) = 0`
    let w : Fin r → ℂ := fun k => g ⟨e₂ k, Finset.mem_image_of_mem e₂ (Finset.mem_univ k)⟩
    have hw0 : (M.submatrix e₁ e₂).mulVec w = 0 := by
      ext i
      have hgi := congrFun hg (e₁ i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
      rw [Matrix.mulVec, dotProduct]
      have hsum : ∑ k : Fin r, M (e₁ i) (e₂ k) * w k =
          ∑ j : keep, g j * M.col j.1 (e₁ i) := by
        refine Finset.sum_bij (fun k _ => ⟨e₂ k, Finset.mem_image_of_mem e₂ (Finset.mem_univ k)⟩)
          ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_univ _
        · intro k₁ _ k₂ _ h; exact e₂.injective (congrArg Subtype.val h)
        · intro ⟨j, hj⟩ _
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
          exact ⟨k, Finset.mem_univ k, rfl⟩
        · intro k _; simp [w, mul_comm]
      simpa [Matrix.submatrix_apply, hsum] using hgi
    have hw_zero : w = 0 := by
      have hunit : IsUnit (M.submatrix e₁ e₂).det := isUnit_iff_ne_zero.mpr hdet_sub
      have := congrArg ((M.submatrix e₁ e₂)⁻¹.mulVec) hw0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    intro ⟨j, hj⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact congrFun hw_zero k
  -- Step 3: Extend `{ M.col j | j ∈ keep }` to a basis of `ℂ^N` using columns of `V`!
  let s_keep_fin : Finset (Fin N → ℂ) := keep.image M.col
  have hinj_keep : Set.InjOn M.col (keep : Set (Fin N)) := by
    have hfi := hkeep_ind.injective
    intro a ha b hb hab
    exact congrArg Subtype.val (hfi (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  have hs_keep_card : s_keep_fin.card = r := by
    rw [Finset.card_image_of_injOn hinj_keep, hkeep_card]
  have hs_keep_ind : LinearIndependent ℂ (fun x : s_keep_fin => (x : Fin N → ℂ)) := by
    let e : keep ≃ s_keep_fin := Equiv.ofBijective
      (fun j => ⟨M.col j.1, Finset.mem_image_of_mem _ j.2⟩)
      ⟨fun a b h => Subtype.ext (hinj_keep a.2 b.2 (congrArg Subtype.val h)),
       fun ⟨v, hv⟩ => by
         obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
         exact ⟨⟨j, hj⟩, rfl⟩⟩
    have hcomp : (fun x : s_keep_fin => (x : Fin N → ℂ)) ∘ e = fun j : keep => M.col j.1 := rfl
    rw [← hcomp] at hkeep_ind
    exact (linearIndependent_equiv e).mp hkeep_ind
  have hs_eq_M : Submodule.span ℂ (s_keep_fin : Set (Fin N → ℂ)) =
      Submodule.span ℂ (Set.range M.col) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · refine Submodule.span_mono ?_
      rintro _ hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨j, rfl⟩
    · have hrange : (s_keep_fin : Set (Fin N → ℂ)) =
          Set.range (fun x : s_keep_fin => (x : Fin N → ℂ)) := by
        ext v; simp
      rw [← Matrix.rank_eq_finrank_span_cols, hrange,
        finrank_span_eq_card hs_keep_ind, Fintype.card_coe, hs_keep_card]
  have hext : ∀ (T : Finset (Fin N → ℂ)) (S : Finset (Fin N → ℂ)),
      LinearIndependent ℂ (fun x : S => (x : Fin N → ℂ)) →
      ∃ B : Finset (Fin N → ℂ), S ⊆ B ∧
        (B : Set (Fin N → ℂ)) ⊆ (S : Set (Fin N → ℂ)) ∪ (T : Set (Fin N → ℂ)) ∧
        LinearIndependent ℂ (fun x : B => (x : Fin N → ℂ)) ∧
        Submodule.span ℂ (B : Set (Fin N → ℂ)) =
          Submodule.span ℂ ((S : Set (Fin N → ℂ)) ∪ (T : Set (Fin N → ℂ))) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro S hS
      exact ⟨S, Finset.Subset.refl _, by simp, hS, by simp⟩
    | @insert v T hv ih =>
      intro S hS
      obtain ⟨B, hSB, hBsub, hBind, hBspan⟩ := ih S hS
      by_cases hvmem : v ∈ Submodule.span ℂ (B : Set _)
      · refine ⟨B, hSB, hBsub.trans (Set.union_subset_union_right _ (by simp)), hBind, ?_⟩
        rw [hBspan]
        refine le_antisymm (Submodule.span_mono (Set.union_subset_union_right _ (by simp))) ?_
        rw [Finset.coe_insert, Set.union_insert, Submodule.span_insert, sup_le_iff]
        exact ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hBspan ▸ hvmem)), le_rfl⟩
      · have hv_not_B : v ∉ B := fun h => hvmem (Submodule.subset_span h)
        refine ⟨insert v B, hSB.trans (Finset.subset_insert v B), ?_, ?_, ?_⟩
        · rw [Finset.coe_insert, Finset.coe_insert, Set.union_insert]
          exact Set.insert_subset_insert hBsub
        · rw [Fintype.linearIndependent_iff]
          intro g hg
          have hsplit : ∑ x : ↥(insert v B), g x • (x : Fin N → ℂ) =
              g ⟨v, Finset.mem_insert_self v B⟩ • v +
              ∑ x : ↥B, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • (x : Fin N → ℂ) := by
            have h1 : ∑ x : ↥(insert v B), g x • (x : Fin N → ℂ) =
                ∑ y ∈ insert v B, (if h : y ∈ insert v B then g ⟨y, h⟩ • y else 0) := by
              rw [← Finset.sum_coe_sort (insert v B)]
              refine Finset.sum_congr rfl fun x _ => by simp [x.2]
            rw [h1, Finset.sum_insert hv_not_B, dif_pos (Finset.mem_insert_self v B)]
            congr 1
            rw [← Finset.sum_coe_sort B]
            refine Finset.sum_congr rfl fun x _ => by simp [Finset.mem_insert_of_mem x.2]
          rw [hsplit] at hg
          have hgv : g ⟨v, Finset.mem_insert_self v B⟩ = 0 := by
            by_contra hne
            have hv_in : v ∈ Submodule.span ℂ (B : Set _) := by
              have h1 : v = (g ⟨v, Finset.mem_insert_self v B⟩)⁻¹ •
                  (-(∑ x : B, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • (x : Fin N → ℂ))) := by
                have h2 : g ⟨v, Finset.mem_insert_self v B⟩ • v =
                    -(∑ x : B, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • (x : Fin N → ℂ)) :=
                  eq_neg_of_add_eq_zero_left hg
                rw [← h2, inv_smul_smul₀ hne]
              rw [h1]
              exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun x _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span x.2)))
            exact hvmem hv_in
          rw [hgv, zero_smul, zero_add] at hg
          have hgB := Fintype.linearIndependent_iff.mp hBind
            (fun x : B => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) hg
          intro ⟨y, hy⟩
          rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact hgv
          · exact hgB ⟨y, hyB⟩
        · rw [Finset.coe_insert, Submodule.span_insert, hBspan, Finset.coe_insert,
            Set.union_insert, Submodule.span_insert]
  obtain ⟨B_fin, hkeep_sub_B, hB_sub, hB_ind, hB_span⟩ :=
    hext (Finset.univ.image V.col) s_keep_fin hs_keep_ind
  have hspan_top : Submodule.span ℂ
      ((s_keep_fin : Set (Fin N → ℂ)) ∪ ((Finset.univ.image V.col : Finset (Fin N → ℂ)) : Set (Fin N → ℂ))) = ⊤ := by
    rw [Submodule.span_union, hs_eq_M, ← Submodule.span_union]
    have hV : (Finset.univ.image V.col : Set (Fin N → ℂ)) = Set.range V.col := by
      ext x; simp
    rw [hV]
    exact hMV_top
  have hB_card : B_fin.card = N := by
    have hrange : (B_fin : Set (Fin N → ℂ)) =
        Set.range (fun x : B_fin => (x : Fin N → ℂ)) := by
      ext v; simp
    have h1 : Module.finrank ℂ (Submodule.span ℂ (B_fin : Set (Fin N → ℂ))) = B_fin.card := by
      rw [hrange, finrank_span_eq_card hB_ind, Fintype.card_coe]
    rw [hB_span, hspan_top, finrank_top, Module.finrank_pi, Fintype.card_fin] at h1
    exact h1.symm
  let repl : Finset (Fin N) := Finset.univ \ keep
  let extra : Finset (Fin N → ℂ) := B_fin \ s_keep_fin
  have hcard_eq : repl.card = extra.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ keep), Finset.card_univ, Fintype.card_fin,
      hkeep_card, Finset.card_sdiff_of_subset hkeep_sub_B, hB_card, hs_keep_card]
  -- Every vector in `extra` is a column of `V`!
  have hextra_V : ∀ x ∈ extra, ∃ k : Fin N, V.col k = x := by
    intro x hx
    have hxB : x ∈ (B_fin : Set _) := Finset.mem_coe.mpr (Finset.mem_sdiff.mp hx).1
    have hx_not_s : x ∉ (s_keep_fin : Set _) := fun h => (Finset.mem_sdiff.mp hx).2 h
    have hxV : x ∈ (Finset.univ.image V.col : Set _) := (hB_sub hxB).resolve_left hx_not_s
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxV)
    exact ⟨k, rfl⟩
  choose fV hfV using hextra_V
  let eqv_re : repl ≃ extra := Fintype.equivOfCardEq (by simpa using hcard_eq)
  let r_map : Fin N → Fin N := fun j =>
    if hj : j ∈ repl then fV (eqv_re ⟨j, hj⟩).1 (eqv_re ⟨j, hj⟩).2 else j
  let α : Fin N × Fin N → ℕ := fun rc => if rc.2 ∈ repl ∧ rc.1 = r_map rc.2 then 1 else 0
  refine ⟨t, α, ht_bin, ?_, ?_⟩
  · -- Order of `α` is `repl.card = N - r ≤ cutPrelog G D`!
    have hord : multiOrder α = repl.card := by
      unfold multiOrder
      rw [Fintype.sum_prod_type_right]
      calc ∑ c : Fin N, ∑ r' : Fin N, α (r', c)
          = ∑ c : Fin N, if c ∈ repl then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : c ∈ repl
            · simp [α, hc]
            · simp [α, hc]
        _ = repl.card := by simp
    rw [hord, Finset.card_sdiff_of_subset (Finset.subset_univ keep), Finset.card_univ,
      Fintype.card_fin, hkeep_card]
    omega
  · -- Evaluate derivative: it equals `det M_rep`, whose columns are a bijection with `B_fin`, hence nonzero!
    rw [evalMat_pderivMulti_det_add_mul U V R repl r_map]
    let M_rep : Matrix (Fin N) (Fin N) ℂ :=
      fun i j => if j ∈ repl then V i (r_map j) else M i j
    change M_rep.det ≠ 0
    have hcol_repl : ∀ j (hj : j ∈ repl), M_rep.col j = (eqv_re ⟨j, hj⟩).1 := by
      intro j hj
      ext i
      change (if j ∈ repl then V i (r_map j) else M i j) = (eqv_re ⟨j, hj⟩).1 i
      rw [if_pos hj]
      dsimp only [r_map]
      rw [dif_pos hj]
      exact congrFun (hfV _ (eqv_re ⟨j, hj⟩).2) i
    have hcol_keep : ∀ j, j ∉ repl → M_rep.col j = M.col j := by
      intro j hj
      ext i
      change (if j ∈ repl then V i (r_map j) else M i j) = M i j
      rw [if_neg hj]
    have hcol_mem : ∀ j : Fin N, M_rep.col j ∈ B_fin := by
      intro j
      by_cases hj : j ∈ repl
      · rw [hcol_repl j hj]
        exact (Finset.mem_sdiff.mp (eqv_re ⟨j, hj⟩).2).1
      · have hjk : j ∈ keep := by simpa [repl] using hj
        rw [hcol_keep j hj]
        exact hkeep_sub_B (Finset.mem_image_of_mem M.col hjk)
    have hcol_inj : Function.Injective (fun j : Fin N => (⟨M_rep.col j, hcol_mem j⟩ : B_fin)) := by
      intro j₁ j₂ heq
      have hcol_eq : M_rep.col j₁ = M_rep.col j₂ := congrArg Subtype.val heq
      by_cases h1 : j₁ ∈ repl <;> by_cases h2 : j₂ ∈ repl
      · have hc1 := hcol_repl j₁ h1
        have hc2 := hcol_repl j₂ h2
        have := eqv_re.injective (Subtype.ext (hc1.symm.trans (hcol_eq.trans hc2)))
        exact congrArg Subtype.val this
      · exfalso
        have hjk2 : j₂ ∈ keep := by simpa [repl] using h2
        have hmem_s : (eqv_re ⟨j₁, h1⟩).1 ∈ s_keep_fin := by
          rw [← hcol_repl j₁ h1, hcol_eq, hcol_keep j₂ h2]
          exact Finset.mem_image_of_mem M.col hjk2
        exact (Finset.mem_sdiff.mp (eqv_re ⟨j₁, h1⟩).2).2 hmem_s
      · exfalso
        have hjk1 : j₁ ∈ keep := by simpa [repl] using h1
        have hmem_s : (eqv_re ⟨j₂, h2⟩).1 ∈ s_keep_fin := by
          rw [← hcol_repl j₂ h2, ← hcol_eq, hcol_keep j₁ h1]
          exact Finset.mem_image_of_mem M.col hjk1
        exact (Finset.mem_sdiff.mp (eqv_re ⟨j₂, h2⟩).2).2 hmem_s
      · have hjk1 : j₁ ∈ keep := by simpa [repl] using h1
        have hjk2 : j₂ ∈ keep := by simpa [repl] using h2
        have hMeq : M.col j₁ = M.col j₂ :=
          (hcol_keep j₁ h1).symm.trans (hcol_eq.trans (hcol_keep j₂ h2))
        exact hinj_keep hjk1 hjk2 hMeq
    have hind_rep : LinearIndependent ℂ M_rep.col :=
      LinearIndependent.comp hB_ind (fun j : Fin N => ⟨M_rep.col j, hcol_mem j⟩) hcol_inj
    intro hdet0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hcomb : ∑ j : Fin N, v j • M_rep.col j = 0 := by
      ext i
      have hi := congrFun hv_zero i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
    have hv0 : ∀ j : Fin N, v j = 0 := Fintype.linearIndependent_iff.mp hind_rep v hcomb
    exact hv_ne (funext hv0)

/-! ### Part 3: Weinstein–Aronszajn, row orthonormalization, and Lemma 2 -/

/-- Weinstein–Aronszajn identity: `det (1 + X * Y) = det (1 + Y * X)` over any commutative ring. -/
lemma det_one_add_mul_comm {R : Type*} [CommRing R] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) R) (Y : Matrix (Fin n) (Fin m) R) :
    (1 + X * Y).det = (1 + Y * X).det := by
  letI : Invertible (1 : Matrix (Fin m) (Fin m) R) := invertibleOne
  letI : Invertible (1 : Matrix (Fin n) (Fin n) R) := invertibleOne
  have h1 := Matrix.det_fromBlocks₁₁ (1 : Matrix (Fin m) (Fin m) R) (-X) Y 1
  have h2 := Matrix.det_fromBlocks₂₂ (1 : Matrix (Fin m) (Fin m) R) (-X) Y 1
  simp only [Matrix.det_one, invOf_one, one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    sub_neg_eq_add] at h1 h2
  exact h2.symm.trans h1

/-- Row-orthonormalization: for any `M : Matrix (Fin N) (Fin N) ℂ`, there exists an invertible
matrix `S : Matrix (Fin N) (Fin N) ℂ` such that `S * Sᴴ + (S * M) * (S * M)ᴴ = 1`. -/
lemma exists_row_orthonormalize {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ S : Matrix (Fin N) (Fin N) ℂ,
      S.det ≠ 0 ∧ S * Sᴴ + (S * M) * (S * M)ᴴ = 1 := by
  set H : Matrix (Fin N) (Fin N) ℂ := 1 + M * Mᴴ
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  -- Every eigenvalue of `H = 1 + M * Mᴴ` is `≥ 1 > 0`!
  have heig_pos : ∀ i : Fin N, 0 < hH_herm.eigenvalues i := by
    intro i
    let v : EuclideanSpace ℂ (Fin N) := hH_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hH_herm.eigenvectorBasis.orthonormal.1 i
    have hv_eig : H.toEuclideanLin v = (hH_herm.eigenvalues i : ℂ) • v := by
      have := hH_herm.mulVec_eigenvectorBasis i
      ext j
      have h1 := congrFun (toEuclideanLin_ofLp H v) j
      simpa [v, h1] using congrFun this j
    have hinner : inner ℂ v (H.toEuclideanLin v) = (hH_herm.eigenvalues i : ℂ) := by
      rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
      simp
    have hge1 : 1 ≤ (inner ℂ v (H.toEuclideanLin v)).re := by
      have hsplit : H.toEuclideanLin v = v + M.toEuclideanLin (Mᴴ.toEuclideanLin v) := by
        ext j
        have h1 := congrFun (toEuclideanLin_ofLp H v) j
        have h2 := congrFun (toEuclideanLin_ofLp M (Mᴴ.toEuclideanLin v)) j
        have h3 := toEuclideanLin_ofLp Mᴴ v
        rw [h1, PiLp.add_apply, h2, h3, Matrix.mulVec_mulVec]
        simp [H, Matrix.add_mulVec, Matrix.one_mulVec]
      rw [hsplit, inner_add_right, inner_toEuclideanLin, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hv_norm]
      simp only [Complex.add_re, Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
        one_pow]
      linarith [sq_nonneg ‖Mᴴ.toEuclideanLin v‖]
    rw [hinner, Complex.ofReal_re] at hge1
    linarith
  let U : Matrix (Fin N) (Fin N) ℂ := (hH_herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  let d_inv_sqrt : Fin N → ℂ := fun i => (((hH_herm.eigenvalues i).sqrt)⁻¹ : ℝ)
  let S : Matrix (Fin N) (Fin N) ℂ := U * Matrix.diagonal d_inv_sqrt * Uᴴ
  have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH_herm.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) * Uᴴ := by
    have := hH_herm.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using this
  have hS_herm : Sᴴ = S := by
    have hd_star : star d_inv_sqrt = d_inv_sqrt := by ext i; simp [d_inv_sqrt]
    dsimp only [S]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, hd_star, Matrix.mul_assoc]
  refine ⟨S, ?_, ?_⟩
  · -- `S.det ≠ 0`
    have hU_det : U.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hU_mul'
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at this
      exact zero_ne_one this
    have hUh_det : Uᴴ.det ≠ 0 := by
      rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hU_det
    have hd_det : (Matrix.diagonal d_inv_sqrt).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (heig_pos i)).ne')
    dsimp only [S]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hU_det hd_det) hUh_det
  · -- `S * Sᴴ + (S * M) * (S * M)ᴴ = S * H * Sᴴ = 1`
    have hfact : S * Sᴴ + (S * M) * (S * M)ᴴ = S * H * Sᴴ := by
      simp only [H, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, conjTranspose_mul,
        Matrix.mul_assoc]
    rw [hfact, hS_herm, hspec]
    have hdiag_mul : Matrix.diagonal d_inv_sqrt *
        Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) *
        Matrix.diagonal d_inv_sqrt = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d_inv_sqrt, Function.comp_apply,
          RCLike.ofReal_real_eq_id]
        have hpos : 0 < hH_herm.eigenvalues i := heig_pos i
        have hsq : (hH_herm.eigenvalues i).sqrt * (hH_herm.eigenvalues i).sqrt =
            hH_herm.eigenvalues i := Real.mul_self_sqrt hpos.le
        have hne : (hH_herm.eigenvalues i).sqrt ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hreal : (hH_herm.eigenvalues i).sqrt⁻¹ * hH_herm.eigenvalues i *
            (hH_herm.eigenvalues i).sqrt⁻¹ = 1 := by
          field_simp [hne]; exact (Real.sq_sqrt hpos.le).symm
        have hcast : ((hH_herm.eigenvalues i).sqrt⁻¹ : ℂ) * (hH_herm.eigenvalues i : ℂ) *
            ((hH_herm.eigenvalues i).sqrt⁻¹ : ℂ) = 1 := by
          exact_mod_cast hreal
        simpa using hcast
      · simp [hij]
    calc S * (U * Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) * Uᴴ) * S
        = U * Matrix.diagonal d_inv_sqrt * (Uᴴ * U) *
            Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) * (Uᴴ * U) *
            Matrix.diagonal d_inv_sqrt * Uᴴ := by
          simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d_inv_sqrt *
            Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) *
            Matrix.diagonal d_inv_sqrt) * Uᴴ := by
          rw [hU_mul, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_mul, Matrix.mul_one, hU_mul']

/-- Finite set of multi-indices `α : Fin N × Fin N → ℕ` of order `≤ δ`. -/
noncomputable def multiIndexFinset (N δ : ℕ) : Finset (Fin N × Fin N → ℕ) :=
  letI := Classical.decEq (Fin N × Fin N → ℕ)
  (Fintype.piFinset (fun _ : Fin N × Fin N => Finset.range (δ + 1))).filter
    (fun α => multiOrder α ≤ δ)

lemma mem_multiIndexFinset {N δ : ℕ} {α : Fin N × Fin N → ℕ} :
    α ∈ multiIndexFinset N δ ↔ multiOrder α ≤ δ := by
  classical
  simp only [multiIndexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun rc => ?_, h⟩
    have hle : α rc ≤ multiOrder α :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ rc)
    omega

/-- Finite set of binary parameter vectors `t : PhysicalIndex G → ℝ` for `ch`. -/
noncomputable def binarySettingFinset {N : ℕ} (G : SimpleGraph (Fin N)) (ch : BinaryChoices G) :
    Finset (PhysicalIndex G → ℝ) :=
  letI := Classical.decRel G.Adj
  letI := Classical.decEq ℝ
  Fintype.piFinset (fun j : PhysicalIndex G => ({ch.val0 j, ch.val1 j} : Finset ℝ))

lemma mem_binarySettingFinset {N : ℕ} {G : SimpleGraph (Fin N)} {ch : BinaryChoices G}
    {t : PhysicalIndex G → ℝ} :
    t ∈ binarySettingFinset G ch ↔ IsBinarySetting ch t := by
  classical
  simp [binarySettingFinset, IsBinarySetting]

lemma evalMat_smul {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (c : ℂ)
    (P : MvPolynomial (Fin N × Fin N) ℂ) :
    evalMat Z (c • P) = c * evalMat Z P := by
  unfold evalMat
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- The finite maximum of `‖(∂^α P)(R(B(t)))‖` over binary `t` and `|α| ≤ δ`. -/
noncomputable def maxBinaryDeriv {N D : ℕ} (G : SimpleGraph (Fin N)) (ch : BinaryChoices G)
    (P : MvPolynomial (Fin N × Fin N) ℂ) : ℝ :=
  ((binarySettingFinset G ch) ×ˢ (multiIndexFinset N (cutPrelog G D))).sup'
    (by
      refine Finset.Nonempty.product ?_ ?_
      · exact ⟨ch.val0, mem_binarySettingFinset.mpr (fun j => Or.inl rfl)⟩
      · exact ⟨0, mem_multiIndexFinset.mpr (by simp [multiOrder])⟩)
    (fun p => ‖evalMat (resolvent (physicalB p.1)) (pderivMulti p.2 P)‖)

lemma le_maxBinaryDeriv {N D : ℕ} (G : SimpleGraph (Fin N)) (ch : BinaryChoices G)
    (P : MvPolynomial (Fin N × Fin N) ℂ)
    {t : PhysicalIndex G → ℝ} (ht : IsBinarySetting ch t)
    {α : Fin N × Fin N → ℕ} (hα : multiOrder α ≤ cutPrelog G D) :
    ‖evalMat (resolvent (physicalB t)) (pderivMulti α P)‖ ≤ maxBinaryDeriv (D := D) G ch P := by
  unfold maxBinaryDeriv
  have hmem : (t, α) ∈ (binarySettingFinset G ch) ×ˢ (multiIndexFinset N (cutPrelog G D)) :=
    Finset.mem_product.mpr ⟨mem_binarySettingFinset.mpr ht, mem_multiIndexFinset.mpr hα⟩
  exact Finset.le_sup'
    (f := fun p : (PhysicalIndex G → ℝ) × (Fin N × Fin N → ℕ) =>
      ‖evalMat (resolvent (physicalB p.1)) (pderivMulti p.2 P)‖) hmem

private lemma finset_sup'_const_mul {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    s.sup' hs (fun x => c * f x) = c * s.sup' hs f := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x hx
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc
  · by_cases hc0 : c = 0
    · rw [hc0, zero_mul]
      obtain ⟨x₀, hx₀⟩ := hs
      exact le_trans (by simp) (Finset.le_sup' (fun x => (0 : ℝ) * f x) hx₀)
    · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀' hpos, Finset.sup'_le_iff]
      intro x hx
      rw [le_div_iff₀' hpos]
      exact Finset.le_sup' (fun y => c * f y) hx

lemma maxBinaryDeriv_smul {N D : ℕ} (G : SimpleGraph (Fin N)) (ch : BinaryChoices G)
    (c : ℂ) (P : MvPolynomial (Fin N × Fin N) ℂ) :
    maxBinaryDeriv (D := D) G ch (c • P) = ‖c‖ * maxBinaryDeriv (D := D) G ch P := by
  unfold maxBinaryDeriv
  have hterm : ∀ p : (PhysicalIndex G → ℝ) × (Fin N × Fin N → ℕ),
      ‖evalMat (resolvent (physicalB p.1)) (pderivMulti p.2 (c • P))‖ =
      ‖c‖ * ‖evalMat (resolvent (physicalB p.1)) (pderivMulti p.2 P)‖ := by
    intro p
    rw [pderivMulti_smul, evalMat_smul, norm_mul]
  simp_rw [hterm]
  exact finset_sup'_const_mul _ _ _ (norm_nonneg c)

/-- Helper predicate: a family `F : X → MvPolynomial (Fin N × Fin N) ℂ` is a finite linear
combination of fixed polynomials with continuous `ℂ`-valued coefficients. -/
private def IsPolyCont {X : Type} [TopologicalSpace X] {N : ℕ}
    (F : X → MvPolynomial (Fin N × Fin N) ℂ) : Prop :=
  ∃ (S : Finset ℕ) (g : ℕ → X → ℂ) (Q : ℕ → MvPolynomial (Fin N × Fin N) ℂ),
    (∀ m ∈ S, Continuous (g m)) ∧ ∀ x, F x = ∑ m ∈ S, g m x • Q m

private lemma isPolyCont_const {X : Type} [TopologicalSpace X] {N : ℕ}
    (P : MvPolynomial (Fin N × Fin N) ℂ) : IsPolyCont (fun _ : X => P) :=
  ⟨{0}, fun _ _ => 1, fun _ => P, fun _ _ => continuous_const, fun _ => by simp⟩

private lemma isPolyCont_C {X : Type} [TopologicalSpace X] {N : ℕ}
    {g : X → ℂ} (hg : Continuous g) : IsPolyCont (fun x => MvPolynomial.C (g x) : X → MvPolynomial (Fin N × Fin N) ℂ) :=
  ⟨{0}, fun _ => g, fun _ => 1, fun _ _ => hg, fun x => by simp [MvPolynomial.C_eq_smul_one]⟩

private lemma isPolyCont_add {X : Type} [TopologicalSpace X] {N : ℕ}
    {F₁ F₂ : X → MvPolynomial (Fin N × Fin N) ℂ}
    (h1 : IsPolyCont F₁) (h2 : IsPolyCont F₂) : IsPolyCont (fun x => F₁ x + F₂ x) := by
  rcases h1 with ⟨S₁, g₁, Q₁, hg₁, hF₁⟩
  rcases h2 with ⟨S₂, g₂, Q₂, hg₂, hF₂⟩
  classical
  let off := S₁.sup id + 1
  let S₂' := S₂.image (· + off)
  have hdisj : Disjoint S₁ S₂' := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have hle : m ≤ S₁.sup id := Finset.le_sup (f := id) hm1
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm2
    omega
  refine ⟨S₁ ∪ S₂',
    fun m x => if m ∈ S₁ then g₁ m x else g₂ (m - off) x,
    fun m => if m ∈ S₁ then Q₁ m else Q₂ (m - off),
    fun m hm => ?_, fun x => ?_⟩
  · by_cases h1m : m ∈ S₁
    · simpa [h1m] using hg₁ m h1m
    · have h2m : m ∈ S₂' := (Finset.mem_union.mp hm).resolve_left h1m
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2m
      simpa [h1m] using hg₂ k hk
  · dsimp only
    rw [Finset.sum_union hdisj, hF₁, hF₂]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => by simp [hm]
    · rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hni : k + off ∉ S₁ := fun h =>
        Finset.disjoint_left.mp hdisj h (Finset.mem_image_of_mem _ hk)
      simp [hni]

private lemma isPolyCont_mul {X : Type} [TopologicalSpace X] {N : ℕ}
    {F₁ F₂ : X → MvPolynomial (Fin N × Fin N) ℂ}
    (h1 : IsPolyCont F₁) (h2 : IsPolyCont F₂) : IsPolyCont (fun x => F₁ x * F₂ x) := by
  rcases h1 with ⟨S₁, g₁, Q₁, hg₁, hF₁⟩
  rcases h2 with ⟨S₂, g₂, Q₂, hg₂, hF₂⟩
  classical
  let pairs := S₁ ×ˢ S₂
  let eqv := Fintype.equivFin pairs
  let S := (Finset.univ : Finset (Fin (Fintype.card pairs))).image Fin.val
  refine ⟨S,
    fun m x => if h : m < Fintype.card pairs then
        g₁ (eqv.symm ⟨m, h⟩).1.1 x * g₂ (eqv.symm ⟨m, h⟩).1.2 x else 0,
    fun m => if h : m < Fintype.card pairs then
        Q₁ (eqv.symm ⟨m, h⟩).1.1 * Q₂ (eqv.symm ⟨m, h⟩).1.2 else 0,
    fun m _ => ?_, fun x => ?_⟩
  · by_cases h : m < Fintype.card pairs
    · simp only [dif_pos h]
      have hmem := (eqv.symm ⟨m, h⟩).2
      rw [Finset.mem_product] at hmem
      exact (hg₁ _ hmem.1).mul (hg₂ _ hmem.2)
    · simp only [dif_neg h]
      exact continuous_const
  · dsimp only
    rw [hF₁, hF₂, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
    rw [← Finset.sum_coe_sort pairs]
    refine (Equiv.sum_comp eqv.symm _).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (⟨k.val, k.isLt⟩ : Fin (Fintype.card pairs)) = k := Fin.eta k _
    simp only [k.isLt, ↓reduceDIte, hk, smul_mul_smul_comm]

private lemma isPolyCont_sum {X ι : Type} [TopologicalSpace X] {N : ℕ}
    (s : Finset ι) (F : ι → X → MvPolynomial (Fin N × Fin N) ℂ)
    (hF : ∀ i ∈ s, IsPolyCont (F i)) : IsPolyCont (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, fun _ _ => 0, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ => by simp⟩
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isPolyCont_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma isPolyCont_prod {X ι : Type} [TopologicalSpace X] {N : ℕ}
    (s : Finset ι) (F : ι → X → MvPolynomial (Fin N × Fin N) ℂ)
    (hF : ∀ i ∈ s, IsPolyCont (F i)) : IsPolyCont (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{0}, fun _ _ => 1, fun _ => 1, fun _ _ => continuous_const, fun _ => by simp⟩
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact isPolyCont_mul (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma isPolyCont_units_smul {X : Type} [TopologicalSpace X] {N : ℕ}
    (u : ℤˣ) {F : X → MvPolynomial (Fin N × Fin N) ℂ}
    (hF : IsPolyCont F) : IsPolyCont (fun x => u • F x) := by
  rcases hF with ⟨S, g, Q, hg, hFeq⟩
  refine ⟨S, fun m x => (u : ℂ) * g m x, Q, fun m hm => continuous_const.mul (hg m hm), fun x => ?_⟩
  dsimp only
  rw [hFeq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [neg_smul]

private lemma continuous_evalMat_pderivMulti_of_isPolyCont {X : Type} [TopologicalSpace X] {N : ℕ}
    (R : Matrix (Fin N) (Fin N) ℂ) (α : Fin N × Fin N → ℕ)
    {F : X → MvPolynomial (Fin N × Fin N) ℂ} (hF : IsPolyCont F) :
    Continuous (fun x => evalMat R (pderivMulti α (F x))) := by
  rcases hF with ⟨S, g, Q, hg, hFeq⟩
  have hsum_pd : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin N × Fin N) ℂ),
      pderivMulti α (∑ m ∈ s, f m) = ∑ m ∈ s, pderivMulti α (f m) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      have := pderivMulti_smul α (0 : ℂ) (0 : MvPolynomial (Fin N × Fin N) ℂ)
      simpa using this
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, pderivMulti_add, ih, Finset.sum_insert ha]
  have hfun : (fun x => evalMat R (pderivMulti α (F x))) =
      fun x => ∑ m ∈ S, g m x * evalMat R (pderivMulti α (Q m)) := by
    ext x
    rw [hFeq x, hsum_pd]
    unfold evalMat
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pderivMulti_smul]
    exact evalMat_smul R (g m x) (pderivMulti α (Q m))
  rw [hfun]
  clear hfun hFeq hsum_pd
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((hg a (Finset.mem_insert_self a s)).mul continuous_const).add
      (ih (fun m hm => hg m (Finset.mem_insert_of_mem hm)))

/-- Continuity of `pderivMulti` evaluated at a fixed matrix `R`, as a function of the
coefficients of `U, V`. -/
lemma continuous_evalMat_pderivMulti_UV {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (α : Fin N × Fin N → ℕ) :
    Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
      evalMat R (pderivMulti α (p.1.map MvPolynomial.C + p.2.map MvPolynomial.C * ZVar N).det)) := by
  refine continuous_evalMat_pderivMulti_of_isPolyCont R α ?_
  have hPC_entry : ∀ i j : Fin N,
      IsPolyCont (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        ((p.1.map MvPolynomial.C + p.2.map MvPolynomial.C * ZVar N : Matrix (Fin N) (Fin N) _) i j)) := by
    intro i j
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
    refine isPolyCont_add (isPolyCont_C ((continuous_apply_apply i j).comp continuous_fst)) ?_
    refine isPolyCont_sum Finset.univ _ fun k _ => ?_
    exact isPolyCont_mul (isPolyCont_C ((continuous_apply_apply i k).comp continuous_snd))
      (isPolyCont_const (ZVar N k j))
  simp_rw [Matrix.det_apply]
  refine isPolyCont_sum Finset.univ _ fun σ _ => ?_
  exact isPolyCont_units_smul _ (isPolyCont_prod Finset.univ _ fun j _ => hPC_entry (σ j) j)

/-- Continuity of `A ↦ evalMat R (pderivMulti α (detPoly A L W))` for fixed `L, W, R, α`. -/
lemma continuous_evalMat_pderivMulti_A {N l : ℕ}
    (L : Matrix (Fin l) (Fin N) ℂ) (W : Matrix (Fin N) (Fin l) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (α : Fin N × Fin N → ℕ) :
    Continuous (fun A : Matrix (Fin l) (Fin l) ℂ =>
      evalMat R (pderivMulti α (detPoly A L W))) := by
  refine continuous_evalMat_pderivMulti_of_isPolyCont R α ?_
  unfold detPoly
  simp_rw [Matrix.det_apply]
  refine isPolyCont_sum Finset.univ _ fun σ _ => ?_
  refine isPolyCont_units_smul _ (isPolyCont_prod Finset.univ _ fun j _ => ?_)
  exact isPolyCont_add (isPolyCont_C (continuous_apply_apply (σ j) j))
    (isPolyCont_const ((L.map MvPolynomial.C * ZVar N * W.map MvPolynomial.C :
      Matrix (Fin l) (Fin l) _) (σ j) j))

/-- **Lemma 2 (`lem:derivative`)**: For a fixed binary circuit `(G, ch)`, there exists `c₀ ≥ 0`
independent of `l ≤ D`, `A`, `L`, `W` such that for `f(Z) = det (A + L Z W)` and every `Z` with
`opNorm Z ≤ 1`,
`‖f(Z)‖ ≤ c₀ * max_{B binary, |α| ≤ δ(G, D)} ‖(∂^α f)(R(B))‖`. -/
theorem lemma2_derivative_bound {N D : ℕ} (G : SimpleGraph (Fin N)) (ch : BinaryChoices G) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧
      ∀ (l : ℕ) (_hl : l ≤ D)
        (A : Matrix (Fin l) (Fin l) ℂ)
        (L : Matrix (Fin l) (Fin N) ℂ)
        (W : Matrix (Fin N) (Fin l) ℂ)
        (Z : Matrix (Fin N) (Fin N) ℂ),
        opNorm Z ≤ 1 →
        ‖(A + L * Z * W).det‖ ≤ c₀ * maxBinaryDeriv (D := D) G ch (detPoly A L W) := by
  classical
  -- Step 1: Compactness on `OrthonormalPairSet N D` gives a positive minimum `m₀ > 0` for `Φ`.
  let Φ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ → ℝ :=
    fun p => maxBinaryDeriv (D := D) G ch (p.1.map MvPolynomial.C + p.2.map MvPolynomial.C * ZVar N).det
  have hΦ_cont : Continuous Φ := by
    unfold Φ maxBinaryDeriv
    refine Continuous.finset_sup'_apply ?_ fun q _ => ?_
    · exact (continuous_evalMat_pderivMulti_UV (resolvent (physicalB q.1)) q.2).norm
  have hΦ_pos : ∀ p ∈ OrthonormalPairSet N D, 0 < Φ p := by
    intro p hp
    obtain ⟨t, α, ht, hα, hne⟩ := exists_nonzero_pderiv_on_orthonormalPair (D := D) G ch hp
    exact lt_of_lt_of_le (norm_pos_iff.mpr hne) (le_maxBinaryDeriv (D := D) G ch _ ht hα)
  have hne_K : (OrthonormalPairSet N D).Nonempty := ⟨(1, 0), one_zero_mem_orthonormalPairSet N D⟩
  obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
    (isCompact_orthonormalPairSet N D).exists_isMinOn hne_K hΦ_cont.continuousOn
  set m₀ : ℝ := Φ p_min
  have hm₀_pos : 0 < m₀ := hΦ_pos p_min hp_min_mem
  -- Step 2: Uniform upper bound `M₀` on `‖(U + V * Z).det‖` for `(U, V) ∈ OrthonormalPairSet N D`, `opNorm Z ≤ 1`.
  let M₀ : ℝ := (Nat.factorial N : ℝ) * ((1 + (N : ℝ)) ^ N)
  have hM₀_nonneg : 0 ≤ M₀ := by positivity
  have hdet_le_M₀ : ∀ (U V Z : Matrix (Fin N) (Fin N) ℂ),
      (U, V) ∈ OrthonormalPairSet N D → opNorm Z ≤ 1 →
      ‖(U + V * Z).det‖ ≤ M₀ := by
    intro U V Z hp hZ
    have hentry : ∀ i j : Fin N, ‖(U + V * Z) i j‖ ≤ 1 + (N : ℝ) := by
      intro i j
      -- Each entry of `U` and `V` has norm `≤ 1`, and each entry of `Z` has norm `≤ opNorm Z ≤ 1`!
      have hdiag : (∑ k : Fin N, ‖U i k‖ ^ 2) + (∑ k : Fin N, ‖V i k‖ ^ 2) = 1 := by
        have hi := congrArg Complex.re (congrFun (congrFun hp.1 i) i)
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply_eq, Complex.add_re, Complex.re_sum, Complex.one_re, star_def,
          Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at hi
        simpa [Complex.normSq_eq_norm_sq] using hi
      have hU_le : ‖U i j‖ ≤ 1 := by
        have h1 : ‖U i j‖ ^ 2 ≤ ∑ k : Fin N, ‖U i k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖U i k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 : 0 ≤ ∑ k : Fin N, ‖V i k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
        nlinarith [norm_nonneg (U i j)]
      have hV_le : ∀ k : Fin N, ‖V i k‖ ≤ 1 := by
        intro k
        have h1 : ‖V i k‖ ^ 2 ≤ ∑ r : Fin N, ‖V i r‖ ^ 2 :=
          Finset.single_le_sum (f := fun r => ‖V i r‖ ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ k)
        have h2 : 0 ≤ ∑ r : Fin N, ‖U i r‖ ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
        nlinarith [norm_nonneg (V i k)]
      have hZ_le : ∀ k : Fin N, ‖Z k j‖ ≤ 1 := by
        intro k
        let ej : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Pi.single j 1)
        have hej_norm : ‖ej‖ = 1 := by
          simp [ej, EuclideanSpace.norm_eq, Pi.single_apply]
        have happly := opNorm_apply_le Z ej
        rw [hej_norm, mul_one] at happly
        have hk : ‖Z k j‖ ≤ ‖Z.toEuclideanLin ej‖ := by
          have h1 : (Z.toEuclideanLin ej).ofLp k = Z k j := by
            have := congrFun (toEuclideanLin_ofLp Z ej) k
            simpa [ej, Matrix.mulVec, dotProduct, Pi.single_apply] using this
          rw [← h1]
          exact PiLp.norm_apply_le (Z.toEuclideanLin ej) k
        linarith
      calc ‖(U + V * Z) i j‖
          ≤ ‖U i j‖ + ‖(V * Z) i j‖ := norm_add_le _ _
        _ ≤ 1 + ∑ k : Fin N, ‖V i k‖ * ‖Z k j‖ := by
            refine add_le_add hU_le ?_
            rw [Matrix.mul_apply]
            exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => by rw [norm_mul])
        _ ≤ 1 + ∑ _k : Fin N, (1 : ℝ) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
            nlinarith [hV_le k, hZ_le k, norm_nonneg (V i k), norm_nonneg (Z k j)]
        _ = 1 + (N : ℝ) := by simp
    rw [Matrix.det_apply]
    calc ‖∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin N, (U + V * Z) (σ i) i‖
        ≤ ∑ σ : Equiv.Perm (Fin N), ‖(Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin N, (U + V * Z) (σ i) i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin N), (1 + (N : ℝ)) ^ N := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : ‖(Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin N, (U + V * Z) (σ i) i‖ =
              ‖∏ i : Fin N, (U + V * Z) (σ i) i‖ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, norm_prod]
          have hprod_le : ∀ (s : Finset (Fin N)),
              ∏ i ∈ s, ‖(U + V * Z) (σ i) i‖ ≤ (1 + (N : ℝ)) ^ s.card := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
              exact mul_le_mul (hentry (σ a) a) ih
                (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
          simpa using hprod_le Finset.univ
      _ = M₀ := by simp [M₀, Fintype.card_perm]
  -- Set `c₀ = M₀ / m₀`.
  refine ⟨M₀ / m₀, div_nonneg hM₀_nonneg hm₀_pos.le, ?_⟩
  -- Step 3: Prove the bound for invertible `A` via Weinstein–Aronszajn + row orthonormalization!
  have hinv : ∀ (l : ℕ) (_hl : l ≤ D)
      (A : Matrix (Fin l) (Fin l) ℂ) (_hA : A.det ≠ 0)
      (L : Matrix (Fin l) (Fin N) ℂ) (W : Matrix (Fin N) (Fin l) ℂ)
      (Z : Matrix (Fin N) (Fin N) ℂ),
      opNorm Z ≤ 1 →
      ‖(A + L * Z * W).det‖ ≤ (M₀ / m₀) * maxBinaryDeriv (D := D) G ch (detPoly A L W) := by
    intro l hl A hA L W Z hZ
    have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
    set M₂ : Matrix (Fin N) (Fin N) ℂ := W * A⁻¹ * L
    obtain ⟨S, hS_det, hS_orth⟩ := exists_row_orthonormalize M₂
    set U : Matrix (Fin N) (Fin N) ℂ := S
    set V : Matrix (Fin N) (Fin N) ℂ := S * M₂
    have hV_rank : V.rank ≤ D := by
      have h1 : V.rank ≤ M₂.rank := Matrix.rank_mul_le_right S M₂
      have h2 : M₂.rank ≤ L.rank := Matrix.rank_mul_le_right (W * A⁻¹) L
      have h3 : L.rank ≤ l := by simpa using Matrix.rank_le_card_height L
      omega
    have hp_mem : (U, V) ∈ OrthonormalPairSet N D := ⟨hS_orth, hV_rank⟩
    -- Polynomial identity: `detPoly A L W = (A.det / S.det) • det (U + V * ZVar N)`!
    have hpoly_eq : detPoly A L W =
        (A.det / S.det) • (U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N).det := by
      -- Prove equality of polynomials by checking it after evaluating at every `Z`?
      -- Even simpler: prove it algebraically directly in `MvPolynomial (Fin N × Fin N) ℂ`!
      -- `det (A + L Z W) = det A * det (1 + A⁻¹ L Z W) = det A * det (1 + W A⁻¹ L Z)`!
      have hstep1 : detPoly A L W =
          MvPolynomial.C A.det * (1 + (W * A⁻¹ * L).map MvPolynomial.C * ZVar N).det := by
        unfold detPoly
        have hfac : A.map MvPolynomial.C + L.map MvPolynomial.C * ZVar N * W.map MvPolynomial.C =
            A.map MvPolynomial.C *
              (1 + (A⁻¹ * L).map MvPolynomial.C * ZVar N * W.map MvPolynomial.C) := by
          rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            ← Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mul]
        rw [hfac, Matrix.det_mul, det_map_eq,
          det_one_add_mul_comm ((A⁻¹ * L).map MvPolynomial.C * ZVar N) (W.map MvPolynomial.C)]
        congr 2
        rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc]
      have hstep2 : (U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N).det =
          MvPolynomial.C S.det * (1 + M₂.map MvPolynomial.C * ZVar N).det := by
        have hfac : U.map MvPolynomial.C + V.map MvPolynomial.C * ZVar N =
            S.map MvPolynomial.C * (1 + M₂.map MvPolynomial.C * ZVar N) := by
          rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.map_mul]
        rw [hfac, Matrix.det_mul, det_map_eq]
      rw [hstep1, hstep2, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
        div_mul_cancel₀ _ hS_det]
    have heval_eq : (A + L * Z * W).det = (A.det / S.det) * (U + V * Z).det := by
      have := congrArg (evalMat Z) hpoly_eq
      rw [evalMat_detPoly, evalMat_smul] at this
      rw [this]
      congr 1
      unfold evalMat
      rw [← det_map_eq]
      congr 1; ext i j; simp [Matrix.mul_apply, ZVar]
    rw [heval_eq, norm_mul, hpoly_eq, maxBinaryDeriv_smul]
    have hUV_bound : ‖(U + V * Z).det‖ ≤ (M₀ / m₀) * Φ (U, V) := by
      have hm_le : m₀ ≤ Φ (U, V) := hp_min hp_mem
      have hM : ‖(U + V * Z).det‖ ≤ M₀ := hdet_le_M₀ U V Z hp_mem hZ
      calc ‖(U + V * Z).det‖ ≤ M₀ := hM
        _ = (M₀ / m₀) * m₀ := by field_simp [hm₀_pos.ne']
        _ ≤ (M₀ / m₀) * Φ (U, V) := mul_le_mul_of_nonneg_left hm_le (div_nonneg hM₀_nonneg hm₀_pos.le)
    calc ‖A.det / S.det‖ * ‖(U + V * Z).det‖
        ≤ ‖A.det / S.det‖ * ((M₀ / m₀) * Φ (U, V)) :=
          mul_le_mul_of_nonneg_left hUV_bound (norm_nonneg _)
      _ = (M₀ / m₀) * (‖A.det / S.det‖ * Φ (U, V)) := by ring
  -- Step 4: Approximate general `A` by invertible `A + ε • 1` as `ε → 0⁺`!
  intro l hl A L W Z hZ
  -- The polynomial `t ↦ (A + t • 1).det` has degree `l` (monic), hence only finitely many roots!
  -- So there is a sequence `ε_n → 0` with `(A + ε_n • 1).det ≠ 0`!
  have hseq : ∃ ε : ℕ → ℂ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n, (A + ε n • 1).det ≠ 0 := by
    let P_char : Polynomial ℂ := (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • 1).det
    have hP_ne : P_char ≠ 0 := by
      -- Leading term is `X^l` (or evaluate `P_char.coeff l = 1`)!
      -- Even simpler: `P_char = (A.charpoly)`? Wait: `charpoly` is `det(X • 1 - A)`, and
      -- `P_char = (-1)^l * (-A).charpoly`, which is monic up to sign!
      have hmonic : ((-A).charpoly).Monic := Matrix.charpoly_monic (-A)
      have hEq : P_char = (-A).charpoly := by
        unfold P_char Matrix.charpoly Matrix.charmatrix
        congr 1
        ext i j
        by_cases hij : i = j
        · subst hij; simp [add_comm]
        · simp [hij]
      rw [hEq]
      exact hmonic.ne_zero
    have hfin : (P_char.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    -- For each `n`, there are only finitely many roots, so pick `k_n` such that `1/(n + 1 + k_n)` is not a root!
    have hex : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 / (n + 1 : ℝ) ∧ P_char.eval (r : ℂ) ≠ 0 := by
      intro n
      have hinf : (Set.Ioo (0 : ℝ) (1 / (n + 1 : ℝ))).Infinite :=
        Set.Ioo_infinite (by positivity)
      have hnot_sub : ¬ (Complex.ofReal '' Set.Ioo (0 : ℝ) (1 / (n + 1 : ℝ)) ⊆
          (P_char.roots.toFinset : Set ℂ)) := by
        intro hsub
        exact (hinf.image Complex.ofReal_injective.injOn) (hfin.subset hsub)
      obtain ⟨z, ⟨r, hr, rfl⟩, hnotroot⟩ := Set.not_subset.mp hnot_sub
      refine ⟨r, hr.1, hr.2, ?_⟩
      intro hev
      apply hnotroot
      simp [Polynomial.mem_roots hP_ne, hev]
    choose r hr_pos hr_lt hr_ne using hex
    refine ⟨fun n => (r n : ℂ), ?_, fun n => ?_⟩
    · have h0 : Filter.Tendsto (fun n : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
      have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hr_tend : Filter.Tendsto r Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le h0 h1 (fun n => (hr_pos n).le) (fun n => (hr_lt n).le)
      exact (Complex.continuous_ofReal.tendsto 0).comp hr_tend
    · have hev : (A + (r n : ℂ) • 1).det = P_char.eval (r n : ℂ) := by
        change (A + (r n : ℂ) • 1).det = Polynomial.evalRingHom (r n : ℂ) P_char
        unfold P_char
        rw [← det_map_eq (Polynomial.evalRingHom (r n : ℂ))]
        congr 1; ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hev]
      exact hr_ne n
  obtain ⟨ε, hε_tend, hε_det⟩ := hseq
  have hbound_n : ∀ n, ‖(A + ε n • 1 + L * Z * W).det‖ ≤
      (M₀ / m₀) * maxBinaryDeriv (D := D) G ch (detPoly (A + ε n • 1) L W) :=
    fun n => hinv l hl (A + ε n • 1) (hε_det n) L W Z hZ
  have hA_tend : Filter.Tendsto (fun n => A + ε n • (1 : Matrix (Fin l) (Fin l) ℂ))
      Filter.atTop (nhds A) := by
    have h1 : Continuous (fun c : ℂ => A + c • (1 : Matrix (Fin l) (Fin l) ℂ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa [Function.comp_def] using (h1.tendsto 0).comp hε_tend
  have hlhs_tend : Filter.Tendsto (fun n => ‖(A + ε n • 1 + L * Z * W).det‖)
      Filter.atTop (nhds ‖(A + L * Z * W).det‖) := by
    have hcont : Continuous (fun X : Matrix (Fin l) (Fin l) ℂ => ‖(X + L * Z * W).det‖) :=
      ((continuous_id.add continuous_const).matrix_det).norm
    exact (hcont.tendsto A).comp hA_tend
  have hrhs_tend : Filter.Tendsto (fun n =>
      (M₀ / m₀) * maxBinaryDeriv (D := D) G ch (detPoly (A + ε n • 1) L W))
      Filter.atTop (nhds ((M₀ / m₀) * maxBinaryDeriv (D := D) G ch (detPoly A L W))) := by
    have hcont : Continuous (fun X : Matrix (Fin l) (Fin l) ℂ =>
        (M₀ / m₀) * maxBinaryDeriv (D := D) G ch (detPoly X L W)) := by
      refine continuous_const.mul ?_
      have hne_bm : ((binarySettingFinset G ch) ×ˢ (multiIndexFinset N (cutPrelog G D))).Nonempty :=
        Finset.Nonempty.product
          ⟨ch.val0, mem_binarySettingFinset.mpr (fun j => Or.inl rfl)⟩
          ⟨0, mem_multiIndexFinset.mpr (by simp [multiOrder])⟩
      change Continuous (fun X => ((binarySettingFinset G ch) ×ˢ (multiIndexFinset N (cutPrelog G D))).sup'
        hne_bm (fun p => ‖evalMat (resolvent (physicalB p.1)) (pderivMulti p.2 (detPoly X L W))‖))
      exact Continuous.finset_sup'_apply hne_bm fun q _ =>
        (continuous_evalMat_pderivMulti_A L W (resolvent (physicalB q.1)) q.2).norm
    exact (hcont.tendsto A).comp hA_tend
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Filter.Eventually.of_forall hbound_n)

end InfoTheory.PaperProofs.RisConnectivity
