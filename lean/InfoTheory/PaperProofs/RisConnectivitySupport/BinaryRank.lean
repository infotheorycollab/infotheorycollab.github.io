import InfoTheory.PaperProofs.RisConnectivitySupport.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Lemma 1: Binary Switch Rank Bound

Proves the multilinear binary rank lower bound (`eq:rank`) and Lemma 1 (`lem:rank`):
for `U, V ∈ ℂ^{N × N}` with `rank [U V] = N` and `rank V ≤ D`, there exists a binary
setting `t` such that `rank (U + V R(B(t))) ≥ N - δ(G, D)`.
-/

namespace InfoTheory.PaperProofs.RisConnectivity

open Matrix Complex SimpleGraph MvPolynomial
open scoped BigOperators

lemma det_map_eq {R S n : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]
    (f : R →+* S) (M : Matrix n n R) : (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

/-- Horizontal concatenation `[A B]` of two matrices with the same row index. -/
def hcatMat {R α β₁ β₂ : Type*} (A : Matrix α β₁ R) (B : Matrix α β₂ R) :
    Matrix α (β₁ ⊕ β₂) R :=
  fun i j => Sum.elim (A i) (B i) j

/-- Vertical concatenation `[A; B]` of two matrices with the same column index. -/
def vcatMat {R α₁ α₂ β : Type*} (A : Matrix α₁ β R) (B : Matrix α₂ β R) :
    Matrix (α₁ ⊕ α₂) β R :=
  fun i j => Sum.elim (fun i₁ => A i₁ j) (fun i₂ => B i₂ j) i

@[simp] lemma hcatMat_apply_inl {R α β₁ β₂ : Type*} (A : Matrix α β₁ R) (B : Matrix α β₂ R)
    (i : α) (j : β₁) : hcatMat A B i (Sum.inl j) = A i j := rfl

@[simp] lemma hcatMat_apply_inr {R α β₁ β₂ : Type*} (A : Matrix α β₁ R) (B : Matrix α β₂ R)
    (i : α) (j : β₂) : hcatMat A B i (Sum.inr j) = B i j := rfl

@[simp] lemma vcatMat_apply_inl {R α₁ α₂ β : Type*} (A : Matrix α₁ β R) (B : Matrix α₂ β R)
    (i : α₁) (j : β) : vcatMat A B (Sum.inl i) j = A i j := rfl

@[simp] lemma vcatMat_apply_inr {R α₁ α₂ β : Type*} (A : Matrix α₁ β R) (B : Matrix α₂ β R)
    (i : α₂) (j : β) : vcatMat A B (Sum.inr i) j = B i j := rfl

/-- Single-column matrix from a vector. -/
def col1 {R α : Type*} (u : α → R) : Matrix α (Fin 1) R := fun i _ => u i

/-- Single-row matrix from a vector. -/
def row1 {R β : Type*} (v : β → R) : Matrix (Fin 1) β R := fun _ j => v j

@[simp] lemma col1_apply {R α : Type*} (u : α → R) (i : α) (j : Fin 1) : col1 u i j = u i := rfl
@[simp] lemma row1_apply {R β : Type*} (v : β → R) (i : Fin 1) (j : β) : row1 v i j = v j := rfl

lemma transpose_row1 {R β : Type*} (v : β → R) : (row1 v)ᵀ = col1 v := by ext j i; rfl

lemma transpose_vcatMat {R α₁ α₂ β : Type*} (A : Matrix α₁ β R) (B : Matrix α₂ β R) :
    (vcatMat A B)ᵀ = hcatMat Aᵀ Bᵀ := by
  ext j i; cases i <;> rfl

/-! ### Part 1: Multilinear polynomial non-vanishing on a product of two-point sets -/

/-- A nonzero multivariate polynomial of degree at most 1 in each variable cannot vanish on
every point of a product of two-point sets. -/
lemma exists_binary_eval_ne_zero {K : Type*} [Field K] :
    ∀ {k : ℕ} (P : MvPolynomial (Fin k) K),
      P ≠ 0 →
      (∀ j : Fin k, P.degreeOf j ≤ 1) →
      ∀ (a b : Fin k → K), (∀ j, a j ≠ b j) →
      ∃ t : Fin k → K, (∀ j, t j = a j ∨ t j = b j) ∧ MvPolynomial.eval t P ≠ 0
  | 0, P, hP, _, a, b, _ => by
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
    intro heval
    apply hP
    have hconst : P = MvPolynomial.C (P.coeff 0) := by
      have h1 := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm_apply_apply P
      simpa using h1.symm
    have hcoeff : P.coeff 0 = 0 := by
      have := congrArg (MvPolynomial.eval Fin.elim0) hconst
      rw [heval, MvPolynomial.eval_C] at this
      exact this.symm
    rw [hconst, hcoeff, map_zero]
  | k + 1, P, hP, hdeg, a, b, hab => by
    let e := MvPolynomial.finSuccEquiv K k
    set Q : Polynomial (MvPolynomial (Fin k) K) := e P
    have hQ_ne : Q ≠ 0 := fun h => hP (e.injective (by simpa [Q] using h))
    have hQ_deg : Q.natDegree ≤ 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      ext m
      rw [show Q.coeff n = (MvPolynomial.finSuccEquiv K k P).coeff n from rfl,
        MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_zero]
      by_contra hne
      have hmem : Finsupp.cons n m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : (Finsupp.cons n m) 0 ≤ P.degreeOf 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin (k + 1) →₀ ℕ => s 0) hmem
      simp only [Finsupp.cons_zero] at hle
      have h0 := hdeg 0
      omega
    set P₀ : MvPolynomial (Fin k) K := Q.coeff 0
    set P₁ : MvPolynomial (Fin k) K := Q.coeff 1
    have hQ_eq : Q = Polynomial.C P₀ + Polynomial.C P₁ * Polynomial.X := by
      ext n
      match n with
      | 0 => simp [P₀]
      | 1 => simp [P₁]
      | n + 2 =>
        have hgt : Q.natDegree < n + 2 := lt_of_le_of_lt hQ_deg (by omega)
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    have hdeg_coeff : ∀ (n : ℕ) (j : Fin k), (Q.coeff n).degreeOf j ≤ 1 := by
      intro n j
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
      intro m hm
      have hne : (Q.coeff n).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [show Q.coeff n = (MvPolynomial.finSuccEquiv K k P).coeff n from rfl,
        MvPolynomial.finSuccEquiv_coeff_coeff] at hne
      have hmem : Finsupp.cons n m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : (Finsupp.cons n m) j.succ ≤ P.degreeOf j.succ := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin (k + 1) →₀ ℕ => s j.succ) hmem
      simpa [Finsupp.cons_succ] using le_trans hle (hdeg j.succ)
    have heval_cons : ∀ (x : K) (t' : Fin k → K),
        MvPolynomial.eval (Fin.cons x t') P =
          MvPolynomial.eval t' P₀ + x * MvPolynomial.eval t' P₁ := by
      intro x t'
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' t' x P
      rw [show MvPolynomial.finSuccEquiv K k P = Q from rfl, hQ_eq] at h1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] at h1
      rw [h1]
      ring
    by_cases hP₁ : P₁ ≠ 0
    · obtain ⟨t', ht', hne⟩ :=
        exists_binary_eval_ne_zero P₁ hP₁ (hdeg_coeff 1) (a ∘ Fin.succ) (b ∘ Fin.succ)
          (fun j => hab j.succ)
      by_cases ha : MvPolynomial.eval (Fin.cons (a 0) t') P ≠ 0
      · refine ⟨Fin.cons (a 0) t', ?_, ha⟩
        intro j
        refine Fin.cases (Or.inl rfl) (fun j' => ht' j') j
      · push Not at ha
        refine ⟨Fin.cons (b 0) t', ?_, ?_⟩
        · intro j
          refine Fin.cases (Or.inr rfl) (fun j' => ht' j') j
        · intro hb
          rw [heval_cons] at ha hb
          have hsub : (a 0 - b 0) * MvPolynomial.eval t' P₁ = 0 := by linear_combination ha - hb
          rcases mul_eq_zero.mp hsub with h1 | h2
          · exact hab 0 (sub_eq_zero.mp h1)
          · exact hne h2
    · push Not at hP₁
      have hP₀ : P₀ ≠ 0 := by
        intro h0
        apply hQ_ne
        rw [hQ_eq, h0, hP₁, map_zero, zero_mul, add_zero]
      obtain ⟨t', ht', hne⟩ :=
        exists_binary_eval_ne_zero P₀ hP₀ (hdeg_coeff 0) (a ∘ Fin.succ) (b ∘ Fin.succ)
          (fun j => hab j.succ)
      refine ⟨Fin.cons (a 0) t', ?_, ?_⟩
      · intro j
        refine Fin.cases (Or.inl rfl) (fun j' => ht' j') j
      · rw [heval_cons, hP₁, map_zero, mul_zero, add_zero]
        exact hne

/-! ### Part 2: Degree ≤ 1 in each variable for minors of `L + ∑ X_j u_j v_jᵀ` -/

/-- If every column of `M` over `Polynomial R` is either constant (`natDegree = 0`) or of the
form `X * C (c_j * u i)` (proportional to `u`), then `M.det.natDegree ≤ 1`. -/
lemma natDegree_det_le_one_of_const_or_X_u {R : Type*} [CommRing R] {r : ℕ}
    (u : Fin r → R) (M : Matrix (Fin r) (Fin r) (Polynomial R))
    (hM : ∀ j : Fin r, (∀ i, (M i j).natDegree = 0) ∨
      ∃ c : R, ∀ i, M i j = Polynomial.X * Polynomial.C (c * u i)) :
    M.det.natDegree ≤ 1 := by
  classical
  let bad := Finset.univ.filter (fun j : Fin r => ¬ ∀ i, (M i j).natDegree = 0)
  by_cases hcard : 2 ≤ bad.card
  · obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hcard)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    rcases hM j₁ with h1 | ⟨c₁, hc₁⟩
    · exact absurd h1 hj₁
    rcases hM j₂ with h2 | ⟨c₂, hc₂⟩
    · exact absurd h2 hj₂
    have hdet0 : M.det = 0 := by
      let M₁ := M.updateCol j₁ (Polynomial.C ∘ u)
      let M₂ := M₁.updateCol j₂ (Polynomial.C ∘ u)
      have hcol1 : M = M₁.updateCol j₁ ((Polynomial.X * Polynomial.C c₁) • (Polynomial.C ∘ u)) := by
        apply Matrix.ext; intro i j
        by_cases hj : j = j₁
        · subst hj
          simp only [Matrix.updateCol_self, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
            hc₁ i, map_mul]
          ring
        · simp [M₁, hj]
      have hcol2 : M₁ = M₂.updateCol j₂ ((Polynomial.X * Polynomial.C c₂) • (Polynomial.C ∘ u)) := by
        apply Matrix.ext; intro i j
        by_cases hj : j = j₂
        · subst hj
          simp only [M₁, Matrix.updateCol_self, Matrix.updateCol_ne (Ne.symm hne),
            Pi.smul_apply, Function.comp_apply, smul_eq_mul, hc₂ i, map_mul]
          ring
        · simp [M₂, hj]
      have hM₁_self : M₁.updateCol j₁ (Polynomial.C ∘ u) = M₁ := by
        apply Matrix.ext; intro i j
        by_cases hj : j = j₁
        · subst hj; simp [M₁]
        · simp [hj]
      have hM₂_self : M₂.updateCol j₂ (Polynomial.C ∘ u) = M₂ := by
        apply Matrix.ext; intro i j
        by_cases hj : j = j₂
        · subst hj; simp [M₂]
        · simp [hj]
      have hM₂_det : M₂.det = 0 := by
        refine Matrix.det_zero_of_column_eq hne (fun i => ?_)
        simp [M₂, M₁, hne]
      rw [hcol1, Matrix.det_updateCol_smul, hM₁_self, hcol2, Matrix.det_updateCol_smul,
        hM₂_self, hM₂_det, mul_zero, mul_zero]
    rw [hdet0]
    simp
  · have hle1 : bad.card ≤ 1 := by omega
    rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    have hsign : ((Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin r, M (σ i) i).natDegree ≤
        (∏ i : Fin r, M (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    refine le_trans hsign ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hsum : ∑ i : Fin r, (M (σ i) i).natDegree ≤ ∑ _i ∈ bad, 1 := by
      calc ∑ i : Fin r, (M (σ i) i).natDegree
          = ∑ i ∈ bad, (M (σ i) i).natDegree := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjb => ?_
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjb
            exact hjb (σ j)
        _ ≤ ∑ _i ∈ bad, 1 := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rcases hM j with h0 | ⟨c, hc⟩
            · exact absurd h0 hj
            · rw [hc]
              have hX := Polynomial.natDegree_X_le (R := R)
              have hC : (Polynomial.C (c * u (σ j))).natDegree = 0 := Polynomial.natDegree_C _
              exact le_trans Polynomial.natDegree_mul_le (by omega)
    simpa using le_trans hsum (by simpa using hle1)

/-- Clean proof that `det (A + X • u vᵀ)` has degree at most 1 in `X`. -/
lemma natDegree_det_add_X_rankOne {R : Type*} [CommRing R] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (u v : Fin r → R) :
    (A.map Polynomial.C + (Polynomial.X : Polynomial R) •
      Matrix.vecMulVec (Polynomial.C ∘ u) (Polynomial.C ∘ v)).det.natDegree ≤ 1 := by
  classical
  suffices h : ∀ (s : Finset (Fin r)) (M : Matrix (Fin r) (Fin r) (Polynomial R)),
      (∀ j ∉ s, (∀ i, (M i j).natDegree = 0) ∨
        ∃ c : R, ∀ i, M i j = Polynomial.X * Polynomial.C (c * u i)) →
      (∀ j ∈ s, ∀ i, M i j = Polynomial.C (A i j) + Polynomial.X * Polynomial.C (v j * u i)) →
      M.det.natDegree ≤ 1 by
    refine h Finset.univ _ (fun j hj => absurd (Finset.mem_univ j) hj) (fun j _ i => ?_)
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul, map_mul]
    ring
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro M hcol _
    exact natDegree_det_le_one_of_const_or_X_u u M (fun j => hcol j (Finset.notMem_empty j))
  | @insert j s hj ih =>
    intro M hcol hs
    let cA : Fin r → Polynomial R := fun i => Polynomial.C (A i j)
    let cX : Fin r → Polynomial R := fun i => Polynomial.X * Polynomial.C (v j * u i)
    have hM_eq : M = M.updateCol j (cA + cX) := by
      apply Matrix.ext; intro i k
      by_cases hk : k = j
      · rw [hk]
        simp [cA, cX, hs j (Finset.mem_insert_self j s) i]
      · simp [hk]
    rw [hM_eq, Matrix.det_updateCol_add]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine ih (M.updateCol j cA) (fun k hk => ?_) (fun k hk i => ?_)
      · by_cases hkj : k = j
        · rw [hkj]; left; intro i; simp [cA]
        · have hk' : k ∉ insert j s := by simp [hk, hkj]
          simpa [hkj] using hcol k hk'
      · have hkj : k ≠ j := fun h => hj (h ▸ hk)
        simpa [hkj] using hs k (Finset.mem_insert_of_mem hk) i
    · refine ih (M.updateCol j cX) (fun k hk => ?_) (fun k hk i => ?_)
      · by_cases hkj : k = j
        · rw [hkj]; right; exact ⟨v j, fun i => by simp [cX]⟩
        · have hk' : k ∉ insert j s := by simp [hk, hkj]
          simpa [hkj] using hcol k hk'
      · have hkj : k ≠ j := fun h => hj (h ▸ hk)
        simpa [hkj] using hs k (Finset.mem_insert_of_mem hk) i

/-- Every minor of `L + ∑_j X_j u_j v_jᵀ` over `MvPolynomial (Fin k) K` has degree ≤ 1 in
every variable `X_idx`. -/
lemma degreeOf_det_submatrix_affine {K : Type*} [CommRing K] {p q k r : ℕ}
    (L : Matrix (Fin p) (Fin q) K)
    (u : Fin k → Fin p → K) (v : Fin k → Fin q → K)
    (e₁ : Fin r → Fin p) (e₂ : Fin r → Fin q) (idx : Fin k) :
    ((L.map MvPolynomial.C + ∑ j : Fin k,
      (MvPolynomial.X j : MvPolynomial (Fin k) K) •
        Matrix.vecMulVec (MvPolynomial.C ∘ u j) (MvPolynomial.C ∘ v j)).submatrix
      e₁ e₂).det.degreeOf idx ≤ 1 := by
  classical
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt))
  let sw : Fin (k' + 1) ≃ Fin (k' + 1) := Equiv.swap idx 0
  let φ : MvPolynomial (Fin (k' + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin k') K) :=
    (MvPolynomial.renameEquiv K sw).trans (MvPolynomial.finSuccEquiv K k')
  have hdeg_le : ∀ P : MvPolynomial (Fin (k' + 1)) K, P.degreeOf idx ≤ (φ P).natDegree := by
    intro P
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
    intro m hm
    have hcoeff_ne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    let m' : Fin (k' + 1) →₀ ℕ := m.mapDomain sw
    have hm'_0 : m' 0 = m idx := by
      have h1 : m' = Finsupp.equivMapDomain sw m := (Finsupp.equivMapDomain_eq_mapDomain sw m).symm
      rw [h1, Finsupp.equivMapDomain_apply]
      simp [sw]
    let m_tail : Fin k' →₀ ℕ := m'.comapDomain Fin.succ (Fin.succ_injective k').injOn
    have hm'_eq : Finsupp.cons (m' 0) m_tail = m' := by
      ext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · simp only [Finsupp.cons_succ]
        exact Finsupp.comapDomain_apply Fin.succ m' (Fin.succ_injective k').injOn j'
    have hφ_coeff : ((φ P).coeff (m idx)).coeff m_tail = P.coeff m := by
      change ((MvPolynomial.finSuccEquiv K k' (MvPolynomial.rename sw P)).coeff (m idx)).coeff m_tail = P.coeff m
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, ← hm'_0, hm'_eq]
      exact MvPolynomial.coeff_rename_mapDomain sw sw.injective P m
    have hne : (φ P).coeff (m idx) ≠ 0 := by
      intro h0
      apply hcoeff_ne
      rw [← hφ_coeff, h0]
      simp
    exact Polynomial.le_natDegree_of_ne_zero hne
  refine le_trans (hdeg_le _) ?_
  set M_mv : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (k' + 1)) K) :=
    (L.map MvPolynomial.C + ∑ j : Fin (k' + 1),
      (MvPolynomial.X j : MvPolynomial (Fin (k' + 1)) K) •
        Matrix.vecMulVec (MvPolynomial.C ∘ u j) (MvPolynomial.C ∘ v j)).submatrix e₁ e₂
  rw [show φ M_mv.det = (M_mv.map φ.toRingHom).det from (det_map_eq φ.toRingHom M_mv).symm]
  set R := MvPolynomial (Fin k') K
  let A : Matrix (Fin r) (Fin r) R :=
    fun i₁ i₂ => MvPolynomial.C (L (e₁ i₁) (e₂ i₂)) +
      ∑ j : Fin k',
        MvPolynomial.X j * MvPolynomial.C (u (sw.symm j.succ) (e₁ i₁) * v (sw.symm j.succ) (e₂ i₂))
  let u₀ : Fin r → R := fun i₁ => MvPolynomial.C (u idx (e₁ i₁))
  let v₀ : Fin r → R := fun i₂ => MvPolynomial.C (v idx (e₂ i₂))
  have hmat : M_mv.map φ.toRingHom =
      A.map Polynomial.C + (Polynomial.X : Polynomial R) •
        Matrix.vecMulVec (Polynomial.C ∘ u₀) (Polynomial.C ∘ v₀) := by
    have hC : ∀ c : K, φ.toRingHom (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := fun c => by
      change MvPolynomial.finSuccEquiv K k' (MvPolynomial.rename sw (MvPolynomial.C c)) = _
      rw [MvPolynomial.rename_C]
      exact (MvPolynomial.finSuccEquiv K k').commutes c
    have hX_idx : φ.toRingHom (MvPolynomial.X idx) = Polynomial.X := by
      change MvPolynomial.finSuccEquiv K k' (MvPolynomial.rename sw (MvPolynomial.X idx)) = _
      rw [MvPolynomial.rename_X, show sw idx = 0 from Equiv.swap_apply_left idx 0,
        MvPolynomial.finSuccEquiv_X_zero]
    have hX_succ : ∀ j : Fin k',
        φ.toRingHom (MvPolynomial.X (sw.symm j.succ)) = Polynomial.C (MvPolynomial.X j) := fun j => by
      change MvPolynomial.finSuccEquiv K k' (MvPolynomial.rename sw (MvPolynomial.X (sw.symm j.succ))) = _
      rw [MvPolynomial.rename_X, Equiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_succ]
    have hsw0 : sw.symm 0 = idx := by simp [sw]
    apply Matrix.ext; intro i₁ i₂
    simp only [M_mv, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul,
      map_add, map_sum, map_mul]
    rw [← Equiv.sum_comp sw.symm (fun j =>
      φ.toRingHom (MvPolynomial.X j) * (φ.toRingHom (MvPolynomial.C (u j (e₁ i₁))) *
        φ.toRingHom (MvPolynomial.C (v j (e₂ i₂)))))]
    rw [Fin.sum_univ_succ]
    simp only [hsw0, hC, hX_idx, hX_succ, A, u₀, v₀, map_add, map_sum, map_mul]
    abel
  rw [hmat]
  exact natDegree_det_add_X_rankOne A u₀ v₀

/-! ### Part 3: Submatrix characterization of matrix rank over a field -/

/-- Subadditivity of matrix rank over a field. -/
lemma rank_add_le_of_field {K α β : Type*} [Field K] [Fintype β] [Fintype α]
    (A B : Matrix α β K) : (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have h : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      ext i; simp [Matrix.add_mulVec]
    rw [h]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono : Module.finrank K (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hle
  have hAB : Module.finrank K (LinearMap.range (A + B).mulVecLin) = (A + B).rank := rfl
  have hA : Module.finrank K (LinearMap.range A.mulVecLin) = A.rank := rfl
  have hB : Module.finrank K (LinearMap.range B.mulVecLin) = B.rank := rfl
  omega

/-- A matrix `M : Matrix (Fin p) (Fin q) K` over a field has rank `≥ r` iff it has an `r × r`
submatrix with nonzero determinant. -/
lemma rank_ge_iff_exists_submatrix_det_ne_zero {K : Type*} [Field K] {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (e₁ : Fin r ↪ Fin p) (e₂ : Fin r ↪ Fin q), (M.submatrix e₁ e₂).det ≠ 0 := by
  classical
  constructor
  · intro hr
    let cols : Fin q → (Fin p → K) := fun j i => M i j
    have hcol : r ≤ Module.finrank K (Submodule.span K (Set.range cols)) := by
      have heq : Submodule.span K (Set.range cols) = LinearMap.range M.mulVecLin := by
        rw [Matrix.range_mulVecLin]; rfl
      rw [heq]; exact hr
    obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent K (Set.range cols)
    have hs_fin : s.Finite := (Set.finite_range cols).subset hs_sub
    letI : Fintype s := hs_fin.fintype
    have hcard_ge : r ≤ hs_fin.toFinset.card := by
      have hfin : Module.finrank K (Submodule.span K s) = hs_fin.toFinset.card := by
        rw [finrank_span_set_eq_card hs_ind, Set.toFinset_card, Set.Finite.card_toFinset]
      rw [hs_span] at hfin
      omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard_ge
    have ht_range : ∀ x ∈ t, ∃ j : Fin q, cols j = x := fun x hx =>
      hs_sub (hs_fin.mem_toFinset.mp (ht_sub hx))
    choose f hf using ht_range
    let e_t : Fin r ≃ t := (Fintype.equivFinOfCardEq (by simpa using ht_card)).symm
    let e₂_fun : Fin r → Fin q := fun k => f (e_t k).1 (e_t k).2
    have he₂_inj : Function.Injective e₂_fun := by
      intro k₁ k₂ h
      dsimp only [e₂_fun] at h
      have h1 : (e_t k₁).1 = (e_t k₂).1 := by
        rw [← hf _ (e_t k₁).2, ← hf _ (e_t k₂).2, h]
      exact e_t.injective (Subtype.ext h1)
    let e₂ : Fin r ↪ Fin q := ⟨e₂_fun, he₂_inj⟩
    have hM₂_rank : (M.submatrix id e₂).rank = r := by
      have hind : LinearIndependent K (fun k : Fin r => fun i : Fin p => (M.submatrix id e₂) i k) := by
        have hcomp : (fun k : Fin r => fun i : Fin p => (M.submatrix id e₂) i k) =
            (fun x : s => (x : Fin p → K)) ∘ (fun k : Fin r => ⟨(e_t k).1,
              hs_fin.mem_toFinset.mp (ht_sub (e_t k).2)⟩) := by
          ext k i
          have := congrFun (hf (e_t k).1 (e_t k).2) i
          simpa [e₂, e₂_fun, cols] using this
        rw [hcomp]
        exact LinearIndependent.comp hs_ind
          (fun k : Fin r => ⟨(e_t k).1, hs_fin.mem_toFinset.mp (ht_sub (e_t k).2)⟩)
          (fun k₁ k₂ h => e_t.injective (Subtype.ext (congrArg (Subtype.val : s → _) h)))
      have heq : LinearMap.range (M.submatrix id e₂).mulVecLin =
          Submodule.span K (Set.range (fun k : Fin r => fun i : Fin p => (M.submatrix id e₂) i k)) := by
        rw [Matrix.range_mulVecLin]; rfl
      change Module.finrank K (LinearMap.range (M.submatrix id e₂).mulVecLin) = r
      rw [heq, finrank_span_eq_card hind, Fintype.card_fin]
    -- Now pick `r` linearly independent rows of `M.submatrix id e₂`
    let rows : Fin p → (Fin r → K) := fun i => (M.submatrix id e₂) i
    have hrow : r ≤ Module.finrank K (Submodule.span K (Set.range rows)) := by
      have heq : Module.finrank K (Submodule.span K (Set.range rows)) = (M.submatrix id e₂).rank := by
        rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]; rfl
      rw [heq, hM₂_rank]
    obtain ⟨s', hs'_sub, hs'_span, hs'_ind⟩ := exists_linearIndependent K (Set.range rows)
    have hs'_fin : s'.Finite := (Set.finite_range rows).subset hs'_sub
    letI : Fintype s' := hs'_fin.fintype
    have hcard'_ge : r ≤ hs'_fin.toFinset.card := by
      have hfin : Module.finrank K (Submodule.span K s') = hs'_fin.toFinset.card := by
        rw [finrank_span_set_eq_card hs'_ind, Set.toFinset_card, Set.Finite.card_toFinset]
      rw [hs'_span] at hfin
      omega
    obtain ⟨t', ht'_sub, ht'_card⟩ := Finset.exists_subset_card_eq hcard'_ge
    have ht'_range : ∀ x ∈ t', ∃ i : Fin p, rows i = x := fun x hx =>
      hs'_sub (hs'_fin.mem_toFinset.mp (ht'_sub hx))
    choose g hg using ht'_range
    let e_t' : Fin r ≃ t' := (Fintype.equivFinOfCardEq (by simpa using ht'_card)).symm
    let e₁_fun : Fin r → Fin p := fun k => g (e_t' k).1 (e_t' k).2
    have he₁_inj : Function.Injective e₁_fun := by
      intro k₁ k₂ h
      dsimp only [e₁_fun] at h
      have h1 : (e_t' k₁).1 = (e_t' k₂).1 := by
        rw [← hg _ (e_t' k₁).2, ← hg _ (e_t' k₂).2, h]
      exact e_t'.injective (Subtype.ext h1)
    let e₁ : Fin r ↪ Fin p := ⟨e₁_fun, he₁_inj⟩
    refine ⟨e₁, e₂, ?_⟩
    have hind' : LinearIndependent K (fun k : Fin r => (M.submatrix e₁ e₂) k) := by
      have hcomp : (fun k : Fin r => (M.submatrix e₁ e₂) k) =
          (fun x : s' => (x : Fin r → K)) ∘ (fun k : Fin r => ⟨(e_t' k).1,
            hs'_fin.mem_toFinset.mp (ht'_sub (e_t' k).2)⟩) := by
        ext k j
        have := congrFun (hg (e_t' k).1 (e_t' k).2) j
        simpa [e₁, e₁_fun, rows] using this
      rw [hcomp]
      exact LinearIndependent.comp hs'_ind
        (fun k : Fin r => ⟨(e_t' k).1, hs'_fin.mem_toFinset.mp (ht'_sub (e_t' k).2)⟩)
        (fun k₁ k₂ h => e_t'.injective (Subtype.ext (congrArg (Subtype.val : s' → _) h)))
    have hrank' : (M.submatrix e₁ e₂).rank = r := by
      rw [← Matrix.rank_transpose]
      change Module.finrank K (LinearMap.range (M.submatrix e₁ e₂)ᵀ.mulVecLin) = r
      have heq : LinearMap.range (M.submatrix e₁ e₂)ᵀ.mulVecLin =
          Submodule.span K (Set.range (fun k : Fin r => (M.submatrix e₁ e₂) k)) := by
        rw [Matrix.range_mulVecLin]; rfl
      rw [heq, finrank_span_eq_card hind', Fintype.card_fin]
    intro hdet0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hfin_ker : 0 < Module.finrank K (LinearMap.ker (M.submatrix e₁ e₂).mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv_zero⟩, fun h => hv_ne (congrArg Subtype.val h)⟩
    have hnull := LinearMap.finrank_range_add_finrank_ker (M.submatrix e₁ e₂).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hnull
    have hrange : Module.finrank K (LinearMap.range (M.submatrix e₁ e₂).mulVecLin) = r := hrank'
    omega
  · rintro ⟨e₁, e₂, hdet⟩
    have h1 : (M.submatrix e₁ e₂).rank = r := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    rw [← h1]
    exact Matrix.rank_submatrix_le M e₁ e₂

/-! ### Part 4: One-variable rank identity over a field `K` -/

/-- Adding one column increases rank by at most 1. -/
lemma rank_hcat_single_le {K : Type*} [Field K] {p q : ℕ}
    (L : Matrix (Fin p) (Fin q) K) (u : Fin p → K) :
    (hcatMat L (col1 u)).rank ≤ L.rank + 1 := by
  have h1 : hcatMat L (col1 u) =
      hcatMat L (0 : Matrix (Fin p) (Fin 1) K) +
      hcatMat (0 : Matrix (Fin p) (Fin q) K) (col1 u) := by
    ext i j; cases j <;> simp
  rw [h1]
  refine le_trans (rank_add_le_of_field _ _) ?_
  have hL : (hcatMat L (0 : Matrix (Fin p) (Fin 1) K)).rank ≤ L.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    cases j with
    | inl j => exact Submodule.subset_span ⟨j, rfl⟩
    | inr j =>
      have : (hcatMat L (0 : Matrix (Fin p) (Fin 1) K)).col (Sum.inr j) = 0 := by ext i; simp
      rw [this]; exact Submodule.zero_mem _
  have hu : (hcatMat (0 : Matrix (Fin p) (Fin q) K) (col1 u)).rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hle : Submodule.span K (Set.range (hcatMat (0 : Matrix (Fin p) (Fin q) K)
        (col1 u)).col) ≤ Submodule.span K {u} := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      cases j with
      | inl j =>
        have : (hcatMat (0 : Matrix (Fin p) (Fin q) K) (col1 u)).col
            (Sum.inl j) = 0 := by ext i; simp
        rw [this]; exact Submodule.zero_mem _
      | inr j =>
        have : (hcatMat (0 : Matrix (Fin p) (Fin q) K) (col1 u)).col
            (Sum.inr j) = u := by ext i; simp
        rw [this]; exact Submodule.subset_span rfl
    exact le_trans (Submodule.finrank_mono hle) (by simpa using finrank_span_le_card ({u} : Set (Fin p → K)))
  omega

/-- Adding one row increases rank by at most 1. -/
lemma rank_vcat_single_le {K : Type*} [Field K] {p q : ℕ}
    (L : Matrix (Fin p) (Fin q) K) (v : Fin q → K) :
    (vcatMat L (row1 v)).rank ≤ L.rank + 1 := by
  rw [← Matrix.rank_transpose, transpose_vcatMat, transpose_row1]
  simpa [Matrix.rank_transpose] using rank_hcat_single_le Lᵀ v

/-- One-variable rank lower bound: over `RatFunc K`, `rank(L + X u vᵀ) ≥ min(rank [L u], rank [L; vᵀ])`. -/
lemma rank_one_var_ge {K : Type*} [Field K] {p q : ℕ}
    (L : Matrix (Fin p) (Fin q) K) (u : Fin p → K) (v : Fin q → K) :
    min (hcatMat L (col1 u)).rank
        (vcatMat L (row1 v)).rank ≤
      (L.map (algebraMap K (RatFunc K)) +
        (RatFunc.X : RatFunc K) •
          Matrix.vecMulVec (algebraMap K (RatFunc K) ∘ u)
            (algebraMap K (RatFunc K) ∘ v)).rank := by
  classical
  set r := L.rank
  set M_poly : Matrix (Fin p) (Fin q) (Polynomial K) :=
    L.map Polynomial.C + (Polynomial.X : Polynomial K) •
      Matrix.vecMulVec (Polynomial.C ∘ u) (Polynomial.C ∘ v)
  set M_rat : Matrix (Fin p) (Fin q) (RatFunc K) :=
    L.map (algebraMap K (RatFunc K)) +
      (RatFunc.X : RatFunc K) •
        Matrix.vecMulVec (algebraMap K (RatFunc K) ∘ u) (algebraMap K (RatFunc K) ∘ v)
  have hM_rat : M_rat = M_poly.map (algebraMap (Polynomial K) (RatFunc K)) := by
    ext i j
    simp only [M_rat, M_poly, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul, map_add, map_mul,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rfl
  have hpoly_to_rat : ∀ (s : ℕ) (e₁ : Fin s ↪ Fin p) (e₂ : Fin s ↪ Fin q),
      (M_poly.submatrix e₁ e₂).det ≠ 0 → s ≤ M_rat.rank := by
    intro s e₁ e₂ hne
    rw [rank_ge_iff_exists_submatrix_det_ne_zero]
    refine ⟨e₁, e₂, ?_⟩
    rw [hM_rat, Matrix.submatrix_map, det_map_eq]
    exact fun h => hne (IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using h))
  obtain ⟨e₁, e₂, hL₀_det⟩ := (rank_ge_iff_exists_submatrix_det_ne_zero L r).mp le_rfl
  have hr_le : r ≤ M_rat.rank := by
    refine hpoly_to_rat r e₁ e₂ ?_
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    rw [Polynomial.eval_zero] at hev
    have hmap : Polynomial.eval 0 (M_poly.submatrix e₁ e₂).det =
        ((M_poly.submatrix e₁ e₂).map (Polynomial.evalRingHom 0)).det :=
      RingHom.map_det (Polynomial.evalRingHom 0) (M_poly.submatrix e₁ e₂)
    rw [hmap] at hev
    have hsub : (M_poly.submatrix e₁ e₂).map (Polynomial.evalRingHom 0) = L.submatrix e₁ e₂ := by
      ext i j; simp [M_poly]
    rw [hsub] at hev
    exact hL₀_det hev
  have hcol_le := rank_hcat_single_le L u
  have hrow_le := rank_vcat_single_le L v
  by_cases hboth : r < (hcatMat L (col1 u)).rank ∧
      r < (vcatMat L (row1 v)).rank
  · have hmin_eq : min (hcatMat L (col1 u)).rank
        (vcatMat L (row1 v)).rank = r + 1 := by omega
    rw [hmin_eq]
    set L₀ : Matrix (Fin r) (Fin r) K := L.submatrix e₁ e₂
    have hL₀_unit : IsUnit L₀.det := isUnit_iff_ne_zero.mpr hL₀_det
    let u' : Fin p → K := u - (L.submatrix id e₂).mulVec (L₀⁻¹.mulVec (u ∘ e₁))
    have hu'_ne : ∃ i₀ : Fin p, u' i₀ ≠ 0 := by
      by_contra h
      push Not at h
      have hu_eq : u = (L.submatrix id e₂).mulVec (L₀⁻¹.mulVec (u ∘ e₁)) :=
        sub_eq_zero.mp (funext h)
      have hspan : Submodule.span K (Set.range (hcatMat L (col1 u)).col) ≤
          Submodule.span K (Set.range L.col) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        cases j with
        | inl j => exact Submodule.subset_span ⟨j, rfl⟩
        | inr j =>
          have hcol_u : (hcatMat L (col1 u)).col (Sum.inr j) = u := by ext i; simp
          have hsum : (L.submatrix id e₂).mulVec (L₀⁻¹.mulVec (u ∘ e₁)) =
              ∑ k : Fin r, (L₀⁻¹.mulVec (u ∘ e₁)) k • L.col (e₂ k) := by
            ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
          rw [hcol_u, hu_eq, hsum]
          refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
          exact Submodule.subset_span ⟨e₂ k, rfl⟩
      have hle : (hcatMat L (col1 u)).rank ≤ r := by
        rw [Matrix.rank_eq_finrank_span_cols, show r = Module.finrank K (Submodule.span K (Set.range L.col)) from
          Matrix.rank_eq_finrank_span_cols L]
        exact Submodule.finrank_mono hspan
      omega
    obtain ⟨i₀, hi₀⟩ := hu'_ne
    have hi₀_not : ∀ k : Fin r, e₁ k ≠ i₀ := by
      intro k hk
      apply hi₀
      rw [← hk]
      simp only [u', Pi.sub_apply]
      have hmul : ((L.submatrix id e₂).mulVec (L₀⁻¹.mulVec (u ∘ e₁))) (e₁ k) = u (e₁ k) := by
        have h1 : ((L.submatrix id e₂).mulVec (L₀⁻¹.mulVec (u ∘ e₁))) (e₁ k) =
            (L₀.mulVec (L₀⁻¹.mulVec (u ∘ e₁))) k := rfl
        rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL₀_unit, Matrix.one_mulVec]
        rfl
      rw [hmul, sub_self]
    let v' : Fin q → K := v - ((v ∘ e₂) ᵥ* L₀⁻¹) ᵥ* (L.submatrix e₁ id)
    have hv'_ne : ∃ j₀ : Fin q, v' j₀ ≠ 0 := by
      by_contra h
      push Not at h
      have hv_eq : v = ((v ∘ e₂) ᵥ* L₀⁻¹) ᵥ* (L.submatrix e₁ id) :=
        sub_eq_zero.mp (funext h)
      have hspan : Submodule.span K (Set.range (vcatMat L (row1 v)).row) ≤
          Submodule.span K (Set.range L.row) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        cases i with
        | inl i => exact Submodule.subset_span ⟨i, rfl⟩
        | inr i =>
          have hrow_v : (vcatMat L (row1 v)).row (Sum.inr i) = v := by ext j; simp
          rw [hrow_v, hv_eq]
          have hsum : ((v ∘ e₂) ᵥ* L₀⁻¹) ᵥ* (L.submatrix e₁ id) =
              ∑ k : Fin r, ((v ∘ e₂) ᵥ* L₀⁻¹) k • L.row (e₁ k) := by
            ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
          rw [hsum]
          refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
          exact Submodule.subset_span ⟨e₁ k, rfl⟩
      have hle : (vcatMat L (row1 v)).rank ≤ r := by
        rw [Matrix.rank_eq_finrank_span_row, show r = Module.finrank K (Submodule.span K (Set.range L.row)) from
          Matrix.rank_eq_finrank_span_row L]
        exact Submodule.finrank_mono hspan
      omega
    obtain ⟨j₀, hj₀⟩ := hv'_ne
    have hj₀_not : ∀ k : Fin r, e₂ k ≠ j₀ := by
      intro k hk
      apply hj₀
      rw [← hk]
      simp only [v', Pi.sub_apply]
      have hmul : (((v ∘ e₂) ᵥ* L₀⁻¹) ᵥ* (L.submatrix e₁ id)) (e₂ k) = v (e₂ k) := by
        have h1 : (((v ∘ e₂) ᵥ* L₀⁻¹) ᵥ* (L.submatrix e₁ id)) (e₂ k) =
            (((v ∘ e₂) ᵥ* L₀⁻¹) ᵥ* L₀) k := rfl
        rw [h1, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hL₀_unit, Matrix.vecMul_one]
        rfl
      rw [hmul, sub_self]
    let e₁' : Fin (r + 1) ↪ Fin p :=
      ⟨fun k => if h : k.val < r then e₁ ⟨k.val, h⟩ else i₀, by
        intro a b hab
        by_cases ha : a.val < r <;> by_cases hb : b.val < r
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) (e₁.injective hab))
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd hab (hi₀_not ⟨a.val, ha⟩)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd hab.symm (hi₀_not ⟨b.val, hb⟩)
        · exact Fin.ext (by omega)⟩
    let e₂' : Fin (r + 1) ↪ Fin q :=
      ⟨fun k => if h : k.val < r then e₂ ⟨k.val, h⟩ else j₀, by
        intro a b hab
        by_cases ha : a.val < r <;> by_cases hb : b.val < r
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) (e₂.injective hab))
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd hab (hj₀_not ⟨a.val, ha⟩)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd hab.symm (hj₀_not ⟨b.val, hb⟩)
        · exact Fin.ext (by omega)⟩
    refine hpoly_to_rat (r + 1) e₁' e₂' ?_
    let eqv : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
    set S_poly : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) (Polynomial K) :=
      (M_poly.submatrix e₁' e₂').submatrix eqv eqv
    suffices hS_ne : S_poly.det ≠ 0 by
      intro h0
      apply hS_ne
      rw [Matrix.det_submatrix_equiv_self, h0]
    let b : Matrix (Fin r) (Fin 1) K := fun k _ => L (e₁ k) j₀
    let c : Matrix (Fin 1) (Fin r) K := fun _ k => L i₀ (e₂ k)
    let d : Matrix (Fin 1) (Fin 1) K := fun _ _ => L i₀ j₀
    have hcast : ∀ i : Fin r, eqv (Sum.inl i) = Fin.castSucc i := fun i => Fin.ext (by simp [eqv])
    have hlast : eqv (Sum.inr 0) = Fin.last r := Fin.ext (by simp [eqv])
    have he₁_c : ∀ i : Fin r, e₁' (Fin.castSucc i) = e₁ i := fun i => by
      change (if h : i.val < r then e₁ ⟨i.val, h⟩ else i₀) = e₁ i
      exact dif_pos i.isLt
    have he₁_l : e₁' (Fin.last r) = i₀ := by
      change (if h : r < r then e₁ ⟨r, h⟩ else i₀) = i₀
      exact dif_neg (lt_irrefl r)
    have he₂_c : ∀ j : Fin r, e₂' (Fin.castSucc j) = e₂ j := fun j => by
      change (if h : j.val < r then e₂ ⟨j.val, h⟩ else j₀) = e₂ j
      exact dif_pos j.isLt
    have he₂_l : e₂' (Fin.last r) = j₀ := by
      change (if h : r < r then e₂ ⟨r, h⟩ else j₀) = j₀
      exact dif_neg (lt_irrefl r)
    have hschur0 : d - c * L₀⁻¹ * b = 0 := by
      have hdetL : (Matrix.fromBlocks L₀ b c d).det = 0 := by
        have hsub : Matrix.fromBlocks L₀ b c d = (L.submatrix e₁' e₂').submatrix eqv eqv := by
          ext i j
          cases i with
          | inl i =>
            cases j with
            | inl j => simp only [Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, hcast, he₁_c, he₂_c, L₀]
            | inr j =>
              fin_cases j
              change L (e₁ i) j₀ = L (e₁' (eqv (Sum.inl i))) (e₂' (eqv (Sum.inr 0)))
              rw [hcast, hlast, he₁_c, he₂_l]
          | inr i =>
            fin_cases i
            cases j with
            | inl j =>
              change L i₀ (e₂ j) = L (e₁' (eqv (Sum.inr 0))) (e₂' (eqv (Sum.inl j)))
              rw [hcast, hlast, he₁_l, he₂_c]
            | inr j =>
              fin_cases j
              change L i₀ j₀ = L (e₁' (eqv (Sum.inr 0))) (e₂' (eqv (Sum.inr 0)))
              rw [hlast, he₁_l, he₂_l]
        rw [hsub, Matrix.det_submatrix_equiv_self]
        by_contra hne
        have hle : r + 1 ≤ L.rank :=
          (rank_ge_iff_exists_submatrix_det_ne_zero L (r + 1)).mpr ⟨e₁', e₂', hne⟩
        omega
      letI : Invertible L₀ := Matrix.invertibleOfIsUnitDet L₀ hL₀_unit
      rw [Matrix.det_fromBlocks₁₁ L₀ b c d] at hdetL
      rcases mul_eq_zero.mp hdetL with h1 | h2
      · exact absurd h1 hL₀_det
      · ext i j
        fin_cases i; fin_cases j
        have hinv : ⅟L₀ = L₀⁻¹ := Matrix.invOf_eq_nonsing_inv L₀
        rw [← hinv]
        simpa [Matrix.det_fin_one] using h2
    let P_K : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) K :=
      Matrix.fromBlocks 1 0 (-(c * L₀⁻¹)) 1
    let Q_K : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) K :=
      Matrix.fromBlocks 1 (-(L₀⁻¹ * b)) 0 1
    have hP_det : (P_K.map Polynomial.C).det = 1 := by
      rw [det_map_eq, Matrix.det_fromBlocks_zero₁₂]
      simp
    have hQ_det : (Q_K.map Polynomial.C).det = 1 := by
      rw [det_map_eq, Matrix.det_fromBlocks_zero₂₁]
      simp
    set T_poly := P_K.map Polynomial.C * S_poly * Q_K.map Polynomial.C
    have hT_det : T_poly.det = S_poly.det := by
      simp [T_poly, Matrix.det_mul, hP_det, hQ_det]
    rw [← hT_det]
    let u₀ : Fin r → K := u ∘ e₁
    let v₀ : Fin r → K := v ∘ e₂
    let u₁ : Fin 1 → K := fun _ => u' i₀
    let v₁ : Fin 1 → K := fun _ => v' j₀
    let u_blk : Fin r ⊕ Fin 1 → K := Sum.elim u₀ (fun _ => u i₀)
    let v_blk : Fin r ⊕ Fin 1 → K := Sum.elim v₀ (fun _ => v j₀)
    let u_elim : Fin r ⊕ Fin 1 → K := Sum.elim u₀ u₁
    let v_elim : Fin r ⊕ Fin 1 → K := Sum.elim v₀ v₁
    have hS_eq : S_poly =
        (Matrix.fromBlocks L₀ b c d).map Polynomial.C +
        (Polynomial.X : Polynomial K) • Matrix.vecMulVec (Polynomial.C ∘ u_blk) (Polynomial.C ∘ v_blk) := by
      apply Matrix.ext; intro i j
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          change Polynomial.C (L (e₁' (eqv (Sum.inl i))) (e₂' (eqv (Sum.inl j)))) +
            Polynomial.X * (Polynomial.C (u (e₁' (eqv (Sum.inl i)))) * Polynomial.C (v (e₂' (eqv (Sum.inl j))))) = _
          simp only [hcast, he₁_c, he₂_c]; rfl
        | inr j =>
          rw [Fin.eq_zero j]
          change Polynomial.C (L (e₁' (eqv (Sum.inl i))) (e₂' (eqv (Sum.inr 0)))) +
            Polynomial.X * (Polynomial.C (u (e₁' (eqv (Sum.inl i)))) * Polynomial.C (v (e₂' (eqv (Sum.inr 0))))) = _
          simp only [hcast, hlast, he₁_c, he₂_l]; rfl
      | inr i =>
        rw [Fin.eq_zero i]
        cases j with
        | inl j =>
          change Polynomial.C (L (e₁' (eqv (Sum.inr 0))) (e₂' (eqv (Sum.inl j)))) +
            Polynomial.X * (Polynomial.C (u (e₁' (eqv (Sum.inr 0)))) * Polynomial.C (v (e₂' (eqv (Sum.inl j))))) = _
          simp only [hcast, hlast, he₁_l, he₂_c]; rfl
        | inr j =>
          rw [Fin.eq_zero j]
          change Polynomial.C (L (e₁' (eqv (Sum.inr 0))) (e₂' (eqv (Sum.inr 0)))) +
            Polynomial.X * (Polynomial.C (u (e₁' (eqv (Sum.inr 0)))) * Polynomial.C (v (e₂' (eqv (Sum.inr 0))))) = _
          simp only [hlast, he₁_l, he₂_l]; rfl
    have hconst : P_K * Matrix.fromBlocks L₀ b c d * Q_K = Matrix.fromBlocks L₀ 0 0 0 := by
      have h1 : -(c * L₀⁻¹) * L₀ + c = 0 := by
        rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL₀_unit, Matrix.mul_one,
          neg_add_cancel]
      have h2 : L₀ * -(L₀⁻¹ * b) + b = 0 := by
        rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hL₀_unit, Matrix.one_mul,
          neg_add_cancel]
      have h3 : -(c * L₀⁻¹) * b + d = 0 := by
        rw [Matrix.neg_mul, add_comm, ← sub_eq_add_neg]; exact hschur0
      simp only [P_K, Q_K, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      rw [h1, h2, Matrix.zero_mul, zero_add, h3]
    have hPu : P_K.mulVec u_blk = u_elim := by
      ext x
      cases x with
      | inl i =>
        simp [P_K, u_blk, u_elim, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      | inr i =>
        rw [Fin.eq_zero i]
        simp only [P_K, u_blk, u_elim, u₁, u', Sum.elim_inr, Pi.sub_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Fin.sum_univ_one, Sum.elim_inl]
        have h1 : (1 : Matrix (Fin 1) (Fin 1) K) 0 0 = 1 := Matrix.one_apply_eq 0
        rw [h1, one_mul, sub_eq_add_neg, add_comm]
        congr 1
        have hdot : ∑ k : Fin r, (-(c * L₀⁻¹)) 0 k * u₀ k = -((c * L₀⁻¹).mulVec u₀) 0 := by
          simp [Matrix.mulVec, dotProduct]
        rw [hdot, ← Matrix.mulVec_mulVec]
        congr 1
    have hvQ : v_blk ᵥ* Q_K = v_elim := by
      ext y
      cases y with
      | inl j =>
        simp [Q_K, v_blk, v_elim, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      | inr j =>
        rw [Fin.eq_zero j]
        simp only [Q_K, v_blk, v_elim, v₁, v', Sum.elim_inr, Pi.sub_apply, Matrix.vecMul,
          dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
          Fin.sum_univ_one, Sum.elim_inl]
        have h1 : (1 : Matrix (Fin 1) (Fin 1) K) 0 0 = 1 := Matrix.one_apply_eq 0
        rw [h1, mul_one, sub_eq_add_neg, add_comm]
        congr 1
        have hdot : ∑ k : Fin r, v₀ k * (-(L₀⁻¹ * b)) k 0 = -(v₀ ᵥ* (L₀⁻¹ * b)) 0 := by
          simp [Matrix.vecMul, dotProduct]
        rw [hdot, ← Matrix.vecMul_vecMul]
        congr 1
    have hrank1_mul : P_K * Matrix.vecMulVec u_blk v_blk * Q_K = Matrix.vecMulVec u_elim v_elim := by
      ext i j
      rw [← hPu, ← hvQ]
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by ring
    have hT_eq : T_poly =
        (Matrix.fromBlocks L₀ 0 0 0).map Polynomial.C +
        (Polynomial.X : Polynomial K) • Matrix.vecMulVec (Polynomial.C ∘ u_elim) (Polynomial.C ∘ v_elim) := by
      rw [show T_poly = P_K.map Polynomial.C * S_poly * Q_K.map Polynomial.C from rfl, hS_eq,
        Matrix.mul_add, Matrix.add_mul, ← Matrix.map_mul, ← Matrix.map_mul, hconst,
        mul_smul_comm, smul_mul_assoc]
      congr 2
      have hmap_v : Matrix.vecMulVec (Polynomial.C ∘ u_blk) (Polynomial.C ∘ v_blk) =
          (Matrix.vecMulVec u_blk v_blk).map Polynomial.C := by
        ext i j; simp [Matrix.vecMulVec_apply]
      have hmap_e : Matrix.vecMulVec (Polynomial.C ∘ u_elim) (Polynomial.C ∘ v_elim) =
          (Matrix.vecMulVec u_elim v_elim).map Polynomial.C := by
        ext i j; simp [Matrix.vecMulVec_apply]
      rw [hmap_v, hmap_e, ← Matrix.map_mul, ← Matrix.map_mul, hrank1_mul]
    let T' : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) (Polynomial K) :=
      fun i j => match i with
        | Sum.inl i' => T_poly (Sum.inl i') j
        | Sum.inr i' => Polynomial.C (u_elim (Sum.inr i') * v_elim j)
    have hfactor : T_poly = T'.updateRow (Sum.inr 0) ((Polynomial.X : Polynomial K) • T' (Sum.inr 0)) := by
      apply Matrix.ext; intro i j
      cases i with
      | inl i =>
        rw [Matrix.updateRow_ne (by simp)]
      | inr i =>
        rw [Fin.eq_zero i, Matrix.updateRow_self]
        change T_poly (Sum.inr 0) j = Polynomial.X * Polynomial.C (u_elim (Sum.inr 0) * v_elim j)
        rw [hT_eq]
        cases j <;> simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.vecMulVec_apply]
    rw [hfactor, Matrix.det_updateRow_smul, show T'.updateRow (Sum.inr 0) (T' (Sum.inr 0)) = T' from
      Matrix.updateRow_eq_self _ _]
    intro h0
    rcases mul_eq_zero.mp h0 with hX | hT'
    · exact Polynomial.X_ne_zero hX
    · have hev := congrArg (Polynomial.evalRingHom (0 : K)) hT'
      rw [map_zero, ← det_map_eq (Polynomial.evalRingHom (0 : K))] at hev
      have hT'_eval : T'.map (Polynomial.evalRingHom (0 : K)) =
          Matrix.fromBlocks L₀ 0
            (Matrix.vecMulVec u₁ v₀) (Matrix.vecMulVec u₁ v₁) := by
        ext i j
        rw [Matrix.map_apply]
        cases i with
        | inl i =>
          cases j <;> simp [T', hT_eq, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
        | inr i =>
          fin_cases i
          cases j <;> simp [T', u_elim, v_elim, Matrix.vecMulVec_apply]
      rw [hT'_eval, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one] at hev
      simp only [Matrix.vecMulVec_apply, u₁, v₁] at hev
      exact mul_ne_zero hL₀_det (mul_ne_zero hi₀ hj₀) hev
  · have hmin_le : min (hcatMat L (col1 u)).rank
        (vcatMat L (row1 v)).rank ≤ r := by
      by_cases h1 : r < (hcatMat L (col1 u)).rank
      · have h2 : (vcatMat L (row1 v)).rank ≤ r := by omega
        exact le_trans (min_le_right _ _) h2
      · exact le_trans (min_le_left _ _) (by omega)
    exact le_trans hmin_le hr_le

/-! ### Part 5: Multi-variable binary rank lower bound (`eq:rank`) -/

/-- Block matrix `[[L, U_X], [V_Yᵀ, 0]]` for a subset `X ⊆ Fin k`. -/
def partitionBlock {K : Type*} [Zero K] {p q k : ℕ}
    (L : Matrix (Fin p) (Fin q) K)
    (u : Fin k → Fin p → K) (v : Fin k → Fin q → K)
    (X : Finset (Fin k)) :
    Matrix (Fin p ⊕ { j : Fin k // j ∉ X }) (Fin q ⊕ { j : Fin k // j ∈ X }) K :=
  Matrix.fromBlocks L (fun i j => u j.1 i) (fun j i => v j.1 i) 0

/-- Generic rank of `L + ∑_{j < k} X_j u_j v_jᵀ` over `FractionRing (MvPolynomial (Fin k) K)`
is at least the minimum of `rank (partitionBlock L u v X)` over all `X : Finset (Fin k)`. -/
lemma generic_rank_affine_ge :
    ∀ {k : ℕ} {K : Type} [Field K] {p q : ℕ}
      (L : Matrix (Fin p) (Fin q) K)
      (u : Fin k → Fin p → K) (v : Fin k → Fin q → K),
      ∃ X : Finset (Fin k),
        (partitionBlock L u v X).rank ≤
          (L.map (algebraMap K (FractionRing (MvPolynomial (Fin k) K))) +
            ∑ j : Fin k,
              (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K))
                (MvPolynomial.X j)) •
                Matrix.vecMulVec
                  (algebraMap K (FractionRing (MvPolynomial (Fin k) K)) ∘ u j)
                  (algebraMap K (FractionRing (MvPolynomial (Fin k) K)) ∘ v j)).rank
  | 0, K, _, p, q, L, u, v => by
    refine ⟨∅, ?_⟩
    have h1 : (partitionBlock L u v ∅).rank = L.rank := by
      let eqv₁ : Fin p ⊕ { j : Fin 0 // j ∉ (∅ : Finset (Fin 0)) } ≃ Fin p :=
        Equiv.sumEmpty (Fin p) _
      let eqv₂ : Fin q ⊕ { j : Fin 0 // j ∈ (∅ : Finset (Fin 0)) } ≃ Fin q :=
        Equiv.sumEmpty (Fin q) _
      rw [← Matrix.rank_submatrix L eqv₁ eqv₂]
      congr 1
      ext i j
      cases i with
      | inl i => cases j with
        | inl j => rfl
        | inr j => exact Fin.elim0 j.1
      | inr i => exact Fin.elim0 i.1
    rw [h1]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    obtain ⟨e₁, e₂, hdet⟩ := (rank_ge_iff_exists_submatrix_det_ne_zero L L.rank).mp le_rfl
    rw [rank_ge_iff_exists_submatrix_det_ne_zero]
    refine ⟨e₁, e₂, ?_⟩
    rw [Matrix.submatrix_map, det_map_eq]
    exact fun h => hdet ((algebraMap K (FractionRing (MvPolynomial (Fin 0) K))).injective
      (by rw [h, map_zero]))
  | k + 1, K, _, p, q, L, u, v => by
    classical
    set Rk := MvPolynomial (Fin k) K
    set Fk := FractionRing Rk
    set Rk1 := MvPolynomial (Fin (k + 1)) K
    set Fk1 := FractionRing Rk1
    let e := MvPolynomial.finSuccEquiv K k
    let Lk : Matrix (Fin p) (Fin q) Fk :=
      L.map (algebraMap K Fk) +
        ∑ j : Fin k,
          (algebraMap Rk Fk (MvPolynomial.X j)) •
            Matrix.vecMulVec (algebraMap K Fk ∘ u j.succ) (algebraMap K Fk ∘ v j.succ)
    let u0_Fk : Fin p → Fk := algebraMap K Fk ∘ u 0
    let v0_Fk : Fin q → Fk := algebraMap K Fk ∘ v 0
    have h1var := rank_one_var_ge Lk u0_Fk v0_Fk
    let ψ : Rk1 →+* RatFunc Fk :=
      (algebraMap (Polynomial Fk) (RatFunc Fk)).comp
        ((Polynomial.mapRingHom (algebraMap Rk Fk)).comp e.toRingEquiv.toRingHom)
    have hψ_inj : Function.Injective ψ := by
      refine (IsFractionRing.injective (Polynomial Fk) (RatFunc Fk)).comp ?_
      refine (Polynomial.map_injective (algebraMap Rk Fk)
        (IsFractionRing.injective Rk Fk)).comp e.injective
    let Ψ : Fk1 →+* RatFunc Fk := IsFractionRing.lift hψ_inj
    set Mk1 : Matrix (Fin p) (Fin q) Fk1 :=
      L.map (algebraMap K Fk1) +
        ∑ j : Fin (k + 1),
          (algebraMap Rk1 Fk1 (MvPolynomial.X j)) •
            Matrix.vecMulVec (algebraMap K Fk1 ∘ u j) (algebraMap K Fk1 ∘ v j)
    have hΨ_Mk1 : Mk1.map Ψ =
        Lk.map (algebraMap Fk (RatFunc Fk)) +
          (RatFunc.X : RatFunc Fk) •
            Matrix.vecMulVec (algebraMap Fk (RatFunc Fk) ∘ u0_Fk)
              (algebraMap Fk (RatFunc Fk) ∘ v0_Fk) := by
      have hΨ_alg : ∀ c : K, Ψ (algebraMap K Fk1 c) =
          algebraMap Fk (RatFunc Fk) (algebraMap K Fk c) := by
        intro c
        have h1 : algebraMap K Fk1 c = algebraMap Rk1 Fk1 (MvPolynomial.C c) := rfl
        rw [h1, IsFractionRing.lift_algebraMap]
        change algebraMap (Polynomial Fk) (RatFunc Fk)
          (Polynomial.map (algebraMap Rk Fk) (e (MvPolynomial.C c))) = _
        rw [show e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) from e.commutes c,
          Polynomial.map_C, RatFunc.algebraMap_C]
        rfl
      have hΨ_X0 : Ψ (algebraMap Rk1 Fk1 (MvPolynomial.X 0)) = (RatFunc.X : RatFunc Fk) := by
        rw [IsFractionRing.lift_algebraMap]
        change algebraMap (Polynomial Fk) (RatFunc Fk)
          (Polynomial.map (algebraMap Rk Fk) (e (MvPolynomial.X 0))) = _
        rw [show e (MvPolynomial.X 0) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero,
          Polynomial.map_X, RatFunc.algebraMap_X]
      have hΨ_Xsucc : ∀ j : Fin k, Ψ (algebraMap Rk1 Fk1 (MvPolynomial.X j.succ)) =
          algebraMap Fk (RatFunc Fk) (algebraMap Rk Fk (MvPolynomial.X j)) := by
        intro j
        rw [IsFractionRing.lift_algebraMap]
        change algebraMap (Polynomial Fk) (RatFunc Fk)
          (Polynomial.map (algebraMap Rk Fk) (e (MvPolynomial.X j.succ))) = _
        rw [show e (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) from
          MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, RatFunc.algebraMap_C]
        rfl
      ext i₁ i₂
      simp only [Mk1, Lk, u0_Fk, v0_Fk, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul,
        map_add, map_sum, map_mul, Fin.sum_univ_succ, hΨ_alg, hΨ_X0, hΨ_Xsucc]
      ring
    have hMk1_rank : (Mk1.map Ψ).rank = Mk1.rank := by
      apply le_antisymm
      · obtain ⟨e₁, e₂, hdet⟩ :=
          (rank_ge_iff_exists_submatrix_det_ne_zero (Mk1.map Ψ) (Mk1.map Ψ).rank).mp le_rfl
        rw [rank_ge_iff_exists_submatrix_det_ne_zero]
        refine ⟨e₁, e₂, fun h0 => hdet ?_⟩
        rw [Matrix.submatrix_map, det_map_eq, h0, map_zero]
      · obtain ⟨e₁, e₂, hdet⟩ :=
          (rank_ge_iff_exists_submatrix_det_ne_zero Mk1 Mk1.rank).mp le_rfl
        rw [rank_ge_iff_exists_submatrix_det_ne_zero]
        refine ⟨e₁, e₂, ?_⟩
        rw [Matrix.submatrix_map, det_map_eq]
        exact fun h => hdet (Ψ.injective (by simpa using h))
    rw [← hΨ_Mk1, hMk1_rank] at h1var
    rcases le_total (hcatMat Lk (col1 u0_Fk)).rank
        (vcatMat Lk (row1 v0_Fk)).rank with hle | hle
    · rw [min_eq_left hle] at h1var
      let eqvQ : Fin q ⊕ Fin 1 ≃ Fin (q + 1) := finSumFinEquiv
      let L' : Matrix (Fin p) (Fin (q + 1)) K :=
        (hcatMat L (col1 (u 0))).submatrix id eqvQ.symm
      let u' : Fin k → Fin p → K := fun j => u j.succ
      let v' : Fin k → Fin (q + 1) → K := fun j l =>
        match eqvQ.symm l with
        | Sum.inl l₀ => v j.succ l₀
        | Sum.inr _ => 0
      obtain ⟨X', hX'⟩ := generic_rank_affine_ge L' u' v'
      have hreindex : (L'.map (algebraMap K Fk) +
          ∑ j : Fin k, (algebraMap Rk Fk (MvPolynomial.X j)) •
            Matrix.vecMulVec (algebraMap K Fk ∘ u' j) (algebraMap K Fk ∘ v' j)) =
          (hcatMat Lk (col1 u0_Fk)).submatrix (Equiv.refl _) eqvQ.symm := by
        ext i l
        simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul, Matrix.submatrix_apply,
          Equiv.refl_apply, id_eq, L', u', v', Lk, u0_Fk]
        cases eqvQ.symm l with
        | inl l₀ =>
          simp only [hcatMat_apply_inl, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
            Matrix.smul_apply, Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul]
        | inr l₁ => simp
      rw [hreindex, Matrix.rank_submatrix] at hX'
      let X : Finset (Fin (k + 1)) := insert 0 (X'.map ⟨Fin.succ, Fin.succ_injective _⟩)
      refine ⟨X, le_trans ?_ (le_trans hX' h1var)⟩
      let eqvRow : Fin p ⊕ { j : Fin (k + 1) // j ∉ X } ≃ Fin p ⊕ { j : Fin k // j ∉ X' } :=
        Equiv.sumCongr (Equiv.refl _)
          { toFun := fun ⟨j, hj⟩ =>
              let hne : j ≠ 0 := fun h0 => hj (h0 ▸ Finset.mem_insert_self 0 _)
              ⟨j.pred hne, by
                intro hmem
                apply hj
                refine Finset.mem_insert_of_mem ?_
                exact Finset.mem_map.mpr ⟨j.pred hne, hmem, Fin.succ_pred j hne⟩⟩
            invFun := fun ⟨j, hj⟩ =>
              ⟨j.succ, by
                intro hmem
                rcases Finset.mem_insert.mp hmem with h0 | hmap
                · exact Fin.succ_ne_zero _ h0
                · rw [Finset.mem_map] at hmap
                  obtain ⟨j', hj', heq⟩ := hmap
                  exact hj (Fin.succ_injective _ heq ▸ hj')⟩
            left_inv := fun ⟨j, hj⟩ => by ext; simp
            right_inv := fun ⟨j, hj⟩ => by ext; simp }
      let eqvCol : Fin q ⊕ { j : Fin (k + 1) // j ∈ X } ≃ Fin (q + 1) ⊕ { j : Fin k // j ∈ X' } :=
        { toFun := fun x => match x with
            | Sum.inl l => Sum.inl (eqvQ (Sum.inl l))
            | Sum.inr ⟨j, hj⟩ =>
              if h0 : j = 0 then Sum.inl (eqvQ (Sum.inr 0))
              else Sum.inr ⟨j.pred h0, by
                rcases Finset.mem_insert.mp hj with rfl | hmap
                · exact absurd rfl h0
                · rw [Finset.mem_map] at hmap
                  obtain ⟨j', hj', heq⟩ := hmap
                  have : j.pred h0 = j' := Fin.succ_injective _ (by rw [Fin.succ_pred]; exact heq.symm)
                  rwa [this]⟩
          invFun := fun y => match y with
            | Sum.inl l => match eqvQ.symm l with
              | Sum.inl l₀ => Sum.inl l₀
              | Sum.inr _ => Sum.inr ⟨0, Finset.mem_insert_self 0 _⟩
            | Sum.inr ⟨j, hj⟩ =>
              Sum.inr ⟨j.succ, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)⟩
          left_inv := fun x => by
            cases x with
            | inl l => simp
            | inr x =>
              rcases x with ⟨j, hj⟩
              by_cases h0 : j = 0
              · subst h0; simp
              · simp [h0]
          right_inv := fun y => by
            cases y with
            | inl l =>
              cases h : eqvQ.symm l with
              | inl l₀ =>
                have hl : l = eqvQ (Sum.inl l₀) := eqvQ.symm_apply_eq.mp h
                simp [hl]
              | inr l₁ =>
                fin_cases l₁
                have hl : l = eqvQ (Sum.inr 0) := eqvQ.symm_apply_eq.mp h
                simp [hl]
            | inr y =>
              rcases y with ⟨j, hj⟩
              simp [Fin.succ_ne_zero] }
      have hblock : partitionBlock L u v X =
          (partitionBlock L' u' v' X').submatrix eqvRow eqvCol := by
        ext i j
        cases i with
        | inl i =>
          cases j with
          | inl l =>
            change L i l = L' i (eqvQ (Sum.inl l))
            simp [L']
          | inr x =>
            rcases x with ⟨idx, hidx⟩
            by_cases h0 : idx = 0
            · subst h0
              change u 0 i = L' i (eqvQ (Sum.inr 0))
              simp [L']
            · simp only [Matrix.submatrix_apply, eqvRow, eqvCol, Equiv.coe_fn_mk,
                Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, h0, ↓reduceDIte]
              change u idx i = u' (idx.pred h0) i
              simp [u', Fin.succ_pred]
        | inr i =>
          rcases i with ⟨idx_i, hidx_i⟩
          have hne_i : idx_i ≠ 0 := fun h0 => hidx_i (h0 ▸ Finset.mem_insert_self 0 _)
          cases j with
          | inl l =>
            change v idx_i l = v' (idx_i.pred hne_i) (eqvQ (Sum.inl l))
            simp [v', Fin.succ_pred]
          | inr x =>
            rcases x with ⟨idx_j, hidx_j⟩
            by_cases h0 : idx_j = 0
            · subst h0
              change (0 : K) = v' (idx_i.pred hne_i) (eqvQ (Sum.inr 0))
              simp [v']
            · simp only [Matrix.submatrix_apply, eqvRow, eqvCol, Equiv.coe_fn_mk,
                Equiv.sumCongr_apply, Sum.map_inr, h0, ↓reduceDIte]
              rfl
      rw [hblock, Matrix.rank_submatrix]
    · rw [min_eq_right hle] at h1var
      let eqvP : Fin p ⊕ Fin 1 ≃ Fin (p + 1) := finSumFinEquiv
      let L'' : Matrix (Fin (p + 1)) (Fin q) K :=
        (vcatMat L (row1 (v 0))).submatrix eqvP.symm id
      let u'' : Fin k → Fin (p + 1) → K := fun j l =>
        match eqvP.symm l with
        | Sum.inl l₀ => u j.succ l₀
        | Sum.inr _ => 0
      let v'' : Fin k → Fin q → K := fun j => v j.succ
      obtain ⟨X', hX'⟩ := generic_rank_affine_ge L'' u'' v''
      have hreindex : (L''.map (algebraMap K Fk) +
          ∑ j : Fin k, (algebraMap Rk Fk (MvPolynomial.X j)) •
            Matrix.vecMulVec (algebraMap K Fk ∘ u'' j) (algebraMap K Fk ∘ v'' j)) =
          (vcatMat Lk (row1 v0_Fk)).submatrix eqvP.symm (Equiv.refl _) := by
        ext l j
        simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul, Matrix.submatrix_apply,
          Equiv.refl_apply, id_eq, L'', u'', v'', Lk, v0_Fk]
        cases eqvP.symm l with
        | inl l₀ =>
          simp only [vcatMat_apply_inl, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
            Matrix.smul_apply, Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul]
        | inr l₁ => simp
      rw [hreindex, Matrix.rank_submatrix] at hX'
      let X : Finset (Fin (k + 1)) := X'.map ⟨Fin.succ, Fin.succ_injective _⟩
      refine ⟨X, le_trans ?_ (le_trans hX' h1var)⟩
      let eqvRow : Fin p ⊕ { j : Fin (k + 1) // j ∉ X } ≃ Fin (p + 1) ⊕ { j : Fin k // j ∉ X' } :=
        { toFun := fun x => match x with
            | Sum.inl l => Sum.inl (eqvP (Sum.inl l))
            | Sum.inr ⟨j, hj⟩ =>
              if h0 : j = 0 then Sum.inl (eqvP (Sum.inr 0))
              else Sum.inr ⟨j.pred h0, by
                intro hmem
                apply hj
                exact Finset.mem_map.mpr ⟨j.pred h0, hmem, Fin.succ_pred j h0⟩⟩
          invFun := fun y => match y with
            | Sum.inl l => match eqvP.symm l with
              | Sum.inl l₀ => Sum.inl l₀
              | Sum.inr _ => Sum.inr ⟨0, by
                  intro hmem
                  rw [Finset.mem_map] at hmem
                  obtain ⟨j', _, heq⟩ := hmem
                  exact Fin.succ_ne_zero _ heq⟩
            | Sum.inr ⟨j, hj⟩ =>
              Sum.inr ⟨j.succ, by
                intro hmem
                rw [Finset.mem_map] at hmem
                obtain ⟨j', hj', heq⟩ := hmem
                exact hj (Fin.succ_injective _ heq ▸ hj')⟩
          left_inv := fun x => by
            cases x with
            | inl l => simp
            | inr x =>
              rcases x with ⟨j, hj⟩
              by_cases h0 : j = 0
              · subst h0; simp
              · simp [h0]
          right_inv := fun y => by
            cases y with
            | inl l =>
              cases h : eqvP.symm l with
              | inl l₀ =>
                have hl : l = eqvP (Sum.inl l₀) := eqvP.symm_apply_eq.mp h
                simp [hl]
              | inr l₁ =>
                fin_cases l₁
                have hl : l = eqvP (Sum.inr 0) := eqvP.symm_apply_eq.mp h
                simp [hl]
            | inr y =>
              rcases y with ⟨j, hj⟩
              simp [Fin.succ_ne_zero] }
      let eqvCol : Fin q ⊕ { j : Fin (k + 1) // j ∈ X } ≃ Fin q ⊕ { j : Fin k // j ∈ X' } :=
        Equiv.sumCongr (Equiv.refl _)
          { toFun := fun ⟨j, hj⟩ =>
              ⟨j.pred (by
                intro h0; subst h0
                rw [Finset.mem_map] at hj
                obtain ⟨j', _, heq⟩ := hj
                exact Fin.succ_ne_zero j' heq), by
                rw [Finset.mem_map] at hj
                obtain ⟨j', hj', heq⟩ := hj
                have hne : j ≠ 0 := by intro h0; exact Fin.succ_ne_zero j' (heq.trans h0)
                have : j.pred hne = j' := Fin.succ_injective _ (by rw [Fin.succ_pred, ← heq]; rfl)
                rwa [this]⟩
            invFun := fun ⟨j, hj⟩ => ⟨j.succ, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
            left_inv := fun ⟨j, hj⟩ => by ext; simp
            right_inv := fun ⟨j, hj⟩ => by ext; simp }
      have hblock : partitionBlock L u v X =
          (partitionBlock L'' u'' v'' X').submatrix eqvRow eqvCol := by
        have hne_X : ∀ x : { j : Fin (k + 1) // j ∈ X }, x.1 ≠ 0 := by
          rintro ⟨j, hj⟩ h0
          subst h0
          rw [Finset.mem_map] at hj
          obtain ⟨j', _, heq⟩ := hj
          exact Fin.succ_ne_zero j' heq
        ext i j
        cases i with
        | inl i =>
          cases j with
          | inl l =>
            change L i l = L'' (eqvP (Sum.inl i)) l
            simp [L'']
          | inr x =>
            change u x.1 i = u'' (x.1.pred (hne_X x)) (eqvP (Sum.inl i))
            simp [u'', Fin.succ_pred]
        | inr i =>
          rcases i with ⟨idx_i, hidx_i⟩
          cases j with
          | inl l =>
            by_cases h0 : idx_i = 0
            · subst h0
              change v 0 l = L'' (eqvP (Sum.inr 0)) l
              simp [L'']
            · simp only [Matrix.submatrix_apply, eqvRow, eqvCol, Equiv.coe_fn_mk,
                Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, h0, ↓reduceDIte]
              change v idx_i l = v'' (idx_i.pred h0) l
              simp [v'', Fin.succ_pred]
          | inr x =>
            by_cases h0 : idx_i = 0
            · subst h0
              change (0 : K) = u'' (x.1.pred (hne_X x)) (eqvP (Sum.inr 0))
              simp [u'']
            · simp only [Matrix.submatrix_apply, eqvRow, eqvCol, Equiv.coe_fn_mk,
                Equiv.sumCongr_apply, Sum.map_inr, h0, ↓reduceDIte]
              rfl
      rw [hblock, Matrix.rank_submatrix]

/-- Binary specialization of `generic_rank_affine_ge`: there exists a binary setting `t`
achieving rank at least `rank (partitionBlock L u v X)` for some `X`. -/
lemma exists_binary_rank_ge {K : Type} [Field K] {p q k : ℕ}
    (L : Matrix (Fin p) (Fin q) K)
    (u : Fin k → Fin p → K) (v : Fin k → Fin q → K)
    (a b : Fin k → K) (hab : ∀ j, a j ≠ b j) :
    ∃ (t : Fin k → K) (X : Finset (Fin k)),
      (∀ j, t j = a j ∨ t j = b j) ∧
      (partitionBlock L u v X).rank ≤
        (L + ∑ j : Fin k, t j • Matrix.vecMulVec (u j) (v j)).rank := by
  classical
  obtain ⟨X, hX⟩ := generic_rank_affine_ge L u v
  set r := (partitionBlock L u v X).rank
  set Rk := MvPolynomial (Fin k) K
  set Fk := FractionRing Rk
  set M_poly : Matrix (Fin p) (Fin q) Rk :=
    L.map MvPolynomial.C + ∑ j : Fin k,
      (MvPolynomial.X j : Rk) • Matrix.vecMulVec (MvPolynomial.C ∘ u j) (MvPolynomial.C ∘ v j)
  have hM_Fk : (L.map (algebraMap K Fk) + ∑ j : Fin k,
      (algebraMap Rk Fk (MvPolynomial.X j)) •
        Matrix.vecMulVec (algebraMap K Fk ∘ u j) (algebraMap K Fk ∘ v j)) =
      M_poly.map (algebraMap Rk Fk) := by
    ext i j
    simp [M_poly, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Algebra.smul_def]
    rfl
  rw [hM_Fk] at hX
  obtain ⟨e₁, e₂, hdet_Fk⟩ := (rank_ge_iff_exists_submatrix_det_ne_zero _ r).mp hX
  set P : Rk := (M_poly.submatrix e₁ e₂).det
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hdet_Fk
    rw [Matrix.submatrix_map, det_map_eq, show (M_poly.submatrix e₁ e₂).det = P from rfl,
      h0, map_zero]
  have hP_deg : ∀ idx : Fin k, P.degreeOf idx ≤ 1 :=
    fun idx => degreeOf_det_submatrix_affine L u v e₁ e₂ idx
  obtain ⟨t, ht, hPt⟩ := exists_binary_eval_ne_zero P hP_ne hP_deg a b hab
  refine ⟨t, X, ht, ?_⟩
  rw [rank_ge_iff_exists_submatrix_det_ne_zero]
  refine ⟨e₁, e₂, ?_⟩
  have hev : ((L + ∑ j : Fin k, t j • Matrix.vecMulVec (u j) (v j)).submatrix e₁ e₂).det =
      MvPolynomial.eval t P := by
    rw [show P = (M_poly.submatrix e₁ e₂).det from rfl, ← det_map_eq (MvPolynomial.eval t)]
    congr 1
    ext i j
    simp [M_poly, Matrix.vecMulVec_apply]
  rw [hev]
  exact hPt

/-! ### Part 6: Block-rank lower bounds, cut extraction, and Lemma 1 -/

/-- For any block matrix `[[A, B], [C, 0]]` over a field, `rank B + rank C ≤ rank [[A, B], [C, 0]]`. -/
lemma rank_fromBlocks_zero₂₂_ge {K : Type*} [Field K] {p₁ p₂ q₁ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₁) K) (B : Matrix (Fin p₁) (Fin q₂) K)
    (C : Matrix (Fin p₂) (Fin q₁) K) :
    B.rank + C.rank ≤ (Matrix.fromBlocks A B C 0).rank := by
  set M := Matrix.fromBlocks A B C (0 : Matrix (Fin p₂) (Fin q₂) K)
  set R := LinearMap.range M.mulVecLin
  let π : (Fin p₁ ⊕ Fin p₂ → K) →ₗ[K] (Fin p₂ → K) :=
    { toFun := fun v => v ∘ Sum.inr
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : R →ₗ[K] (Fin p₂ → K) := π.comp R.subtype
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = LinearMap.range C.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, f, LinearMap.comp_apply, Submodule.coe_subtype, π,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      refine ⟨x ∘ Sum.inl, ?_⟩
      ext i
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · rintro ⟨x₁, rfl⟩
      let x : Fin q₁ ⊕ Fin q₂ → K := Sum.elim x₁ 0
      refine ⟨⟨M.mulVecLin x, ⟨x, rfl⟩⟩, ?_⟩
      ext i
      simp [M, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hker : B.rank ≤ Module.finrank K (LinearMap.ker f) := by
    let ι : (Fin p₁ → K) →ₗ[K] (Fin p₁ ⊕ Fin p₂ → K) :=
      { toFun := fun w => Sum.elim w 0
        map_add' := fun w₁ w₂ => by ext i; cases i <;> simp
        map_smul' := fun c w => by ext i; cases i <;> simp }
    have hι_inj : Function.Injective ι := by
      intro w₁ w₂ h
      ext i
      exact congrFun h (Sum.inl i)
    let g : LinearMap.range B.mulVecLin →ₗ[K] LinearMap.ker f :=
      { toFun := fun w =>
          ⟨⟨ι w.1, by
            obtain ⟨x₂, hx₂⟩ := w.2
            refine ⟨Sum.elim 0 x₂, ?_⟩
            ext i; cases i <;> simp [M, ι, ← hx₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]⟩,
            by ext i; simp [f, π, ι]⟩
        map_add' := fun _ _ => by
          apply Subtype.ext; apply Subtype.ext; exact ι.map_add _ _
        map_smul' := fun c _ => by
          apply Subtype.ext; apply Subtype.ext; exact ι.map_smul c _ }
    have hg_inj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply hι_inj
      exact congrArg (fun z => z.1.1) hab
    exact LinearMap.finrank_le_finrank_of_injective hg_inj
  have hR_eq : Module.finrank K R = M.rank := rfl
  have hC_eq : Module.finrank K (LinearMap.range f) = C.rank := by rw [hrange]; rfl
  omega

/-- Auxiliary: `rank W ≤ rank [U + V, i U W]` when `rank [U, V] = N`. -/
lemma rank_top_block_ge {N k : ℕ}
    (U V : Matrix (Fin N) (Fin N) ℂ) (W : Matrix (Fin N) (Fin k) ℂ)
    (hUV : (hcatMat U V).rank = N) :
    W.rank ≤ (hcatMat (U + V) (Complex.I • (U * W))).rank := by
  have htop : LinearMap.range (U + V).mulVecLin ⊔ LinearMap.range U.mulVecLin = ⊤ := by
    have hUV_top : LinearMap.range (hcatMat U V).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin]; exact hUV)
    rw [eq_top_iff, ← hUV_top]
    rintro _ ⟨x, rfl⟩
    have hsplit : (hcatMat U V).mulVecLin x =
        (U + V).mulVecLin (x ∘ Sum.inr) + U.mulVecLin (x ∘ Sum.inl - x ∘ Sum.inr) := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        hcatMat_apply_inl, hcatMat_apply_inr, Matrix.add_apply,
        Pi.add_apply, Pi.sub_apply, Function.comp_apply, add_mul, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  have hrange_eq : LinearMap.range (hcatMat (U + V) (Complex.I • (U * W))).mulVecLin =
      LinearMap.range (U + V).mulVecLin ⊔ LinearMap.range (U * W).mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hsplit : (hcatMat (U + V) (Complex.I • (U * W))).mulVecLin x =
          (U + V).mulVecLin (x ∘ Sum.inl) + (U * W).mulVecLin (Complex.I • (x ∘ Sum.inr)) := by
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          hcatMat_apply_inl, hcatMat_apply_inr, Matrix.smul_apply,
          Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
    · intro hy
      rw [Submodule.mem_sup] at hy
      rcases hy with ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩
      refine ⟨Sum.elim x₁ ((-Complex.I) • x₂), ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        hcatMat_apply_inl, hcatMat_apply_inr, Matrix.smul_apply,
        Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      calc Complex.I * (U * W) i j * (-Complex.I * x₂ j)
          = -(Complex.I * Complex.I) * ((U * W) i j * x₂ j) := by ring
        _ = (U * W) i j * x₂ j := by rw [Complex.I_mul_I]; ring
  set S := LinearMap.range (U + V).mulVecLin ⊔ LinearMap.range (U * W).mulVecLin
  let q : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) ⧸ S := S.mkQ
  let φ : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) ⧸ S := q.comp U.mulVecLin
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective S z
    have hy : y ∈ LinearMap.range (U + V).mulVecLin ⊔ LinearMap.range U.mulVecLin := by
      rw [htop]; trivial
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨y₁, hy₁, _, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    simp only [φ, q, LinearMap.comp_apply, map_add]
    have h0 : S.mkQ y₁ = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.mem_sup_left hy₁)
    rw [h0, zero_add]
  have hker_ge : LinearMap.range W.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    simp only [φ, q, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    refine Submodule.mem_sup_right ?_
    exact ⟨x, by simp [Matrix.mulVec_mulVec]⟩
  have hnull_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hrange_φ : Module.finrank ℂ (LinearMap.range φ) = Module.finrank ℂ ((Fin N → ℂ) ⧸ S) := by
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top]
  have hquot := Submodule.finrank_quotient_add_finrank S
  have hker_le : W.rank ≤ Module.finrank ℂ (LinearMap.ker φ) := Submodule.finrank_mono hker_ge
  have hS_eq : Module.finrank ℂ S = (hcatMat (U + V) (Complex.I • (U * W))).rank := by
    rw [← hrange_eq]; rfl
  rw [Module.finrank_pi, Fintype.card_fin] at hnull_φ hquot
  omega

/-- **Lemma 1 (`lem:rank`)**: For any graph `G` on `N` vertices, binary choices `ch`, and
`U, V ∈ ℂ^{N × N}` with `rank [U V] = N` and `rank V ≤ D`, there exists a binary setting `t`
such that `rank (U + V R(B(t))) ≥ N - δ(G, D)`. -/
theorem lemma1_binary_rank {N D : ℕ} (G : SimpleGraph (Fin N)) (ch : BinaryChoices G)
    (U V : Matrix (Fin N) (Fin N) ℂ)
    (hUV : (hcatMat U V).rank = N)
    (hV : V.rank ≤ D) :
    ∃ t : PhysicalIndex G → ℝ, IsBinarySetting ch t ∧
      N - cutPrelog G D ≤ (U + V * resolvent (physicalB t)).rank := by
  classical
  let k := Fintype.card (PhysicalIndex G)
  let eJ : Fin k ≃ PhysicalIndex G := (Fintype.equivFin (PhysicalIndex G)).symm
  let wC : Fin k → Fin N → ℂ := fun j i => (physicalVec (eJ j) i : ℂ)
  let u_vec : Fin k → Fin N → ℂ := fun j => Complex.I • U.mulVec (wC j)
  let a_ch : Fin k → ℂ := fun j => (ch.val0 (eJ j) : ℂ)
  let b_ch : Fin k → ℂ := fun j => (ch.val1 (eJ j) : ℂ)
  have hab : ∀ j, a_ch j ≠ b_ch j := fun j h =>
    ch.distinct (eJ j) (Complex.ofReal_injective h)
  obtain ⟨tC, X, htC, hrank_block⟩ := exists_binary_rank_ge (U + V) u_vec wC a_ch b_ch hab
  let t : PhysicalIndex G → ℝ := fun idx =>
    if tC (eJ.symm idx) = a_ch (eJ.symm idx) then ch.val0 idx else ch.val1 idx
  have ht_bin : IsBinarySetting ch t := by
    intro idx
    dsimp only [t]
    split_ifs <;> simp
  have htC_eq : ∀ j : Fin k, tC j = (t (eJ j) : ℂ) := by
    intro j
    dsimp only [t]
    rw [Equiv.symm_apply_apply]
    rcases htC j with h0 | h1
    · rw [if_pos h0]; exact h0
    · rw [if_neg (fun h => hab j (h.symm.trans h1))]; exact h1
  refine ⟨t, ht_bin, ?_⟩
  have hB_symm : (physicalB t).IsSymm := (physicalB_isGraphSymm t).1
  have hmul_eq : (U + V * resolvent (physicalB t)) *
      ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • ofRealMat (physicalB t)) =
      (U + V) + ∑ j : Fin k, tC j • Matrix.vecMulVec (u_vec j) (wC j) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc,
      resolvent_mul_one_add_I hB_symm, Matrix.mul_one, add_assoc,
      add_comm (U * (Complex.I • ofRealMat (physicalB t))) V, ← add_assoc]
    congr 1
    rw [mul_smul_comm]
    have hofReal : ofRealMat (physicalB t) =
        ∑ j : Fin k, (t (eJ j) : ℂ) • Matrix.vecMulVec (wC j) (wC j) := by
      ext r c
      simp only [ofRealMat, physicalB, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, wC]
      exact (Equiv.sum_comp eJ (fun idx =>
        (t idx : ℂ) * ((physicalVec idx r : ℂ) * (physicalVec idx c : ℂ)))).symm
    rw [hofReal, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htC_eq j]
    ext r c
    simp only [u_vec, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hrank_eq : (U + V * resolvent (physicalB t)).rank =
      ((U + V) + ∑ j : Fin k, tC j • Matrix.vecMulVec (u_vec j) (wC j)).rank := by
    rw [← hmul_eq]
    exact (Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_one_add_I_smul hB_symm)).symm
  rw [hrank_eq]
  refine le_trans ?_ hrank_block
  let WX : Matrix (Fin N) { j : Fin k // j ∈ X } ℂ := fun i j => wC j.1 i
  let WY : Matrix (Fin N) { j : Fin k // j ∉ X } ℂ := fun i j => wC j.1 i
  let a : ℕ := N - WX.rank
  let c : ℕ := N - WY.rank
  have hWX_le : WX.rank ≤ N := by simpa using Matrix.rank_le_card_height WX
  have hWY_le : WY.rank ≤ N := by simpa using Matrix.rank_le_card_height WY
  have hpb_eq : partitionBlock (U + V) u_vec wC X =
      Matrix.fromBlocks (U + V) (Complex.I • (U * WX)) WYᵀ 0 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change (Complex.I • U.mulVec (wC j.1)) i = (Complex.I • (U * WX)) i j
        rw [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
        rfl
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j => rfl
  rw [hpb_eq]
  -- Bound 1: `N - a ≤ rank M`
  have hb1 : N - a ≤ (Matrix.fromBlocks (U + V) (Complex.I • (U * WX)) WYᵀ 0).rank := by
    have htop_sub : (hcatMat (U + V) (Complex.I • (U * WX))).rank ≤
        (Matrix.fromBlocks (U + V) (Complex.I • (U * WX)) WYᵀ 0).rank := by
      let eR : Fin N → Fin N ⊕ { j : Fin k // j ∉ X } := Sum.inl
      have hsub : hcatMat (U + V) (Complex.I • (U * WX)) =
          (Matrix.fromBlocks (U + V) (Complex.I • (U * WX)) WYᵀ 0).submatrix eR id := by
        ext i j; cases j <;> rfl
      rw [hsub]
      exact Matrix.rank_submatrix_le _ eR id
    have hreindex_WX : WX.rank ≤ (hcatMat (U + V) (Complex.I • (U * WX))).rank := by
      let eqvX := Fintype.equivFin { j : Fin k // j ∈ X }
      let WX' : Matrix (Fin N) (Fin (Fintype.card { j : Fin k // j ∈ X })) ℂ :=
        WX.submatrix id eqvX.symm
      have h1 := rank_top_block_ge U V WX' hUV
      have hWX'_rank : WX'.rank = WX.rank := Matrix.rank_submatrix WX (Equiv.refl _) eqvX.symm
      have hcol_rank : (hcatMat (U + V) (Complex.I • (U * WX'))).rank =
          (hcatMat (U + V) (Complex.I • (U * WX))).rank := by
        let eqvC : Fin N ⊕ Fin (Fintype.card { j : Fin k // j ∈ X }) ≃
            Fin N ⊕ { j : Fin k // j ∈ X } := Equiv.sumCongr (Equiv.refl _) eqvX.symm
        have hmat : hcatMat (U + V) (Complex.I • (U * WX')) =
            (hcatMat (U + V) (Complex.I • (U * WX))).submatrix (Equiv.refl _) eqvC := by
          ext i j; cases j with
          | inl j => rfl
          | inr j => simp [WX', eqvC, Matrix.mul_apply]
        rw [hmat, Matrix.rank_submatrix]
      omega
    omega
  -- Bound 2: `N - c ≤ rank M`
  have hb2 : N - c ≤ (Matrix.fromBlocks (U + V) (Complex.I • (U * WX)) WYᵀ 0).rank := by
    have hsub : WYᵀ = (Matrix.fromBlocks (U + V) (Complex.I • (U * WX)) WYᵀ 0).submatrix
        Sum.inr Sum.inl := by ext i j; rfl
    have h1 : WYᵀ.rank ≤ (Matrix.fromBlocks (U + V) (Complex.I • (U * WX)) WYᵀ 0).rank := by
      rw [hsub]; exact Matrix.rank_submatrix_le _ Sum.inr Sum.inl
    rw [Matrix.rank_transpose] at h1
    omega
  -- Bound 3: `2 * N - a - c - D ≤ rank M`
  have hb3 : 2 * N - a - c - D ≤ (Matrix.fromBlocks (U + V) (Complex.I • (U * WX)) WYᵀ 0).rank := by
    let eqvX := Fintype.equivFin { j : Fin k // j ∈ X }
    let eqvY := Fintype.equivFin { j : Fin k // j ∉ X }
    let WX' := WX.submatrix id eqvX.symm
    let WY' := WY.submatrix id eqvY.symm
    have h3 := rank_fromBlocks_zero₂₂_ge (U + V) (Complex.I • (U * WX')) WY'ᵀ
    have hmat_eq : Matrix.fromBlocks (U + V) (Complex.I • (U * WX')) WY'ᵀ 0 =
        (Matrix.fromBlocks (U + V) (Complex.I • (U * WX)) WYᵀ 0).submatrix
          (Equiv.sumCongr (Equiv.refl _) eqvY.symm)
          (Equiv.sumCongr (Equiv.refl _) eqvX.symm) := by
      ext i j
      cases i <;> cases j <;> simp [WX', WY', Matrix.mul_apply]
    rw [hmat_eq, Matrix.rank_submatrix] at h3
    have hI : (Complex.I • (U * WX')).rank = (U * WX').rank :=
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero Complex.I_ne_zero)
    have hUWX : U.rank + WX'.rank ≤ N + (U * WX').rank := by
      have := Matrix.rank_mul_ge U WX'
      simpa [add_comm] using this
    have hU_ge : N - D ≤ U.rank := by
      have hUV_le : (hcatMat U V).rank ≤ U.rank + V.rank := by
        have hsplit : hcatMat U V = hcatMat U 0 + hcatMat 0 V := by
          ext i j; cases j <;> simp
        rw [hsplit]
        refine le_trans (rank_add_le_of_field _ _) ?_
        have h1 : (hcatMat U (0 : Matrix (Fin N) (Fin N) ℂ)).rank ≤ U.rank := by
          rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
          refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
          rintro _ ⟨j, rfl⟩
          cases j with
          | inl j => exact Submodule.subset_span ⟨j, rfl⟩
          | inr j =>
            have : (hcatMat U (0 : Matrix (Fin N) (Fin N) ℂ)).col (Sum.inr j) = 0 := by ext i; simp
            rw [this]; exact Submodule.zero_mem _
        have h2 : (hcatMat (0 : Matrix (Fin N) (Fin N) ℂ) V).rank ≤ V.rank := by
          rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
          refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
          rintro _ ⟨j, rfl⟩
          cases j with
          | inl j =>
            have : (hcatMat (0 : Matrix (Fin N) (Fin N) ℂ) V).col (Sum.inl j) = 0 := by ext i; simp
            rw [this]; exact Submodule.zero_mem _
          | inr j => exact Submodule.subset_span ⟨j, rfl⟩
        omega
      omega
    have hWX'_eq : WX'.rank = WX.rank := Matrix.rank_submatrix WX (Equiv.refl _) eqvX.symm
    have hWY'_eq : WY'ᵀ.rank = WY.rank := by
      rw [Matrix.rank_transpose]
      exact Matrix.rank_submatrix WY (Equiv.refl _) eqvY.symm
    omega
  -- Cut extraction
  let A : Finset (Fin N) :=
    Finset.univ.filter (fun v : Fin N => ∃ x : Fin N → ℂ, WXᵀ.mulVec x = 0 ∧ x v ≠ 0)
  let C : Finset (Fin N) :=
    Finset.univ.filter (fun v : Fin N => ∃ y : Fin N → ℂ, WYᵀ.mulVec y = 0 ∧ y v ≠ 0)
  let S : Finset (Fin N) := Finset.univ \ (A ∪ C)
  have ha_le : a ≤ A.card := by
    let res : LinearMap.ker WXᵀ.mulVecLin →ₗ[ℂ] (A → ℂ) :=
      { toFun := fun x v => x.1 v.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hres_inj : Function.Injective res := by
      intro x₁ x₂ h
      apply Subtype.ext
      ext v
      by_cases hv : v ∈ A
      · exact congrFun h ⟨v, hv⟩
      · have hx1 : x₁.1 v = 0 := by
          by_contra hne
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨x₁.1, x₁.2, hne⟩⟩)
        have hx2 : x₂.1 v = 0 := by
          by_contra hne
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨x₂.1, x₂.2, hne⟩⟩)
        rw [hx1, hx2]
    have hle := LinearMap.finrank_le_finrank_of_injective hres_inj
    have hnull := LinearMap.finrank_range_add_finrank_ker WXᵀ.mulVecLin
    have hr : Module.finrank ℂ (LinearMap.range WXᵀ.mulVecLin) = WX.rank := by
      change WXᵀ.rank = WX.rank; exact Matrix.rank_transpose WX
    rw [Module.finrank_pi, Fintype.card_fin] at hnull
    rw [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  have hc_le : c ≤ C.card := by
    let res : LinearMap.ker WYᵀ.mulVecLin →ₗ[ℂ] (C → ℂ) :=
      { toFun := fun y v => y.1 v.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hres_inj : Function.Injective res := by
      intro y₁ y₂ h
      apply Subtype.ext
      ext v
      by_cases hv : v ∈ C
      · exact congrFun h ⟨v, hv⟩
      · have hy1 : y₁.1 v = 0 := by
          by_contra hne
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨y₁.1, y₁.2, hne⟩⟩)
        have hy2 : y₂.1 v = 0 := by
          by_contra hne
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨y₂.1, y₂.2, hne⟩⟩)
        rw [hy1, hy2]
    have hle := LinearMap.finrank_le_finrank_of_injective hres_inj
    have hnull := LinearMap.finrank_range_add_finrank_ker WYᵀ.mulVecLin
    have hr : Module.finrank ℂ (LinearMap.range WYᵀ.mulVecLin) = WY.rank := by
      change WYᵀ.rank = WY.rank; exact Matrix.rank_transpose WY
    rw [Module.finrank_pi, Fintype.card_fin] at hnull
    rw [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  have hAC_disj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro v hvA hvC
    simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvC
    let idx := eJ.symm (Sum.inl v)
    by_cases hmem : idx ∈ X
    · obtain ⟨x, hx0, hxv⟩ := hvA
      have hdot : ∑ i : Fin N, (physicalVec (G := G) (Sum.inl v) i : ℂ) * x i = 0 := by
        have h0 := congrFun hx0 ⟨idx, hmem⟩
        rw [Matrix.mulVec, dotProduct] at h0
        simp only [Matrix.transpose_apply, Pi.zero_apply] at h0
        simpa [WX, wC, idx] using h0
      have hsum : (∑ i : Fin N, (physicalVec (G := G) (Sum.inl v) i : ℂ) * x i) = x v := by
        rw [Finset.sum_eq_single v]
        · simp [physicalVec]
        · intro b _ hbv; simp [physicalVec, Pi.single_apply, hbv]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [hsum] at hdot
      exact hxv hdot
    · obtain ⟨y, hy0, hyv⟩ := hvC
      have hdot : ∑ i : Fin N, (physicalVec (G := G) (Sum.inl v) i : ℂ) * y i = 0 := by
        have h0 := congrFun hy0 ⟨idx, hmem⟩
        rw [Matrix.mulVec, dotProduct] at h0
        simp only [Matrix.transpose_apply, Pi.zero_apply] at h0
        simpa [WY, wC, idx] using h0
      have hsum : (∑ i : Fin N, (physicalVec (G := G) (Sum.inl v) i : ℂ) * y i) = y v := by
        rw [Finset.sum_eq_single v]
        · simp [physicalVec]
        · intro b _ hbv; simp [physicalVec, Pi.single_apply, hbv]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [hsum] at hdot
      exact hyv hdot
  have hno_edge : ∀ u ∈ A, ∀ v ∈ C, ¬ G.Adj u v := by
    intro u huA v hvC hadj
    have hne : u ≠ v := G.ne_of_adj hadj
    let e : OrientedEdge G :=
      if hlt : u < v then ⟨(u, v), hlt, hadj⟩
      else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, hadj.symm⟩
    let idx := eJ.symm (Sum.inr e)
    have heq_of_orth : ∀ z : Fin N → ℂ,
        (∑ i : Fin N, (physicalVec (Sum.inr e) i : ℂ) * z i) = 0 → z u = z v := by
      intro z hz
      have hsum : (∑ i : Fin N, (physicalVec (Sum.inr e) i : ℂ) * z i) =
          z e.1.1 - z e.1.2 := by
        simp only [physicalVec, Pi.sub_apply, Pi.single_apply, Complex.ofReal_sub, sub_mul,
          Finset.sum_sub_distrib]
        have h1 : ∀ a : Fin N, (∑ i : Fin N, (↑(if i = a then (1 : ℝ) else 0) : ℂ) * z i) = z a := by
          intro a
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [hba]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [h1, h1]
      rw [hsum] at hz
      have he12 : z e.1.1 = z e.1.2 := sub_eq_zero.mp hz
      dsimp only [e] at he12
      split_ifs at he12
      · exact he12
      · exact he12.symm
    by_cases hmem : idx ∈ X
    · obtain ⟨x, hx0, hxu⟩ := (Finset.mem_filter.mp huA).2
      have hdot : ∑ i : Fin N, (physicalVec (Sum.inr e) i : ℂ) * x i = 0 := by
        have h0 := congrFun hx0 ⟨idx, hmem⟩
        rw [Matrix.mulVec, dotProduct] at h0
        simp only [Matrix.transpose_apply, Pi.zero_apply] at h0
        simpa [WX, wC, idx] using h0
      have hxv : x v ≠ 0 := by rw [← heq_of_orth x hdot]; exact hxu
      have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨x, hx0, hxv⟩⟩
      exact Finset.disjoint_left.mp hAC_disj hvA hvC
    · obtain ⟨y, hy0, hyv⟩ := (Finset.mem_filter.mp hvC).2
      have hdot : ∑ i : Fin N, (physicalVec (Sum.inr e) i : ℂ) * y i = 0 := by
        have h0 := congrFun hy0 ⟨idx, hmem⟩
        rw [Matrix.mulVec, dotProduct] at h0
        simp only [Matrix.transpose_apply, Pi.zero_apply] at h0
        simpa [WY, wC, idx] using h0
      have hyu : y u ≠ 0 := by rw [heq_of_orth y hdot]; exact hyv
      have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨y, hy0, hyu⟩⟩
      exact Finset.disjoint_left.mp hAC_disj huA huC
  have hpart : IsCutPartition G A S C := by
    refine ⟨?_, hAC_disj, ?_, ?_, hno_edge⟩
    · exact Finset.disjoint_left.mpr fun x hx hS =>
        (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_left C hx)
    · exact Finset.disjoint_left.mpr fun x hS hx =>
        (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_right A hx)
    · ext v; simp [S]; tauto
  have hS_card : S.card ≤ N - a - c := by
    have hcard : S.card = N - (A ∪ C).card := by
      simp [S, Finset.card_sdiff]
    have hAC_card : (A ∪ C).card = A.card + C.card := Finset.card_union_of_disjoint hAC_disj
    omega
  have hcut_le : cutVal D A S C ≤ cutPrelog G D := by
    refine le_csSup ?_ ⟨A, S, C, hpart, rfl⟩
    refine ⟨D, ?_⟩
    rintro _ ⟨A', S', C', _, rfl⟩
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Nat.sub_le _ _))
  have hval_ge : min a (min c (D - (N - a - c))) ≤ cutVal D A S C := by
    unfold cutVal
    exact min_le_min ha_le (min_le_min hc_le (Nat.sub_le_sub_left hS_card D))
  have hdelta : min a (min c (D - (N - a - c))) ≤ cutPrelog G D := le_trans hval_ge hcut_le
  rw [min_le_iff, min_le_iff] at hdelta
  have hac : a + c ≤ N := by
    have h1 := Finset.card_le_univ (A ∪ C)
    rw [Finset.card_union_of_disjoint hAC_disj, Fintype.card_fin] at h1
    omega
  set M_blk := Matrix.fromBlocks (U + V) (Complex.I • (U * WX)) WYᵀ 0
  have hb1' : N - a ≤ M_blk.rank := hb1
  have hb2' : N - c ≤ M_blk.rank := hb2
  have hb3' : 2 * N - a - c - D ≤ M_blk.rank := hb3
  rcases hdelta with h | h | h <;> omega

end InfoTheory.PaperProofs.RisConnectivity
