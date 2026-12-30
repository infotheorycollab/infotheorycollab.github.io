import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-!
# Core Definitions for Higher-Order MDS(3) Codes and Interpolation

Defines `IsMdsL`, `IsMds3`, `IsMds`, `qStar`, column brackets `[X, S]`, homogeneous polynomial
evaluation `homogEval`, and invariance properties (column scaling, injective puncturing, invertible
linear maps, and field extensions).
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.HigherOrderMds3Bounds

universe u v

section CoreDefs

variable {F : Type u} [Field F] {k n : ℕ}

/-- Column span `V_A = span_F {g_j : j ∈ A} ⊆ F^k`. -/
def colSpan (g : Fin n → Fin k → F) (A : Finset (Fin n)) : Submodule F (Fin k → F) :=
  Submodule.span F (g '' (A : Set (Fin n)))

/-- Function field `F(z_{ij})` of a generic `k × n` matrix of indeterminates. -/
abbrev GenericField (F : Type u) [Field F] (k n : ℕ) :=
  FractionRing (MvPolynomial (Fin k × Fin n) F)

/-- Column `j` of the generic `k × n` matrix `Z = (z_{ij})` over `F(z_{ij})`. -/
noncomputable def genericCol (F : Type u) [Field F] (k n : ℕ) (j : Fin n) :
    Fin k → GenericField F k n :=
  fun i => algebraMap (MvPolynomial (Fin k × Fin n) F) (GenericField F k n)
    (MvPolynomial.X (i, j))

/-- A matrix with columns `g : Fin n → Fin k → F` generates an `MDS(ℓ)` code if every
`ℓ`-tuple of subsets of cardinality at most `k` has the same column-span intersection dimension
as the generic `k × n` matrix over `F(z_{ij})`. -/
def IsMdsL (ℓ : ℕ) (g : Fin n → Fin k → F) : Prop :=
  ∀ A : Fin ℓ → Finset (Fin n),
    (∀ i, (A i).card ≤ k) →
    Module.finrank F (⨅ i, colSpan g (A i) : Submodule F (Fin k → F)) =
      Module.finrank (GenericField F k n)
        (⨅ i, colSpan (genericCol F k n) (A i) :
          Submodule (GenericField F k n) (Fin k → GenericField F k n))

/-- Third-order MDS (`MDS(3)`) predicate. -/
def IsMds3 (g : Fin n → Fin k → F) : Prop :=
  IsMdsL 3 g

/-- Ordinary MDS predicate: every `k` columns are linearly independent. -/
def IsMds (g : Fin n → Fin k → F) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → LinearIndependent F (fun s : S => g s.1)

/-- Minimum field size `q*(n, k, ℓ)` for which an `[n, k]_q` `MDS(ℓ)` code exists. -/
noncomputable def qStar (n k ℓ : ℕ) : ℕ :=
  sInf {q : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F),
    Fintype.card F = q ∧ ∃ g : Fin n → Fin k → F, IsMdsL ℓ g}

/-- Ordered `k × k` matrix whose 0-th column is `X` and remaining `k - 1` columns are `g_s`
for `s ∈ S` in increasing order. -/
def bracketMatrix (g : Fin n → Fin k → F) (X : Fin k → F)
    (S : Finset (Fin n)) (hS : S.card = k - 1) : Matrix (Fin k) (Fin k) F :=
  fun i j =>
    if h0 : j.1 = 0 then X i
    else g (S.orderEmbOfFin hS ⟨j.1 - 1, by omega⟩) i

/-- Column bracket `[X, S] = det(X, g_{s_1}, ..., g_{s_{k-1}})` for `|S| = k - 1`. -/
def bracket (g : Fin n → Fin k → F) (X : Fin k → F)
    (S : Finset (Fin n)) (hS : S.card = k - 1) : F :=
  (bracketMatrix g X S hS).det

end CoreDefs

section FieldHomLinearAlgebra

private theorem det_ne_zero_of_li_rows {F : Type u} [Field F] {m : ℕ}
    (B : Matrix (Fin m) (Fin m) F) (hB : LinearIndependent F B.row) :
    B.det ≠ 0 := by
  intro h0
  have hnot_inj : ¬ Function.Injective B.transpose.mulVecLin := fun hinj => by
    have hbij : Function.Bijective B.transpose.mulVecLin :=
      ⟨hinj, (LinearMap.injective_iff_surjective (f := B.transpose.mulVecLin)).mp hinj⟩
    let e := LinearEquiv.ofBijective B.transpose.mulVecLin hbij
    let Binv : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : B.transpose * Binv = 1 := by
      apply LinearMap.toMatrix'.symm.injective
      apply LinearMap.ext; intro x; ext i
      have h1 : (LinearMap.toMatrix'.symm (B.transpose * Binv)) x i =
          (B.transpose.mulVecLin (e.symm x)) i := by
        change ((B.transpose * Binv).mulVec x) i = (B.transpose.mulVec (e.symm x)) i
        rw [← Matrix.mulVec_mulVec]
        congr 1
        simp [Binv, LinearMap.toMatrix'_mulVec]
      rw [h1]
      change (e (e.symm x)) i = (LinearMap.toMatrix'.symm 1) x i
      rw [e.apply_symm_apply]
      simp
    have hdet1 : (B.transpose * Binv).det = 1 := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  have hne : LinearMap.ker B.transpose.mulVecLin ≠ ⊥ := by
    intro hbot
    exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hsum : ∑ i : Fin m, v i • B.row i = 0 := by
    ext j
    have hj := congrFun hv_mem j
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.zero_apply] at hj ⊢
    rw [Finset.sum_apply]
    convert hj using 1
    refine Finset.sum_congr rfl fun i _ => by simp [Matrix.row_apply, mul_comm]
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hB v hsum))

private theorem det_ne_zero_of_li_cols {F : Type u} [Field F] {m : ℕ}
    (B : Matrix (Fin m) (Fin m) F) (hB : LinearIndependent F B.col) :
    B.det ≠ 0 := by
  rw [← Matrix.det_transpose]
  exact det_ne_zero_of_li_rows B.transpose hB

private theorem exists_fin_basis_cols {F : Type u} [Field F]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β F) :
    ∃ cols : Fin M.rank → β, LinearIndependent F (fun r => M.col (cols r)) := by
  classical
  have hspan : Submodule.span F (Set.range M.col) = LinearMap.range M.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec_single, Matrix.col_apply]⟩
    · rintro _ ⟨x, rfl⟩
      have hx : M.mulVecLin x = ∑ j : β, x j • M.col j := by
        ext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
      rw [hx]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range M.col)
  have hs_fin : s.Finite := (Set.finite_range M.col).subset hs_sub
  letI : Fintype s := hs_fin.fintype
  have hs_card : Fintype.card s = M.rank := by
    have h1 := finrank_span_eq_card (R := F) hs_li
    have hsr : Submodule.span F (Set.range ((↑) : s → α → F)) = LinearMap.range M.mulVecLin := by
      simpa using (hs_span.trans hspan)
    rw [hsr] at h1
    exact h1.symm
  let e : s ≃ Fin M.rank := Fintype.equivFinOfCardEq hs_card
  have hex : ∀ r : Fin M.rank, ∃ j : β, M.col j = (e.symm r).1 := fun r =>
    hs_sub (e.symm r).2
  choose cols hcols using hex
  refine ⟨cols, ?_⟩
  have hfun : (fun r => M.col (cols r)) = (fun r => (e.symm r).1) := funext hcols
  rw [hfun]
  exact hs_li.comp e.symm e.symm.injective

private theorem rank_mapMatrix_le {F : Type u} {K : Type v} [Field F] [Field K] (φ : F →+* K)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β F) :
    (M.map φ).rank ≤ M.rank := by
  classical
  let b := Module.finBasis F (LinearMap.range M.mulVecLin)
  let r := Module.finrank F (LinearMap.range M.mulVecLin)
  have hb_eq : ∀ j : β, ∃ c : Fin r → F,
      M.col j = ∑ t : Fin r, c t • (b t).1 := fun j => by
    have hmem : M.col j ∈ LinearMap.range M.mulVecLin :=
      ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec_single, Matrix.col_apply]⟩
    refine ⟨fun t => b.repr ⟨M.col j, hmem⟩ t, ?_⟩
    have h := congrArg Subtype.val (b.sum_repr ⟨M.col j, hmem⟩)
    rw [Submodule.coe_sum] at h
    simpa only [Submodule.coe_smul_of_tower] using h.symm
  choose coeff hcoeff using hb_eq
  let v : Fin r → (α → K) := fun t i => φ ((b t).1 i)
  have hsub : LinearMap.range (M.map φ).mulVecLin ≤ Submodule.span K (Set.range v) := by
    rintro _ ⟨x, rfl⟩
    have hcol : ∀ j : β, (M.map φ).col j ∈ Submodule.span K (Set.range v) := fun j => by
      have heq : (M.map φ).col j = ∑ t : Fin r, φ (coeff j t) • v t := by
        ext i
        have hi := congrFun (hcoeff j) i
        simp only [Matrix.col_apply, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, v] at hi ⊢
        rw [hi, map_sum]
        refine Finset.sum_congr rfl fun t _ => by simp [map_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have hx : (M.map φ).mulVecLin x = ∑ j : β, x j • (M.map φ).col j := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
    rw [hx]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcol j)
  calc (M.map φ).rank
      = Module.finrank K (LinearMap.range (M.map φ).mulVecLin) := rfl
    _ ≤ Module.finrank K (Submodule.span K (Set.range v)) := Submodule.finrank_mono hsub
    _ ≤ Fintype.card (Fin r) := by
        have h := finrank_span_le_card (R := K) (Set.range v)
        refine h.trans ?_
        have hcard : (Set.range v).toFinset = Finset.univ.image v := by
          ext x; simp
        rw [hcard]
        exact Finset.card_image_le.trans (by simp)
    _ = M.rank := Fintype.card_fin r

/-- A field homomorphism preserves the rank of any finite matrix. -/
theorem rank_mapMatrix_eq {F : Type u} {K : Type v} [Field F] [Field K] (φ : F →+* K)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β F) :
    (M.map φ).rank = M.rank := by
  classical
  have hge : M.rank ≤ (M.map φ).rank := by
    obtain ⟨cols, hcols⟩ := exists_fin_basis_cols M
    let S : Matrix α (Fin M.rank) F := fun i r => M i (cols r)
    have hS_rank : S.rank = M.rank := by
      rw [Matrix.rank]
      have hspan : LinearMap.range S.mulVecLin =
          Submodule.span F (Set.range (fun r => M.col (cols r))) := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          have hx : S.mulVecLin x = ∑ r : Fin M.rank, x r • M.col (cols r) := by
            ext i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
            change ∑ c : Fin M.rank, M i (cols c) * x c = ∑ c : Fin M.rank, x c * M i (cols c)
            exact Finset.sum_congr rfl fun c _ => mul_comm _ _
          rw [hx]
          exact Submodule.sum_mem _ fun r _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          exact ⟨Pi.single r 1, by
            ext i
            change (S.mulVec (Pi.single r 1)) i = M i (cols r)
            rw [Matrix.mulVec_single]; simp [S]; rfl⟩
      rw [hspan, finrank_span_eq_card hcols, Fintype.card_fin]
    have hSt_rank : S.transpose.rank = M.rank := by
      rw [Matrix.rank_transpose, hS_rank]
    obtain ⟨rows', hrows'⟩ := exists_fin_basis_cols S.transpose
    let rows : Fin M.rank → α := fun r => rows' (finCongr hSt_rank.symm r)
    let B : Matrix (Fin M.rank) (Fin M.rank) F := fun i j => M (rows i) (cols j)
    have hB_li : LinearIndependent F B.row := by
      have hfun : B.row = (fun r => S.transpose.col (rows' (finCongr hSt_rank.symm r))) := by
        ext i j; rfl
      rw [hfun]
      exact hrows'.comp (finCongr hSt_rank.symm) (finCongr hSt_rank.symm).injective
    have hB_det : B.det ≠ 0 := det_ne_zero_of_li_rows B hB_li
    have hφB_det : (B.map φ).det ≠ 0 := by
      rw [show B.map φ = φ.mapMatrix B from rfl, ← RingHom.map_det]
      exact (map_ne_zero φ).mpr hB_det
    have hφB_li_cols : LinearIndependent K (B.map φ).col :=
      Matrix.linearIndependent_cols_of_det_ne_zero hφB_det
    have hφcols_li : LinearIndependent K (fun j : Fin M.rank => (M.map φ).col (cols j)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hφB_li_cols c
      ext i
      have hi := congrFun hc (rows i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.col_apply, Matrix.map_apply, B] at hi ⊢
      exact hi
    have hsub : Submodule.span K (Set.range (fun j : Fin M.rank => (M.map φ).col (cols j))) ≤
        LinearMap.range (M.map φ).mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single (cols j) 1, by ext i; simp [Matrix.mulVec_single, Matrix.col_apply]⟩
    calc M.rank
        = Fintype.card (Fin M.rank) := (Fintype.card_fin _).symm
      _ = Module.finrank K
            (Submodule.span K (Set.range (fun j : Fin M.rank => (M.map φ).col (cols j)))) :=
          (finrank_span_eq_card hφcols_li).symm
      _ ≤ Module.finrank K (LinearMap.range (M.map φ).mulVecLin) :=
          Submodule.finrank_mono hsub
      _ = (M.map φ).rank := rfl
  exact le_antisymm (rank_mapMatrix_le φ M) hge

end FieldHomLinearAlgebra

section BasicInvariance

variable {F : Type u} [Field F] {k n m ℓ : ℕ}

/-- `colSpan g ∅ = ⊥`. -/
@[simp] theorem colSpan_empty (g : Fin n → Fin k → F) : colSpan g ∅ = ⊥ := by
  simp [colSpan]

/-- `g j ∈ colSpan g A` whenever `j ∈ A`. -/
theorem mem_colSpan_of_mem (g : Fin n → Fin k → F) {A : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ A) : g j ∈ colSpan g A :=
  Submodule.subset_span ⟨j, hj, rfl⟩

/-- `colSpan g A ≤ colSpan g B` whenever `A ⊆ B`. -/
theorem colSpan_mono (g : Fin n → Fin k → F) {A B : Finset (Fin n)} (h : A ⊆ B) :
    colSpan g A ≤ colSpan g B :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

/-- `finrank (colSpan g A) ≤ A.card`. -/
theorem finrank_colSpan_le (g : Fin n → Fin k → F) (A : Finset (Fin n)) :
    Module.finrank F (colSpan g A) ≤ A.card := by
  classical
  have h := finrank_span_le_card (R := F) (g '' (A : Set (Fin n)))
  calc Module.finrank F (colSpan g A)
      ≤ (g '' (A : Set (Fin n))).toFinset.card := h
    _ = (A.image g).card := by simp
    _ ≤ A.card := Finset.card_image_le

/-- If `g` restricted to `A` is linearly independent, then `finrank (colSpan g A) = A.card`. -/
theorem finrank_colSpan_eq_card_of_linearIndependent (g : Fin n → Fin k → F)
    {A : Finset (Fin n)} (hli : LinearIndependent F (fun s : A => g s.1)) :
    Module.finrank F (colSpan g A) = A.card := by
  have heq : (g '' (A : Set (Fin n))) = Set.range (fun s : A => g s.1) := by
    ext x; simp
  rw [colSpan, heq, finrank_span_eq_card hli, Fintype.card_coe]

/-- Linearly independent subset of an MDS column set (size `≤ k`). -/
theorem isMds_linearIndependent_of_le (g : Fin n → Fin k → F) (hmds : IsMds g)
    (hn : k ≤ n) {A : Finset (Fin n)} (hA : A.card ≤ k) :
    LinearIndependent F (fun s : A => g s.1) := by
  obtain ⟨B, hAB, hBcard⟩ := Finset.exists_superset_card_eq hA (by simpa using hn)
  have hBli := hmds B hBcard
  let incl : A → B := fun s => ⟨s.1, hAB s.2⟩
  have hinj : Function.Injective incl := fun a b h =>
    Subtype.ext (by simpa [incl] using congrArg Subtype.val h)
  exact hBli.comp incl hinj

/-- If `g` is MDS and `k ≤ n`, every `k`-subset spans `F^k`. -/
theorem isMds_colSpan_eq_top (g : Fin n → Fin k → F) (hmds : IsMds g)
    {A : Finset (Fin n)} (hA : A.card = k) :
    colSpan g A = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_colSpan_eq_card_of_linearIndependent g (hmds A hA), hA, Module.finrank_pi_fintype]
  simp

private theorem transpose_updateCol_eq (M : Matrix (Fin k) (Fin k) F) (j : Fin k) (v : Fin k → F) :
    (Matrix.updateCol M j v).transpose = Matrix.updateRow M.transpose j v := by
  ext a b
  by_cases ha : a = j
  · subst ha; simp [Matrix.updateCol_self, Matrix.updateRow_self]
  · simp [Matrix.updateCol_ne ha, Matrix.updateRow_ne ha]

/-- Bracket as a linear functional of its first argument `X`. -/
def bracketLinearMap (g : Fin n → Fin k → F) (S : Finset (Fin n)) (hS : S.card = k - 1)
    (hk : 1 ≤ k) : (Fin k → F) →ₗ[F] F where
  toFun X := bracket g X S hS
  map_add' X Y := by
    unfold bracket
    let M : Matrix (Fin k) (Fin k) F := bracketMatrix g X S hS
    have heq : bracketMatrix g (X + Y) S hS = Matrix.updateCol M ⟨0, by omega⟩ (X + Y) := by
      ext i j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp [bracketMatrix]
      · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp [bracketMatrix, M, Matrix.updateCol_ne hj, hj0]
    have hX : bracketMatrix g X S hS = Matrix.updateCol M ⟨0, by omega⟩ X := by
      ext i j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp [bracketMatrix]
      · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp [bracketMatrix, M, Matrix.updateCol_ne hj, hj0]
    have hY : bracketMatrix g Y S hS = Matrix.updateCol M ⟨0, by omega⟩ Y := by
      ext i j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp [bracketMatrix]
      · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp [bracketMatrix, M, Matrix.updateCol_ne hj, hj0]
    rw [heq, hX, hY, ← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.updateCol M _ X),
      ← Matrix.det_transpose (Matrix.updateCol M _ Y),
      transpose_updateCol_eq, transpose_updateCol_eq, transpose_updateCol_eq]
    exact Matrix.det_updateRow_add M.transpose ⟨0, by omega⟩ X Y
  map_smul' c X := by
    unfold bracket
    simp only [RingHom.id_apply, smul_eq_mul]
    let M : Matrix (Fin k) (Fin k) F := bracketMatrix g X S hS
    have heq : bracketMatrix g (c • X) S hS = Matrix.updateCol M ⟨0, by omega⟩ (c • X) := by
      ext i j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp [bracketMatrix]
      · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp [bracketMatrix, M, Matrix.updateCol_ne hj, hj0]
    have hX : bracketMatrix g X S hS = Matrix.updateCol M ⟨0, by omega⟩ X := by
      ext i j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp [bracketMatrix]
      · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp [bracketMatrix, M, Matrix.updateCol_ne hj, hj0]
    rw [heq, hX, ← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.updateCol M _ X),
      transpose_updateCol_eq, transpose_updateCol_eq]
    exact Matrix.det_updateRow_smul M.transpose ⟨0, by omega⟩ c X

/-- Bracket vanishes when `X = g s` for `s ∈ S`. -/
theorem bracket_self_mem (g : Fin n → Fin k → F) {S : Finset (Fin n)} (hS : S.card = k - 1)
    {s : Fin n} (hs : s ∈ S) (hk : 1 ≤ k) : bracket g (g s) S hS = 0 := by
  unfold bracket
  let e := S.orderEmbOfFin hS
  have hs_range : s ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]; exact hs
  obtain ⟨r, hr⟩ := hs_range
  apply Matrix.det_zero_of_column_eq (i := ⟨0, by omega⟩) (j := ⟨r.1 + 1, by omega⟩)
  · simp [Fin.ext_iff]
  · intro i
    simp [bracketMatrix, e, hr]

/-- Bracket vanishes whenever `X ∈ colSpan g S`. -/
theorem bracket_eq_zero_of_mem_colSpan (g : Fin n → Fin k → F) {S : Finset (Fin n)}
    (hS : S.card = k - 1) {X : Fin k → F} (hX : X ∈ colSpan g S) (hk : 1 ≤ k) :
    bracket g X S hS = 0 := by
  have hle : colSpan g S ≤ LinearMap.ker (bracketLinearMap g S hS hk) := by
    rw [colSpan, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact bracket_self_mem g hS hs hk
  exact hle hX

/-- Bracket of `X` with `S` is nonzero iff the columns `(X, g_s : s ∈ S)` are linearly independent. -/
theorem bracket_ne_zero_iff_linearIndependent (g : Fin n → Fin k → F) {S : Finset (Fin n)}
    (hS : S.card = k - 1) (X : Fin k → F) :
    bracket g X S hS ≠ 0 ↔ LinearIndependent F (fun j : Fin k => (bracketMatrix g X S hS).col j) := by
  constructor
  · intro hdet
    exact Matrix.linearIndependent_cols_of_det_ne_zero hdet
  · intro hli
    exact det_ne_zero_of_li_cols (bracketMatrix g X S hS) hli

/-- For an MDS code with `k ≤ n`, `[g_A, S] ≠ 0` whenever `A ∉ S` and `|S| = k - 1`. -/
theorem bracket_ne_zero_of_isMds (g : Fin n → Fin k → F) (hmds : IsMds g)
    (hk : 1 ≤ k) {S : Finset (Fin n)} (hS : S.card = k - 1) {A : Fin n} (hA : A ∉ S) :
    bracket g (g A) S hS ≠ 0 := by
  rw [bracket_ne_zero_iff_linearIndependent]
  let idx : Fin k → ↥(insert A S) := fun j =>
    if h0 : j.1 = 0 then ⟨A, Finset.mem_insert_self A S⟩
    else ⟨S.orderEmbOfFin hS ⟨j.1 - 1, by omega⟩,
      Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem S hS _)⟩
  have hinj : Function.Injective idx := by
    intro j1 j2 heq
    have hval := congrArg Subtype.val heq
    by_cases h1 : j1.1 = 0 <;> by_cases h2 : j2.1 = 0
    · exact Fin.ext (by omega)
    · exfalso
      simp only [idx, dif_pos h1, dif_neg h2] at hval
      exact hA (hval ▸ Finset.orderEmbOfFin_mem S hS _)
    · exfalso
      simp only [idx, dif_neg h1, dif_pos h2] at hval
      exact hA (hval.symm ▸ Finset.orderEmbOfFin_mem S hS _)
    · simp only [idx, dif_neg h1, dif_neg h2] at hval
      have hfin := (S.orderEmbOfFin hS).injective hval
      have hv : j1.1 - 1 = j2.1 - 1 := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hcard : (insert A S).card = k := by rw [Finset.card_insert_of_notMem hA, hS]; omega
  have hli := (hmds (insert A S) hcard).comp idx hinj
  convert hli using 1
  ext j i
  by_cases h0 : j.1 = 0
  · simp [bracketMatrix, Matrix.col_apply, idx, h0]
  · simp [bracketMatrix, Matrix.col_apply, idx, h0]

/-- If `g_s` (`s ∈ S`) are linearly independent and `|S| = k - 1`, then
`bracket g X S hS = 0 ↔ X ∈ colSpan g S`. -/
theorem bracket_eq_zero_iff_mem_colSpan (g : Fin n → Fin k → F) {S : Finset (Fin n)}
    (hS : S.card = k - 1) (hk : 1 ≤ k)
    (hli : LinearIndependent F (fun s : S => g s.1)) (X : Fin k → F) :
    bracket g X S hS = 0 ↔ X ∈ colSpan g S := by
  constructor
  · intro hzero
    by_contra hnot
    apply (bracket_ne_zero_iff_linearIndependent g hS X).mpr _ hzero
    have hli_tail : LinearIndependent F (fun j : Fin (k - 1) => g (S.orderEmbOfFin hS j)) := by
      let f : Fin (k - 1) → S := fun j => ⟨S.orderEmbOfFin hS j, Finset.orderEmbOfFin_mem S hS j⟩
      have hf : Function.Injective f := fun a b h =>
        (S.orderEmbOfFin hS).injective (congrArg Subtype.val h)
      exact hli.comp f hf
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : c ⟨0, by omega⟩ • X +
        ∑ j : Fin (k - 1), c ⟨j.1 + 1, by omega⟩ • g (S.orderEmbOfFin hS j) = 0 := by
      let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by omega)
      have hsum : ∑ j : Fin ((k - 1) + 1), c (e j) • (bracketMatrix g X S hS).col (e j) = 0 := by
        rw [Equiv.sum_comp e (fun j => c j • (bracketMatrix g X S hS).col j)]
        exact hc
      rw [Fin.sum_univ_succ] at hsum
      have h0 : (bracketMatrix g X S hS).col (e 0) = X := by
        ext i; simp [bracketMatrix, e, Matrix.col_apply]
      have hsucc : ∀ j : Fin (k - 1),
          (bracketMatrix g X S hS).col (e j.succ) = g (S.orderEmbOfFin hS j) := fun j => by
        ext i; simp [bracketMatrix, e, Matrix.col_apply]
      rw [h0] at hsum
      simp_rw [hsucc] at hsum
      exact hsum
    have hc0 : c ⟨0, by omega⟩ = 0 := by
      by_contra hne
      apply hnot
      have hXeq : X = -(c ⟨0, by omega⟩)⁻¹ •
          ∑ j : Fin (k - 1), c ⟨j.1 + 1, by omega⟩ • g (S.orderEmbOfFin hS j) := by
        have h1 : c ⟨0, by omega⟩ • X =
            -∑ j : Fin (k - 1), c ⟨j.1 + 1, by omega⟩ • g (S.orderEmbOfFin hS j) :=
          eq_neg_of_add_eq_zero_left hsplit
        have h2 := congrArg ((c ⟨0, by omega⟩)⁻¹ • ·) h1
        simpa [smul_smul, inv_mul_cancel₀ hne, neg_smul] using h2
      rw [hXeq]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      exact mem_colSpan_of_mem g (Finset.orderEmbOfFin_mem S hS j)
    have hrest : ∑ j : Fin (k - 1), c ⟨j.1 + 1, by omega⟩ • g (S.orderEmbOfFin hS j) = 0 := by
      simpa [hc0] using hsplit
    have hcrest := (Fintype.linearIndependent_iff.mp hli_tail) _ hrest
    intro j
    by_cases hj : j.1 = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext hj
      rwa [this]
    · have hj_lt : j.1 - 1 < k - 1 := by
        have := j.2; omega
      have hj_pos : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj
      have hj' : j = ⟨(j.1 - 1) + 1, by rw [Nat.sub_add_cancel hj_pos]; exact j.2⟩ :=
        Fin.ext (Nat.sub_add_cancel hj_pos).symm
      rw [hj']
      exact hcrest ⟨j.1 - 1, hj_lt⟩
  · intro hX
    exact bracket_eq_zero_of_mem_colSpan g hS hX hk

/-- Bracket transforms linearly in `g` under a linear map `L : F^k →ₗ[F] F^k`. -/
theorem bracket_comp_linearMap (g : Fin n → Fin k → F) (L : (Fin k → F) →ₗ[F] (Fin k → F))
    (X : Fin k → F) (S : Finset (Fin n)) (hS : S.card = k - 1) :
    bracket (fun j => L (g j)) (L X) S hS = L.toMatrix'.det * bracket g X S hS := by
  unfold bracket
  have hmul : bracketMatrix (fun j => L (g j)) (L X) S hS =
      L.toMatrix' * bracketMatrix g X S hS := by
    ext i j
    rw [Matrix.mul_apply]
    have hcol : ∀ v : Fin k → F, (L v) i = ∑ r : Fin k, L.toMatrix' i r * v r := fun v => by
      have := congrFun (LinearMap.toMatrix'_mulVec L v) i
      simpa [Matrix.mulVec, dotProduct] using this.symm
    by_cases hj : j.1 = 0
    · simp only [bracketMatrix, dif_pos hj]
      exact hcol X
    · simp only [bracketMatrix, dif_neg hj]
      exact hcol (g (S.orderEmbOfFin hS ⟨j.1 - 1, by omega⟩))
  rw [hmul, Matrix.det_mul]

/-- The block matrix whose kernel encodes `⋂_{i : Fin ℓ} colSpan g (A i)`. -/
def generalBlockMatrix (g : Fin n → Fin k → F) (A : Fin ℓ → Finset (Fin n)) :
    Matrix (Fin ℓ × Fin k) (Fin k ⊕ Σ i : Fin ℓ, A i) F :=
  fun ⟨i, r⟩ c =>
    match c with
    | Sum.inl r' => if r' = r then 1 else 0
    | Sum.inr ⟨i', j⟩ => if i' = i then -(g j.1 r) else 0

/-- Kernel of `generalBlockMatrix` is linearly equivalent to `⨅ i, colSpan g (A i)` whenever
each `g|_{A i}` is linearly independent. -/
noncomputable def generalBlockKerEquiv (g : Fin n → Fin k → F) (A : Fin ℓ → Finset (Fin n))
    (hli : ∀ i, LinearIndependent F (fun s : A i => g s.1)) :
    LinearMap.ker (generalBlockMatrix g A).mulVecLin ≃ₗ[F]
      ((⨅ i, colSpan g (A i) : Submodule F (Fin k → F))) := by
  let proj : LinearMap.ker (generalBlockMatrix g A).mulVecLin →ₗ[F] (Fin k → F) :=
    { toFun := fun x => fun r => x.1 (Sum.inl r)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrow : ∀ (x : LinearMap.ker (generalBlockMatrix g A).mulVecLin) (i : Fin ℓ),
      proj x = ∑ j : A i, x.1 (Sum.inr ⟨i, j⟩) • g j.1 := by
    intro x i
    ext r
    have hr := congrFun x.2 (i, r)
    change (generalBlockMatrix g A).mulVec x.1 (i, r) = 0 at hr
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, generalBlockMatrix,
      Fintype.sum_sum_type, Fintype.sum_sigma] at hr
    have hleft : ∑ r' : Fin k, (if r' = r then (1 : F) else 0) * x.1 (Sum.inl r') =
        x.1 (Sum.inl r) := by simp
    have hright : ∑ i' : Fin ℓ, ∑ j : A i',
        (if i' = i then -g j.1 r else 0) * x.1 (Sum.inr ⟨i', j⟩) =
        -∑ j : A i, x.1 (Sum.inr ⟨i, j⟩) * g j.1 r := by
      simp [Finset.sum_neg_distrib, mul_comm]
    rw [hleft, hright] at hr
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hr)
  have hmem : ∀ x, proj x ∈ (⨅ i, colSpan g (A i) : Submodule F (Fin k → F)) := fun x => by
    rw [Submodule.mem_iInf]
    intro i
    rw [hrow x i]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem_colSpan_of_mem g j.2)
  refine LinearEquiv.ofBijective
    { toFun := fun x => ⟨proj x, hmem x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ⟨?_, ?_⟩
  · intro x y hxy
    have hproj : proj x = proj y := congrArg Subtype.val hxy
    apply Subtype.ext; ext c
    rcases c with r | ⟨i, j⟩
    · exact congrFun hproj r
    · have hdiff : ∑ j' : A i, (x.1 (Sum.inr ⟨i, j'⟩) - y.1 (Sum.inr ⟨i, j'⟩)) • g j'.1 = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, ← hrow x i, ← hrow y i, hproj, sub_self]
      exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp (hli i)) _ hdiff j)
  · rintro ⟨v, hv⟩
    rw [Submodule.mem_iInf] at hv
    have hex : ∀ i, ∃ c : A i → F, ∑ j : A i, c j • g j.1 = v := by
      intro i
      have hi := hv i
      have hspan : colSpan g (A i) = Submodule.span F (Set.range (fun j : A i => g j.1)) := by
        rw [colSpan]; congr 1; ext x; simp
      rw [hspan, Finsupp.mem_span_range_iff_exists_finsupp] at hi
      obtain ⟨f, rfl⟩ := hi
      exact ⟨fun j => f j, by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]⟩
    choose c hc using hex
    let w : (Fin k ⊕ Σ i : Fin ℓ, A i) → F := Sum.elim v (fun p => c p.1 p.2)
    have hker : (generalBlockMatrix g A).mulVec w = 0 := by
      ext ⟨i, r⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, generalBlockMatrix,
        Fintype.sum_sum_type, Fintype.sum_sigma, w, Sum.elim_inl, Sum.elim_inr]
      have h1 : ∑ a₁ : Fin k, (if a₁ = r then (1 : F) else 0) * v a₁ = v r := by simp
      have h2 : ∑ x : Fin ℓ, ∑ j : A x, (if x = i then -g j.1 r else 0) * c x j =
          -(∑ j : A i, g j.1 r * c i j) := by
        simp [Finset.sum_neg_distrib]
      have hr : ∑ j : A i, g j.1 r * c i j = v r := by
        simpa [mul_comm] using congrFun (hc i) r
      rw [h1, h2, hr, add_neg_cancel]
    exact ⟨⟨w, hker⟩, Subtype.ext rfl⟩

/-- Every subset of cardinality `≤ k` of columns of `genericCol` is linearly independent. -/
theorem genericCol_linearIndependent_of_le (F : Type u) [Field F] {k n : ℕ}
    {A : Finset (Fin n)} (hA : A.card ≤ k) :
    LinearIndependent (GenericField F k n) (fun s : A => genericCol F k n s.1) := by
  classical
  let e : A ≃ Fin A.card := A.equivFin
  let spec : MvPolynomial (Fin k × Fin n) F →+* F :=
    MvPolynomial.eval (fun ⟨r, j⟩ =>
      if h : j ∈ A then (if r.1 = (e ⟨j, h⟩).1 then 1 else 0) else 0)
  let B : Matrix (Fin A.card) (Fin A.card) (MvPolynomial (Fin k × Fin n) F) :=
    fun r c => MvPolynomial.X (⟨r.1, lt_of_lt_of_le r.2 hA⟩, (e.symm c).1)
  have hBspec : spec.mapMatrix B = 1 := by
    ext r c
    change spec (B r c) = (1 : Matrix (Fin A.card) (Fin A.card) F) r c
    simp only [B, spec, MvPolynomial.eval_X, (e.symm c).2, dite_true,
      Subtype.coe_eta, Equiv.apply_symm_apply, Matrix.one_apply, Fin.ext_iff]
  have hBdet_ne : B.det ≠ 0 := by
    intro h0
    have h1 : (spec.mapMatrix B).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    rw [hBspec, Matrix.det_one] at h1
    exact one_ne_zero h1
  let alg : MvPolynomial (Fin k × Fin n) F →+* GenericField F k n :=
    algebraMap (MvPolynomial (Fin k × Fin n) F) (GenericField F k n)
  have hBdet_K : (alg.mapMatrix B).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h0
    exact hBdet_ne (IsFractionRing.injective (MvPolynomial (Fin k × Fin n) F)
      (GenericField F k n) (h0.trans (map_zero alg).symm))
  have hli_cols : LinearIndependent (GenericField F k n) (alg.mapMatrix B).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hBdet_K
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hwc : ∀ c : Fin A.card, w (e.symm c) = 0 := by
    apply Fintype.linearIndependent_iff.mp hli_cols (fun c => w (e.symm c))
    ext r
    have hr := congrFun hw ⟨r.1, lt_of_lt_of_le r.2 hA⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
    rw [← Equiv.sum_comp e.symm] at hr
    exact (Finset.sum_congr rfl fun c _ => by
      change w (e.symm c) * (alg (MvPolynomial.X (⟨r.1, lt_of_lt_of_le r.2 hA⟩, (e.symm c).1))) =
        w (e.symm c) * ((alg.mapMatrix B).col c r)
      rfl).trans hr
  intro s
  simpa using hwc (e s)

/-- Any field homomorphism `φ : F →+* K` preserves `finrank (⨅ i, colSpan g (A i))` whenever
every `g|_{A i}` is linearly independent. -/
theorem finrank_iInf_colSpan_map_ringHom {K : Type v} [Field K] (φ : F →+* K)
    (g : Fin n → Fin k → F) (A : Fin ℓ → Finset (Fin n))
    (hli : ∀ i, LinearIndependent F (fun s : A i => g s.1)) :
    Module.finrank K (⨅ i, colSpan (fun j r => φ (g j r)) (A i) : Submodule K (Fin k → K)) =
      Module.finrank F (⨅ i, colSpan g (A i) : Submodule F (Fin k → F)) := by
  have hliK : ∀ i, LinearIndependent K (fun s : A i => fun r => φ (g s.1 r)) := by
    intro i
    let M : Matrix (Fin k) (A i) F := fun r s => g s.1 r
    have hM_rank : M.rank = (A i).card := by
      rw [Matrix.rank]
      have hspan : LinearMap.range M.mulVecLin = colSpan g (A i) := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          have hx : M.mulVecLin x = ∑ s : A i, x s • g s.1 := by
            ext r
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            change ∑ s : A i, g s.1 r * x s = ∑ s : A i, x s * g s.1 r
            exact Finset.sum_congr rfl fun s _ => mul_comm _ _
          rw [hx]
          exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (mem_colSpan_of_mem g s.2)
        · rw [colSpan, Submodule.span_le]
          rintro _ ⟨j, hj, rfl⟩
          exact ⟨Pi.single ⟨j, hj⟩ 1, by
            ext r; change (M.mulVec (Pi.single ⟨j, hj⟩ 1)) r = g j r
            rw [Matrix.mulVec_single]; simp [M]; rfl⟩
      rw [hspan, finrank_colSpan_eq_card_of_linearIndependent g (hli i)]
    have hMK_rank : (M.map φ).rank = (A i).card := by
      rw [rank_mapMatrix_eq φ M, hM_rank]
    have hspanK : LinearMap.range (M.map φ).mulVecLin =
        colSpan (fun j r => φ (g j r)) (A i) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        have hx : (M.map φ).mulVecLin x = ∑ s : A i, x s • (fun r => φ (g s.1 r)) := by
          ext r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          change ∑ s : A i, φ (g s.1 r) * x s = ∑ s : A i, x s * φ (g s.1 r)
          exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        rw [hx]
        exact Submodule.sum_mem _ fun s _ =>
          Submodule.smul_mem _ _ (mem_colSpan_of_mem (fun j r => φ (g j r)) s.2)
      · rw [colSpan, Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨Pi.single ⟨j, hj⟩ 1, by
          ext r; change ((M.map φ).mulVec (Pi.single ⟨j, hj⟩ 1)) r = φ (g j r)
          rw [Matrix.mulVec_single]; simp [M]; rfl⟩
    have hcard_eq : Module.finrank K
        (Submodule.span K (Set.range (fun s : A i => fun r => φ (g s.1 r)))) =
        Fintype.card (A i) := by
      have heq : Set.range (fun s : A i => fun r => φ (g s.1 r)) =
          (fun j r => φ (g j r)) '' ((A i) : Set (Fin n)) := by ext x; simp
      rw [heq, ← colSpan, ← hspanK, ← Matrix.rank, hMK_rank, Fintype.card_coe]
    exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [← hcard_eq]; rfl)
  have hmat : (generalBlockMatrix g A).map φ =
      generalBlockMatrix (fun j r => φ (g j r)) A := by
    ext ⟨i, r⟩ c
    rcases c with r' | ⟨i', j⟩
    · simp only [Matrix.map_apply, generalBlockMatrix]
      split_ifs <;> simp
    · simp only [Matrix.map_apply, generalBlockMatrix]
      split_ifs <;> simp
  have hrkF := LinearMap.finrank_range_add_finrank_ker (generalBlockMatrix g A).mulVecLin
  have hrkK := LinearMap.finrank_range_add_finrank_ker
    (generalBlockMatrix (fun j r => φ (g j r)) A).mulVecLin
  have heq_rk : (generalBlockMatrix (fun j r => φ (g j r)) A).rank =
      (generalBlockMatrix g A).rank := by
    rw [← hmat, rank_mapMatrix_eq]
  rw [← (generalBlockKerEquiv (fun j r => φ (g j r)) A hliK).finrank_eq,
      ← (generalBlockKerEquiv g A hli).finrank_eq]
  simp only [Matrix.rank] at heq_rk
  have hdom : Module.finrank K ((Fin k ⊕ Σ i : Fin ℓ, A i) → K) =
      Module.finrank F ((Fin k ⊕ Σ i : Fin ℓ, A i) → F) := by
    simp [Module.finrank_pi_fintype]
  omega

/-- Any field homomorphism preserves the intersection dimension of `genericCol` for subsets of
cardinality `≤ k`. -/
theorem finrank_generic_map_ringHom {K : Type v} [Field K] (φ : F →+* K)
    (A : Fin ℓ → Finset (Fin n)) (hA : ∀ i, (A i).card ≤ k) :
    Module.finrank (GenericField K k n)
      (⨅ i, colSpan (genericCol K k n) (A i) :
        Submodule (GenericField K k n) (Fin k → GenericField K k n)) =
      Module.finrank (GenericField F k n)
        (⨅ i, colSpan (genericCol F k n) (A i) :
          Submodule (GenericField F k n) (Fin k → GenericField F k n)) := by
  classical
  let ι : MvPolynomial (Fin k × Fin n) F →+* MvPolynomial (Fin k × Fin n) K :=
    MvPolynomial.map φ
  have hι_inj : Function.Injective ι := MvPolynomial.map_injective φ φ.injective
  let algK : MvPolynomial (Fin k × Fin n) K →+* GenericField K k n := algebraMap _ _
  let ιF : GenericField F k n →+* GenericField K k n :=
    IsFractionRing.lift (g := algK.comp ι) ((IsFractionRing.injective _ _).comp hι_inj)
  have hcol : (fun j r => ιF (genericCol F k n j r)) = genericCol K k n := by
    ext j r
    simp [genericCol, ιF, ι, algK, IsFractionRing.lift_algebraMap]
  rw [← hcol]
  exact finrank_iInf_colSpan_map_ringHom ιF (genericCol F k n) A
    (fun i => genericCol_linearIndependent_of_le F (hA i))

/-- Extending scalars along any field homomorphism `φ : F →+* K` preserves `IsMdsL`. -/
theorem isMdsL_map_ringHom {K : Type v} [Field K] (φ : F →+* K)
    (g : Fin n → Fin k → F) (hmdsL : IsMdsL ℓ g)
    (hmds_sub : ∀ A : Finset (Fin n), A.card ≤ k →
      LinearIndependent F (fun s : A => g s.1)) :
    IsMdsL ℓ (fun j r => φ (g j r)) := by
  intro A hA
  rw [finrank_iInf_colSpan_map_ringHom φ g A (fun i => hmds_sub (A i) (hA i)),
      finrank_generic_map_ringHom φ A hA]
  exact hmdsL A hA

/-- Permuting/injectively relabeling columns preserves `genericCol` intersection dimensions. -/
theorem finrank_generic_reindex (φ : Fin m → Fin n) (hφ : Function.Injective φ)
    (A : Fin ℓ → Finset (Fin m)) (hA : ∀ i, (A i).card ≤ k) :
    Module.finrank (GenericField F k m)
      (⨅ i, colSpan (genericCol F k m) (A i) :
        Submodule (GenericField F k m) (Fin k → GenericField F k m)) =
      Module.finrank (GenericField F k n)
        (⨅ i, colSpan (genericCol F k n) ((A i).image φ) :
          Submodule (GenericField F k n) (Fin k → GenericField F k n)) := by
  classical
  let σ : Fin k × Fin m → Fin k × Fin n := fun ⟨r, j⟩ => (r, φ j)
  have hσ : Function.Injective σ := by
    rintro ⟨r1, j1⟩ ⟨r2, j2⟩ h
    simp only [σ, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hφ h.2)
  let ι : MvPolynomial (Fin k × Fin m) F →+* MvPolynomial (Fin k × Fin n) F :=
    (MvPolynomial.rename σ).toRingHom
  have hι_inj : Function.Injective ι := MvPolynomial.rename_injective σ hσ
  let algN : MvPolynomial (Fin k × Fin n) F →+* GenericField F k n := algebraMap _ _
  let ιF : GenericField F k m →+* GenericField F k n :=
    IsFractionRing.lift (g := algN.comp ι) ((IsFractionRing.injective _ _).comp hι_inj)
  have hcol : ∀ j r, ιF (genericCol F k m j r) = genericCol F k n (φ j) r := fun j r => by
    simp [genericCol, ιF, ι, algN, σ, IsFractionRing.lift_algebraMap]
  have hmap := finrank_iInf_colSpan_map_ringHom ιF (genericCol F k m) A
    (fun i => genericCol_linearIndependent_of_le F (hA i))
  rw [← hmap]
  have heq_sub : ∀ i, colSpan (fun j r => ιF (genericCol F k m j r)) (A i) =
      colSpan (genericCol F k n) ((A i).image φ) := fun i => by
    rw [colSpan, colSpan]; congr 1; ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨φ j, ⟨j, hj, rfl⟩, by ext r; exact (hcol j r).symm⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, by ext r; exact hcol j r⟩
  have heq_iInf : (⨅ i, colSpan (fun j r => ιF (genericCol F k m j r)) (A i) :
      Submodule (GenericField F k n) (Fin k → GenericField F k n)) =
      (⨅ i, colSpan (genericCol F k n) ((A i).image φ) :
      Submodule (GenericField F k n) (Fin k → GenericField F k n)) := by
    exact iInf_congr heq_sub
  rw [heq_iInf]

/-- Puncturing (or injectively relabeling) columns preserves `IsMdsL`. -/
theorem isMdsL_comp_injective (g : Fin n → Fin k → F) (φ : Fin m → Fin n)
    (hφ : Function.Injective φ) (hmdsL : IsMdsL ℓ g) :
    IsMdsL ℓ (g ∘ φ) := by
  intro A hA
  have hcol : ∀ i, colSpan (g ∘ φ) (A i) = colSpan g ((A i).image φ) := fun i => by
    rw [colSpan, colSpan]; congr 1; ext x; simp
  have heq_iInf : (⨅ i, colSpan (g ∘ φ) (A i) : Submodule F (Fin k → F)) =
      (⨅ i, colSpan g ((A i).image φ) : Submodule F (Fin k → F)) := iInf_congr hcol
  rw [heq_iInf, hmdsL (fun i => (A i).image φ) (fun i => Finset.card_image_le.trans (hA i)),
      finrank_generic_reindex φ hφ A hA]

/-- Invertible linear maps on `F^k` preserve `colSpan` intersection dimensions. -/
theorem finrank_iInf_colSpan_linearEquiv (g : Fin n → Fin k → F)
    (e : (Fin k → F) ≃ₗ[F] (Fin k → F)) (A : Fin ℓ → Finset (Fin n)) :
    Module.finrank F (⨅ i, colSpan (fun j => e (g j)) (A i) : Submodule F (Fin k → F)) =
      Module.finrank F (⨅ i, colSpan g (A i) : Submodule F (Fin k → F)) := by
  have hmap : ∀ i, colSpan (fun j => e (g j)) (A i) = (colSpan g (A i)).map e.toLinearMap := by
    intro i
    rw [colSpan, colSpan, Submodule.map_span]
    congr 1; ext x; simp
  have hiInf : (⨅ i, colSpan (fun j => e (g j)) (A i) : Submodule F (Fin k → F)) =
      (⨅ i, colSpan g (A i) : Submodule F (Fin k → F)).map e.toLinearMap := by
    simp_rw [hmap]
    ext x
    simp only [Submodule.mem_iInf, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro h
      refine ⟨e.symm x, fun i => ?_, e.apply_symm_apply x⟩
      obtain ⟨y, hy, hyx⟩ := h i
      have : y = e.symm x := e.injective (by rw [hyx, e.apply_symm_apply])
      rwa [← this]
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨y, hy i, rfl⟩
  rw [hiInf, LinearEquiv.finrank_map_eq]

/-- Invertible linear maps preserve `IsMdsL`. -/
theorem isMdsL_comp_linearEquiv (g : Fin n → Fin k → F)
    (e : (Fin k → F) ≃ₗ[F] (Fin k → F)) (h : IsMdsL ℓ g) :
    IsMdsL ℓ (fun j => e (g j)) := by
  intro A hA
  rw [finrank_iInf_colSpan_linearEquiv]
  exact h A hA

/-- Scaling each column by a nonzero scalar preserves `colSpan`. -/
theorem colSpan_scale_cols (g : Fin n → Fin k → F) (c : Fin n → F) (hc : ∀ j, c j ≠ 0)
    (A : Finset (Fin n)) :
    colSpan (fun j => c j • g j) A = colSpan g A := by
  apply le_antisymm
  · rw [colSpan, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.smul_mem _ _ (mem_colSpan_of_mem g hj)
  · rw [colSpan, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hmem : c j • g j ∈ colSpan (fun j => c j • g j) A :=
      mem_colSpan_of_mem (fun j => c j • g j) hj
    have := Submodule.smul_mem _ (c j)⁻¹ hmem
    simpa [smul_smul, inv_mul_cancel₀ (hc j)] using this

/-- Scaling each column by a nonzero scalar preserves `IsMdsL`. -/
theorem isMdsL_scale_cols (g : Fin n → Fin k → F) (c : Fin n → F) (hc : ∀ j, c j ≠ 0)
    (h : IsMdsL ℓ g) : IsMdsL ℓ (fun j => c j • g j) := by
  intro A hA
  have heq_iInf : (⨅ i, colSpan (fun j => c j • g j) (A i) : Submodule F (Fin k → F)) =
      (⨅ i, colSpan g (A i) : Submodule F (Fin k → F)) :=
    iInf_congr fun i => colSpan_scale_cols g c hc (A i)
  rw [heq_iInf]
  exact h A hA

/-- Scaling each column by a nonzero scalar preserves `IsMds`. -/
theorem isMds_scale_cols (g : Fin n → Fin k → F) (c : Fin n → F) (hc : ∀ j, c j ≠ 0)
    (h : IsMds g) : IsMds (fun j => c j • g j) := by
  intro S hS
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hw' : ∑ s : S, (w s * c s.1) • g s.1 = 0 := by
    convert hw using 2 with s
    rw [mul_smul]
  have hz := (Fintype.linearIndependent_iff.mp (h S hS)) _ hw'
  intro s
  exact (mul_eq_zero.mp (hz s)).resolve_right (hc s.1)

/-- Homogeneous polynomial evaluation map from `F[x_1, ..., x_k]_j` to `F^n`. -/
noncomputable def homogEval (g : Fin n → Fin k → F) (j : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin k) F j →ₗ[F] (Fin n → F) where
  toFun p i := MvPolynomial.eval (g i) p.1
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

private noncomputable def fintypeDegreeTuples (k j : ℕ) :
    Fintype {d : Fin k → ℕ // ∑ i : Fin k, d i = j} := by
  classical
  let T : Finset (Fin k → ℕ) :=
    Fintype.piFinset (fun _ : Fin k => Finset.range (j + 1))
  let S : Finset (Fin k → ℕ) := T.filter (fun d => ∑ i : Fin k, d i = j)
  refine Fintype.ofEquiv S
    { toFun := fun ⟨d, hd⟩ => ⟨d, (Finset.mem_filter.mp hd).2⟩
      invFun := fun ⟨d, hd⟩ => ⟨d, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_range.mpr (by
          have : d i ≤ ∑ i' : Fin k, d i' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega), hd⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Dimension of the space of homogeneous polynomials of degree `j` in `k` variables (`k ≥ 1`)
equals `C(j + k - 1, k - 1)`, and the space is finite-dimensional. -/
theorem homogeneousSubmodule_finite_and_finrank (F : Type u) [Field F] {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    Module.Finite F (MvPolynomial.homogeneousSubmodule (Fin k) F j) ∧
    Module.finrank F (MvPolynomial.homogeneousSubmodule (Fin k) F j) =
      (j + k - 1).choose (k - 1) := by
  classical
  letI : Fintype {d : Fin k → ℕ // ∑ i : Fin k, d i = j} := fintypeDegreeTuples k j
  let S := {d : Fin k → ℕ // ∑ i : Fin k, d i = j}
  let mon : S → MvPolynomial.homogeneousSubmodule (Fin k) F j := fun d =>
    ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) 1, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      apply MvPolynomial.isHomogeneous_monomial 1
      rw [Finsupp.degree_eq_sum]
      simpa using d.2⟩
  have hli : LinearIndependent F mon := by
    rw [Fintype.linearIndependent_iff]
    intro c hc d0
    have hval : (∑ d : S, c d • (mon d).1 : MvPolynomial (Fin k) F) = 0 := by
      have := congrArg Subtype.val hc
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using this
    have hcoeff := congrArg (MvPolynomial.lcoeff F (Finsupp.equivFunOnFinite.symm d0.1)) hval
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, mon,
      MvPolynomial.lcoeff_apply] at hcoeff
    have hinj : Function.Injective (fun d : S => Finsupp.equivFunOnFinite.symm d.1) :=
      fun a b h => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)
    have heq_c : ∀ d : S, (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) (1 : F)).coeff
        (Finsupp.equivFunOnFinite.symm d0.1) = if d = d0 then 1 else 0 := fun d => by
      rw [MvPolynomial.coeff_monomial]
      by_cases hd : d = d0
      · subst hd; simp
      · have hne : Finsupp.equivFunOnFinite.symm d.1 ≠ Finsupp.equivFunOnFinite.symm d0.1 :=
          fun h => hd (hinj h)
        simp [hd, hne]
    simp_rw [heq_c] at hcoeff
    simpa using hcoeff
  have hspan : Submodule.span F (Set.range mon) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p, hp⟩ _
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    have hdecomp : p = ∑ d ∈ p.support, p.coeff d • MvPolynomial.monomial d (1 : F) := by
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [MvPolynomial.smul_monomial]
    have hmem : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule (Fin k) F j) =
        ∑ d : p.support, p.coeff d.1 •
          mon ⟨Finsupp.equivFunOnFinite d.1, by
            have hd := hp (MvPolynomial.mem_support_iff.mp d.2)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
            simpa using hd⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, mon]
      conv_lhs => rw [hdecomp, ← Finset.sum_coe_sort p.support]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hd_eq : Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite d.1) = d.1 :=
        Finsupp.equivFunOnFinite.symm_apply_apply d.1
      rw [hd_eq]
    rw [hmem]
    exact Submodule.sum_mem _ fun d _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let b := Module.Basis.mk hli (by rw [hspan])
  have hfin : Module.Finite F (MvPolynomial.homogeneousSubmodule (Fin k) F j) :=
    Module.Finite.of_basis b
  have hfr : Module.finrank F (MvPolynomial.homogeneousSubmodule (Fin k) F j) = Fintype.card S := by
    rw [Module.finrank_eq_card_basis b]
  refine ⟨hfin, ?_⟩
  rw [hfr]
  have hsb : ∀ (m r : ℕ),
      @Fintype.card {d : Fin (m + 1) → ℕ // ∑ i : Fin (m + 1), d i = r}
        (fintypeDegreeTuples (m + 1) r) = (r + m).choose m := by
    intro m
    induction m with
    | zero =>
      intro r
      letI := fintypeDegreeTuples 1 r
      letI : Unique {d : Fin 1 → ℕ // ∑ i : Fin 1, d i = r} :=
        { default := ⟨fun _ => r, by simp⟩
          uniq := fun ⟨d, hd⟩ => Subtype.ext (by ext i; fin_cases i; simpa using hd) }
      rw [Fintype.card_unique]
      simp
    | succ m ih =>
      intro r
      letI := fintypeDegreeTuples (m + 2) r
      letI : ∀ a : ℕ, Fintype {d : Fin (m + 1) → ℕ // ∑ i : Fin (m + 1), d i = a} :=
        fun a => fintypeDegreeTuples (m + 1) a
      have hcard_eq : Fintype.card {d : Fin (m + 2) → ℕ // ∑ i : Fin (m + 2), d i = r} =
          ∑ a ∈ Finset.range (r + 1),
            Fintype.card {d : Fin (m + 1) → ℕ // ∑ i : Fin (m + 1), d i = r - a} := by
        let e : {d : Fin (m + 2) → ℕ // ∑ i : Fin (m + 2), d i = r} ≃
            Σ a : Fin (r + 1), {d : Fin (m + 1) → ℕ // ∑ i : Fin (m + 1), d i = r - a.1} :=
          { toFun := fun ⟨d, hd⟩ =>
              ⟨⟨d 0, by
                have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
                omega⟩,
               ⟨fun i => d i.succ, by
                rw [Fin.sum_univ_succ] at hd
                dsimp only
                omega⟩⟩
            invFun := fun ⟨a, ⟨d, hd⟩⟩ =>
              ⟨Fin.cons a.1 d, by
                rw [Fin.sum_univ_succ]
                simp only [Fin.cons_zero, Fin.cons_succ]
                have ha : a.1 ≤ r := Nat.le_of_lt_succ a.2
                omega⟩
            left_inv := fun ⟨d, hd⟩ => Subtype.ext (by
              ext i; refine Fin.cases ?_ ?_ i <;> simp)
            right_inv := fun ⟨a, ⟨d, hd⟩⟩ => by
              ext <;> simp }
        rw [Fintype.card_congr e, Fintype.card_sigma]
        rw [Fin.sum_univ_eq_sum_range (fun a =>
          Fintype.card {d : Fin (m + 1) → ℕ // ∑ i : Fin (m + 1), d i = r - a})]
      rw [hcard_eq]
      simp_rw [ih]
      have hrev : ∑ a ∈ Finset.range (r + 1), (r - a + m).choose m =
          ∑ t ∈ Finset.range (r + 1), (t + m).choose m := by
        rw [← Finset.sum_range_reflect (fun t => (t + m).choose m) (r + 1)]
        refine Finset.sum_congr rfl fun a ha => ?_
        have := Finset.mem_range.mp ha
        exact congrArg (fun x => Nat.choose x m) (by omega)
      rw [hrev]
      clear hrev hcard_eq
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr]
        have := Nat.choose_succ_succ (r + 1 + m) m
        rw [add_right_comm r 1 m] at this
        simpa [add_assoc, add_comm, add_left_comm] using this.symm
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have heq_l : j + (m + 1) - 1 = j + m := by omega
  have heq_r : m + 1 - 1 = m := by omega
  rw [heq_l, heq_r]
  exact hsb m j

theorem finrank_homogeneousSubmodule_eq (F : Type u) [Field F] {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    Module.finrank F (MvPolynomial.homogeneousSubmodule (Fin k) F j) =
      (j + k - 1).choose (k - 1) :=
  (homogeneousSubmodule_finite_and_finrank F hk j).2

/-- Hypersurface bound from surjective homogeneous evaluation: if `homogEval g j` is surjective
and `f ≠ 0` is homogeneous of degree `e` vanishing on `M ⊆ Fin n`, then
`M.card ≤ C(j + k - 1, k - 1) - C(j - e + k - 1, k - 1)` (with the second term `0` if `j < e`). -/
theorem hypersurface_card_bound (g : Fin n → Fin k → F) (hk : 1 ≤ k) (j e : ℕ)
    (hsurj : Function.Surjective (homogEval g j))
    (f : MvPolynomial (Fin k) F) (hf_hom : f ∈ MvPolynomial.homogeneousSubmodule (Fin k) F e)
    (hf_ne : f ≠ 0) (M : Finset (Fin n)) (hvan : ∀ i ∈ M, MvPolynomial.eval (g i) f = 0) :
    M.card ≤ (j + k - 1).choose (k - 1) -
      (if e ≤ j then (j - e + k - 1).choose (k - 1) else 0) := by
  have : Module.Finite F (MvPolynomial.homogeneousSubmodule (Fin k) F j) :=
    (homogeneousSubmodule_finite_and_finrank F hk j).1
  let evalM : MvPolynomial.homogeneousSubmodule (Fin k) F j →ₗ[F] (M → F) :=
    { toFun := fun p i => MvPolynomial.eval (g i.1) p.1
      map_add' := fun p q => by ext i; simp
      map_smul' := fun c p => by ext i; simp }
  have hsurjM : Function.Surjective evalM := fun v => by
    obtain ⟨p, hp⟩ := hsurj (fun i => if h : i ∈ M then v ⟨i, h⟩ else 0)
    refine ⟨p, funext fun i => ?_⟩
    have := congrFun hp i.1
    simpa [evalM, homogEval, i.2] using this
  have hrank := LinearMap.finrank_range_add_finrank_ker evalM
  rw [LinearMap.range_eq_top.mpr hsurjM, finrank_top, Module.finrank_pi_fintype] at hrank
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    Module.finrank_self, mul_one] at hrank
  rw [finrank_homogeneousSubmodule_eq F hk j] at hrank
  by_cases hej : e ≤ j
  · simp only [ite_eq_left hej]
    have : Module.Finite F (MvPolynomial.homogeneousSubmodule (Fin k) F (j - e)) :=
      (homogeneousSubmodule_finite_and_finrank F hk (j - e)).1
    let mulF : MvPolynomial.homogeneousSubmodule (Fin k) F (j - e) →ₗ[F]
        LinearMap.ker evalM :=
      { toFun := fun q => ⟨⟨f * q.1, by
            have hq : q.1.IsHomogeneous (j - e) :=
              (MvPolynomial.mem_homogeneousSubmodule _ _).mp q.2
            have hf' : f.IsHomogeneous e :=
              (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf_hom
            rw [MvPolynomial.mem_homogeneousSubmodule]
            have := hf'.mul hq
            rwa [Nat.add_sub_of_le hej] at this⟩, by
          ext i
          simp [evalM, hvan i.1 i.2]⟩
        map_add' := fun p q => Subtype.ext (Subtype.ext (mul_add f p.1 q.1))
        map_smul' := fun c p => Subtype.ext (Subtype.ext (by simp)) }
    have hmul_inj : Function.Injective mulF := fun p q hpq => by
      have h : f * p.1 = f * q.1 := congrArg (fun x => x.1.1) hpq
      exact Subtype.ext (mul_left_cancel₀ hf_ne h)
    have hker_ge : (j - e + k - 1).choose (k - 1) ≤ Module.finrank F (LinearMap.ker evalM) := by
      rw [← finrank_homogeneousSubmodule_eq F hk (j - e)]
      exact LinearMap.finrank_le_finrank_of_injective hmul_inj
    omega
  · simp only [ite_eq_right hej, Nat.sub_zero]
    omega

/-- Evaluation surjectivity propagates upward in degree whenever every column is nonzero. -/
theorem homogEval_surjective_of_le (g : Fin n → Fin k → F) (hcol : ∀ i, g i ≠ 0)
    {j J : ℕ} (hjJ : j ≤ J) (hsurj : Function.Surjective (homogEval g j)) :
    Function.Surjective (homogEval g J) := by
  have hex_lin : ∀ i : Fin n, ∃ r : Fin k, g i r ≠ 0 := fun i => by
    by_contra h
    push Not at h
    exact hcol i (funext h)
  have hsingle : ∀ i : Fin n, ∃ p : MvPolynomial.homogeneousSubmodule (Fin k) F J,
      homogEval g J p = Pi.single i 1 := by
    intro i
    obtain ⟨p, hp⟩ := hsurj (Pi.single i 1)
    obtain ⟨r, hr⟩ := hex_lin i
    let L : MvPolynomial (Fin k) F := MvPolynomial.C (g i r)⁻¹ * MvPolynomial.X r
    have hL_hom : L ∈ MvPolynomial.homogeneousSubmodule (Fin k) F 1 := by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa using (MvPolynomial.isHomogeneous_C (Fin k) (g i r)⁻¹).mul
        (MvPolynomial.isHomogeneous_X F r)
    have hLp_hom : p.1 * L ^ (J - j) ∈ MvPolynomial.homogeneousSubmodule (Fin k) F J := by
      have hp' : p.1.IsHomogeneous j := (MvPolynomial.mem_homogeneousSubmodule _ _).mp p.2
      have hL' : L.IsHomogeneous 1 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hL_hom
      rw [MvPolynomial.mem_homogeneousSubmodule]
      have := hp'.mul (hL'.pow (J - j))
      simpa [Nat.add_sub_of_le hjJ] using this
    refine ⟨⟨p.1 * L ^ (J - j), hLp_hom⟩, ?_⟩
    ext i'
    have hp' := congrFun hp i'
    simp only [homogEval, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_pow] at hp' ⊢
    by_cases h : i' = i
    · subst h
      simp [hp', L, inv_mul_cancel₀ hr]
    · simp [hp', Pi.single_eq_of_ne h]
  choose sep hsep using hsingle
  intro v
  refine ⟨∑ i : Fin n, v i • sep i, ?_⟩
  ext i
  simp [map_sum, map_smul, hsep, Pi.single_apply]

end BasicInvariance

end InfoTheory.PaperProofs.HigherOrderMds3Bounds
