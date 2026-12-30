import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Maximally Recoverable LRCs: Core Definitions (Definition 1)

Defines `(gr, r, h, a)` locally recoverable codes (LRCs), admissible erasure patterns,
maximally recoverable LRCs (`IsMRLRC`), MDS-local MR-LRCs (`IsMRLRC_MDS`), and the
minimum field size functions `qStar` and `qStarMDS`, matching Definition 1 of
`paper/mr-lrc-field-size-bounds/main.tex`.
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

open scoped BigOperators Matrix

section CoreDefs

variable {F : Type*} [Field F]

/-- The block parity-check matrix `H ∈ F^{(ga + h) × (gr)}` of an `(gr, r, h, a)` LRC
with local blocks `L i ∈ F^{a × r}` and global blocks `G i ∈ F^{h × r}` (Eq. (2)). -/
def parityCheckMatrix {g r h a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F)
    (G : Fin g → Matrix (Fin h) (Fin r) F) :
    Matrix ((Fin g × Fin a) ⊕ Fin h) (Fin g × Fin r) F :=
  Matrix.of fun row col =>
    match row with
    | Sum.inl (i, s) => if i = col.1 then L i s col.2 else 0
    | Sum.inr t => G col.1 t col.2

/-- Local coordinates of `E ⊆ Fin g × Fin r` inside group `i`. -/
def groupSlice {g r : ℕ} (E : Finset (Fin g × Fin r)) (i : Fin g) : Finset (Fin r) :=
  (E.filter (fun p => p.1 = i)).image Prod.snd

lemma mem_groupSlice {g r : ℕ} {E : Finset (Fin g × Fin r)} {i : Fin g} {j : Fin r} :
    j ∈ groupSlice E i ↔ (i, j) ∈ E := by
  simp only [groupSlice, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨i', j', ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨i, j, ⟨h, rfl⟩, rfl⟩

lemma card_groupSlice {g r : ℕ} (E : Finset (Fin g × Fin r)) (i : Fin g) :
    (groupSlice E i).card = (E.filter (fun p => p.1 = i)).card := by
  unfold groupSlice
  apply Finset.card_image_of_injOn
  intro p hp q hq hpq
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  exact Prod.ext (hp.2.trans hq.2.symm) hpq

/-- An erasure pattern `E ⊆ Fin g × Fin r` is admissible for `(gr, r, h, a)` if
`|E ∩ Γ_i| = a + e_i` for integers `0 ≤ e_i ≤ r - a` with `∑ e_i = h`. -/
def IsAdmissible (g r h a : ℕ) (E : Finset (Fin g × Fin r)) : Prop :=
  ∃ e : Fin g → ℕ,
    (∀ i, e i ≤ r - a) ∧
    (∑ i : Fin g, e i = h) ∧
    (∀ i, (groupSlice E i).card = a + e i)

lemma card_of_isAdmissible {g r h a : ℕ} {E : Finset (Fin g × Fin r)}
    (hE : IsAdmissible g r h a E) : E.card = g * a + h := by
  rcases hE with ⟨e, _, hsum, hcard⟩
  have hpart : E.card = ∑ i : Fin g, (E.filter (fun p => p.1 = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hij (hp1.2.symm.trans hp2.2)
  rw [hpart]
  have : ∀ i : Fin g, (E.filter (fun p => p.1 = i)).card = a + e i := fun i => by
    rw [← card_groupSlice, hcard i]
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hsum]

/-- Column restriction of a matrix `M` to a subset `E` of columns. -/
def restrictCols {α β : Type*} (M : Matrix α β F) (E : Finset β) :
    Matrix α E F :=
  M.submatrix id Subtype.val

/-- A matrix `M` has nonsingular restriction to columns `E` if its columns in `E`
are linearly independent (equivalently, when `|E| = |row|`, the square submatrix `M|_E`
is nonsingular). -/
def ColsNonsingular {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β F) (E : Finset β) : Prop :=
  ∀ x : β → F, (∀ p, p ∉ E → x p = 0) → M.mulVec x = 0 → x = 0

/-- Equivalence between `ColsNonsingular` and `IsUnit det` for square restrictions. -/
lemma colsNonsingular_iff_isUnit_det {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M : Matrix α β F) (E : Finset β) (e : α ≃ E) :
    ColsNonsingular M E ↔ IsUnit ((M.submatrix id (fun i => (e i).1)).det) := by
  let A : Matrix α α F := M.submatrix id (fun i => (e i).1)
  have hunit : IsUnit A.det ↔ LinearMap.ker A.mulVecLin = ⊥ := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    constructor
    · intro hU
      rcases hU with ⟨u, hu⟩
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have h1 : (u.inv : Matrix α α F).mulVec (A.mulVec v) = 0 := by rw [hv, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, ← hu, u.inv_val, Matrix.one_mulVec] at h1
      exact h1
    · intro hker
      have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hker
      have hbij : Function.Bijective A.mulVecLin :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let f : (α → F) ≃ₗ[F] (α → F) := LinearEquiv.ofBijective A.mulVecLin hbij
      let B : Matrix α α F := LinearMap.toMatrix' f.symm.toLinearMap
      have hAB : A * B = 1 := by
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun v => ?_
        simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
          B, Matrix.toLin'_toMatrix']
        exact f.apply_symm_apply v
      have hBA : B * A = 1 := by
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun v => ?_
        simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
          B, Matrix.toLin'_toMatrix']
        exact f.symm_apply_apply v
      exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  rw [hunit]
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    let x : β → F := fun b => if hb : b ∈ E then v (e.symm ⟨b, hb⟩) else 0
    have hx_supp : ∀ p, p ∉ E → x p = 0 := fun p hp => dite_eq_right_iff.mpr (fun h => absurd h hp)
    have hx_mul : M.mulVec x = 0 := by
      ext r
      have hvr : (A.mulVec v) r = 0 := congrFun hv r
      simp only [Pi.zero_apply]
      rw [← hvr]
      simp only [Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_subset (Finset.subset_univ E)]
      · rw [← Finset.sum_coe_sort E]
        refine Fintype.sum_equiv e.symm _ _ fun b => ?_
        have hb : b.1 ∈ E := b.2
        simp [x, hb]
      · intro b _ hb
        simp [x, hb]
    have hx0 : x = 0 := h x hx_supp hx_mul
    ext i
    have hi : (e i).1 ∈ E := (e i).2
    have := congrFun hx0 (e i).1
    simpa [x, hi] using this
  · intro h x hx_supp hx_mul
    let v : α → F := fun i => x (e i).1
    have hv : A.mulVecLin v = 0 := by
      ext r
      have hxr : (M.mulVec x) r = 0 := congrFun hx_mul r
      simp only [Pi.zero_apply]
      rw [← hxr]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply,
        id_eq, v]
      rw [← Finset.sum_subset (Finset.subset_univ E)]
      · rw [← Finset.sum_coe_sort E]
        exact Fintype.sum_equiv e _ _ fun i => rfl
      · intro b _ hb
        simp [hx_supp b hb]
    have hv0 : v = 0 := by
      have : v ∈ LinearMap.ker A.mulVecLin := hv
      rw [h] at this
      exact this
    ext b
    by_cases hb : b ∈ E
    · have := congrFun hv0 (e.symm ⟨b, hb⟩)
      simpa [v] using this
    · exact hx_supp b hb

/-- A pair `(L, G)` defines an `(gr, r, h, a)` MR-LRC over `F` if `H|_E` is nonsingular
for every admissible erasure pattern `E`. -/
def IsMRLRC {g r h a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F)
    (G : Fin g → Matrix (Fin h) (Fin r) F) : Prop :=
  ∀ E : Finset (Fin g × Fin r), IsAdmissible g r h a E →
    ColsNonsingular (parityCheckMatrix L G) E

/-- An `m × r` matrix over `F` is the parity-check matrix of an `[r, r - m]` MDS code
if every `m` columns are linearly independent (equivalently, every `m × m` minor is nonzero). -/
def IsMDSMatrix {m r : ℕ} (M : Matrix (Fin m) (Fin r) F) : Prop :=
  ∀ S : Finset (Fin r), S.card = m → ColsNonsingular M S

/-- An `(gr, r, h, a)` MR-LRC with MDS local parity-check blocks (as in GGY 2020 §I-A). -/
def IsMRLRC_MDS {g r h a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F)
    (G : Fin g → Matrix (Fin h) (Fin r) F) : Prop :=
  IsMRLRC L G ∧ ∀ i : Fin g, IsMDSMatrix (L i)

/-- Unfolding `parityCheckMatrix L G *ᵥ x = 0` into local and global equations. -/
lemma parityCheckMatrix_mulVec_eq_zero_iff {g r h a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F)
    (G : Fin g → Matrix (Fin h) (Fin r) F)
    (x : Fin g × Fin r → F) :
    (parityCheckMatrix L G).mulVec x = 0 ↔
      (∀ i : Fin g, (L i).mulVec (fun j => x (i, j)) = 0) ∧
      (∑ i : Fin g, (G i).mulVec (fun j => x (i, j)) = 0) := by
  constructor
  · intro hx
    constructor
    · intro i
      ext s
      have h0 := congrFun hx (Sum.inl (i, s))
      simp only [Matrix.mulVec, dotProduct, parityCheckMatrix, Matrix.of_apply, Pi.zero_apply] at h0 ⊢
      rw [Fintype.sum_prod_type] at h0
      rw [← h0]
      symm
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        simp [Ne.symm hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · ext t
      have h0 := congrFun hx (Sum.inr t)
      simp only [Matrix.mulVec, dotProduct, parityCheckMatrix, Matrix.of_apply, Pi.zero_apply,
        Finset.sum_apply] at h0 ⊢
      rw [Fintype.sum_prod_type] at h0
      exact h0
  · rintro ⟨hL, hG⟩
    ext row
    cases row with
    | inl p =>
      rcases p with ⟨i, s⟩
      have h0 := congrFun (hL i) s
      simp only [Matrix.mulVec, dotProduct, parityCheckMatrix, Matrix.of_apply, Pi.zero_apply] at h0 ⊢
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simpa using h0
      · intro i' _ hi'
        simp [Ne.symm hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    | inr t =>
      have h0 := congrFun hG t
      simp only [Matrix.mulVec, dotProduct, parityCheckMatrix, Matrix.of_apply, Pi.zero_apply,
        Finset.sum_apply] at h0 ⊢
      rw [Fintype.sum_prod_type]
      exact h0

end CoreDefs

section FieldSizeDefs

/-- Existence of an `(gr, r, h, a)` MR-LRC over a finite field of order `q`. -/
def ExistsMRLRC (q g r h a : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧
    ∃ (L : Fin g → Matrix (Fin a) (Fin r) F) (G : Fin g → Matrix (Fin h) (Fin r) F),
      IsMRLRC L G

/-- Existence of an `(gr, r, h, a)` MR-LRC with MDS local blocks over a finite field of order `q`. -/
def ExistsMRLRC_MDS (q g r h a : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧
    ∃ (L : Fin g → Matrix (Fin a) (Fin r) F) (G : Fin g → Matrix (Fin h) (Fin r) F),
      IsMRLRC_MDS L G

/-- Minimum prime power `q*` for which an `(gr, r, h, a)` MR-LRC exists (Definition 1). -/
noncomputable def qStar (g r h a : ℕ) : ℕ :=
  sInf {q : ℕ | ExistsMRLRC q g r h a}

/-- Minimum prime power `q*_MDS` for which an MDS-local `(gr, r, h, a)` MR-LRC exists (Definition 1). -/
noncomputable def qStarMDS (g r h a : ℕ) : ℕ :=
  sInf {q : ℕ | ExistsMRLRC_MDS q g r h a}

lemma existsMRLRC_of_existsMRLRC_MDS {q g r h a : ℕ} (hM : ExistsMRLRC_MDS q g r h a) :
    ExistsMRLRC q g r h a := by
  rcases hM with ⟨F, hF, hFin, hcard, L, G, hMR, _⟩
  exact ⟨F, hF, hFin, hcard, L, G, hMR⟩

lemma qStar_le_qStarMDS {g r h a : ℕ} (hne : ∃ q, ExistsMRLRC_MDS q g r h a) :
    qStar g r h a ≤ qStarMDS g r h a := by
  rcases hne with ⟨q₀, hq₀⟩
  apply csInf_le_csInf (OrderBot.bddBelow _) ⟨q₀, hq₀⟩
  intro q hq
  exact existsMRLRC_of_existsMRLRC_MDS hq

lemma qStar_le_of_exists {q g r h a : ℕ} (hex : ExistsMRLRC q g r h a) :
    qStar g r h a ≤ q :=
  Nat.sInf_le hex

lemma qStarMDS_le_of_exists {q g r h a : ℕ} (hex : ExistsMRLRC_MDS q g r h a) :
    qStarMDS g r h a ≤ q :=
  Nat.sInf_le hex

lemma le_qStar_of_forall {m g r h a : ℕ} (hne : ∃ q, ExistsMRLRC q g r h a)
    (hall : ∀ q, ExistsMRLRC q g r h a → m ≤ q) :
    m ≤ qStar g r h a :=
  le_csInf hne hall

lemma le_qStarMDS_of_forall {m g r h a : ℕ} (hne : ∃ q, ExistsMRLRC_MDS q g r h a)
    (hall : ∀ q, ExistsMRLRC_MDS q g r h a → m ≤ q) :
    m ≤ qStarMDS g r h a :=
  le_csInf hne hall

lemma two_le_of_existsMRLRC {q g r h a : ℕ} (h : ExistsMRLRC q g r h a) : 2 ≤ q := by
  rcases h with ⟨F, _, _, rfl, _⟩
  exact Fintype.one_lt_card

lemma isPrimePow_of_existsMRLRC {q g r h a : ℕ} (h : ExistsMRLRC q g r h a) : IsPrimePow q := by
  rcases h with ⟨F, _, _, rfl, _⟩
  exact FiniteField.isPrimePow_card F

end FieldSizeDefs

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
