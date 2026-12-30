import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Core Definitions and Dimension Collapse (Section II)

This module formalizes Definition 1 (Linear Coded Computation Scheme and Recovery Threshold),
the tensor subspace equivalence (Eq. 4), scalar-extension invariance, monotonicity, the
definitions of `K*_F(p1,p2,p3; N)` and `K*_F(p1,p2,p3)`, and Lemma 1 (Dimension Collapse
and Zero-Set Bound) from the manuscript.
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open Matrix Submodule Finset BigOperators

section TensorDefs

variable {F : Type*} [CommRing F]

/-- The rank-`≤ 1` tensor `X ⊗ Y` represented as a `(p₁×p₂) × (p₂×p₃)` matrix. -/
def workerTensor {p1 p2 p3 : ℕ}
    (X : Matrix (Fin p1) (Fin p2) F) (Y : Matrix (Fin p2) (Fin p3) F) :
    Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F :=
  Matrix.of fun uv vw => X uv.1 uv.2 * Y vw.1 vw.2

/-- The `(u, w)` matrix-multiplication target tensor `T_{uw} = ∑_v E_{uv} ⊗ E'_{vw}`. -/
def targetTensor {p1 p2 p3 : ℕ} (u : Fin p1) (w : Fin p3) :
    Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F :=
  Matrix.of fun uv vw => if uv.1 = u ∧ vw.2 = w ∧ uv.2 = vw.1 then 1 else 0

/-- The `p₁ p₃`-dimensional matrix-multiplication target subspace `𝒲 ⊆ U ⊗ V`. -/
def targetSubspace (F : Type*) [CommRing F] (p1 p2 p3 : ℕ) :
    Submodule F (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F) :=
  Submodule.span F (Set.range fun uw : Fin p1 × Fin p3 => targetTensor (F := F) (p2 := p2) uw.1 uw.2)

/-- Standard Frobenius bilinear pairing `⟨A, B⟩ = ∑_{i,j} A_{ij} B_{ij}`. -/
def frobPairing {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n F) : F :=
  ∑ i : m, ∑ j : n, A i j * B i j

lemma targetTensor_eq_sum_single {p1 p2 p3 : ℕ} (u : Fin p1) (w : Fin p3) :
    targetTensor (F := F) (p2 := p2) u w =
      ∑ v : Fin p2, workerTensor (Matrix.single u v (1 : F)) (Matrix.single v w (1 : F)) := by
  ext ⟨u', v1⟩ ⟨v2, w'⟩
  simp only [targetTensor, workerTensor, Matrix.of_apply, Matrix.sum_apply]
  by_cases h : u' = u ∧ w' = w ∧ v1 = v2
  · rcases h with ⟨rfl, rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl, rfl⟩]
    rw [Finset.sum_eq_single v1]
    · simp [Matrix.single]
    · intro b _ hb
      simp [Matrix.single, hb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_cases h1 : u = u' ∧ v = v1
    · by_cases h2 : v = v2 ∧ w = w'
      · exact (h ⟨h1.1.symm, h2.2.symm, h1.2.symm.trans h2.1⟩).elim
      · simp [Matrix.single, h2]
    · simp [Matrix.single, h1]

lemma targetTensor_mem_targetSubspace {p1 p2 p3 : ℕ} (u : Fin p1) (w : Fin p3) :
    targetTensor (F := F) (p2 := p2) u w ∈ targetSubspace F p1 p2 p3 :=
  Submodule.subset_span ⟨(u, w), rfl⟩

/-- `T_{uw}` are linearly independent whenever `p₂ > 0`. -/
lemma linearIndependent_targetTensor {F : Type*} [Field F] {p1 p2 p3 : ℕ} (hp2 : 0 < p2) :
    LinearIndependent F (fun uw : Fin p1 × Fin p3 => targetTensor (F := F) (p2 := p2) uw.1 uw.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg uw
  have h0 := congr_fun (congr_fun hg (uw.1, ⟨0, hp2⟩)) (⟨0, hp2⟩, uw.2)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    targetTensor, Matrix.of_apply] at h0
  rw [Finset.sum_eq_single uw] at h0
  · simpa using h0
  · intro b _ hb
    split_ifs with h1
    · exact (hb (Prod.ext h1.1.symm h1.2.1.symm)).elim
    · simp
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma finrank_targetSubspace {F : Type*} [Field F] {p1 p2 p3 : ℕ} (hp2 : 0 < p2) :
    Module.finrank F (targetSubspace F p1 p2 p3) = p1 * p3 := by
  unfold targetSubspace
  rw [finrank_span_eq_card (linearIndependent_targetTensor hp2)]
  simp [Fintype.card_prod]

end TensorDefs

section SchemeDefs

/-- Definition 1: An `N`-worker linear coded computation scheme for `(p₁, p₂, p₃)` over `F`. -/
structure LinearCodedScheme (F : Type*) (p1 p2 p3 N : ℕ) where
  X : Fin N → Matrix (Fin p1) (Fin p2) F
  Y : Fin N → Matrix (Fin p2) (Fin p3) F

namespace LinearCodedScheme

variable {F : Type*}

/-- The rank-`≤ 1` tensor `M_j = X_j ⊗ Y_j` of worker `j`. -/
def tensor [CommRing F] {p1 p2 p3 N : ℕ} (S : LinearCodedScheme F p1 p2 p3 N) (j : Fin N) :
    Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F :=
  workerTensor (S.X j) (S.Y j)

/-- The global span `L = span_F {M_1, ..., M_N}`. -/
def globalSpan [CommRing F] {p1 p2 p3 N : ℕ} (S : LinearCodedScheme F p1 p2 p3 N) :
    Submodule F (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F) :=
  Submodule.span F (Set.range S.tensor)

/-- The span of workers in a subset `T ⊆ [N]`. -/
def subsetSpan [CommRing F] {p1 p2 p3 N : ℕ} (S : LinearCodedScheme F p1 p2 p3 N)
    (T : Finset (Fin N)) :
    Submodule F (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F) :=
  Submodule.span F (S.tensor '' (T : Set (Fin N)))

lemma mem_subsetSpan_iff [CommRing F] {p1 p2 p3 N : ℕ}
    (S : LinearCodedScheme F p1 p2 p3 N) (T : Finset (Fin N))
    (M : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F) :
    M ∈ S.subsetSpan T ↔ ∃ c : Fin N → F, ∑ j ∈ T, c j • S.tensor j = M := by
  classical
  rw [subsetSpan, Submodule.mem_span_image_finset_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun j => if hj : j ∈ T then c ⟨j, hj⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort T]
    congr 1; ext ⟨j, hj⟩
    simp [hj]
  · rintro ⟨c, hc⟩
    refine ⟨fun j => c j.1, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort T]

/-- Worker `j`'s submatrix product `C̃_j` on block matrices `A, B` (Eq. 2). -/
def workerOutput [CommRing F] {p1 p2 p3 N b1 b2 b3 : ℕ}
    (S : LinearCodedScheme F p1 p2 p3 N) (j : Fin N)
    (A : Fin p1 → Fin p2 → Matrix (Fin b1) (Fin b2) F)
    (B : Fin p2 → Fin p3 → Matrix (Fin b2) (Fin b3) F) :
    Matrix (Fin b1) (Fin b3) F :=
  (∑ u : Fin p1, ∑ v : Fin p2, S.X j u v • A u v) *
  (∑ v' : Fin p2, ∑ w : Fin p3, S.Y j v' w • B v' w)

/-- Definition 1 (block-matrix form): recovery threshold `K ≤ N` for block sizes `(b₁, b₂, b₃)`. -/
def HasBlockRecoveryThreshold [CommRing F] {p1 p2 p3 N : ℕ}
    (S : LinearCodedScheme F p1 p2 p3 N) (b1 b2 b3 K : ℕ) : Prop :=
  K ≤ N ∧
  ∀ T : Finset (Fin N), T.card = K →
    ∀ (u : Fin p1) (w : Fin p3),
      ∃ c : Fin N → F,
        ∀ (A : Fin p1 → Fin p2 → Matrix (Fin b1) (Fin b2) F)
          (B : Fin p2 → Fin p3 → Matrix (Fin b2) (Fin b3) F),
          ∑ j ∈ T, c j • S.workerOutput j A B = ∑ v : Fin p2, A u v * B v w

/-- Eq. (4) (tensor-subspace form): recovery threshold `K ≤ N`. -/
def HasRecoveryThreshold [CommRing F] {p1 p2 p3 N : ℕ}
    (S : LinearCodedScheme F p1 p2 p3 N) (K : ℕ) : Prop :=
  K ≤ N ∧
  ∀ T : Finset (Fin N), T.card = K →
    targetSubspace F p1 p2 p3 ≤ S.subsetSpan T

lemma workerOutput_expand [CommRing F] {p1 p2 p3 N b1 b2 b3 : ℕ}
    (S : LinearCodedScheme F p1 p2 p3 N) (j : Fin N)
    (A : Fin p1 → Fin p2 → Matrix (Fin b1) (Fin b2) F)
    (B : Fin p2 → Fin p3 → Matrix (Fin b2) (Fin b3) F) :
    S.workerOutput j A B =
      ∑ uv : Fin p1 × Fin p2, ∑ vw : Fin p2 × Fin p3,
        S.tensor j uv vw • (A uv.1 uv.2 * B vw.1 vw.2) := by
  unfold workerOutput tensor workerTensor
  rw [Fintype.sum_prod_type, Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro u _
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro v _
  rw [Fintype.sum_prod_type, Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro v' _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro w _
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.of_apply]
  rw [mul_comm]

/-- Equivalence between Definition 1 (`HasBlockRecoveryThreshold`) and Eq. (4) (`HasRecoveryThreshold`)
for all positive block dimensions `b₁, b₂, b₃ > 0`. -/
theorem hasBlockRecoveryThreshold_iff_hasRecoveryThreshold [Field F] {p1 p2 p3 N b1 b2 b3 K : ℕ}
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hb3 : 0 < b3)
    (S : LinearCodedScheme F p1 p2 p3 N) :
    S.HasBlockRecoveryThreshold b1 b2 b3 K ↔ S.HasRecoveryThreshold K := by
  constructor
  · rintro ⟨hKN, hrec⟩
    refine ⟨hKN, fun T hT => ?_⟩
    rw [targetSubspace, Submodule.span_le]
    rintro _ ⟨⟨u, w⟩, rfl⟩
    obtain ⟨c, hc⟩ := hrec T hT u w
    change targetTensor (F := F) (p2 := p2) u w ∈ S.subsetSpan T
    rw [S.mem_subsetSpan_iff]
    refine ⟨c, ?_⟩
    ext ⟨u', v1⟩ ⟨v2, w'⟩
    let A : Fin p1 → Fin p2 → Matrix (Fin b1) (Fin b2) F :=
      fun u0 v0 => if u0 = u' ∧ v0 = v1 then Matrix.single ⟨0, hb1⟩ ⟨0, hb2⟩ 1 else 0
    let B : Fin p2 → Fin p3 → Matrix (Fin b2) (Fin b3) F :=
      fun v0 w0 => if v0 = v2 ∧ w0 = w' then Matrix.single ⟨0, hb2⟩ ⟨0, hb3⟩ 1 else 0
    have hAB := congr_fun (congr_fun (hc A B) ⟨0, hb1⟩) ⟨0, hb3⟩
    have hprod : ∀ x y z t,
        (A x y * B z t) ⟨0, hb1⟩ ⟨0, hb3⟩ =
          if (x = u' ∧ y = v1) ∧ (z = v2 ∧ t = w') then (1 : F) else 0 := by
      intro x y z t
      dsimp only [A, B]
      by_cases h1 : x = u' ∧ y = v1
      · by_cases h2 : z = v2 ∧ t = w'
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Matrix.single_mul_single_same]
          simp [Matrix.single]
        · simp [h1, h2]
      · simp [h1]
    have hlhs : (∑ j ∈ T, c j • S.workerOutput j A B) ⟨0, hb1⟩ ⟨0, hb3⟩ =
        ∑ j ∈ T, c j * S.tensor j (u', v1) (v2, w') := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1; ext j
      rw [S.workerOutput_expand j A B]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hprod]
      congr 1
      rw [Finset.sum_eq_single (u', v1)]
      · rw [Finset.sum_eq_single (v2, w')]
        · simp
        · intro vw _ hvw
          have hne : ¬ ((u' = u' ∧ v1 = v1) ∧ (vw.1 = v2 ∧ vw.2 = w')) := by
            rintro ⟨_, h1, h2⟩; exact hvw (Prod.ext h1 h2)
          rw [if_neg hne, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro uv _ huv
        apply Finset.sum_eq_zero
        intro vw _
        have hne : ¬ ((uv.1 = u' ∧ uv.2 = v1) ∧ (vw.1 = v2 ∧ vw.2 = w')) := by
          rintro ⟨⟨h1, h2⟩, _⟩; exact huv (Prod.ext h1 h2)
        rw [if_neg hne, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hrhs : (∑ v : Fin p2, A u v * B v w) ⟨0, hb1⟩ ⟨0, hb3⟩ =
        targetTensor (F := F) (p2 := p2) u w (u', v1) (v2, w') := by
      simp only [Matrix.sum_apply, hprod, targetTensor, Matrix.of_apply]
      by_cases hcond : u' = u ∧ w' = w ∧ v1 = v2
      · rcases hcond with ⟨hu, hw, hv⟩
        rw [if_pos ⟨hu, hw, hv⟩]
        rw [Finset.sum_eq_single v1]
        · simp [hu, hw, hv]
        · intro v _ hvne
          have hne : ¬ ((u = u' ∧ v = v1) ∧ (v = v2 ∧ w = w')) := by
            rintro ⟨⟨_, h1⟩, _⟩; exact hvne h1
          rw [if_neg hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero
        intro v _
        have hne : ¬ ((u = u' ∧ v = v1) ∧ (v = v2 ∧ w = w')) := by
          rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          exact hcond ⟨h1.symm, h4.symm, h2.symm.trans h3⟩
        rw [if_neg hne]
    rw [hlhs, hrhs] at hAB
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hAB
  · rintro ⟨hKN, hsub⟩
    refine ⟨hKN, fun T hT u w => ?_⟩
    have hmem : targetTensor (F := F) (p2 := p2) u w ∈ S.subsetSpan T :=
      hsub T hT (targetTensor_mem_targetSubspace u w)
    rw [S.mem_subsetSpan_iff] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, fun A B => ?_⟩
    have h1 : ∑ j ∈ T, c j • S.workerOutput j A B =
        ∑ uv : Fin p1 × Fin p2, ∑ vw : Fin p2 × Fin p3,
          (∑ j ∈ T, c j • S.tensor j) uv vw • (A uv.1 uv.2 * B vw.1 vw.2) := by
      calc ∑ j ∈ T, c j • S.workerOutput j A B
          = ∑ j ∈ T, c j • (∑ uv : Fin p1 × Fin p2, ∑ vw : Fin p2 × Fin p3,
              S.tensor j uv vw • (A uv.1 uv.2 * B vw.1 vw.2)) := by
            congr 1; ext j; rw [S.workerOutput_expand]
        _ = ∑ j ∈ T, ∑ uv : Fin p1 × Fin p2, ∑ vw : Fin p2 × Fin p3,
              (c j * S.tensor j uv vw) • (A uv.1 uv.2 * B vw.1 vw.2) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro uv _
            rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro vw _
            rw [smul_smul]
        _ = ∑ uv : Fin p1 × Fin p2, ∑ vw : Fin p2 × Fin p3,
              ∑ j ∈ T, (c j * S.tensor j uv vw) • (A uv.1 uv.2 * B vw.1 vw.2) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro uv _
            rw [Finset.sum_comm]
        _ = ∑ uv : Fin p1 × Fin p2, ∑ vw : Fin p2 × Fin p3,
              (∑ j ∈ T, c j • S.tensor j) uv vw • (A uv.1 uv.2 * B vw.1 vw.2) := by
            apply Finset.sum_congr rfl; intro uv _
            apply Finset.sum_congr rfl; intro vw _
            rw [← Finset.sum_smul]
            congr 1
            simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h1, hc]
    simp only [targetTensor, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · apply Finset.sum_congr rfl; intro v _
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hw'; simp [hw']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro v' _ hv'
        apply Finset.sum_eq_zero; intro w' _
        simp [Ne.symm hv']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro u' _ hu'
      apply Finset.sum_eq_zero; intro v _
      apply Finset.sum_eq_zero; intro vw _
      simp [hu']
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Monotonicity in `K`: a scheme of threshold `K ≤ K' ≤ N` also has threshold `K'`. -/
lemma HasRecoveryThreshold.mono_K [CommRing F] {p1 p2 p3 N K K' : ℕ}
    {S : LinearCodedScheme F p1 p2 p3 N}
    (hS : S.HasRecoveryThreshold K) (hKK' : K ≤ K') (hK'N : K' ≤ N) :
    S.HasRecoveryThreshold K' := by
  refine ⟨hK'N, fun T hT => ?_⟩
  obtain ⟨T0, hT0sub, hT0card⟩ := Finset.exists_subset_card_eq (hT ▸ hKK')
  exact (hS.2 T0 hT0card).trans (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hT0sub)))

/-- Restricting a scheme along an injection `ι : Fin N' ↪ Fin N`. -/
def restrict {p1 p2 p3 N N' : ℕ} (S : LinearCodedScheme F p1 p2 p3 N) (ι : Fin N' ↪ Fin N) :
    LinearCodedScheme F p1 p2 p3 N' where
  X j := S.X (ι j)
  Y j := S.Y (ι j)

lemma HasRecoveryThreshold.restrict [CommRing F] {p1 p2 p3 N N' K : ℕ}
    {S : LinearCodedScheme F p1 p2 p3 N} (hS : S.HasRecoveryThreshold K)
    (ι : Fin N' ↪ Fin N) (hKN' : K ≤ N') :
    (S.restrict ι).HasRecoveryThreshold K := by
  refine ⟨hKN', fun T hT => ?_⟩
  have hcard : (T.map ι).card = K := by rw [Finset.card_map, hT]
  have hsub := hS.2 (T.map ι) hcard
  have himg : (S.restrict ι).tensor '' (T : Set (Fin N')) = S.tensor '' ((T.map ι : Finset (Fin N)) : Set (Fin N)) := by
    ext M
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨ι j, ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨i, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
  simpa [subsetSpan, himg] using hsub

/-- Scalar extension of a scheme along a ring homomorphism `φ : F →+* K'`. -/
def mapRingHom {K' : Type*} [CommRing F] [CommRing K']
    (φ : F →+* K') {p1 p2 p3 N : ℕ} (S : LinearCodedScheme F p1 p2 p3 N) :
    LinearCodedScheme K' p1 p2 p3 N where
  X j := (S.X j).map φ
  Y j := (S.Y j).map φ

lemma mapRingHom_tensor {K' : Type*} [CommRing F] [CommRing K']
    (φ : F →+* K') {p1 p2 p3 N : ℕ} (S : LinearCodedScheme F p1 p2 p3 N) (j : Fin N) :
    (S.mapRingHom φ).tensor j = (S.tensor j).map φ := by
  ext uv vw
  simp [mapRingHom, tensor, workerTensor, map_mul]

/-- Scalar extension preserves recovery threshold `K` (Section II). -/
lemma HasRecoveryThreshold.mapRingHom {K' : Type*} [CommRing F] [CommRing K']
    (φ : F →+* K') {p1 p2 p3 N K : ℕ} {S : LinearCodedScheme F p1 p2 p3 N}
    (hS : S.HasRecoveryThreshold K) :
    (S.mapRingHom φ).HasRecoveryThreshold K := by
  refine ⟨hS.1, fun T hT => ?_⟩
  rw [targetSubspace, Submodule.span_le]
  rintro _ ⟨⟨u, w⟩, rfl⟩
  have hmem : targetTensor (F := F) (p2 := p2) u w ∈ S.subsetSpan T :=
    hS.2 T hT (targetTensor_mem_targetSubspace u w)
  rw [S.mem_subsetSpan_iff] at hmem
  obtain ⟨c, hc⟩ := hmem
  change targetTensor (F := K') (p2 := p2) u w ∈ (S.mapRingHom φ).subsetSpan T
  rw [(S.mapRingHom φ).mem_subsetSpan_iff]
  refine ⟨fun j => φ (c j), ?_⟩
  ext uv vw
  have h1 := congr_arg φ (congr_fun (congr_fun hc uv) vw)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at h1
  have h2 : targetTensor (F := K') (p2 := p2) u w uv vw =
      φ (targetTensor (F := F) (p2 := p2) u w uv vw) := by
    simp only [targetTensor, Matrix.of_apply]
    split_ifs <;> simp
  rw [h2, ← h1]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mapRingHom_tensor, Matrix.map_apply]

end LinearCodedScheme

/-- Minimum recovery threshold `K*_F(p₁, p₂, p₃; N) ∈ ℕ∞` achievable with `N` workers. -/
noncomputable def optThresholdFinite (F : Type*) [CommRing F] (p1 p2 p3 N : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ K : ℕ, (K : ℕ∞) = k ∧ ∃ S : LinearCodedScheme F p1 p2 p3 N, S.HasRecoveryThreshold K}

/-- Optimal uniform recovery threshold `K*_F(p₁, p₂, p₃) ∈ ℕ∞` (Eq. 1'):
`inf {K ≥ 1 : ∀ N ≥ K, K*_F(p₁, p₂, p₃; N) ≤ K}`. -/
noncomputable def optThreshold (F : Type*) [CommRing F] (p1 p2 p3 : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ K : ℕ, 1 ≤ K ∧ (K : ℕ∞) = k ∧
    ∀ N : ℕ, K ≤ N → optThresholdFinite F p1 p2 p3 N ≤ K}

lemma optThresholdFinite_le_of_scheme {F : Type*} [CommRing F] {p1 p2 p3 N K : ℕ}
    (S : LinearCodedScheme F p1 p2 p3 N) (hS : S.HasRecoveryThreshold K) :
    optThresholdFinite F p1 p2 p3 N ≤ K :=
  sInf_le ⟨K, rfl, S, hS⟩

lemma le_optThresholdFinite_of_no_scheme {F : Type*} [CommRing F] {p1 p2 p3 N B : ℕ}
    (h : ∀ K < B, ∀ S : LinearCodedScheme F p1 p2 p3 N, ¬ S.HasRecoveryThreshold K) :
    (B : ℕ∞) ≤ optThresholdFinite F p1 p2 p3 N := by
  apply le_sInf
  rintro k ⟨K, rfl, S, hS⟩
  by_contra hlt
  have hKB : K < B := by exact_mod_cast not_le.mp hlt
  exact h K hKB S hS

/-- If `N₁ ≤ N₂` and an `N₁`-worker scheme exists (i.e., `N₁ ≥ R`), then
`K*_F(p₁, p₂, p₃; N₁) ≤ K*_F(p₁, p₂, p₃; N₂)`. -/
lemma optThresholdFinite_mono {F : Type*} [CommRing F] {p1 p2 p3 N1 N2 : ℕ}
    (hN : N1 ≤ N2) (hex : ∃ S : LinearCodedScheme F p1 p2 p3 N1, S.HasRecoveryThreshold N1) :
    optThresholdFinite F p1 p2 p3 N1 ≤ optThresholdFinite F p1 p2 p3 N2 := by
  apply le_sInf
  rintro k ⟨K, rfl, S, hS⟩
  by_cases hKN1 : K ≤ N1
  · exact optThresholdFinite_le_of_scheme (S.restrict (Fin.castLEEmb hN)) (hS.restrict _ hKN1)
  · obtain ⟨S1, hS1⟩ := hex
    have h1 : optThresholdFinite F p1 p2 p3 N1 ≤ N1 := optThresholdFinite_le_of_scheme S1 hS1
    have h2 : (N1 : ℕ∞) ≤ K := by exact_mod_cast le_of_not_ge hKN1
    exact h1.trans h2

lemma optThreshold_le_of_forall {F : Type*} [CommRing F] {p1 p2 p3 K : ℕ}
    (hK : 1 ≤ K) (h : ∀ N, K ≤ N → ∃ S : LinearCodedScheme F p1 p2 p3 N, S.HasRecoveryThreshold K) :
    optThreshold F p1 p2 p3 ≤ K := by
  apply sInf_le
  refine ⟨K, hK, rfl, fun N hKN => ?_⟩
  obtain ⟨S, hS⟩ := h N hKN
  exact optThresholdFinite_le_of_scheme S hS

lemma le_optThreshold_of_no_scheme {F : Type*} [CommRing F] {p1 p2 p3 N0 B : ℕ}
    (hBN0 : B ≤ N0)
    (h : ∀ K < B, ∀ S : LinearCodedScheme F p1 p2 p3 N0, ¬ S.HasRecoveryThreshold K) :
    (B : ℕ∞) ≤ optThreshold F p1 p2 p3 := by
  apply le_sInf
  rintro k ⟨K, _, rfl, hK⟩
  by_contra hlt
  have hKB : K < B := by exact_mod_cast not_le.mp hlt
  have hle : optThresholdFinite F p1 p2 p3 (max K N0) ≤ K := hK (max K N0) (le_max_left _ _)
  have hlt_top : optThresholdFinite F p1 p2 p3 (max K N0) < (K + 1 : ℕ) :=
    lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self K)
  rw [optThresholdFinite, sInf_lt_iff] at hlt_top
  rcases hlt_top with ⟨_, ⟨K', rfl, S, hS⟩, hK'lt⟩
  have hK'leK : K' ≤ K := Nat.lt_succ_iff.mp (by exact_mod_cast hK'lt)
  have hK'N0 : K' ≤ N0 := le_trans hK'leK (le_trans (le_of_lt hKB) hBN0)
  exact h K' (lt_of_le_of_lt hK'leK hKB)
    (S.restrict (Fin.castLEEmb (le_max_right K N0)))
    (hS.restrict _ hK'N0)

end SchemeDefs

section Lemma1

variable {F : Type*} [Field F]

private lemma finrank_subsetSpan_le {p1 p2 p3 N : ℕ}
    (S : LinearCodedScheme F p1 p2 p3 N) (T : Finset (Fin N)) :
    Module.finrank F (S.subsetSpan T) ≤ T.card := by
  let g : (T → F) →ₗ[F] Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F :=
    { toFun := fun c => ∑ j : T, c j • S.tensor j.1
      map_add' := fun c1 c2 => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [smul_smul, Finset.smul_sum] }
  have hrange : LinearMap.range g = S.subsetSpan T := by
    ext M
    rw [LinearMap.mem_range, S.mem_subsetSpan_iff]
    constructor
    · rintro ⟨c, rfl⟩
      classical
      refine ⟨fun j => if hj : j ∈ T then c ⟨j, hj⟩ else 0, ?_⟩
      rw [← Finset.sum_coe_sort T]
      apply Finset.sum_congr rfl; intro ⟨j, hj⟩ _; simp [hj]
    · rintro ⟨c, rfl⟩
      refine ⟨fun j => c j.1, ?_⟩
      exact Finset.sum_coe_sort T (fun j => c j • S.tensor j)
  rw [← hrange]
  calc Module.finrank F (LinearMap.range g)
      ≤ Module.finrank F (T → F) := LinearMap.finrank_range_le g
    _ = T.card := by simp

private lemma finrank_comap_subtype_eq {V : Type*} [AddCommGroup V] [Module F V]
    {P Q : Submodule F V} (hPQ : P ≤ Q) :
    Module.finrank F (P.comap Q.subtype) = Module.finrank F P := by
  have hmap : (P.comap Q.subtype).map Q.subtype = P :=
    Submodule.map_comap_eq_self (by simpa using hPQ)
  calc Module.finrank F (P.comap Q.subtype)
      = Module.finrank F ((P.comap Q.subtype).map Q.subtype) :=
        (Submodule.finrank_map_subtype_eq Q (P.comap Q.subtype)).symm
    _ = Module.finrank F P := by rw [hmap]

private lemma finrank_map_mkQ_add {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W U : Submodule F V} (hWU : W ≤ U) :
    Module.finrank F (U.map W.mkQ) + Module.finrank F W = Module.finrank F U := by
  let f : U →ₗ[F] (V ⧸ W) := W.mkQ.comp U.subtype
  have hrange : LinearMap.range f = U.map W.mkQ := by
    ext q; simp [f, LinearMap.mem_range, Submodule.mem_map]
  have hker : LinearMap.ker f = W.comap U.subtype := by
    ext ⟨x, hx⟩
    change W.mkQ x = 0 ↔ x ∈ W
    exact Submodule.Quotient.mk_eq_zero W
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, finrank_comap_subtype_eq hWU] at h
  exact h

/-- **Lemma 1(a)** (Dimension Collapse): For any `N`-worker linear coded computation scheme
with recovery threshold `K ≤ N` (for positive `p₁, p₂, p₃`), `dim_F L ≤ K`,
where `L = span_F {M_1, ..., M_N}`. -/
theorem lemma_1a_dim_collapse {p1 p2 p3 N K : ℕ} (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3)
    (S : LinearCodedScheme F p1 p2 p3 N) (hS : S.HasRecoveryThreshold K) :
    Module.finrank F S.globalSpan ≤ K := by
  classical
  let W := targetSubspace F p1 p2 p3
  obtain ⟨T0, hT0⟩ : ∃ T0 : Finset (Fin N), T0.card = K := by
    obtain ⟨T0, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (by simpa using hS.1)
    exact ⟨T0, hcard⟩
  have hW_le_L : W ≤ S.globalSpan := by
    refine (hS.2 T0 hT0).trans (Submodule.span_mono ?_)
    rintro _ ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  have hdimW : Module.finrank F W = p1 * p3 := finrank_targetSubspace hp2
  have hp13_le_K : p1 * p3 ≤ K := by
    have h1 : Module.finrank F W ≤ Module.finrank F (S.subsetSpan T0) :=
      Submodule.finrank_mono (hS.2 T0 hT0)
    have h2 : Module.finrank F (S.subsetSpan T0) ≤ K := hT0 ▸ finrank_subsetSpan_le S T0
    omega
  by_contra hgt
  push Not at hgt
  let Q_L := S.globalSpan.map W.mkQ
  have hdimQ_add : Module.finrank F Q_L + Module.finrank F W = Module.finrank F S.globalSpan :=
    finrank_map_mkQ_add hW_le_L
  have hdimQ_ge : K - p1 * p3 + 1 ≤ Module.finrank F Q_L := by omega
  let v : Fin N → Q_L := fun j =>
    ⟨W.mkQ (S.tensor j), ⟨S.tensor j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩⟩
  have hv_span : Submodule.span F (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨q, ⟨x, hx, rfl⟩⟩ _
    change x ∈ Submodule.span F (Set.range S.tensor) at hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, hc⟩ := hx
    have hEq : (⟨W.mkQ x, ⟨x, by
        rw [← hc]; exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩⟩ : Q_L) =
        ∑ j : Fin N, c j • v j := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, v, ← hc, map_sum, map_smul]
    rw [hEq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨I, hI_sub, hI_span, hI_indep⟩ := exists_linearIndependent F (Set.range v)
  have hI_fin : I.Finite := Set.Finite.subset (Set.finite_range v) hI_sub
  let I_fin : Finset Q_L := hI_fin.toFinset
  have hI_coe : (I_fin : Set Q_L) = I := hI_fin.coe_toFinset
  have hI_card : I_fin.card = Module.finrank F Q_L := by
    have hsp : Submodule.span F (I_fin : Set Q_L) = ⊤ := by
      rw [hI_coe, hI_span, hv_span]
    have hind : LinearIndependent F (fun x : I_fin => (x : Q_L)) :=
      hI_indep.comp (fun x : I_fin => (⟨x.1, hI_coe ▸ x.2⟩ : I))
        (fun _ _ h => Subtype.ext (by simpa using congr_arg Subtype.val h))
    have h := finrank_span_eq_card hind
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hsp, finrank_top] at h
    simpa using h.symm
  obtain ⟨J_fin, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq (hI_card.symm ▸ hdimQ_ge)
  have hmem_range : ∀ q ∈ J_fin, ∃ j : Fin N, v j = q := fun q hq =>
    hI_sub (hI_fin.mem_toFinset.mp (hJ_sub hq))
  choose pre hpre using hmem_range
  let T : Finset (Fin N) := J_fin.attach.image (fun q => pre q.1 q.2)
  have hT_card : T.card = K - p1 * p3 + 1 := by
    have hinj : Set.InjOn (fun q : {x // x ∈ J_fin} => pre q.1 q.2) (J_fin.attach : Set {x // x ∈ J_fin}) := by
      intro a _ b _ hab
      dsimp only at hab
      apply Subtype.ext
      rw [← hpre a.1 a.2, ← hpre b.1 b.2, hab]
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hJ_card]
  have hT_le_K : T.card ≤ K := by
    have hp13_pos : 1 ≤ p1 * p3 := Nat.mul_pos hp1 hp3
    omega
  obtain ⟨S_sub, hT_sub_S, hS_card⟩ :=
    Finset.exists_superset_card_eq (s := T) hT_le_K (by simpa using hS.1)
  have hW_le_VS : W ≤ S.subsetSpan S_sub := hS.2 S_sub hS_card
  have hdim_QS_add : Module.finrank F ((S.subsetSpan S_sub).map W.mkQ) + Module.finrank F W =
      Module.finrank F (S.subsetSpan S_sub) := finrank_map_mkQ_add hW_le_VS
  have hdim_VS_le : Module.finrank F (S.subsetSpan S_sub) ≤ K :=
    hS_card ▸ finrank_subsetSpan_le S S_sub
  -- Map `J_fin` into `(S.subsetSpan S_sub).map W.mkQ` via `Subtype.val`.
  have hJ_le_QS : Submodule.span F (Subtype.val '' (J_fin : Set Q_L)) ≤ (S.subsetSpan S_sub).map W.mkQ := by
    rw [Submodule.span_le]
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨S.tensor (pre q hq), ?_, congr_arg Subtype.val (hpre q hq)⟩
    exact Submodule.subset_span ⟨pre q hq, hT_sub_S (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
  have hdim_QS_ge : K - p1 * p3 + 1 ≤ Module.finrank F ((S.subsetSpan S_sub).map W.mkQ) := by
    have hindJ : LinearIndependent F (fun x : J_fin => (x.1 : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F ⧸ W)) := by
      have hindJ0 : LinearIndependent F (fun x : J_fin => (x : Q_L)) :=
        hI_indep.comp (fun x : J_fin => (⟨x.1, hI_coe ▸ hJ_sub x.2⟩ : I))
          (fun _ _ h => Subtype.ext (by simpa using congr_arg Subtype.val h))
      exact hindJ0.map' Q_L.subtype (Submodule.ker_subtype Q_L)
    have hspJ : Module.finrank F (Submodule.span F (Subtype.val '' (J_fin : Set Q_L))) = K - p1 * p3 + 1 := by
      have h := finrank_span_eq_card hindJ
      have hrange : Set.range (fun x : J_fin => (x.1 : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F ⧸ W)) =
          Subtype.val '' (J_fin : Set Q_L) := by
        ext y; simp
      rw [hrange] at h
      simpa [hJ_card] using h
    rw [← hspJ]
    exact Submodule.finrank_mono hJ_le_QS
  omega

/-- **Lemma 1(b)** (Zero-Set Bound for `X`): For every nonzero `Λ ∈ F^{p₁ × p₂}`, the pairing
`⟨Λ, X_j⟩` vanishes for at most `K - 1` workers `j ∈ [N]`. -/
theorem lemma_1b_zero_set_X {p1 p2 p3 N K : ℕ} (hp3 : 0 < p3)
    (S : LinearCodedScheme F p1 p2 p3 N) (hS : S.HasRecoveryThreshold K)
    (Λ : Matrix (Fin p1) (Fin p2) F) (hΛ : Λ ≠ 0) :
    haveI := Classical.decEq F
    (Finset.univ.filter fun j : Fin N => frobPairing Λ (S.X j) = 0).card ≤ K - 1 := by
  classical
  by_contra hgt
  push Not at hgt
  have ⟨u0, v0, hΛne⟩ : ∃ u0 v0, Λ u0 v0 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hΛ (by ext u v; exact hall u v)
  have hKpos : 1 ≤ K := by
    by_contra hK0
    have hKeq : K = 0 := by omega
    subst hKeq
    have hsub := hS.2 ∅ rfl
    simp only [LinearCodedScheme.subsetSpan, Finset.coe_empty, Set.image_empty,
      Submodule.span_empty] at hsub
    have hmem : targetTensor (F := F) (p2 := p2) u0 ⟨0, hp3⟩ ∈ (⊥ : Submodule F _) :=
      hsub (targetTensor_mem_targetSubspace u0 ⟨0, hp3⟩)
    rw [Submodule.mem_bot] at hmem
    have h1 := congr_fun (congr_fun hmem (u0, v0)) (v0, ⟨0, hp3⟩)
    simp [targetTensor] at h1
  have hgeK : K ≤ (Finset.univ.filter fun j : Fin N => frobPairing Λ (S.X j) = 0).card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hgeK
  let w0 : Fin p3 := ⟨0, hp3⟩
  let Φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F →ₗ[F] F :=
    { toFun := fun M => ∑ u : Fin p1, ∑ v : Fin p2, Λ u v * M (u, v) (v0, w0)
      map_add' := fun M1 M2 => by
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        congr 1; ext u; congr 1; ext v; ring }
  have hΦ_zero : ∀ j ∈ T, Φ (S.tensor j) = 0 := by
    intro j hj
    have hpair : frobPairing Λ (S.X j) = 0 := (Finset.mem_filter.mp (hT_sub hj)).2
    change ∑ u : Fin p1, ∑ v : Fin p2, Λ u v * (S.X j u v * S.Y j v0 w0) = 0
    have : ∑ u : Fin p1, ∑ v : Fin p2, Λ u v * (S.X j u v * S.Y j v0 w0) =
        frobPairing Λ (S.X j) * S.Y j v0 w0 := by
      unfold frobPairing
      rw [Finset.sum_mul]
      congr 1; ext u
      rw [Finset.sum_mul]
      congr 1; ext v; ring
    rw [this, hpair, zero_mul]
  have hmem : targetTensor (F := F) (p2 := p2) u0 w0 ∈ S.subsetSpan T :=
    hS.2 T hT_card (targetTensor_mem_targetSubspace u0 w0)
  rw [S.mem_subsetSpan_iff] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hΦ_T : Φ (targetTensor (F := F) (p2 := p2) u0 w0) = 0 := by
    rw [← hc, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [map_smul, hΦ_zero j hj, smul_zero]
  have hΦ_val : Φ (targetTensor (F := F) (p2 := p2) u0 w0) = Λ u0 v0 := by
    change ∑ u : Fin p1, ∑ v : Fin p2, Λ u v * targetTensor (F := F) (p2 := p2) u0 w0 (u, v) (v0, w0) = Λ u0 v0
    rw [Finset.sum_eq_single u0]
    · rw [Finset.sum_eq_single v0]
      · simp [targetTensor]
      · intro v _ hv; simp [targetTensor, hv]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro u _ hu
      apply Finset.sum_eq_zero; intro v _
      simp [targetTensor, hu]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hΦ_val] at hΦ_T
  exact hΛne hΦ_T

/-- **Lemma 1(b)** (Zero-Set Bound for `Y`): For every nonzero `Γ ∈ F^{p₂ × p₃}`, the pairing
`⟨Γ, Y_j⟩` vanishes for at most `K - 1` workers `j ∈ [N]`. -/
theorem lemma_1b_zero_set_Y {p1 p2 p3 N K : ℕ} (hp1 : 0 < p1)
    (S : LinearCodedScheme F p1 p2 p3 N) (hS : S.HasRecoveryThreshold K)
    (Γ : Matrix (Fin p2) (Fin p3) F) (hΓ : Γ ≠ 0) :
    haveI := Classical.decEq F
    (Finset.univ.filter fun j : Fin N => frobPairing Γ (S.Y j) = 0).card ≤ K - 1 := by
  classical
  by_contra hgt
  push Not at hgt
  have ⟨v0, w0, hΓne⟩ : ∃ v0 w0, Γ v0 w0 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hΓ (by ext v w; exact hall v w)
  have hKpos : 1 ≤ K := by
    by_contra hK0
    have hKeq : K = 0 := by omega
    subst hKeq
    have hsub := hS.2 ∅ rfl
    simp only [LinearCodedScheme.subsetSpan, Finset.coe_empty, Set.image_empty,
      Submodule.span_empty] at hsub
    have hmem : targetTensor (F := F) (p2 := p2) ⟨0, hp1⟩ w0 ∈ (⊥ : Submodule F _) :=
      hsub (targetTensor_mem_targetSubspace ⟨0, hp1⟩ w0)
    rw [Submodule.mem_bot] at hmem
    have h1 := congr_fun (congr_fun hmem (⟨0, hp1⟩, v0)) (v0, w0)
    simp [targetTensor] at h1
  have hgeK : K ≤ (Finset.univ.filter fun j : Fin N => frobPairing Γ (S.Y j) = 0).card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hgeK
  let u0 : Fin p1 := ⟨0, hp1⟩
  let Φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F →ₗ[F] F :=
    { toFun := fun M => ∑ v : Fin p2, ∑ w : Fin p3, Γ v w * M (u0, v0) (v, w)
      map_add' := fun M1 M2 => by
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        congr 1; ext v; congr 1; ext w; ring }
  have hΦ_zero : ∀ j ∈ T, Φ (S.tensor j) = 0 := by
    intro j hj
    have hpair : frobPairing Γ (S.Y j) = 0 := (Finset.mem_filter.mp (hT_sub hj)).2
    change ∑ v : Fin p2, ∑ w : Fin p3, Γ v w * (S.X j u0 v0 * S.Y j v w) = 0
    have : ∑ v : Fin p2, ∑ w : Fin p3, Γ v w * (S.X j u0 v0 * S.Y j v w) =
        S.X j u0 v0 * frobPairing Γ (S.Y j) := by
      unfold frobPairing
      rw [Finset.mul_sum]
      congr 1; ext v
      rw [Finset.mul_sum]
      congr 1; ext w; ring
    rw [this, hpair, mul_zero]
  have hmem : targetTensor (F := F) (p2 := p2) u0 w0 ∈ S.subsetSpan T :=
    hS.2 T hT_card (targetTensor_mem_targetSubspace u0 w0)
  rw [S.mem_subsetSpan_iff] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hΦ_T : Φ (targetTensor (F := F) (p2 := p2) u0 w0) = 0 := by
    rw [← hc, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [map_smul, hΦ_zero j hj, smul_zero]
  have hΦ_val : Φ (targetTensor (F := F) (p2 := p2) u0 w0) = Γ v0 w0 := by
    change ∑ v : Fin p2, ∑ w : Fin p3, Γ v w * targetTensor (F := F) (p2 := p2) u0 w0 (u0, v0) (v, w) = Γ v0 w0
    rw [Finset.sum_eq_single v0]
    · rw [Finset.sum_eq_single w0]
      · simp [targetTensor]
      · intro w _ hw; simp [targetTensor, hw]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro v _ hv
      apply Finset.sum_eq_zero; intro w _
      simp [targetTensor, Ne.symm hv]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hΦ_val] at hΦ_T
  exact hΓne hΦ_T

end Lemma1

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
