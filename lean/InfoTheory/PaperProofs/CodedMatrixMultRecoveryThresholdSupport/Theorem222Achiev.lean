import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Card

/-!
# Entangled Polynomial Code Achievability for (2,2,2) and (2,3,2)

This module formalizes Step 1 of Theorem 1: over any field `F` with `N ≥ 9` distinct evaluation
points (in particular, any infinite field `F` for all `N ≥ 9`), the Entangled Polynomial code
achieves recovery threshold `K = 9` for `(2, 2, 2)`, giving `K*_F(2,2,2) ≤ 9`.
We also include the `(2, 3, 2)` EP code achieving `K = 14` (used in Corollary 1).
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open Matrix Submodule Finset BigOperators

section VandermondeHelper

variable {F : Type*} [Field F]

/-- If `v : Fin K → F` is injective and `M_j = ∑_{r=0}^{K-1} (v j)^r • C r`, then every `C r`
lies in `span_F {M_j : j ∈ Fin K}`. -/
lemma mem_span_of_vandermonde {V : Type*} [AddCommGroup V] [Module F V] {K : ℕ}
    (v : Fin K → F) (hv : Function.Injective v)
    (C : Fin K → V) (M : Fin K → V)
    (hM : ∀ j : Fin K, M j = ∑ r : Fin K, (v j) ^ (r : ℕ) • C r)
    (r0 : Fin K) :
    C r0 ∈ Submodule.span F (Set.range M) := by
  let A : Matrix (Fin K) (Fin K) F := Matrix.vandermonde v
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hv h))
  have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
  have hEq : ∑ j : Fin K, A⁻¹ r0 j • M j = C r0 := by
    calc ∑ j : Fin K, A⁻¹ r0 j • M j
        = ∑ j : Fin K, A⁻¹ r0 j • (∑ r : Fin K, A j r • C r) := by
          apply Finset.sum_congr rfl; intro j _
          rw [hM j]
          rfl
      _ = ∑ j : Fin K, ∑ r : Fin K, (A⁻¹ r0 j * A j r) • C r := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [smul_smul]
      _ = ∑ r : Fin K, (∑ j : Fin K, A⁻¹ r0 j * A j r) • C r := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_smul]
      _ = ∑ r : Fin K, (A⁻¹ * A) r0 r • C r := by
          apply Finset.sum_congr rfl; intro r _
          simp [Matrix.mul_apply]
      _ = ∑ r : Fin K, (if r0 = r then (1 : F) else 0) • C r := by
          rw [hmul]
          apply Finset.sum_congr rfl; intro r _
          simp [Matrix.one_apply]
      _ = C r0 := by
          rw [Finset.sum_eq_single r0]
          · simp
          · intro r _ hr; simp [hr.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [← hEq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- From an infinite type `F`, extract `N` pairwise distinct elements `Fin N ↪ F`. -/
lemma exists_embedding_fin_of_infinite [Infinite F] (N : ℕ) : Nonempty (Fin N ↪ F) :=
  ⟨Fin.valEmbedding.trans (Infinite.natEmbedding F)⟩

end VandermondeHelper

section EP222

variable {F : Type*} [Field F]

/-- Entangled Polynomial (EP) code for `(2, 2, 2)` evaluated at points `t : Fin N → F`:
`X(t) = [[1, t], [t^2, t^3]]`, `Y(t) = [[t, t^5], [1, t^4]]`. -/
def epScheme222 {N : ℕ} (t : Fin N → F) : LinearCodedScheme F 2 2 2 N where
  X j := !![1, t j; (t j)^2, (t j)^3]
  Y j := !![t j, (t j)^5; 1, (t j)^4]

/-- Degree-`r` coefficient tensor `C_r` of `X(t) ⊗ Y(t)` for the `(2, 2, 2)` EP code. -/
def epCoeff222 (r : Fin 9) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F :=
  Matrix.of fun uv vw =>
    let degX : ℕ := 2 * uv.1.val + uv.2.val
    let degY : ℕ := (1 - vw.1.val) + 4 * vw.2.val
    if degX + degY = r.val then 1 else 0

lemma epScheme222_tensor_eq_sum {N : ℕ} (t : Fin N → F) (j : Fin N) :
    (epScheme222 t).tensor j = ∑ r : Fin 9, (t j) ^ (r : ℕ) • epCoeff222 (F := F) r := by
  ext ⟨u, v1⟩ ⟨v2, w⟩
  simp only [LinearCodedScheme.tensor, workerTensor, epScheme222, epCoeff222,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases u <;> fin_cases v1 <;> fin_cases v2 <;> fin_cases w <;>
    simp [Fin.sum_univ_succ, pow_succ, mul_comm, mul_left_comm, mul_assoc] <;> ring

lemma epCoeff222_targets :
    epCoeff222 (F := F) ⟨1, by omega⟩ = targetTensor 0 0 ∧
    epCoeff222 (F := F) ⟨3, by omega⟩ = targetTensor 1 0 ∧
    epCoeff222 (F := F) ⟨5, by omega⟩ = targetTensor 0 1 ∧
    epCoeff222 (F := F) ⟨7, by omega⟩ = targetTensor 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext ⟨u, v1⟩ ⟨v2, w⟩
    simp only [epCoeff222, targetTensor, Matrix.of_apply]
    apply if_congr _ rfl rfl
    simp only [Fin.ext_iff]
    omega

/-- **Theorem 1 (Step 1 / Achievability)**: Over any field `F`, evaluating the `(2, 2, 2)` EP code
at `N ≥ 9` distinct points achieves recovery threshold `K = 9`. -/
theorem epScheme222_hasRecoveryThreshold {N : ℕ} (hN : 9 ≤ N)
    (t : Fin N → F) (ht : Function.Injective t) :
    (epScheme222 t).HasRecoveryThreshold 9 := by
  refine ⟨hN, fun T hT => ?_⟩
  rw [targetSubspace, Submodule.span_le]
  rintro _ ⟨⟨u, w⟩, rfl⟩
  let e : Fin 9 ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
  have hmem_range : ∀ r : Fin 9, epCoeff222 (F := F) r ∈
      Submodule.span F (Set.range fun i : Fin 9 => (epScheme222 t).tensor (e i).1) := by
    intro r
    exact mem_span_of_vandermonde (fun i => t (e i).1)
      (fun i1 i2 h => e.injective (Subtype.ext (ht h)))
      (epCoeff222 (F := F))
      (fun i => (epScheme222 t).tensor (e i).1)
      (fun i => epScheme222_tensor_eq_sum t (e i).1) r
  have hspan_le : Submodule.span F (Set.range fun i : Fin 9 => (epScheme222 t).tensor (e i).1) ≤
      (epScheme222 t).subsetSpan T := by
    rw [LinearCodedScheme.subsetSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(e i).1, (e i).2, rfl⟩
  have htargets := epCoeff222_targets (F := F)
  fin_cases u <;> fin_cases w
  · change targetTensor 0 0 ∈ _; rw [← htargets.1]; exact hspan_le (hmem_range ⟨1, by omega⟩)
  · change targetTensor 0 1 ∈ _; rw [← htargets.2.2.1]; exact hspan_le (hmem_range ⟨5, by omega⟩)
  · change targetTensor 1 0 ∈ _; rw [← htargets.2.1]; exact hspan_le (hmem_range ⟨3, by omega⟩)
  · change targetTensor 1 1 ∈ _; rw [← htargets.2.2.2]; exact hspan_le (hmem_range ⟨7, by omega⟩)

/-- Over every infinite field `F`, `K*_F(2, 2, 2) ≤ 9`. -/
theorem optThreshold_222_le_nine [Infinite F] : optThreshold F 2 2 2 ≤ 9 := by
  apply optThreshold_le_of_forall (K := 9) (by omega)
  intro N hN
  obtain ⟨ι⟩ := exists_embedding_fin_of_infinite (F := F) N
  exact ⟨epScheme222 ι, epScheme222_hasRecoveryThreshold hN ι ι.injective⟩

end EP222

section EP232

variable {F : Type*} [Field F]

/-- Entangled Polynomial (EP) code for `(2, 3, 2)` evaluated at points `t : Fin N → F`:
`X_{uv}(t) = t^{3u + v}`, `Y_{vw}(t) = t^{(2 - v) + 6w}`, degree `5 + 8 = 13`, threshold `14`. -/
def epScheme232 {N : ℕ} (t : Fin N → F) : LinearCodedScheme F 2 3 2 N where
  X j := Matrix.of fun u v => (t j) ^ (3 * u.val + v.val)
  Y j := Matrix.of fun v w => (t j) ^ ((2 - v.val) + 6 * w.val)

def epCoeff232 (r : Fin 14) : Matrix (Fin 2 × Fin 3) (Fin 3 × Fin 2) F :=
  Matrix.of fun uv vw =>
    if (3 * uv.1.val + uv.2.val) + ((2 - vw.1.val) + 6 * vw.2.val) = r.val then 1 else 0

lemma epScheme232_tensor_eq_sum {N : ℕ} (t : Fin N → F) (j : Fin N) :
    (epScheme232 t).tensor j = ∑ r : Fin 14, (t j) ^ (r : ℕ) • epCoeff232 (F := F) r := by
  ext ⟨u, v1⟩ ⟨v2, w⟩
  simp only [LinearCodedScheme.tensor, workerTensor, epScheme232, epCoeff232,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hlt : (3 * u.val + v1.val) + ((2 - v2.val) + 6 * w.val) < 14 := by omega
  let r0 : Fin 14 := ⟨(3 * u.val + v1.val) + ((2 - v2.val) + 6 * w.val), hlt⟩
  rw [Finset.sum_eq_single r0]
  · simp [r0, pow_add]
  · intro r _ hr
    have hne : (3 * u.val + v1.val) + ((2 - v2.val) + 6 * w.val) ≠ r.val :=
      fun h => hr (Fin.ext h.symm)
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma epCoeff232_targets :
    epCoeff232 (F := F) ⟨2, by omega⟩ = targetTensor 0 0 ∧
    epCoeff232 (F := F) ⟨5, by omega⟩ = targetTensor 1 0 ∧
    epCoeff232 (F := F) ⟨8, by omega⟩ = targetTensor 0 1 ∧
    epCoeff232 (F := F) ⟨11, by omega⟩ = targetTensor 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext ⟨u, v1⟩ ⟨v2, w⟩
    simp only [epCoeff232, targetTensor, Matrix.of_apply]
    apply if_congr _ rfl rfl
    simp only [Fin.ext_iff]
    omega

/-- Over any field `F`, evaluating the `(2, 3, 2)` EP code at `N ≥ 14` distinct points
achieves recovery threshold `K = 14`. -/
theorem epScheme232_hasRecoveryThreshold {N : ℕ} (hN : 14 ≤ N)
    (t : Fin N → F) (ht : Function.Injective t) :
    (epScheme232 t).HasRecoveryThreshold 14 := by
  refine ⟨hN, fun T hT => ?_⟩
  rw [targetSubspace, Submodule.span_le]
  rintro _ ⟨⟨u, w⟩, rfl⟩
  let e : Fin 14 ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
  have hmem_range : ∀ r : Fin 14, epCoeff232 (F := F) r ∈
      Submodule.span F (Set.range fun i : Fin 14 => (epScheme232 t).tensor (e i).1) := by
    intro r
    exact mem_span_of_vandermonde (fun i => t (e i).1)
      (fun i1 i2 h => e.injective (Subtype.ext (ht h)))
      (epCoeff232 (F := F))
      (fun i => (epScheme232 t).tensor (e i).1)
      (fun i => epScheme232_tensor_eq_sum t (e i).1) r
  have hspan_le : Submodule.span F (Set.range fun i : Fin 14 => (epScheme232 t).tensor (e i).1) ≤
      (epScheme232 t).subsetSpan T := by
    rw [LinearCodedScheme.subsetSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(e i).1, (e i).2, rfl⟩
  have htargets := epCoeff232_targets (F := F)
  fin_cases u <;> fin_cases w
  · change targetTensor 0 0 ∈ _; rw [← htargets.1]; exact hspan_le (hmem_range ⟨2, by omega⟩)
  · change targetTensor 0 1 ∈ _; rw [← htargets.2.2.1]; exact hspan_le (hmem_range ⟨8, by omega⟩)
  · change targetTensor 1 0 ∈ _; rw [← htargets.2.1]; exact hspan_le (hmem_range ⟨5, by omega⟩)
  · change targetTensor 1 1 ∈ _; rw [← htargets.2.2.2]; exact hspan_le (hmem_range ⟨11, by omega⟩)

/-- Over every infinite field `F`, `K*_F(2, 3, 2) ≤ 14` (Corollary 1(a) upper bound). -/
theorem optThreshold_232_le_fourteen [Infinite F] : optThreshold F 2 3 2 ≤ 14 := by
  apply optThreshold_le_of_forall (K := 14) (by omega)
  intro N hN
  obtain ⟨ι⟩ := exists_embedding_fin_of_infinite (F := F) N
  exact ⟨epScheme232 ι, epScheme232_hasRecoveryThreshold hN ι ι.injective⟩

end EP232

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
