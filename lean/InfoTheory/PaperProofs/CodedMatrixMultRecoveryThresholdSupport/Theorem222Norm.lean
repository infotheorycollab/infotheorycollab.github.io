import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Theorem 1 Converse — Part 1: Decoder, Kernel Orthogonality, and Normalization (Steps 2–4)

Given a `(2, 2, 2)` linear coded computation scheme with `N ≥ 127` workers and recovery
threshold `K = 8` over an algebraically closed field `K`, this module constructs:
- The row space `W_S` (`dim ≤ 8`), linear decoder `L_S : W_S → K^{2×2}`, and kernel `H_S` (`dim ≤ 4`),
- Basis-change covariance and workerwise rescaling invariance,
- A nonzero vector `x ∈ K^2` and invertible matrix `M ∈ GL_2(K)` with `f(k)ᵀ M g(k) = 0`,
- A 17-worker normalized scheme `S_17` with recovery threshold `8`, pairwise distinct `t_k`,
  and normal form `X_k = !![1, a_k; t_k, b_k]`, `Y_k = !![c_k, d_k; 1, t_k]`.
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open Matrix Submodule Finset BigOperators Polynomial

section DecoderAndRowSpace

variable {K : Type*} [Field K]

/-- Coordinatewise product vector `(α_{uv} β_{wz}) ∈ K^M` of a `(2,2,2)` scheme. -/
def prodVec {M : ℕ} (S : LinearCodedScheme K 2 2 2 M) (u v w z : Fin 2) : Fin M → K :=
  fun k => S.X k u v * S.Y k w z

/-- The row space `W = span_K {α_{uv} β_{wz}} ⊆ K^M`. -/
def rowSpace {M : ℕ} (S : LinearCodedScheme K 2 2 2 M) : Submodule K (Fin M → K) :=
  Submodule.span K (Set.range fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
    prodVec S p.1.1 p.1.2 p.2.1 p.2.2)

lemma prodVec_mem_rowSpace {M : ℕ} (S : LinearCodedScheme K 2 2 2 M) (u v w z : Fin 2) :
    prodVec S u v w z ∈ rowSpace S :=
  Submodule.subset_span ⟨((u, v), (w, z)), rfl⟩

/-- `dim_K (rowSpace S) ≤ 8` whenever `S` has recovery threshold `8` (via Lemma 1(a) and
`rank(Aᵀ) = rank(A)`). -/
lemma finrank_rowSpace_le {M : ℕ} (S : LinearCodedScheme K 2 2 2 M)
    (hS : S.HasRecoveryThreshold 8) :
    Module.finrank K (rowSpace S) ≤ 8 := by
  let A : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin M) K :=
    Matrix.of fun p k => S.tensor k p.1 p.2
  -- `range Aᵀ.mulVecLin = rowSpace S`
  have hrow : LinearMap.range Aᵀ.mulVecLin = rowSpace S := by
    ext v
    rw [LinearMap.mem_range, rowSpace, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext k
      simp [A, Matrix.mulVec, dotProduct, prodVec, LinearCodedScheme.tensor, workerTensor,
        Finset.sum_apply, mul_comm]
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext k
      simp [A, Matrix.mulVec, dotProduct, prodVec, LinearCodedScheme.tensor, workerTensor,
        Finset.sum_apply, mul_comm]
  -- `range A.mulVecLin` is linearly equivalent to `S.globalSpan` via currying.
  let uncurry : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K ≃ₗ[K]
      (((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) → K) :=
    { toFun := fun T p => T p.1 p.2
      invFun := fun f => Matrix.of fun uv vw => f (uv, vw)
      left_inv := fun T => by ext uv vw; rfl
      right_inv := fun f => by ext ⟨uv, vw⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcol : LinearMap.range A.mulVecLin = S.globalSpan.map uncurry.toLinearMap := by
    ext f
    rw [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨∑ k : Fin M, c k • S.tensor k,
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), ?_⟩
      ext ⟨uv, vw⟩
      simp [A, uncurry, Matrix.mulVec, dotProduct, mul_comm]; rfl
    · rintro ⟨T, hT, rfl⟩
      rw [LinearCodedScheme.globalSpan, Submodule.mem_span_range_iff_exists_fun] at hT
      obtain ⟨c, rfl⟩ := hT
      refine ⟨c, ?_⟩
      ext ⟨uv, vw⟩
      simp [A, uncurry, Matrix.mulVec, dotProduct, mul_comm]; rfl
  have h1 : Module.finrank K (rowSpace S) = Aᵀ.rank := by
    rw [← hrow]; rfl
  have h2 : A.rank = Module.finrank K S.globalSpan := by
    change Module.finrank K (LinearMap.range A.mulVecLin) = _
    rw [hcol]
    exact (Submodule.equivMapOfInjective uncurry.toLinearMap uncurry.injective S.globalSpan).finrank_eq.symm
  rw [h1, Matrix.rank_transpose, h2]
  exact lemma_1a_dim_collapse (by omega) (by omega) (by omega) S hS

/-- Existence of the linear decoder `L : rowSpace S →ₗ[K] Matrix (Fin 2) (Fin 2) K`
satisfying Eq. (7): `L (α_{uv} β_{wz}) = δ_{vw} E_{uz}`, with `finrank (ker L) ≤ 4`. -/
lemma exists_decoder_map {M : ℕ} (S : LinearCodedScheme K 2 2 2 M)
    (hS : S.HasRecoveryThreshold 8) :
    ∃ L : rowSpace S →ₗ[K] Matrix (Fin 2) (Fin 2) K,
      (∀ u v w z : Fin 2,
        L ⟨prodVec S u v w z, prodVec_mem_rowSpace S u v w z⟩ =
          if v = w then Matrix.single u z 1 else 0) ∧
      Module.finrank K (LinearMap.ker L) ≤ 4 := by
  obtain ⟨S0, _, hS0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin M)))
    (by simpa using hS.1)
  have hrec : ∀ i j : Fin 2, ∃ c : Fin M → K, ∑ k ∈ S0, c k • S.tensor k = targetTensor i j := by
    intro i j
    have hmem : targetTensor (F := K) (p2 := 2) i j ∈ S.subsetSpan S0 :=
      hS.2 S0 hS0 (targetTensor_mem_targetSubspace i j)
    exact (S.mem_subsetSpan_iff S0 _).mp hmem
  choose c hc using hrec
  let L_all : (Fin M → K) →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun x => Matrix.of fun i j => ∑ k ∈ S0, c i j k * x k
      map_add' := fun x y => by
        ext i j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.of_apply,
          Matrix.smul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring }
  let L : rowSpace S →ₗ[K] Matrix (Fin 2) (Fin 2) K := L_all.comp (rowSpace S).subtype
  have hL_eval : ∀ u v w z : Fin 2,
      L ⟨prodVec S u v w z, prodVec_mem_rowSpace S u v w z⟩ =
        if v = w then Matrix.single u z 1 else 0 := by
    intro u v w z
    ext i j
    change ∑ k ∈ S0, c i j k * (S.X k u v * S.Y k w z) = _
    have hentry := congr_fun (congr_fun (hc i j) (u, v)) (w, z)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, LinearCodedScheme.tensor,
      workerTensor, targetTensor, Matrix.of_apply] at hentry
    rw [hentry]
    by_cases hvw : v = w
    · rw [if_pos hvw]
      simp [Matrix.single, hvw, eq_comm]
    · rw [if_neg hvw]
      simp [hvw]
  have hL_surj : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    rintro B _
    have hB : B = ∑ i : Fin 2, ∑ j : Fin 2, B i j • Matrix.single i j (1 : K) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro j' _ hj'; simp [Matrix.single, hj']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro i' _ hi'
        apply Finset.sum_eq_zero; intro j' _
        simp [Matrix.single, hi']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hB]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ ?_
    refine ⟨⟨prodVec S i 0 0 j, prodVec_mem_rowSpace S i 0 0 j⟩, ?_⟩
    simpa using hL_eval i 0 0 j
  have hrank_null := LinearMap.finrank_range_add_finrank_ker L
  rw [hL_surj, finrank_top] at hrank_null
  have hdimM : Module.finrank K (Matrix (Fin 2) (Fin 2) K) = 4 := by
    simp [Module.finrank_matrix]
  have hdimW : Module.finrank K (rowSpace S) ≤ 8 := finrank_rowSpace_le S hS
  refine ⟨L, hL_eval, by omega⟩

end DecoderAndRowSpace

section Covariance

variable {K : Type*} [Field K]

/-- Basis-change transformation `(α, β) ↦ (U α R, R⁻¹ β V)` (Step 3). -/
noncomputable def basisChange {N : ℕ} (S : LinearCodedScheme K 2 2 2 N)
    (U V R : Matrix (Fin 2) (Fin 2) K) : LinearCodedScheme K 2 2 2 N where
  X k := U * S.X k * R
  Y k := R⁻¹ * S.Y k * V

lemma hasRecoveryThreshold_basisChange {N K0 : ℕ} {S : LinearCodedScheme K 2 2 2 N}
    (hS : S.HasRecoveryThreshold K0)
    {U V R : Matrix (Fin 2) (Fin 2) K}
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hR : IsUnit R.det) :
    (basisChange S U V R).HasRecoveryThreshold K0 := by
  refine ⟨hS.1, fun T hT => ?_⟩
  rw [targetSubspace, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  change targetTensor (F := K) (p2 := 2) i j ∈ (basisChange S U V R).subsetSpan T
  let M : Matrix (Fin 2) (Fin 2) K := U⁻¹ * Matrix.single i j 1 * V⁻¹
  have hM_mem : ∑ a : Fin 2, ∑ b : Fin 2, M a b • targetTensor (F := K) (p2 := 2) a b ∈ S.subsetSpan T :=
    Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (hS.2 T hT (targetTensor_mem_targetSubspace a b))
  rw [S.mem_subsetSpan_iff] at hM_mem
  obtain ⟨c, hc⟩ := hM_mem
  rw [(basisChange S U V R).mem_subsetSpan_iff]
  refine ⟨c, ?_⟩
  ext ⟨u, v⟩ ⟨w, z⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, LinearCodedScheme.tensor,
    workerTensor, CodedMatrixMultRecoveryThreshold.basisChange, Matrix.of_apply, Matrix.mul_apply]
  -- Expand the double sum over `a, p, q, b`
  have hexp : ∑ k ∈ T, c k *
      ((∑ p : Fin 2, (∑ a : Fin 2, U u a * S.X k a p) * R p v) *
       (∑ b : Fin 2, (∑ q : Fin 2, R⁻¹ w q * S.Y k q b) * V b z)) =
      ∑ a : Fin 2, ∑ p : Fin 2, ∑ q : Fin 2, ∑ b : Fin 2,
        (U u a * R p v * R⁻¹ w q * V b z) *
        (∑ k ∈ T, c k * (S.X k a p * S.Y k q b)) := by
    have hterm : ∀ k : Fin N,
        c k * ((∑ p : Fin 2, (∑ a : Fin 2, U u a * S.X k a p) * R p v) *
               (∑ b : Fin 2, (∑ q : Fin 2, R⁻¹ w q * S.Y k q b) * V b z)) =
        ∑ a : Fin 2, ∑ p : Fin 2, ∑ q : Fin 2, ∑ b : Fin 2,
          (U u a * R p v * R⁻¹ w q * V b z) * (c k * (S.X k a p * S.Y k q b)) := by
      intro k
      simp only [Fin.sum_univ_two]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.mul_sum]
  rw [hexp]
  have hinner : ∀ a p q b : Fin 2,
      ∑ k ∈ T, c k * (S.X k a p * S.Y k q b) = if p = q then M a b else 0 := by
    intro a p q b
    have h0 := congr_fun (congr_fun hc (a, p)) (q, b)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, LinearCodedScheme.tensor,
      workerTensor, targetTensor, Matrix.of_apply] at h0
    rw [h0]
    by_cases hpq : p = q
    · rw [if_pos hpq]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hpq]
        · intro b' _ hb'; simp [hb'.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a' _ ha'
        apply Finset.sum_eq_zero; intro b' _
        simp [ha'.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [if_neg hpq]
      apply Finset.sum_eq_zero; intro a' _
      apply Finset.sum_eq_zero; intro b' _
      simp [hpq]
  simp_rw [hinner]
  -- Collapse `q = p` and separate `p` from `a, b`
  have hcoll : ∑ a : Fin 2, ∑ p : Fin 2, ∑ q : Fin 2, ∑ b : Fin 2,
      U u a * R p v * R⁻¹ w q * V b z * (if p = q then M a b else 0) =
      (R⁻¹ * R) w v * (U * M * V) u z := by
    have hq : ∀ a p : Fin 2,
        ∑ q : Fin 2, ∑ b : Fin 2, U u a * R p v * R⁻¹ w q * V b z * (if p = q then M a b else 0) =
        (R⁻¹ w p * R p v) * (∑ b : Fin 2, U u a * M a b * V b z) := by
      intro a p
      rw [Finset.sum_eq_single p]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _; simp; ring
      · intro q _ hq
        apply Finset.sum_eq_zero; intro b _; simp [hq.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hcoll]
  have hRR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR
  have hUMV : U * M * V = Matrix.single i j 1 := by
    dsimp only [M]
    calc U * (U⁻¹ * Matrix.single i j 1 * V⁻¹) * V
        = (U * U⁻¹) * Matrix.single i j 1 * (V⁻¹ * V) := by simp [Matrix.mul_assoc]
      _ = 1 * Matrix.single i j 1 * 1 := by
          rw [Matrix.mul_nonsing_inv U hU, Matrix.nonsing_inv_mul V hV]
      _ = Matrix.single i j 1 := by simp
  rw [hRR, hUMV]
  simp only [Matrix.one_apply, Matrix.single, Matrix.of_apply, targetTensor]
  by_cases hv : w = v <;> by_cases hu : i = u ∧ j = z
  · rw [if_pos hv, if_pos hu, one_mul, if_pos ⟨hu.1.symm, hu.2.symm, hv.symm⟩]
  · rw [if_pos hv, if_neg hu, mul_zero, if_neg (fun h => hu ⟨h.1.symm, h.2.1.symm⟩)]
  · rw [if_neg hv, zero_mul, if_neg (fun h => hv h.2.2.symm)]
  · rw [if_neg hv, zero_mul, if_neg (fun h => hv h.2.2.symm)]

/-- Workerwise nonzero rescaling `(α(k), β(k)) ↦ (λ_k α(k), μ_k β(k))` preserves recovery threshold. -/
def rescaleWorkers {N : ℕ} (S : LinearCodedScheme K 2 2 2 N) (lam mu : Fin N → K) :
    LinearCodedScheme K 2 2 2 N where
  X k := lam k • S.X k
  Y k := mu k • S.Y k

lemma hasRecoveryThreshold_rescaleWorkers {N K0 : ℕ} {S : LinearCodedScheme K 2 2 2 N}
    (hS : S.HasRecoveryThreshold K0) {lam mu : Fin N → K}
    (hlam : ∀ k, lam k ≠ 0) (hmu : ∀ k, mu k ≠ 0) :
    (rescaleWorkers S lam mu).HasRecoveryThreshold K0 := by
  refine ⟨hS.1, fun T hT => ?_⟩
  rw [targetSubspace, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  change targetTensor (F := K) (p2 := 2) i j ∈ (rescaleWorkers S lam mu).subsetSpan T
  have hmem := (S.mem_subsetSpan_iff T _).mp (hS.2 T hT (targetTensor_mem_targetSubspace i j))
  obtain ⟨c, hc⟩ := hmem
  rw [(rescaleWorkers S lam mu).mem_subsetSpan_iff]
  refine ⟨fun k => c k * (lam k * mu k)⁻¹, ?_⟩
  rw [← hc]
  apply Finset.sum_congr rfl; intro k _
  ext uv vw
  simp only [Matrix.smul_apply, smul_eq_mul, LinearCodedScheme.tensor, workerTensor,
    CodedMatrixMultRecoveryThreshold.rescaleWorkers, Matrix.of_apply]
  have hne : lam k * mu k ≠ 0 := mul_ne_zero (hlam k) (hmu k)
  calc c k * (lam k * mu k)⁻¹ * (lam k * S.X k uv.1 uv.2 * (mu k * S.Y k vw.1 vw.2))
      = c k * ((lam k * mu k)⁻¹ * (lam k * mu k)) * (S.X k uv.1 uv.2 * S.Y k vw.1 vw.2) := by ring
    _ = c k * (S.X k uv.1 uv.2 * S.Y k vw.1 vw.2) := by rw [inv_mul_cancel₀ hne, mul_one]

end Covariance

section KernelOrthogonalityAndNorm

variable {K : Type*} [Field K] [IsAlgClosed K]

private lemma exists_inj_fin4 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h : Module.finrank K V ≤ 4) :
    ∃ φ : V →ₗ[K] (Fin 4 → K), Function.Injective φ := by
  let b := Module.finBasis K V
  let d := Module.finrank K V
  refine ⟨{
    toFun := fun v r => if hr : r.val < d then b.repr v ⟨r.val, hr⟩ else 0
    map_add' := fun u v => by ext r; by_cases hr : r.val < d <;> simp [hr]
    map_smul' := fun c v => by ext r; by_cases hr : r.val < d <;> simp [hr] }, ?_⟩
  intro u v huv
  apply b.repr.injective
  ext ⟨r, hr⟩
  have h1 := congr_fun huv ⟨r, lt_of_lt_of_le hr h⟩
  simpa [d, hr] using h1

/-- Any homogeneous quadratic `4 × 4` matrix pencil `x₀² C₀ + x₀ x₁ C₁ + x₁² C₂` over an
algebraically closed field has a nonzero vector `x ∈ K²` where its determinant vanishes. -/
private lemma exists_nonzero_det_zero_quadratic {K : Type*} [Field K] [IsAlgClosed K]
    (C0 C1 C2 : Matrix (Fin 4) (Fin 4) K) :
    ∃ x : Fin 2 → K, x ≠ 0 ∧
      ((x 0)^2 • C0 + (x 0 * x 1) • C1 + (x 1)^2 • C2).det = 0 := by
  by_cases h0 : C0.det = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h; have := congr_fun h 0; simp at this
    · simpa using h0
  · let P : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
      Matrix.of fun r c =>
        Polynomial.C (C0 r c) * Polynomial.X ^ 2 +
        Polynomial.C (C1 r c) * Polynomial.X +
        Polynomial.C (C2 r c)
    have hP_eval : ∀ t : K, (P.det).eval t = ((t^2) • C0 + (t * 1) • C1 + (1^2) • C2).det := by
      intro t
      have hmap : P.map (Polynomial.evalRingHom t) = (t^2) • C0 + (t * 1) • C1 + (1^2) • C2 := by
        ext r c
        simp only [P, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        ring
      rw [← hmap]
      exact RingHom.map_det (Polynomial.evalRingHom t) P
    have hP_deg_le : ∀ r c, (P r c).natDegree ≤ 2 := by
      intro r c
      dsimp only [P, Matrix.of_apply]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    have hP_coeff2 : ∀ r c, (P r c).coeff 2 = C0 r c := by
      intro r c; simp [P, Polynomial.coeff_X_pow]
    have hP_det_coeff8 : (P.det).coeff 8 = C0.det := by
      rw [Matrix.det_apply, Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
      apply Finset.sum_congr rfl; intro σ _
      rw [Polynomial.lcoeff_apply, Units.smul_def, zsmul_eq_mul, Units.smul_def, zsmul_eq_mul,
        Polynomial.coeff_intCast_mul]
      congr 1
      have hprod : ∀ (s : Finset (Fin 4)),
          (∏ i ∈ s, P (σ i) i).coeff (2 * s.card) = ∏ i ∈ s, (P (σ i) i).coeff 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
          have hdeg1 : (P (σ a) a).natDegree ≤ 2 := hP_deg_le (σ a) a
          have hdeg2 : (∏ i ∈ s, P (σ i) i).natDegree ≤ 2 * s.card := by
            calc (∏ i ∈ s, P (σ i) i).natDegree
                ≤ ∑ i ∈ s, (P (σ i) i).natDegree := Polynomial.natDegree_prod_le s _
              _ ≤ ∑ _i ∈ s, 2 := Finset.sum_le_sum fun i _ => hP_deg_le (σ i) i
              _ = 2 * s.card := by simp [mul_comm]
          have hmul_eq : 2 * (s.card + 1) = 2 + 2 * s.card := by omega
          rw [hmul_eq, Polynomial.coeff_mul, Finset.sum_eq_single (2, 2 * s.card)]
          · rw [ih]
          · intro x hx hne
            rw [Finset.mem_antidiagonal] at hx
            by_cases h1 : 2 < x.1
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg1 h1), zero_mul]
            · have h2 : 2 * s.card < x.2 := by
                by_contra hle; push Not at hle
                exact hne (Prod.ext (by omega) (by omega))
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg2 h2), mul_zero]
          · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr rfl)).elim
      simpa [hP_coeff2] using hprod Finset.univ
    have hne : P.det ≠ 0 := by
      intro hz; rw [hz, Polynomial.coeff_zero] at hP_det_coeff8; exact h0 hP_det_coeff8.symm
    have hdeg_pos : 0 < (P.det).natDegree := by
      have h8 : 8 ≤ (P.det).natDegree :=
        Polynomial.le_natDegree_of_ne_zero (hP_det_coeff8.symm ▸ h0)
      omega
    have hdeg_ne : (P.det).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hne]
      exact_mod_cast ne_of_gt hdeg_pos
    obtain ⟨t0, ht0⟩ := IsAlgClosed.exists_root P.det hdeg_ne
    refine ⟨![t0, 1], ?_, ?_⟩
    · intro h; have := congr_fun h 1; simp at this
    · simpa using (hP_eval t0).symm.trans ht0

private lemma sum_smul_eq_zero_of_inj {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] {φ : V →ₗ[K] (ι → K)} (hφ : Function.Injective φ)
    (v : ι → V) (m : ι → K) (h : ∀ c : ι, ∑ r : ι, m r * φ (v r) c = 0) :
    ∑ r : ι, m r • v r = 0 := by
  apply hφ
  rw [map_zero, map_sum]
  ext c
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact h c

/-- Step 3b of Theorem 1: Any nonzero `M` with `f(k)ᵀ M g(k) = 0` for all `k ∈ Fin N`
(`N ≥ 127`) must have `M.det ≠ 0`. -/
private lemma step3b_det_ne_zero {N : ℕ} (hN : 127 ≤ N)
    (S : LinearCodedScheme K 2 2 2 N) (hS : S.HasRecoveryThreshold 8)
    {x : Fin 2 → K} (hx_ne : x ≠ 0) {M : Matrix (Fin 2) (Fin 2) K} (hM_ne : M ≠ 0)
    (hM_orth : ∀ k : Fin N, ∑ i : Fin 2, ∑ j : Fin 2,
      M i j * (x 0 * S.X k i 0 + x 1 * S.X k i 1) * (-x 1 * S.Y k 0 j + x 0 * S.Y k 1 j) = 0) :
    M.det ≠ 0 := by
  classical
  let f : Fin 2 → Fin N → K := fun i k => x 0 * S.X k i 0 + x 1 * S.X k i 1
  let g : Fin 2 → Fin N → K := fun j k => -x 1 * S.Y k 0 j + x 0 * S.Y k 1 j
  intro hdet0
  have hrank1 : ∃ p q : Fin 2 → K, p ≠ 0 ∧ q ≠ 0 ∧ ∀ i j, M i j = p i * q j := by
    rw [Matrix.det_fin_two] at hdet0
    by_cases hrow0 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
    · rcases hrow0 with h00 | h01
      · refine ⟨![1, M 1 0 / M 0 0], ![M 0 0, M 0 1], ?_, ?_, ?_⟩
        · intro h; have := congr_fun h 0; simp at this
        · intro h; exact h00 (by simpa using congr_fun h 0)
        · intro i j; fin_cases i <;> fin_cases j <;> simp [div_mul_cancel₀ _ h00]
          field_simp [h00]; linear_combination hdet0
      · refine ⟨![1, M 1 1 / M 0 1], ![M 0 0, M 0 1], ?_, ?_, ?_⟩
        · intro h; have := congr_fun h 0; simp at this
        · intro h; exact h01 (by simpa using congr_fun h 1)
        · intro i j; fin_cases i <;> fin_cases j <;> simp [div_mul_cancel₀ _ h01]
          field_simp [h01]; linear_combination -hdet0
    · push Not at hrow0
      refine ⟨![0, 1], ![M 1 0, M 1 1], ?_, ?_, ?_⟩
      · intro h; have := congr_fun h 1; simp at this
      · intro h
        apply hM_ne; ext i j; fin_cases i <;> fin_cases j
        · exact hrow0.1
        · exact hrow0.2
        · simpa using congr_fun h 0
        · simpa using congr_fun h 1
      · intro i j; fin_cases i <;> fin_cases j <;> simp [hrow0.1, hrow0.2]
  obtain ⟨p, q, hp, hq, hMpq⟩ := hrank1
  let Λ : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i v => p i * x v
  let Γ : Matrix (Fin 2) (Fin 2) K := Matrix.of fun w j => (if w = 0 then -x 1 else x 0) * q j
  have hΛ_ne : Λ ≠ 0 := by
    intro h0
    have ⟨i0, hi0⟩ : ∃ i, p i ≠ 0 := by
      by_contra hall; push Not at hall; exact hp (funext hall)
    have ⟨v0, hv0⟩ : ∃ v, x v ≠ 0 := by
      by_contra hall; push Not at hall; exact hx_ne (funext hall)
    have := congr_fun (congr_fun h0 i0) v0
    simp [Λ] at this
    exact this.elim hi0 hv0
  have hΓ_ne : Γ ≠ 0 := by
    intro h0
    have ⟨j0, hj0⟩ : ∃ j, q j ≠ 0 := by
      by_contra hall; push Not at hall; exact hq (funext hall)
    by_cases hx0 : x 0 ≠ 0
    · have := congr_fun (congr_fun h0 1) j0
      simp [Γ] at this
      exact this.elim hx0 hj0
    · push Not at hx0
      have hx1 : x 1 ≠ 0 := by
        intro h1; apply hx_ne; ext i; fin_cases i <;> assumption
      have := congr_fun (congr_fun h0 0) j0
      simp [Γ] at this
      exact this.elim hx1 hj0
  have hsub : (Finset.univ : Finset (Fin N)) ⊆
      (Finset.univ.filter fun k => frobPairing Λ (S.X k) = 0) ∪
      (Finset.univ.filter fun k => frobPairing Γ (S.Y k) = 0) := by
    intro k _
    have h0 := hM_orth k
    have hfac : ∑ i : Fin 2, ∑ j : Fin 2, M i j * f i k * g j k =
        frobPairing Λ (S.X k) * frobPairing Γ (S.Y k) := by
      simp [hMpq, frobPairing, Λ, Γ, f, g, Fin.sum_univ_two]
      ring
    rw [hfac, mul_eq_zero] at h0
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h0
  have hcard_le : N ≤ 14 := by
    have h1 := lemma_1b_zero_set_X (by omega) S hS Λ hΛ_ne
    have h2 := lemma_1b_zero_set_Y (by omega) S hS Γ hΓ_ne
    have h3 : (Finset.univ : Finset (Fin N)).card ≤
        (Finset.univ.filter fun k => frobPairing Λ (S.X k) = 0).card +
        (Finset.univ.filter fun k => frobPairing Γ (S.Y k) = 0).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h3
    omega
  omega

/-- Step 3 of Theorem 1: Find nonzero `x ∈ K^2` and invertible `M ∈ GL_2(K)` such that
`f(k)ᵀ M g(k) = 0` for all workers `k ∈ Fin N`. -/
lemma step3_exists_orth_matrix {N : ℕ} (hN : 127 ≤ N)
    (S : LinearCodedScheme K 2 2 2 N) (hS : S.HasRecoveryThreshold 8) :
    ∃ (x : Fin 2 → K) (M : Matrix (Fin 2) (Fin 2) K),
      x ≠ 0 ∧ M.det ≠ 0 ∧
      ∀ k : Fin N, ∑ i : Fin 2, ∑ j : Fin 2,
        M i j * (x 0 * S.X k i 0 + x 1 * S.X k i 1) * (-x 1 * S.Y k 0 j + x 0 * S.Y k 1 j) = 0 := by
  classical
  obtain ⟨L, hL_eval, hker_le⟩ := exists_decoder_map S hS
  -- Push `ker L` to a 1-level submodule `H ≤ (Fin N → K)`.
  let H : Submodule K (Fin N → K) := (LinearMap.ker L).map (rowSpace S).subtype
  have hH_le : Module.finrank K H ≤ 4 := by
    rw [Submodule.finrank_map_subtype_eq]
    exact hker_le
  let v00 (i j : Fin 2) : Fin N → K := prodVec S i 0 1 j
  let v11 (i j : Fin 2) : Fin N → K := -prodVec S i 1 0 j
  let v01 (i j : Fin 2) : Fin N → K := prodVec S i 1 1 j - prodVec S i 0 0 j
  have hv00_H : ∀ i j, v00 i j ∈ H := fun i j =>
    ⟨⟨prodVec S i 0 1 j, prodVec_mem_rowSpace S i 0 1 j⟩,
      by change L _ = 0; rw [hL_eval]; simp, rfl⟩
  have hv11_H : ∀ i j, v11 i j ∈ H := fun i j =>
    ⟨-⟨prodVec S i 1 0 j, prodVec_mem_rowSpace S i 1 0 j⟩,
      by change L _ = 0; simp [hL_eval], rfl⟩
  have hv01_H : ∀ i j, v01 i j ∈ H := fun i j =>
    ⟨⟨prodVec S i 1 1 j, prodVec_mem_rowSpace S i 1 1 j⟩ -
      ⟨prodVec S i 0 0 j, prodVec_mem_rowSpace S i 0 0 j⟩,
      by change L _ = 0; simp [hL_eval], rfl⟩
  obtain ⟨φ, hφ_inj⟩ := exists_inj_fin4 hH_le
  let e4 : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  let C0 : Matrix (Fin 4) (Fin 4) K := Matrix.of fun r c => φ ⟨v00 (e4 r).1 (e4 r).2, hv00_H _ _⟩ c
  let C1 : Matrix (Fin 4) (Fin 4) K := Matrix.of fun r c => φ ⟨v01 (e4 r).1 (e4 r).2, hv01_H _ _⟩ c
  let C2 : Matrix (Fin 4) (Fin 4) K := Matrix.of fun r c => φ ⟨v11 (e4 r).1 (e4 r).2, hv11_H _ _⟩ c
  obtain ⟨x, hx_ne, hdet_zero⟩ := exists_nonzero_det_zero_quadratic C0 C1 C2
  obtain ⟨m_vec, hm_ne, hm_zero⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet_zero
  let M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => m_vec (e4.symm (i, j))
  have hM_ne : M ≠ 0 := by
    intro hM0
    apply hm_ne; ext r
    have := congr_fun (congr_fun hM0 (e4 r).1) (e4 r).2
    simpa [M] using this
  let f : Fin 2 → Fin N → K := fun i k => x 0 * S.X k i 0 + x 1 * S.X k i 1
  let g : Fin 2 → Fin N → K := fun j k => -x 1 * S.Y k 0 j + x 0 * S.Y k 1 j
  have hfg_eq : ∀ i j : Fin 2,
      (fun k => f i k * g j k) = (x 0)^2 • v00 i j + (x 0 * x 1) • v01 i j + (x 1)^2 • v11 i j := by
    intro i j; ext k
    simp only [f, g, v00, v01, v11, prodVec, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  have hM_orth : ∀ k : Fin N, ∑ i : Fin 2, ∑ j : Fin 2, M i j * f i k * g j k = 0 := by
    let u_H : Fin 4 → H := fun r =>
      (x 0)^2 • ⟨v00 (e4 r).1 (e4 r).2, hv00_H _ _⟩ +
      (x 0 * x 1) • ⟨v01 (e4 r).1 (e4 r).2, hv01_H _ _⟩ +
      (x 1)^2 • ⟨v11 (e4 r).1 (e4 r).2, hv11_H _ _⟩
    have hsum_zero : ∑ r : Fin 4, m_vec r • u_H r = 0 := by
      apply sum_smul_eq_zero_of_inj hφ_inj u_H m_vec
      intro c
      have hc0 := congr_fun hm_zero c
      simp only [u_H, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simpa [Matrix.vecMul, dotProduct, C0, C1, C2] using hc0
    have hsum_fn : ∑ r : Fin 4, m_vec r • (u_H r : Fin N → K) = 0 := by
      have h1 := congr_arg H.subtype hsum_zero
      rw [map_sum, map_zero] at h1
      simpa only [map_smul, Submodule.coe_subtype] using h1
    intro k
    have hval := congr_fun hsum_fn k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e4, ← hval]
    apply Finset.sum_congr rfl; intro r _
    have hfg := congr_fun (hfg_eq (e4 r).1 (e4 r).2) k
    simp only [M, Matrix.of_apply, Prod.mk.eta, Equiv.symm_apply_apply]
    rw [mul_assoc, hfg]
    rfl
  exact ⟨x, M, hx_ne, step3b_det_ne_zero hN S hS hx_ne hM_ne hM_orth, hM_orth⟩

/-- Step 3 & Step 4 of Theorem 1: From any `(2, 2, 2)` scheme over an algebraically closed
field `K` with `N ≥ 127` workers and recovery threshold `8`, extract a 17-worker scheme
with recovery threshold `8`, pairwise distinct `t : Fin 17 → K`, and normal form
`X k = !![1, a k; t k, b k]`, `Y k = !![c k, d k; 1, t k]`. -/
theorem exists_normalized_17 {N : ℕ} (hN : 127 ≤ N)
    (S : LinearCodedScheme K 2 2 2 N) (hS : S.HasRecoveryThreshold 8) :
    ∃ (t a b c d : Fin 17 → K),
      Function.Injective t ∧
      (LinearCodedScheme.mk
        (fun k => !![1, a k; t k, b k])
        (fun k => !![c k, d k; 1, t k])).HasRecoveryThreshold 8 := by
  classical
  obtain ⟨x, M, hx_ne, hM_det, hM_orth⟩ := step3_exists_orth_matrix hN S hS
  let f : Fin 2 → Fin N → K := fun i k => x 0 * S.X k i 0 + x 1 * S.X k i 1
  let g : Fin 2 → Fin N → K := fun j k => -x 1 * S.Y k 0 j + x 0 * S.Y k 1 j
  -- Step 4a: Pick `y` with `-x 1 * y 0 + x 0 * y 1 = 1` so `R = [x | y] ∈ SL_2(K)`.
  have hex_y : ∃ y : Fin 2 → K, -x 1 * y 0 + x 0 * y 1 = 1 := by
    by_cases hx0 : x 0 ≠ 0
    · refine ⟨![0, (x 0)⁻¹], ?_⟩; simp [mul_inv_cancel₀ hx0]
    · push Not at hx0
      have hx1 : x 1 ≠ 0 := by
        intro h1; apply hx_ne; ext i; fin_cases i <;> assumption
      refine ⟨![-(x 1)⁻¹, 0], ?_⟩; simp [mul_inv_cancel₀ hx1]
  obtain ⟨y, hy⟩ := hex_y
  let R : Matrix (Fin 2) (Fin 2) K := !![x 0, y 0; x 1, y 1]
  have hR_det : R.det = 1 := by
    rw [Matrix.det_fin_two]; simp [R]; linear_combination hy
  have hR_unit : IsUnit R.det := by rw [hR_det]; exact isUnit_one
  have hR_inv_row1 : R⁻¹ 1 0 = -x 1 ∧ R⁻¹ 1 1 = x 0 := by
    have hinv : R⁻¹ = !![y 1, -y 0; -x 1, x 0] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hy
      · ring
      · ring
      · linear_combination hy
    rw [hinv]; simp
  -- Discard workers with `f · k = 0` or `g · k = 0`.
  let S_surv : Finset (Fin N) :=
    Finset.univ.filter fun k => (f 0 k ≠ 0 ∨ f 1 k ≠ 0) ∧ (g 0 k ≠ 0 ∨ g 1 k ≠ 0)
  have hsurv_card : 113 ≤ S_surv.card := by
    let Λ0 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i v => if i = 0 then x v else 0
    let Γ0 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun w j => if j = 0 then (if w = 0 then -x 1 else x 0) else 0
    have hΛ0_ne : Λ0 ≠ 0 := by
      intro h0
      have ⟨v0, hv0⟩ : ∃ v, x v ≠ 0 := by
        by_contra hall; push Not at hall; exact hx_ne (funext hall)
      have := congr_fun (congr_fun h0 0) v0; simp [Λ0] at this; exact hv0 this
    have hΓ0_ne : Γ0 ≠ 0 := by
      intro h0
      by_cases hx0 : x 0 ≠ 0
      · have := congr_fun (congr_fun h0 1) 0; simp [Γ0] at this; exact hx0 this
      · push Not at hx0
        have hx1 : x 1 ≠ 0 := by intro h1; apply hx_ne; ext i; fin_cases i <;> assumption
        have := congr_fun (congr_fun h0 0) 0; simp [Γ0] at this; exact hx1 this
    have hbad_sub : (Finset.univ \ S_surv) ⊆
        (Finset.univ.filter fun k => frobPairing Λ0 (S.X k) = 0) ∪
        (Finset.univ.filter fun k => frobPairing Γ0 (S.Y k) = 0) := by
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S_surv, Finset.mem_filter,
        not_and_or, not_or, not_not] at hk
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with ⟨hf0, _⟩ | ⟨hg0, _⟩
      · left; simp [frobPairing, Λ0, Fin.sum_univ_two]; simpa [f] using hf0
      · right; simp [frobPairing, Γ0, Fin.sum_univ_two]; simpa [g] using hg0
    have h1 := lemma_1b_zero_set_X (by omega) S hS Λ0 hΛ0_ne
    have h2 := lemma_1b_zero_set_Y (by omega) S hS Γ0 hΓ0_ne
    have h3 : (Finset.univ \ S_surv).card ≤ 14 := by
      have := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
      omega
    have h4 : S_surv.card + (Finset.univ \ S_surv).card = N := by
      have hsub_u : S_surv ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_u]
      have hle : S_surv.card ≤ N := by
        simpa using Finset.card_le_card hsub_u
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    omega
  -- Step 4b: Choose `s ∈ K` such that `f 0 k + s * f 1 k ≠ 0` for all `k ∈ S_surv`.
  have hex_s : ∃ s : K, ∀ k ∈ S_surv, f 0 k + s * f 1 k ≠ 0 := by
    let bad : Finset K := S_surv.image fun k => -(f 0 k) / (f 1 k)
    have ⟨s, hs⟩ : ∃ s : K, s ∉ bad := Infinite.exists_notMem_finset bad
    refine ⟨s, fun k hk heq => ?_⟩
    by_cases hf1 : f 1 k = 0
    · have hf0 : f 0 k ≠ 0 := by
        have h := (Finset.mem_filter.mp hk).2.1
        exact h.resolve_right (not_not.mpr hf1)
      rw [hf1, mul_zero, add_zero] at heq
      exact hf0 heq
    · apply hs
      refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
      field_simp [hf1]
      linear_combination -heq
  obtain ⟨s, hs⟩ := hex_s
  let U : Matrix (Fin 2) (Fin 2) K := !![1, s; 0, 1]
  have hU_det : U.det = 1 := by rw [Matrix.det_fin_two]; simp [U]
  have hU_unit : IsUnit U.det := by rw [hU_det]; exact isUnit_one
  let J : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, 0]
  have hJ_det : J.det = 1 := by rw [Matrix.det_fin_two]; simp [J]
  let JM : Matrix (Fin 2) (Fin 2) K := J * Mᵀ
  have hJM_unit : IsUnit JM.det := by
    dsimp only [JM]
    rw [Matrix.det_mul, hJ_det, one_mul, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hM_det
  let V : Matrix (Fin 2) (Fin 2) K := (JM⁻¹)ᵀ * Uᵀ
  have hV_unit : IsUnit V.det := by
    dsimp only [V]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, hU_det, mul_one,
      Matrix.det_nonsing_inv]
    exact hJM_unit.ringInverse
  -- Apply basis change `(U, V, R)`.
  let S1 := basisChange S U V R
  have hS1 : S1.HasRecoveryThreshold 8 := hasRecoveryThreshold_basisChange hS hU_unit hV_unit hR_unit
  -- For each `k ∈ S_surv`, the first column of `S1.X k` is `U * f(k)` with nonzero 0-entry,
  -- and the second row of `S1.Y k` is a nonzero scalar multiple of `(U * f(k))ᵀ`.
  have hS1_col : ∀ k : Fin N, S1.X k 0 0 = f 0 k + s * f 1 k ∧ S1.X k 1 0 = f 1 k := by
    intro k
    simp only [S1, CodedMatrixMultRecoveryThreshold.basisChange, U, R, f, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    constructor <;> ring
  have hS1_row : ∀ k ∈ S_surv, ∃ μ : K, μ ≠ 0 ∧
      S1.Y k 1 0 = μ * S1.X k 0 0 ∧ S1.Y k 1 1 = μ * S1.X k 1 0 := by
    intro k hk
    -- Express `S1.Y k 1 j = (Vᵀ * g(k)) j`.
    have hY1 : ∀ j : Fin 2, S1.Y k 1 j = (Vᵀ.mulVec (fun i => g i k)) j := by
      intro j
      simp only [S1, CodedMatrixMultRecoveryThreshold.basisChange, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
        hR_inv_row1.1, hR_inv_row1.2, g]
      ring
    -- Since `(Mᵀ * f(k)) ⬝ g(k) = 0` and `Mᵀ * f(k) ≠ 0`, `g(k)` is a nonzero multiple of `JM * f(k)`.
    let v : Fin 2 → K := Mᵀ.mulVec (fun i => f i k)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hMinv : (Mᵀ)⁻¹ * Mᵀ = 1 :=
        Matrix.nonsing_inv_mul Mᵀ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hM_det)
      have hf0 : (fun i => f i k) = 0 := by
        calc (fun i => f i k) = (1 : Matrix (Fin 2) (Fin 2) K).mulVec (fun i => f i k) := by simp
          _ = ((Mᵀ)⁻¹ * Mᵀ).mulVec (fun i => f i k) := by rw [hMinv]
          _ = (Mᵀ)⁻¹.mulVec v := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      have hsurv := (Finset.mem_filter.mp hk).2.1
      rcases hsurv with h0 | h1
      · exact h0 (congr_fun hf0 0)
      · exact h1 (congr_fun hf0 1)
    have hv_orth : v 0 * g 0 k + v 1 * g 1 k = 0 := by
      have h0 := hM_orth k
      simp only [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] at h0 ⊢
      linear_combination h0
    have hJg : ∃ μ : K, μ ≠ 0 ∧ (fun i => g i k) = μ • (J.mulVec v) := by
      have hg_ne : (fun i => g i k) ≠ 0 := by
        intro hg0
        rcases (Finset.mem_filter.mp hk).2.2 with h0 | h1
        · exact h0 (congr_fun hg0 0)
        · exact h1 (congr_fun hg0 1)
      by_cases hv1 : v 1 ≠ 0
      · refine ⟨-(g 0 k) / v 1, ?_, ?_⟩
        · intro hμ
          have hg0 : g 0 k = 0 := by
            have := (div_eq_zero_iff.mp hμ).resolve_right hv1
            exact neg_eq_zero.mp this
          have hg1 : g 1 k = 0 := by
            rw [hg0, mul_zero, zero_add] at hv_orth
            exact (mul_eq_zero.mp hv_orth).resolve_left hv1
          apply hg_ne; ext i; fin_cases i <;> assumption
        · ext i; fin_cases i
          · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hv1]
          · simp [J, dotProduct, Fin.sum_univ_two]; field_simp [hv1]
            linear_combination hv_orth
      · push Not at hv1
        have hv0 : v 0 ≠ 0 := by intro h0; apply hv_ne; ext i; fin_cases i <;> assumption
        have hg0 : g 0 k = 0 := by
          rw [hv1, zero_mul, add_zero] at hv_orth
          exact (mul_eq_zero.mp hv_orth).resolve_left hv0
        have hg1 : g 1 k ≠ 0 := by
          intro h1; apply hg_ne; ext i; fin_cases i <;> assumption
        refine ⟨g 1 k / v 0, div_ne_zero hg1 hv0, ?_⟩
        ext i; fin_cases i
        · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1, hg0]
        · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]; field_simp [hv0]
    obtain ⟨μ, hμ, hg_eq⟩ := hJg
    refine ⟨μ, hμ, ?_, ?_⟩
    · rw [hY1 0, hg_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hVt : Vᵀ * JM = U := by
        dsimp only [V]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
          Matrix.mul_assoc, Matrix.nonsing_inv_mul JM hJM_unit, Matrix.mul_one]
      have hcalc : Vᵀ.mulVec (J.mulVec v) = U.mulVec (fun i => f i k) := by
        dsimp only [v]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hVt]
      rw [hcalc, (hS1_col k).1]
      simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [hY1 1, hg_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hVt : Vᵀ * JM = U := by
        dsimp only [V]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
          Matrix.mul_assoc, Matrix.nonsing_inv_mul JM hJM_unit, Matrix.mul_one]
      have hcalc : Vᵀ.mulVec (J.mulVec v) = U.mulVec (fun i => f i k) := by
        dsimp only [v]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hVt]
      rw [hcalc, (hS1_col k).2]
      simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  -- Rescale workers on `Fin N` (using `1` outside `S_surv`).
  let lam : Fin N → K := fun k => if k ∈ S_surv then (S1.X k 0 0)⁻¹ else 1
  let mu : Fin N → K := fun k => if k ∈ S_surv then (S1.Y k 1 0)⁻¹ else 1
  have hlam : ∀ k, lam k ≠ 0 := by
    intro k; dsimp only [lam]; split_ifs with hk
    · exact inv_ne_zero ((hS1_col k).1 ▸ hs k hk)
    · exact one_ne_zero
  have hmu : ∀ k, mu k ≠ 0 := by
    intro k; dsimp only [mu]; split_ifs with hk
    · obtain ⟨μ, hμ, hY10, _⟩ := hS1_row k hk
      rw [hY10]; exact inv_ne_zero (mul_ne_zero hμ ((hS1_col k).1 ▸ hs k hk))
    · exact one_ne_zero
  let S2 := rescaleWorkers S1 lam mu
  have hS2 : S2.HasRecoveryThreshold 8 := hasRecoveryThreshold_rescaleWorkers hS1 hlam hmu
  -- On `S_surv`, `S2` is in normal form with `t_val k = S2.X k 1 0`.
  let t_val : Fin N → K := fun k => S2.X k 1 0
  have hS2_norm : ∀ k ∈ S_surv,
      S2.X k 0 0 = 1 ∧ S2.Y k 1 0 = 1 ∧ S2.Y k 1 1 = t_val k := by
    intro k hk
    have hX00 : S1.X k 0 0 ≠ 0 := (hS1_col k).1 ▸ hs k hk
    obtain ⟨μ, hμ, hY10, hY11⟩ := hS1_row k hk
    refine ⟨?_, ?_, ?_⟩
    · simp [S2, CodedMatrixMultRecoveryThreshold.rescaleWorkers, lam, hk, inv_mul_cancel₀ hX00]
    · simp only [S2, CodedMatrixMultRecoveryThreshold.rescaleWorkers, mu, hk, ↓reduceIte,
        Matrix.smul_apply, smul_eq_mul, hY10]
      field_simp [hμ, hX00]
    · simp only [S2, t_val, CodedMatrixMultRecoveryThreshold.rescaleWorkers, lam, mu, hk, ↓reduceIte,
        Matrix.smul_apply, smul_eq_mul, hY10, hY11]
      field_simp [hμ, hX00]
  -- Step 4c: For every `t0 ∈ K`, at most 7 workers in `S_surv` have `t_val k = t0`.
  have hfiber : ∀ t0 : K, (S_surv.filter fun k => t_val k = t0).card ≤ 7 := by
    intro t0
    let Λt : Matrix (Fin 2) (Fin 2) K := !![t0, 0; -1, 0]
    have hΛt_ne : Λt ≠ 0 := by
      intro h0; have := congr_fun (congr_fun h0 1) 0; simp [Λt] at this
    have hsub : (S_surv.filter fun k => t_val k = t0) ⊆
        (Finset.univ.filter fun k => frobPairing Λt (S2.X k) = 0) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ k, ?_⟩
      have h1 := (hS2_norm k hk.1).1
      simp only [frobPairing, Λt, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, h1, mul_one, zero_mul, add_zero]
      change t0 + (-1) * t_val k = 0
      rw [hk.2]; ring
    exact (Finset.card_le_card hsub).trans (lemma_1b_zero_set_X (by omega) S2 hS2 Λt hΛt_ne)
  -- Since `|S_surv| ≥ 113 = 16 * 7 + 1`, `|t_val '' S_surv| ≥ 17`.
  have himg_card : 17 ≤ (S_surv.image t_val).card := by
    by_contra hlt
    push Not at hlt
    have hle16 : (S_surv.image t_val).card ≤ 16 := by omega
    have hsum : S_surv.card = ∑ t0 ∈ S_surv.image t_val, (S_surv.filter fun k => t_val k = t0).card :=
      Finset.card_eq_sum_card_fiberwise (fun k hk => Finset.mem_image_of_mem t_val hk)
    have hbound : S_surv.card ≤ 16 * 7 := by
      calc S_surv.card
          = ∑ t0 ∈ S_surv.image t_val, (S_surv.filter fun k => t_val k = t0).card := hsum
        _ ≤ ∑ _t0 ∈ S_surv.image t_val, 7 := Finset.sum_le_sum fun t0 _ => hfiber t0
        _ = (S_surv.image t_val).card * 7 := by simp
        _ ≤ 16 * 7 := Nat.mul_le_mul_right 7 hle16
    omega
  -- Pick 17 distinct values in `S_surv.image t_val` and one preimage in `S_surv` for each.
  obtain ⟨T_vals, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq himg_card
  have hpre_ex : ∀ v ∈ T_vals, ∃ k ∈ S_surv, t_val k = v := fun v hv =>
    Finset.mem_image.mp (hT_sub hv)
  choose pre hpre_mem hpre_eq using hpre_ex
  let e17 : Fin 17 ≃ T_vals := (Fintype.equivFinOfCardEq (by simpa using hT_card)).symm
  let ι : Fin 17 ↪ Fin N :=
    ⟨fun r => pre (e17 r).1 (e17 r).2, fun r1 r2 h => by
      dsimp only at h
      apply e17.injective; apply Subtype.ext
      rw [← hpre_eq (e17 r1).1 (e17 r1).2, ← hpre_eq (e17 r2).1 (e17 r2).2, h]⟩
  let S17 := S2.restrict ι
  have hS17 : S17.HasRecoveryThreshold 8 := hS2.restrict ι (by omega)
  refine ⟨fun r => t_val (ι r), fun r => S2.X (ι r) 0 1, fun r => S2.X (ι r) 1 1,
    fun r => S2.Y (ι r) 0 0, fun r => S2.Y (ι r) 0 1, ?_, ?_⟩
  · intro r1 r2 h
    have h1 := hpre_eq (e17 r1).1 (e17 r1).2
    have h2 := hpre_eq (e17 r2).1 (e17 r2).2
    have hv : (e17 r1).1 = (e17 r2).1 := by rw [← h1, ← h2]; exact h
    exact e17.injective (Subtype.ext hv)
  · have hEq : LinearCodedScheme.mk
        (fun r => !![1, S2.X (ι r) 0 1; t_val (ι r), S2.X (ι r) 1 1])
        (fun r => !![S2.Y (ι r) 0 0, S2.Y (ι r) 0 1; 1, t_val (ι r)]) = S17 := by
      change LinearCodedScheme.mk _ _ = LinearCodedScheme.mk (fun r => S2.X (ι r)) (fun r => S2.Y (ι r))
      congr 1
      · ext r i j
        have hmem : ι r ∈ S_surv := hpre_mem (e17 r).1 (e17 r).2
        fin_cases i <;> fin_cases j <;> simp [t_val, (hS2_norm _ hmem).1]
      · ext r i j
        have hmem : ι r ∈ S_surv := hpre_mem (e17 r).1 (e17 r).2
        fin_cases i <;> fin_cases j <;>
          simp [(hS2_norm _ hmem).2.1, (hS2_norm _ hmem).2.2]
    rw [hEq]
    exact hS17

end KernelOrthogonalityAndNorm

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
