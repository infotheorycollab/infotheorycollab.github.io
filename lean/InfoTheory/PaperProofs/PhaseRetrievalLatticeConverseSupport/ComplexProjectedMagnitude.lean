import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexCovolume
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexObstruction
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

open MeasureTheory Matrix Set Module Function InnerProductSpace
open scoped ENNReal RealInnerProductSpace ComplexOrder

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- The residual projector of a full-column-rank complex sensing design has
at most the surplus number of dimensions. -/
theorem phase_retrieval_nullProjector_rank {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ)
    (hA : IsUnit (Aᴴ * A).det) : (nullProjector A).rank ≤ m - d := by
  let P := nullProjector A
  let B := (Aᴴ * A)⁻¹ * Aᴴ
  have hBA : B * A = 1 := by
    change ((Aᴴ * A)⁻¹ * Aᴴ) * A = _
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA]
  have hInj : Injective A.mulVecLin := by
    intro x y h
    have he : A *ᵥ x = A *ᵥ y := h
    have H := congrArg (fun v => B *ᵥ v) he
    simpa only [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] using H
  have hdimA : Module.finrank ℂ (LinearMap.range A.mulVecLin) = d := by
    simpa using LinearMap.finrank_range_of_inj hInj
  have hker : LinearMap.range A.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
    rintro y ⟨x, rfl⟩
    change P *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, nullProjector_mul A hA, Matrix.zero_mulVec]
  have hdker : d ≤ Module.finrank ℂ (LinearMap.ker P.mulVecLin) :=
    hdimA.symm ▸ Submodule.finrank_mono hker
  have hdimP := P.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at hdimP
  change Module.finrank ℂ (LinearMap.range P.mulVecLin) ≤ m - d
  omega

/-- Trace bound for the actual projected magnitudes in the covolume estimate. -/
theorem phase_retrieval_projectedMagnitude_trace {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℂ) (hA : IsUnit (Aᴴ * A).det)
    (x : Fin d → ℂ) (N : ℝ) :
    let P := nullProjector A
    let z := measuredVector A x
    let D := magnitudeDiagonal z
    let K := N^2 • (D * P * D)
    K.PosSemidef ∧ K.rank ≤ m - d ∧
      K.trace.re ≤ N^2 * ∑ j, ‖z j‖^2 := by
  classical
  intro P z D K
  have hPh : P.IsHermitian := nullProjector_hermitian A
  have hPp : P * P = P := nullProjector_sq A hA
  have hDh : D.IsHermitian := by
    change (diagonal (fun j => (‖z j‖ : ℂ))).IsHermitian
    unfold Matrix.IsHermitian
    rw [Matrix.diagonal_conjTranspose]
    congr 1
  have hP : (D * P * D).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (P * D)
    rwa [Matrix.conjTranspose_mul, hPh.eq, hDh.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc P P D, hPp, ← Matrix.mul_assoc] at h
  have hQh : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hPh
  have hQp : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub P, Matrix.one_mul, Matrix.mul_one, hPp, sub_self, sub_zero]
  have hQ : (D * (1 - P) * D).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self ((1 - P) * D)
    rwa [Matrix.conjTranspose_mul, hQh.eq, hDh.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (1 - P) (1 - P) D, hQp, ← Matrix.mul_assoc] at h
  have hTr : (D * P * D).trace.re ≤ (D * D).trace.re := by
    have h := (Complex.nonneg_iff.mp hQ.trace_nonneg).1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h
    linarith
  have hTrD : (D * D).trace.re = ∑ j, ‖z j‖^2 := by
    change ((Matrix.diagonal (fun j => (‖z j‖ : ℂ))) *
      Matrix.diagonal (fun j => (‖z j‖ : ℂ))).trace.re = _
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    change Complex.reLm (∑ j, (‖z j‖ : ℂ) * (‖z j‖ : ℂ)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((‖z j‖ : ℂ) * (‖z j‖ : ℂ)).re = _
    rw [Complex.re_ofReal_mul, Complex.ofReal_re, pow_two]
  refine ⟨?_, ?_, ?_⟩
  · exact hP.smul (sq_nonneg N)
  · have hK : K = (N^2 • D) * P * D := by
      change N^2 • (D * P * D) = _
      rw [Matrix.smul_mul, Matrix.smul_mul]
    rw [hK]
    exact (Matrix.rank_mul_le_left _ _).trans <|
      (Matrix.rank_mul_le_right _ _).trans (phase_retrieval_nullProjector_rank A hA)
  · change (N^2 • (D * P * D)).trace.re ≤ _
    rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, ← hTrD]
    exact mul_le_mul_of_nonneg_left hTr (sq_nonneg _)

private theorem det_one_add_complex_hermitian {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) :
    (1 + B).det = ∏ i, (1 + (hB.eigenvalues i : ℂ)) := by
  let U := hB.eigenvectorUnitary
  let V := Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))
  let C := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  have hBV : B = C V := hB.spectral_theorem
  have hDet (X : Matrix (Fin n) (Fin n) ℂ) : (C X).det = X.det := by
    have hU : ((star U : Matrix (Fin n) (Fin n) ℂ) * U).det = 1 := by
      rw [Unitary.coe_star_mul_self, Matrix.det_one]
    rw [Matrix.det_mul] at hU
    change ((U : Matrix (Fin n) (Fin n) ℂ) * X *
      (star U : Matrix (Fin n) (Fin n) ℂ)).det = X.det
    rw [Matrix.det_mul, Matrix.det_mul]
    calc
      _ = ((star U : Matrix (Fin n) (Fin n) ℂ)).det *
        ((U : Matrix (Fin n) (Fin n) ℂ)).det * X.det := by ring
      _ = _ := by rw [hU, one_mul]
  calc
    _ = (C (1 + V)).det := by rw [map_add, map_one, ← hBV]
    _ = (1 + V).det := hDet _
    _ = _ := by
      change (1 + Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))).det = _
      rw [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]

/-- The manuscript's covolume upper bound for the exact complex lattice under
its stated upper bound on the measured magnitude energy. -/
theorem gaussian_phase_retrieval_covolume_le {m d : ℕ} (hmd : d < m)
    (A : Matrix (Fin m) (Fin d) ℂ) (x : Fin d → ℂ) (N : ℝ)
    (hA : IsUnit (Aᴴ * A).det)
    (hEnergy : ∑ j, ‖measuredVector A x j‖^2 ≤ 4 * (m : ℝ)) :
    let P := nullProjector A
    let D := magnitudeDiagonal (measuredVector A x)
    (1 + N^2 • (D * P * D) : Matrix (Fin m) (Fin m) ℂ).det.re ≤
      (1 + 4 * (m : ℝ) * N^2 / ((m-d : ℕ) : ℝ))^(m-d) := by
  classical
  intro P D
  let k := m - d
  let B : Matrix (Fin m) (Fin m) ℂ := N^2 • (D * P * D)
  have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨hB, hRank, hTrace⟩ := phase_retrieval_projectedMagnitude_trace A hA x N
  let eigen : Fin m → ℝ := hB.isHermitian.eigenvalues
  let I := {i : Fin m // eigen i ≠ 0}
  have hCard : Fintype.card I ≤ k := by
    change Fintype.card {i // hB.isHermitian.eigenvalues i ≠ 0} ≤ _
    rw [← hB.isHermitian.rank_eq_card_non_zero_eigs]
    exact hRank
  let e : I ↪ Fin k := (Fintype.equivFin I).toEmbedding.trans
    ⟨Fin.castLE hCard, Fin.castLE_injective _⟩
  let p (j : Fin k) := Function.extend e (fun i : I => eigen i) (fun _ => 0) j
  have hp (j : Fin k) : 0 ≤ p j := by
    by_cases he : ∃ i : I, e i = j
    · obtain ⟨i, rfl⟩ := he
      change 0 ≤ Function.extend e (fun i : I => eigen i) (fun _ => 0) (e i)
      rw [e.injective.extend_apply]
      exact hB.eigenvalues_nonneg _
    · change 0 ≤ Function.extend e (fun i : I => eigen i) (fun _ => 0) j
      rw [Function.extend_apply' _ _ _ he]
  have hSum : (∑ j, p j) = ∑ i, eigen i := by
    have ha : (∑ j, p j) = ∑ i : I, eigen i :=
      Finset.sum_extend_zero_of_injective _ e.injective (fun _ => Finset.mem_univ _)
    rw [ha]
    calc
      _ = ∑ i ∈ (Finset.univ.filter fun j => eigen j ≠ 0), eigen i :=
        (Finset.sum_subtype _ (by simp) eigen).symm
      _ = _ := Finset.sum_subset (Finset.filter_subset _ _) (by
        intro i _ hi
        simpa using hi)
  have hProd : (∏ j, (1 + p j)) = ∏ i, (1 + eigen i) := by
    have he (j : Fin k) : 1 + p j =
        Function.extend e (fun i : I => 1 + eigen i) (fun _ => 1) j := by
      by_cases h : ∃ i : I, e i = j
      · obtain ⟨i, rfl⟩ := h
        unfold p
        rw [e.injective.extend_apply, e.injective.extend_apply]
      · unfold p
        rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, add_zero]
    calc
      _ = ∏ j : Fin k, Function.extend e (fun i : I => 1 + eigen i) (1 : Fin k → ℝ) j := by
        apply Finset.prod_congr rfl
        exact fun j _ => he j
      _ = ∏ i : I, (1 + eigen i) :=
        Finset.prod_extend_one_of_injective _ e.injective (fun _ => Finset.mem_univ _)
      _ = ∏ i ∈ (Finset.univ.filter fun j => eigen j ≠ 0), (1 + eigen i) :=
        (Finset.prod_subtype _ (by simp) (fun i => 1 + eigen i)).symm
      _ = _ := Finset.prod_subset (Finset.filter_subset _ _) (by
        intro i _ hi
        have hz : eigen i = 0 := by simpa using hi
        simp [hz])
  have hSumTr : (∑ i, eigen i) = B.trace.re := by
    rw [hB.isHermitian.trace_eq_sum_eigenvalues]
    simp [eigen, ← Complex.ofReal_sum]
  have hdet : (1 + B).det.re = ∏ i, (1 + eigen i) := by
    rw [det_one_add_complex_hermitian B hB.isHermitian]
    simp only [eigen, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hpSum : (∑ j, p j) ≤ 4 * (m : ℝ) * N^2 := by
    rw [hSum, hSumTr]
    calc
      _ ≤ N^2 * ∑ j, ‖measuredVector A x j‖^2 := hTrace
      _ ≤ N^2 * (4 * (m : ℝ)) := mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _)
      _ = _ := by ring
  change (1 + B).det.re ≤ _
  rw [hdet, ← hProd]
  exact complex_covolume_am_gm_le hk p hp (by positivity) hpSum

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
