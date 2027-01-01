import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicTransport
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.UniformInstance

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance UniformInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1600000
noncomputable section
variable {F : Type} [Field F] {K M d : ℕ}

lemma rank_drop {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (h : A.det = 0) :
    A.rank ≤ n := by
  have he := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at he
  obtain ⟨v,hv,hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  by_contra hh
  unfold Matrix.rank at hh
  have hz : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hm : v ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.mpr hv'
  rw [hz,Submodule.mem_bot] at hm
  exact hv hm

lemma normalized_conic (T : Matrix (Fin 3) (Fin 3) F)
    (h0 : eval (basePoint 2) (linSubst T Q) ≠ 0) :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) F, ∀ p : Fin 3 → F,
      eval p (linSubst T Q) = 0 → ((linearPencil A).map (eval p)).rank ≤ 1 := by
  let B (i : Fin 3) : Matrix (Fin 2) (Fin 2) F := !![T 0 i,T 1 i;T 1 i,T 2 i]
  let N (p : Fin 3 → F) := p 0 • B 0 + p 1 • B 1 + p 2 • B 2
  have he (p : Fin 3 → F) : (N p).det = eval p (linSubst T Q) := by
    rw [eval_linSubst]
    simp [N,B,Matrix.det_fin_two,Q,Matrix.mulVec,dotProduct,Fin.sum_univ_three,smul_eq_mul]
    ring
  have hn : (B 0).det ≠ 0 := by
    rw [← he] at h0
    simpa [N,basePoint] using h0
  let A (j : Fin 2) := (B 0)⁻¹ * B j.succ
  refine ⟨A,fun p hp => ?_⟩
  have ha : (linearPencil A).map (eval p) = (B 0)⁻¹ * N p := by
    unfold N
    rw [linearPencil_eval,Fin.sum_univ_two,Matrix.mul_add,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),add_assoc]
    rfl
  rw [ha]
  exact (Matrix.rank_mul_le_right _ _).trans (rank_drop (N p) ((he p).trans hp))

variable [Fintype F] [DecidableEq F] {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

lemma split_single (T : Matrix (Fin 3) (Fin 3) F)
    (h0 : eval (basePoint 2) (linSubst T Q) ≠ 0)
    (a : Fin K → ℝ) (ha : ∀ i, a i = 2 ∨ a i = 1 ∧ eval (point H i) (linSubst T Q) = 0) :
    (fun i => a i / 2) ∈ inst.R_lin_single 2 := by
  obtain ⟨A,hA⟩ := normalized_conic T h0
  apply square_achieves H (by decide) A
  intro i
  rw [Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases ha i with h|⟨h,he⟩
  · rw [h]; exact_mod_cast Matrix.rank_le_height ((linearPencil A).map (eval (point H i)))
  · rw [h]; exact_mod_cast hA _ he

lemma valid (hM : M+d+1 = K) (hs : Uniform (stackMatrix inst.F inst.G) (K-d))
    (I : Finset (Fin K)) (hi : I.card = K-d) : inst.rho I = 1 := by
  have hr : (inst.subFG I).rank = K-d := (hs I hi.le).trans hi
  have hu : (inst.subF I).rank ≤ M := (Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _)
  have hl : inst.rho I ≤ 1 := by
    rw [rho_eq_finrank_range_G_kerF]
    exact (Submodule.finrank_le _).trans_eq (by simp)
  unfold VLSAInstance.rho at *
  omega
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
