import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.ControlCompression
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.ControlledHierarchy

/-! The orthogonal filter onto a control algebra, including zero projections. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
variable {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι]

noncomputable def ctrlFilter (P : Matrix α α ℂ) := P.trace⁻¹ • krausChoi P

lemma proj_psd {P : Matrix α α ℂ} (hp : P.IsHermitian) (hp2 : P*P = P) :
    P.PosSemidef := by simpa [hp.eq,hp2] using Matrix.posSemidef_conjTranspose_mul_self P

lemma ctrl_nonneg {P : Matrix α α ℂ} (hp : P.PosSemidef) : 0 ≤ P.trace⁻¹ := by
  obtain ⟨h1,h2⟩ := Complex.nonneg_iff.mp hp.trace_nonneg
  have h3 : P.trace = (P.trace.re : ℂ) := Complex.ext rfl h2.symm
  rw [h3,← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr h1)

lemma ctrl_zero {P : Matrix α α ℂ} (hp : P.PosSemidef) (h : P.trace = 0) : P = 0 := by
  ext i j
  have he := posSemidef_entry_norm_le_trace hp i j
  rw [h,Complex.zero_re] at he
  exact norm_le_zero_iff.mp he

lemma ctrl_dot (P Q : Matrix α α ℂ) :
    star (krausVec P) ⬝ᵥ krausVec Q = (Pᴴ * Q).trace := by
  simp [dotProduct,krausVec,Fintype.sum_prod_type,Matrix.trace,Matrix.diag,Matrix.mul_apply]

lemma ctrl_outer {κ : Type*} (P Q : Matrix α α ℂ) (v : κ → ℂ) :
    ctrlFilter P * vecOuter (krausVec Q) v =
    (P.trace⁻¹ * (Pᴴ * Q).trace) • vecOuter (krausVec P) v := by
  rw [← ctrl_dot]
  ext i j
  simp only [ctrlFilter,krausChoi,ketbra,vecOuter,Matrix.of_apply,Matrix.mul_apply,
    dotProduct,Pi.star_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ctrl_slack {P : Matrix α α ℂ} (hp : P.IsHermitian) (hp2 : P*P = P) :
    (kron Pᵀ (1 : Matrix α α ℂ) - ctrlFilter P).PosSemidef := by
  let Q := kron Pᵀ (1 : Matrix α α ℂ)
  let T := ctrlFilter P
  have hQ : Q.IsHermitian := (kron_posSemidef (proj_psd hp hp2).transpose
    Matrix.PosSemidef.one).isHermitian
  have hT : T.IsHermitian := ((krausChoi_posSemidef P).smul
    (ctrl_nonneg (proj_psd hp hp2))).isHermitian
  have hQ2 : Q * Q = Q := by rw [kron_mul,← Matrix.transpose_mul,hp2,Matrix.one_mul]
  have hT2 : T * T = T := by
    change ctrlFilter P * (P.trace⁻¹ • vecOuter (krausVec P) (krausVec P)) = _
    rw [Matrix.mul_smul,ctrl_outer,hp.eq,hp2,smul_smul]
    by_cases h : P.trace = 0
    · simp [T,ctrlFilter,h]
    rw [inv_mul_cancel₀ h,mul_one]; rfl
  have hqt : Q * T = T := by
    unfold T ctrlFilter
    rw [Matrix.mul_smul]
    congr 1
    ext i j
    simp [Q,kron,krausChoi,ketbra,vecOuter,krausVec,Matrix.mul_apply,
      Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,← mul_assoc,← Finset.sum_mul]
    rw [← show ∑ k, P k i.1 * P i.2 k = P i.2 i.1 from by
      simpa [Matrix.mul_apply,mul_comm] using congrArg (fun X : Matrix α α ℂ => X i.2 i.1) hp2]
    exact Or.inl rfl
  have htq := congrArg Matrix.conjTranspose hqt
  rw [Matrix.conjTranspose_mul,hT.eq,hQ.eq] at htq
  have h := Matrix.posSemidef_conjTranspose_mul_self (Q-T)
  rw [Matrix.conjTranspose_sub,hQ.eq,hT.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    hQ2,hqt,htq,hT2,sub_self,sub_zero] at h
  exact h

lemma filter_realign {P : ι → Matrix α α ℂ} (hp : IsOrthogonalProjectors P)
    (V : ι → Matrix β β ℂ) :
    (∑ i, ctrlFilter (P i)) * realign (controlledUnitary P V) =
      realign (controlledUnitary P V) := by
  have h : realign (controlledUnitary P V) =
      ∑ i, vecOuter (krausVec (P i)) (star (krausVec (V i))) := by
    ext i j; simp [realign,controlledUnitary,Matrix.sum_apply,kron,krausVec,vecOuter]
  rw [h,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [ctrl_outer,(hp.1 i).eq,hp.2.1,ite_eq_left rfl]
    by_cases he : (P i).trace = 0
    · have h0 := ctrl_zero (proj_psd (hp.1 i) (by simp [hp.2.1])) he
      ext a b; simp [h0,vecOuter,krausVec]
    rw [inv_mul_cancel₀ he,one_smul]
  · intro j _ hj; rw [ctrl_outer,(hp.1 j).eq,hp.2.1,ite_eq_right hj]; simp
  · simp
end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
