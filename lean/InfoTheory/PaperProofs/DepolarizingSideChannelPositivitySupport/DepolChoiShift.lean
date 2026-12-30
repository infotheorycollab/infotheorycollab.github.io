import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ChoiPerturbation
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClosedBkm

/-! The normalized Choi perturbation at the qubit antidegradable boundary. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- The depolarizing action already used for the receiver, packaged as a linear map. -/
noncomputable def depolLinear (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := depolApply p
  map_add' X Y := by
    simp only [depolApply, Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c X := by
    simp only [depolApply, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
      RingHom.id_apply, mul_comm]

private abbrev BellIndex := Fin 2 × Fin 2

private def bellVector : BellIndex → ℂ :=
  fun i => if i.1 = i.2 then 1 else 0

private noncomputable def bellProjector : Matrix BellIndex BellIndex ℂ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec bellVector (star bellVector)

private noncomputable def bellComplement : Matrix BellIndex BellIndex ℂ := 1 - bellProjector

private lemma bellProjector_pos : bellProjector.PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star bellVector).smul (by norm_num)

private lemma bellProjector_idempotent : bellProjector * bellProjector = bellProjector := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellProjector, bellVector, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul, smul_eq_mul,
      Matrix.smul_apply, Complex.star_def]

private lemma bellProjector_complement : bellProjector * bellComplement = 0 := by
  simp [bellComplement, Matrix.mul_sub, bellProjector_idempotent]

private lemma bellComplement_projector : bellComplement * bellProjector = 0 := by
  simp [bellComplement, Matrix.sub_mul, bellProjector_idempotent]

private lemma bellComplement_idempotent : bellComplement * bellComplement = bellComplement := by
  rw [bellComplement, Matrix.sub_mul, Matrix.one_mul]
  change bellComplement - bellProjector * bellComplement = bellComplement
  rw [bellProjector_complement, sub_zero]

private lemma bellComplement_hermitian : bellComplement.IsHermitian :=
  Matrix.isHermitian_one.sub bellProjector_pos.isHermitian

private lemma bellComplement_pos : bellComplement.PosSemidef := by
  simpa only [bellComplement_hermitian.eq, bellComplement_idempotent] using
    Matrix.posSemidef_self_mul_conjTranspose bellComplement

private noncomputable def bellSpectrum (a b : ℝ) : Matrix BellIndex BellIndex ℂ :=
  a • bellProjector + b • bellComplement

private lemma bellSpectrum_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (bellSpectrum a b).PosSemidef :=
  (bellProjector_pos.smul ha).add (bellComplement_pos.smul hb)

private lemma bellSpectrum_mul (a b c d : ℝ) :
    bellSpectrum a b * bellSpectrum c d = bellSpectrum (a * c) (b * d) := by
  simp only [bellSpectrum, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    bellProjector_idempotent, bellComplement_projector, bellProjector_complement,
    bellComplement_idempotent, smul_smul, smul_zero, zero_add, add_zero]
  rw [mul_comm c a, mul_comm d b]

private lemma bellSpectrum_sub (a b c d : ℝ) :
    bellSpectrum a b - bellSpectrum c d = bellSpectrum (a - c) (b - d) := by
  unfold bellSpectrum
  rw [sub_smul, sub_smul]
  abel

private lemma bellSpectrum_algebraMap (r : ℝ) :
    bellSpectrum r r = algebraMap ℝ (Matrix BellIndex BellIndex ℂ) r := by
  rw [bellSpectrum, ← smul_add, Algebra.algebraMap_eq_smul_one]
  congr 1
  unfold bellComplement
  abel

private theorem normalizedChoi_depolLinear_raw (p : ℝ) :
    normalizedChoi (depolLinear p) = depolEta p • bellProjector +
      depolB p • (1 : Matrix BellIndex BellIndex ℂ) := by
  ext ⟨a, r⟩ ⟨b, s⟩
  change (Fintype.card (Fin 2) : ℝ)⁻¹ • depolApply p (Matrix.single a b 1) r s = _
  simp only [depolApply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases s <;>
    norm_num [Fintype.card_fin, depolA, depolB, depolEta, bellProjector,
      bellVector, Matrix.vecMulVec_apply, Matrix.single_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, pauliX, pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply,
      Complex.real_smul, smul_eq_mul] <;> ring

private theorem normalizedChoi_depolLinear_spectral (p : ℝ) :
    normalizedChoi (depolLinear p) = bellSpectrum (depolA p) (depolB p) := by
  rw [normalizedChoi_depolLinear_raw, bellSpectrum, bellComplement, smul_sub]
  have h : depolA p = depolEta p + depolB p := by unfold depolA depolEta depolB; ring
  rw [h, add_smul]
  abel

private lemma boundaryChoi_posDef : (normalizedChoi (depolLinear (1 / 4))).PosDef := by
  rw [normalizedChoi_depolLinear_raw]
  exact Matrix.PosDef.posSemidef_add (bellProjector_pos.smul (by norm_num [depolEta]))
    (Matrix.PosDef.one.smul (by norm_num [depolB]))

private lemma sqrt_bellSpectrum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CFC.sqrt (bellSpectrum a b) = bellSpectrum (Real.sqrt a) (Real.sqrt b) := by
  refine CFC.sqrt_unique ?_ (bellSpectrum_pos (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).nonneg
  rw [bellSpectrum_mul, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]

private lemma inv_sqrt_mul (a b : ℝ) (ha : 0 ≤ a) :
    (Real.sqrt a)⁻¹ * b * (Real.sqrt a)⁻¹ = b / a := by
  calc
    _ = b * ((Real.sqrt a) ^ 2)⁻¹ := by rw [← inv_pow]; ring
    _ = _ := by rw [Real.sq_sqrt ha, div_eq_mul_inv]

set_option maxHeartbeats 500000 in
private lemma norm_whitened_bellSpectrum {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖bellSpectrum (δ / (3 / 4)) ((-δ / 3) / (1 / 12))‖ = 4 * δ := by
  let a := δ / (3 / 4)
  let b := (-δ / 3) / (1 / 12)
  let M := bellSpectrum a b
  have hM : M.IsHermitian := by
    unfold M bellSpectrum
    exact (bellProjector_pos.isHermitian.smul (by simp [IsSelfAdjoint])).add
      (bellComplement_hermitian.smul (by simp [IsSelfAdjoint]))
  have hSquare : Mᴴ * M = bellSpectrum (a * a) (b * b) := by
    rw [hM.eq]
    exact bellSpectrum_mul a b a b
  have hA : 0 ≤ (4 * δ) ^ 2 - a * a := by
    dsimp [a]
    nlinarith [sq_nonneg δ]
  have hB : 0 ≤ (4 * δ) ^ 2 - b * b := by
    dsimp [b]
    nlinarith [sq_nonneg δ]
  refine le_antisymm ?_ ?_
  · have horder : Mᴴ * M ≤ algebraMap ℝ (Matrix BellIndex BellIndex ℂ) ((4 * δ) ^ 2) := by
      rw [Matrix.le_iff, ← bellSpectrum_algebraMap, hSquare, bellSpectrum_sub]
      exact bellSpectrum_pos hA hB
    have hb :=
      (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg (4 * δ))
        (Matrix.posSemidef_conjTranspose_mul_self M).nonneg).2 horder
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two] at hb
    have hδ₄ : 0 ≤ 4 * δ := mul_nonneg (by norm_num) hδ
    exact (sq_le_sq₀ (norm_nonneg M) hδ₄).mp hb
  · let i : BellIndex := (0, 1)
    let v : BellIndex → ℂ := Pi.single i 1
    let v₂ : EuclideanSpace ℂ BellIndex := (EuclideanSpace.equiv BellIndex ℂ).symm v
    have hv : ‖v₂‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
      rw [EuclideanSpace.norm_sq_eq]
      simp [v₂, v, i, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hPv : bellProjector.mulVec v = 0 := by
      ext ⟨r, s⟩
      simp [bellProjector, bellVector, v, i, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply, Matrix.smul_apply, Complex.real_smul, Pi.star_apply, Pi.single_apply]
    have hMv : M.mulVec v = (b : ℂ) • v := by
      simp [M, bellSpectrum, bellComplement, Matrix.add_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec, hPv]
    have h := M.l2_opNorm_mulVec v₂
    change ‖(EuclideanSpace.equiv BellIndex ℂ).symm (M.mulVec v)‖ ≤ ‖M‖ * ‖v₂‖ at h
    rw [hMv, map_smul, norm_smul, hv, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    have hb : b = -(4 * δ) := by dsimp [b]; ring
    rwa [hb, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 4 * δ)] at h

/-- For p equal to one quarter minus delta, the exact relative Choi shift is four delta. -/
theorem depol_relativeChoiNorm_quarter {δ : ℝ} (hδ : 0 ≤ δ) :
    relativeChoiNorm (depolLinear (1 / 4)) (depolLinear (1 / 4 - δ)) = 4 * δ := by
  let N := normalizedChoi (depolLinear (1 / 4))
  let S := bellSpectrum (Real.sqrt (3 / 4)) (Real.sqrt (1 / 12))
  let W := bellSpectrum (Real.sqrt (3 / 4))⁻¹ (Real.sqrt (1 / 12))⁻¹
  have ha : 0 < Real.sqrt (3 / 4) := by positivity
  have hb : 0 < Real.sqrt (1 / 12) := by positivity
  have hN : N = bellSpectrum (3 / 4) (1 / 12) := by
    norm_num [N, normalizedChoi_depolLinear_spectral, depolA, depolB]
  have hS : CFC.sqrt N = S := by
    rw [hN]
    exact sqrt_bellSpectrum _ _ (by norm_num) (by norm_num)
  have hWS : W * S = 1 := by
    dsimp [W, S]
    rw [bellSpectrum_mul, inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne',
      bellSpectrum_algebraMap, map_one]
  have hSW : S * N ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← hS, CFC.sqrt_eq_rpow, ← CFC.rpow_add boundaryChoi_posDef.isUnit]
    rw [show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num]
    exact CFC.rpow_zero N boundaryChoi_posDef.posSemidef.nonneg
  have hW : N ^ (-(1 / 2) : ℝ) = W := by
    calc
      _ = (W * S) * N ^ (-(1 / 2) : ℝ) := by rw [hWS, Matrix.one_mul]
      _ = W := by rw [Matrix.mul_assoc, hSW, Matrix.mul_one]
  have hDelta : normalizedChoi (depolLinear (1 / 4 - δ)) - N =
      bellSpectrum δ (-δ / 3) := by
    rw [normalizedChoi_depolLinear_spectral, hN, bellSpectrum_sub]
    congr 1 <;> simp [depolA, depolB] <;> ring
  change ‖N ^ (-(1 / 2) : ℝ) *
      (normalizedChoi (depolLinear (1 / 4 - δ)) - N) * N ^ (-(1 / 2) : ℝ)‖ = _
  rw [hW, hDelta]
  dsimp [W]
  rw [bellSpectrum_mul, bellSpectrum_mul, inv_sqrt_mul _ _ (by norm_num),
    inv_sqrt_mul _ _ (by norm_num)]
  exact norm_whitened_bellSpectrum hδ

run_cmd do
  let axioms ← Lean.collectAxioms ``depol_relativeChoiNorm_quarter
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "depol_relativeChoiNorm_quarter depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
