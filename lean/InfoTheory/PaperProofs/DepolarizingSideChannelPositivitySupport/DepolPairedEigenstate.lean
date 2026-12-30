import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.DepolBoundaryReceiverBounds
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockChannels
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ReplacementPostselection

/-! The paired receiver and environment test at the depolarizing boundary. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators ComplexOrder

private abbrev QubitWord (n : ℕ) := Fin n → Fin 2

/-- The paired receiver comparisons and environment measurements hold for every
orthogonal pair of full n-qubit states, in any Kraus dilation of the reference
product channel. -/
theorem depolTensor_quarter_paired_state {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (K : E → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hK : krausLinear K = tensorLinear (fun _ => depolLinear (1 / 4))) :
    PairedEigenstateHyp (krausLinear K) (krausComplement K) ((1 / 5 : ℝ) ^ n) ((1 / 3 : ℝ) ^ n) := by
  classical
  have hFloor : HasKrausForm (krausLinear K -
      (((1 / 3 : ℝ) ^ n : ℝ) : ℂ) • krausLinear replacementKraus) := by
    rw [hK, ← tensorLinear_replacement_eq_replacement n]
    exact tensorLinear_cp_lower (fun _ => depolLinear (1 / 4)) (krausLinear replacementKraus)
      ⟨replacementKraus, rfl⟩ (by norm_num) (fun _ => depolLinear_quarter_cp_floor)
  obtain ⟨S, hTrace, hPost⟩ :=
    exists_replacement_environment_postselection K (by positivity) hFloor
  intro ψi ψj hi hj hij
  dsimp only
  let φi := Matrix.vecMulVec ψi (star ψi)
  let φj := Matrix.vecMulVec ψj (star ψj)
  change (krausLinear K φj - _ • krausLinear K φi).PosSemidef ∧
    ∃ P : Matrix E E ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (1 / 3 : ℝ) ^ n ≤ (P * krausComplement K φi).trace.re ∧
      (P * krausComplement K φj).trace.re = 0
  have hφi : IsDensityMatrix φi := ⟨Matrix.posSemidef_vecMulVec_self_star ψi,
    (vecMulVec_trace ψi).trans hi⟩
  have hφj : IsDensityMatrix φj := ⟨Matrix.posSemidef_vecMulVec_self_star ψj,
    (vecMulVec_trace ψj).trans hj⟩
  have hφii : φi * φi = φi := by
    simp only [φi, Matrix.vecMulVec_mul_vecMulVec, hi, one_smul]
  have hφij : φi * φj = 0 := by
    rw [show φi = Matrix.vecMulVec ψi (star ψi) by rfl,
      show φj = Matrix.vecMulVec ψj (star ψj) by rfl, Matrix.vecMulVec_mul_vecMulVec, hij, zero_smul]
    ext a b
    simp [Matrix.vecMulVec_apply]
  constructor
  · rw [hK]
    have hLower := depolTensor_quarter_state_floor hφj
    have hUpper := (depolTensor_quarter_state_ceiling hφi).smul
      (Complex.zero_le_real.mpr (by positivity : 0 ≤ (1 / 5 : ℝ) ^ n))
    simp only [smul_sub, smul_smul, ← Complex.ofReal_mul] at hUpper
    rw [← mul_pow, show (1 / 5 : ℝ) * (5 / 6) = 1 / 6 by norm_num] at hUpper
    convert hLower.add hUpper using 1 <;> abel
  · have hRem : (1 - φi).PosSemidef := by
      have hProj : (1 - φi) * (1 - φi)ᴴ = 1 - φi := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hφi.1.isHermitian.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hφii, sub_self, sub_zero]
      rw [← hProj]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    obtain ⟨P, hP, hP', hPApply⟩ := krausLinear_pullback_binaryEffect S hTrace hφi.1 hRem
    refine ⟨P, hP, hP', ?_, ?_⟩
    · rw [hPApply, hPost, Matrix.mul_smul, hφii, Matrix.trace_smul, hφi.2]
      simp only [smul_eq_mul, mul_one, Complex.ofReal_re, le_refl]
    · rw [hPApply, hPost, Matrix.mul_smul, hφij]
      simp

run_cmd do
  let result := ``depolTensor_quarter_paired_state
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
