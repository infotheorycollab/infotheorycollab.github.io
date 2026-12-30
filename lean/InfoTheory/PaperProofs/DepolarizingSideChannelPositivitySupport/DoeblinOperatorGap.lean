import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockRecovery
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TraceNormTransport
import Mathlib.Analysis.Matrix.Order

/-! The operator contraction of the Perron-normalized map in Theorem 5(3). -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix MatrixOrder CStarAlgebra ComplexOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma trace_mul_ofReal_re {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hstar
  simp [Complex.star_def] at him
  apply Complex.ext
  · simp
  · simpa using (show 0 = (A * B).trace.im by linarith)

private lemma trace_ofReal_re_of_posSemidef {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    (A.trace.re : ℂ) = A.trace := by
  simpa only [Matrix.one_mul] using trace_mul_ofReal_re
    (Matrix.isHermitian_one : (1 : Matrix I I ℂ).IsHermitian) hA.isHermitian

/-- After Perron normalization, the Doeblin bound forces an operator gap of `v^4/2` on
traceless Hermitian matrices. -/
theorem doeblin_operator_gap (L : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    {σ X : Matrix I I ℂ} {v : ℝ} (hv : 0 < v)
    (hσ : σ.PosSemidef) (hLσ : L σ = σ)
    (hfloor : ∀ {P}, P.PosSemidef → (L P - (v * P.trace.re) • σ).PosSemidef)
    (perron : PerronFixedPointHyp L σ v) (hX : X.IsHermitian) (hXtrace : X.trace = 0) :
    (v ^ 4 / 2) * traceNorm X ≤ traceNorm (L X - X) := by
  let G := perron.G
  let S := CFC.sqrt G
  let T := G ^ (-(1 / 2) : ℝ)
  have hGlo : (G - v • (1 : Matrix I I ℂ)).PosSemidef := by
    rw [← algebraMap_smul ℂ v]
    exact perron.G_lo
  have hGhi : (v⁻¹ • (1 : Matrix I I ℂ) - G).PosSemidef := by
    rw [← algebraMap_smul ℂ v⁻¹, map_inv₀]
    exact perron.G_hi
  have hGlo_order : algebraMap ℝ (Matrix I I ℂ) v ≤ G := by
    simpa only [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] using hGlo
  have hvunit : IsUnit (algebraMap ℝ (Matrix I I ℂ) v) :=
    (isUnit_iff_ne_zero.mpr hv.ne').map (algebraMap ℝ (Matrix I I ℂ))
  have hvpsd : 0 ≤ algebraMap ℝ (Matrix I I ℂ) v := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul hv.le
  have hGpositive : _root_.IsStrictlyPositive G :=
    (show _root_.IsStrictlyPositive (algebraMap ℝ (Matrix I I ℂ) v) from ⟨hvpsd, hvunit⟩).of_le
      hGlo_order
  have hG : G.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hGpositive.nonneg).isHermitian
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hT : T.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (show 0 ≤ T from CFC.rpow_nonneg)).isHermitian
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G hGpositive.nonneg
  have hST : S * T = 1 := by
    unfold S T
    rw [CFC.sqrt_eq_rpow, ← CFC.rpow_add hGpositive.isUnit]
    rw [show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num]
    exact CFC.rpow_zero G hGpositive.nonneg
  have hTS : T * S = 1 := by
    unfold S T
    rw [CFC.sqrt_eq_rpow, ← CFC.rpow_add hGpositive.isUnit]
    rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]
    exact CFC.rpow_zero G hGpositive.nonneg
  have hTGT : T * G * T = 1 := by
    calc
      T * G * T = (T * S) * (S * T) := by rw [← hSS]; noncomm_ring
      _ = 1 := by rw [hTS, hST, Matrix.one_mul]
  have hTlo : (T * T - v • (1 : Matrix I I ℂ)).PosSemidef := by
    have h := (hGhi.mul_mul_conjTranspose_same T).smul hv.le
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hT.eq, hTGT, smul_sub, smul_smul, mul_inv_cancel₀ hv.ne', one_smul] using h
  have hThi : (v⁻¹ • (1 : Matrix I I ℂ) - T * T).PosSemidef := by
    have h := (hGlo.mul_mul_conjTranspose_same T).smul (inv_nonneg.mpr hv.le)
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hT.eq, hTGT, smul_sub, smul_smul, inv_mul_cancel₀ hv.ne', one_smul] using h
  let τ := S * σ * S
  let Λ := (matrixConjugation S).comp (L.comp (matrixConjugation T))
  have hτ : τ.PosSemidef := by
    simpa only [τ, hS.eq] using hσ.mul_mul_conjTranspose_same S
  have hτtrace : τ.trace = 1 := by
    unfold τ
    rw [Matrix.trace_mul_cycle, hSS]
    exact perron.G_tr
  have hΛ (P : Matrix I I ℂ) : Λ P = S * L (T * P * T) * S := by
    simp [Λ, hS.eq, hT.eq]
  have hΛtrace (P : Matrix I I ℂ) : (Λ P).trace = P.trace := by
    rw [hΛ, Matrix.trace_mul_cycle, hSS, perron.G_fix]
    calc
      (G * (T * P * T)).trace = ((G * T) * P * T).trace := by simp [Matrix.mul_assoc]
      _ = (T * (G * T) * P).trace := Matrix.trace_mul_cycle _ _ _
      _ = P.trace := by rw [← Matrix.mul_assoc T G T, hTGT, Matrix.one_mul]
  have hreal_smul_trace {P : Matrix I I ℂ} (hP : P.PosSemidef) (d : ℝ) :
      ((d : ℂ) * P.trace) • τ = (d * P.trace.re) • τ := by
    rw [← trace_ofReal_re_of_posSemidef hP, ← Complex.ofReal_mul]
    exact algebraMap_smul ℂ (d * P.trace.re) τ
  have hΛfloor {P : Matrix I I ℂ} (hP : P.PosSemidef) :
      (Λ P - (((v ^ 2 : ℝ) : ℂ) * P.trace) • τ).PosSemidef := by
    have hTP : (T * P * T).PosSemidef := by
      simpa only [hT.eq] using hP.mul_mul_conjTranspose_same T
    have hfirst := (hfloor hTP).mul_mul_conjTranspose_same S
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hS.eq, ← hΛ] at hfirst
    have htr := posSemidef_trace_mul_re_nonneg hTlo hP
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul] at htr
    rw [← Matrix.trace_mul_cycle T P T] at htr
    have htr' : v * P.trace.re ≤ (T * P * T).trace.re := by
      simpa [Complex.sub_re, Complex.real_smul, Complex.mul_re, sub_nonneg] using htr
    have hgain : 0 ≤ v * (T * P * T).trace.re - v ^ 2 * P.trace.re := by
      nlinarith only [mul_le_mul_of_nonneg_left htr' hv.le]
    rw [hreal_smul_trace hP]
    have hdecompose : Λ P - (v ^ 2 * P.trace.re) • τ =
        (Λ P - (v * (T * P * T).trace.re) • τ) +
          (v * (T * P * T).trace.re - v ^ 2 * P.trace.re) • τ := by
      rw [sub_smul]
      abel
    rw [hdecompose]
    exact hfirst.add (hτ.smul hgain)
  let c := (G * X).trace.re
  let X₀ := X - (c : ℂ) • σ
  let Y := S * X₀ * S
  have hX₀ : X₀.IsHermitian := hX.sub (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hσ.isHermitian.eq])
  have hY : Y.IsHermitian := by
    change Yᴴ = Y
    simp [Y, Matrix.conjTranspose_mul, hS.eq, hX₀.eq, Matrix.mul_assoc]
  have hYtrace : Y.trace = 0 := by
    unfold Y X₀ c
    rw [Matrix.trace_mul_cycle, hSS, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, perron.G_tr, smul_eq_mul, mul_one, trace_mul_ofReal_re hG hX, sub_self]
  have hpull : T * Y * T = X₀ := by
    calc
      T * Y * T = (T * S) * X₀ * (S * T) := by unfold Y; noncomm_ring
      _ = X₀ := by rw [hTS, hST, Matrix.one_mul, Matrix.mul_one]
  have hYgain₀ := traceNorm_conjugation_le T v⁻¹ (by simpa only [hT.eq] using hThi) hY
  rw [hT.eq, hpull] at hYgain₀
  have hYgain : (v / 2) * traceNorm X ≤ traceNorm Y := by
    have h := mul_le_mul_of_nonneg_left
      ((traceNorm_sub_smul_ge_half hX hXtrace hσ c).trans hYgain₀) hv.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul, div_eq_mul_inv] using h
  have hcontract := traceNorm_doeblin_contraction Λ hτtrace (v ^ 2) hΛtrace hΛfloor hY hYtrace
  have hΛpos {P : Matrix I I ℂ} (hP : P.PosSemidef) : (Λ P).PosSemidef := by
    rw [← sub_add_cancel (Λ P) ((((v ^ 2 : ℝ) : ℂ) * P.trace) • τ)]
    have hFloor := hΛfloor hP
    rw [hreal_smul_trace hP] at hFloor ⊢
    exact hFloor.add (hτ.smul (mul_nonneg (sq_nonneg _) (Complex.le_def.mp hP.trace_nonneg).1))
  have hTriangle := traceNorm_hermitian_add_le
    (hY.sub (positive_map_hermitian Λ (fun h => hΛpos h) hY))
    (positive_map_hermitian Λ (fun h => hΛpos h) hY)
  rw [sub_add_cancel] at hTriangle
  have hdiff : Y - Λ Y = S * (X - L X) * S := by
    rw [hΛ, hpull]
    unfold Y X₀
    rw [map_sub, map_smul, hLσ]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  have hLpos {P : Matrix I I ℂ} (hP : P.PosSemidef) : (L P).PosSemidef := by
    rw [← sub_add_cancel (L P) ((v * P.trace.re) • σ)]
    exact (hfloor hP).add (hσ.smul (mul_nonneg hv.le (Complex.le_def.mp hP.trace_nonneg).1))
  have hDiffHerm := hX.sub (positive_map_hermitian L (fun h => hLpos h) hX)
  have hconj := traceNorm_conjugation_le S v⁻¹ (by simpa only [hS.eq, hSS] using hGhi) hDiffHerm
  rw [hS.eq, ← hdiff] at hconj
  have hconj' := mul_le_mul_of_nonneg_left hconj hv.le
  rw [← mul_assoc v, mul_inv_cancel₀ hv.ne', one_mul] at hconj'
  have hgap := doeblin_contraction_gap hv hYgain hcontract
    (show traceNorm Y - traceNorm (Λ Y) ≤ traceNorm (Y - Λ Y) by linarith) hconj'
  -- Negation preserves the trace norm, so either orientation of the recovered difference works.
  have hneg := traceNorm_hermitian_neg hDiffHerm
  rw [neg_sub] at hneg
  exact hgap.trans_eq hneg.symm

run_cmd do
  for result in #[``doeblin_operator_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
