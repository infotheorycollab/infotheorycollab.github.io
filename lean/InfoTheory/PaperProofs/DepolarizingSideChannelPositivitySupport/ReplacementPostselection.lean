import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.KrausFlag
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ReplacementChannel
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.CitedInputs

/-! Recovering the original input from the all-replacement environment branch. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators Kronecker ComplexOrder

private def selectReferenceFlag (I : Type*) [DecidableEq I] : Matrix I (Fin 2 × I) ℂ :=
  Matrix.of fun i z => if z = (0, i) then 1 else 0

private lemma selectReferenceFlag_coisometry (I : Type*) [Fintype I] [DecidableEq I] :
    selectReferenceFlag I * (selectReferenceFlag I)ᴴ = 1 := by
  ext i j
  simp [selectReferenceFlag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Prod.mk.injEq, Fintype.sum_prod_type, Fin.sum_univ_two, eq_comm]

private lemma selectReferenceFlag_action {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) :
    selectReferenceFlag I * M * (selectReferenceFlag I)ᴴ =
      M.submatrix (fun i => (0, i)) (fun i => (0, i)) := by
  ext i j
  simp [selectReferenceFlag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Prod.mk.injEq, Fintype.sum_prod_type, Fin.sum_univ_two, eq_comm]

private lemma isometry_complement_posSemidef {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {U : Matrix J I ℂ} (hU : Uᴴ * U = 1) :
    (1 - U * Uᴴ).PosSemidef := by
  let P := U * Uᴴ
  have hP : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hP₂ : P * P = P := by
    calc
      P * P = U * (Uᴴ * U) * Uᴴ := by simp only [P, Matrix.mul_assoc]
      _ = P := by simp [P, hU]
  have h := Matrix.posSemidef_self_mul_conjTranspose (1 - P)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP] at h
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    simp [Matrix.mul_sub, Matrix.sub_mul, hP₂]
  rwa [hQ] at h

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E]

private lemma replacement_marginal (X : Matrix A A ℂ) (b : ℝ) :
    partialTraceRight ((b : ℂ) • krausComplement (replacementKraus (A := A) (B := B)) X) =
      (b : ℂ) • X := by
  have hcard : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [replacementKraus_environment]
  ext i j
  simp only [partialTraceRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard] <;> ring

/-- If the receiver dominates a positive replacement branch in complete
positivity, its actual complementary channel admits a trace-nonincreasing
postselection returning exactly that branch's probability times the input. -/
theorem exists_replacement_environment_postselection (K : E → Matrix B A ℂ) {b : ℝ} (hb : 0 < b)
    (hFloor : HasKrausForm (krausLinear K - (b : ℂ) • krausLinear replacementKraus)) :
    ∃ S : B → Matrix A E ℂ,
      (∀ X : Matrix E E ℂ, X.PosSemidef → (krausLinear S X).trace.re ≤ X.trace.re) ∧
      ∀ X : Matrix A A ℂ, krausLinear S (krausComplement K X) = (b : ℂ) • X := by
  obtain ⟨D, hD⟩ := hFloor
  have hChoi := normalizedChoi_posDef_of_replacement_floor (krausLinear K) hb ⟨D, hD⟩
  let w : Fin 2 → ℝ := fun j => if j = 0 then b else 1
  let F : Fin 2 → A × B → Matrix B A ℂ := fun j => if j = 0 then replacementKraus else D
  have hw (j : Fin 2) : 0 ≤ w j := by unfold w; split_ifs <;> positivity
  have hReceiver : krausLinear (flaggedKraus w F) = krausLinear K := by
    rw [flaggedKraus_receiver w hw F, Fin.sum_univ_two]
    have hOne : (1 : Fin 2) ≠ 0 := by decide
    simp only [w, F, if_pos rfl, if_neg hOne, Complex.ofReal_one, one_smul]
    rw [← hD, add_comm, sub_add_cancel]
  obtain ⟨M, hKM, hM⟩ := exists_krausColumns_isUnit K hChoi
  obtain ⟨U, hU, hKU⟩ := krausComplement_isometric_embedding K M hKM hM
  obtain ⟨V, hV, hFV⟩ :=
    krausComplement_isometric_embedding (flaggedKraus w F) M (hReceiver.trans hKM) hM
  let P := selectReferenceFlag (A × B)
  let C := V * Uᴴ
  let W := P * C
  have hP : (1 - Pᴴ * P).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      isometry_complement_posSemidef (U := Pᴴ)
        (by simpa only [Matrix.conjTranspose_conjTranspose] using selectReferenceFlag_coisometry (A × B))
  have hC : Cᴴ * C = U * Uᴴ := by
    calc
      _ = U * (Vᴴ * V) * Uᴴ := by
        simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by simp [hV]
  have hW : (1 - Wᴴ * W).PosSemidef := by
    have hSl := hP.conjTranspose_mul_mul_same C
    have hWsq : Wᴴ * W = Cᴴ * (Pᴴ * P) * C := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hC, ← hWsq] at hSl
    have hUsl := isometry_complement_posSemidef hU
    convert hUsl.add hSl using 1 <;> abel
  let S : B → Matrix A E ℂ := fun j => Matrix.of fun a i => W (a, j) i
  have hS (X : Matrix E E ℂ) : krausLinear S X = partialTraceRight (W * X * Wᴴ) := by
    ext i j
    simp only [S, krausLinear, LinearMap.coe_mk, AddHom.coe_mk, partialTraceRight,
      Matrix.mul_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  refine ⟨S, ?_, ?_⟩
  · intro X hX
    have hsl := posSemidef_trace_mul_re_nonneg hW hX
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hsl
    rw [hS]
    have ht : (partialTraceRight (W * X * Wᴴ)).trace = (W * X * Wᴴ).trace := by
      simp only [partialTraceRight, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
    rw [ht, Matrix.trace_mul_cycle W]
    exact le_of_sub_nonneg hsl
  · intro X
    rw [hS]
    have hUback : Uᴴ * krausComplement K X * U = krausComplement M X := by
      rw [hKU X]
      calc
        _ = (Uᴴ * U) * krausComplement M X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by simp [hU]
    have hjoint : W * krausComplement K X * Wᴴ =
        P * krausComplement (flaggedKraus w F) X * Pᴴ := by
      rw [hFV X]
      calc
        _ = P * (V * (Uᴴ * krausComplement K X * U) * Vᴴ) * Pᴴ := by
          simp only [W, C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = _ := by rw [hUback]
    rw [hjoint, selectReferenceFlag_action, flaggedKraus_environment_block w hw F]
    simpa [w, F] using replacement_marginal X b

/-- A binary effect on the postselected state pulls back to a binary effect on
the actual environment, with exactly the same measurement probability. -/
theorem krausLinear_pullback_binaryEffect (S : B → Matrix A E ℂ)
    (hTrace : ∀ X : Matrix E E ℂ, X.PosSemidef → (krausLinear S X).trace.re ≤ X.trace.re)
    {Q : Matrix A A ℂ} (hQ : Q.PosSemidef) (hQ' : (1 - Q).PosSemidef) :
    ∃ P : Matrix E E ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      ∀ X, (P * X).trace = (Q * krausLinear S X).trace := by
  let P := ∑ j, (S j)ᴴ * Q * S j
  have hP : P.PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun j _ => hQ.conjTranspose_mul_mul_same (S j)
  have hEval (X : Matrix E E ℂ) : (P * X).trace = (Q * krausLinear S X).trace := by
    simp only [P, Matrix.sum_mul, Matrix.trace_sum, krausLinear, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      _ = ((S j)ᴴ * (Q * (S j * X))).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (S j * X) * (S j)ᴴ).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨P, hP, ?_, hEval⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH := (Matrix.isHermitian_one : (1 : Matrix E E ℂ).IsHermitian).sub hP.isHermitian
  refine ⟨hH, fun v => Complex.le_def.mpr ⟨?_, ?_⟩⟩
  · let X := Matrix.vecMulVec v (star v)
    have hX : X.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
    have hprob := posSemidef_trace_mul_re_nonneg hQ' (krausLinear_posSemidef S hX)
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hprob
    have htrace := hTrace X hX
    have hquad : star v ⬝ᵥ (1 - P).mulVec v = ((1 - P) * X).trace := by
      rw [show X = Matrix.vecMulVec v (star v) by rfl, Matrix.mul_vecMulVec,
        Matrix.trace_vecMulVec, dotProduct_comm]
    rw [Complex.zero_re, hquad, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      Complex.sub_re, hEval]
    linarith
  · simpa using (hH.im_star_dotProduct_mulVec_self v).symm

run_cmd do
  for result in #[``exists_replacement_environment_postselection, ``krausLinear_pullback_binaryEffect] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
