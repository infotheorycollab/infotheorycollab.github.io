import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderEquiv
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.KrausSupport
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.MixtureInformation
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Peeling

/-! The two-branch environment comparison after dephasing the input-independent flag. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped BigOperators Matrix ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A binary effect on an enlarged isometric environment pulls back to a binary
effect with exactly the same probabilities on the original environment. -/
theorem pullback_environment_effect {K : Type*} [Fintype K] [DecidableEq K]
    {V : Matrix K I ℂ} (hV : Vᴴ * V = 1) {P : Matrix K K ℂ}
    (hP : P.PosSemidef) (hP' : (1 - P).PosSemidef) :
    (Vᴴ * P * V).PosSemidef ∧ (1 - Vᴴ * P * V).PosSemidef ∧
      ∀ X : Matrix I I ℂ, ((Vᴴ * P * V) * X).trace = (P * (V * X * Vᴴ)).trace := by
  refine ⟨hP.conjTranspose_mul_mul_same V, ?_, ?_⟩
  · have h := hP'.conjTranspose_mul_mul_same V
    simpa [Matrix.mul_sub, Matrix.sub_mul, hV] using h
  · intro X
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Vᴴ]
    simp only [Matrix.mul_assoc]

/-- Restrict an environment state to the indicated coherent mixture branch. -/
def flagBlock (M : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) (j : Fin 2) : Matrix I I ℂ :=
  M.submatrix (fun i => (j, i)) (fun i => (j, i))

private def flagProjection (j : Fin 2) : Matrix (Fin 2 × I) (Fin 2 × I) ℂ :=
  Matrix.diagonal fun p => if p.1 = j then 1 else 0

private lemma flagProjection_hermitian (j : Fin 2) :
    (flagProjection (I := I) j).IsHermitian := by
  ext p q
  by_cases hpq : p = q
  · subst q
    simp [flagProjection, Matrix.conjTranspose_apply]
  · simp [flagProjection, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hpq, Ne.symm hpq]

private lemma flagProjection_idempotent (j : Fin 2) :
    flagProjection (I := I) j * flagProjection j = flagProjection j := by
  unfold flagProjection
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  by_cases hp : p.1 = j <;> simp [hp]

private lemma flagProjection_sum :
    (∑ j : Fin 2, flagProjection (I := I) j) = 1 := by
  ext ⟨j, a⟩ ⟨k, b⟩
  have hcases : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hcases with rfl | rfl <;>
    simp [Fin.sum_univ_two, flagProjection, Matrix.diagonal_apply, Matrix.one_apply]

private lemma flag_pinching (M : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) :
    (∑ j : Fin 2, flagProjection j * M * flagProjection j) =
      blockDiag (flagBlock M) := by
  ext ⟨j, a⟩ ⟨k, b⟩
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, flagProjection, flagBlock, Matrix.diagonal_mul, Matrix.mul_diagonal,
      blockDiag, Matrix.submatrix_apply]

private theorem flagBlock_support {M S : Matrix (Fin 2 × I) (Fin 2 × I) ℂ}
    (hS : S.PosSemidef) (hMS : suppIncluded M S) (j : Fin 2) :
    suppIncluded (flagBlock M j) (flagBlock S j) := by
  intro u hu
  let w : Fin 2 × I → ℂ := fun q => if q.1 = j then u q.2 else 0
  have hq : star w ⬝ᵥ S.mulVec w = star u ⬝ᵥ (flagBlock S j).mulVec u := by
    fin_cases j <;>
      simp [w, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, flagBlock,
        Matrix.submatrix_apply]
  rw [hu, dotProduct_zero] at hq
  have hSw : S.mulVec w = 0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero hS (by rw [hq]; simp)
  have hMw := hMS w hSw
  ext i
  have hi := congrFun hMw (j, i)
  fin_cases j <;>
    simpa [w, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, flagBlock,
      Matrix.submatrix_apply] using hi

/-- The environment retains the reference branch's relative entropy multiplied by its
input-independent probability. The complementary branch only contributes a nonnegative term. -/
theorem environment_flag_relEnt_lower
    {M S : Matrix (Fin 2 × I) (Fin 2 × I) ℂ} (hM : M.PosSemidef) (hS : S.PosSemidef)
    (hMS : suppIncluded M S)
    {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρσ : suppIncluded ρ σ) {t : ℝ} (ht : 0 < t)
    (hMfirst : flagBlock M 0 = (t : ℂ) • ρ)
    (hSfirst : flagBlock S 0 = (t : ℂ) • σ)
    (hSecondTrace : (flagBlock M 1).trace = (flagBlock S 1).trace) :
    t * relEntNat ρ σ ≤ relEntNat M S := by
  have hMp (j : Fin 2) : (flagBlock M j).PosSemidef := hM.submatrix _
  have hSp (j : Fin 2) : (flagBlock S j).PosSemidef := hS.submatrix _
  have hsupp (j : Fin 2) : suppIncluded (flagBlock M j) (flagBlock S j) :=
    flagBlock_support hS hMS j
  have hdephase := qRelEnt_pinching_le (by decide : 0 < (2 : ℕ)) flagProjection
    flagProjection_hermitian flagProjection_idempotent flagProjection_sum hM hS hMS
  rw [flag_pinching, flag_pinching, qRelEnt_blockDiag hMp hSp hsupp,
    Fin.sum_univ_two, hMfirst, hSfirst, qRelEnt_smul_both hρ hσ hρσ ht] at hdephase
  have hnonneg := qRelEnt_nonneg (hMp 1) (hSp 1) (hsupp 1) hSecondTrace
  unfold relEntNat
  rw [mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.log_pos one_lt_two).le

variable {A B X : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]

private theorem krausComplement_posSemidef {D : Type*} [Fintype D] [DecidableEq D]
    (F : D → Matrix B A ℂ) {Y : Matrix A A ℂ}
    (hY : Y.PosSemidef) : (krausComplement F Y).PosSemidef := by
  rw [krausComplement_eq_krausLinear]
  exact krausLinear_posSemidef _ hY

private lemma flagBlock_weighted_sum (p : X → ℝ)
    (M : X → Matrix (Fin 2 × I) (Fin 2 × I) ℂ) (j : Fin 2) :
    flagBlock (∑ x, (p x : ℂ) • M x) j = ∑ x, (p x : ℂ) • flagBlock (M x) j := by
  ext i k
  simp only [flagBlock, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

/-- The coherent Kraus flag retains the reference branch's weighted Holevo
information on the actual output ensemble. -/
theorem holevoNat_flaggedKraus_lower (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (w : Fin 2 → ℝ) (hw : ∀ j, 0 ≤ w j) (h₀ : 0 < w 0)
    (K : Fin 2 → I → Matrix B A ℂ)
    (branchTrace : Fin 2 → ℂ)
    (hTrace : ∀ j Y, (krausLinear (K j) Y).trace = branchTrace j * Y.trace)
    (ρ : X → Matrix A A ℂ) (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    w 0 * holevoNat p (fun x => krausComplement (K 0) (ρ x)) ≤
      holevoNat p (fun x => krausComplement (flaggedKraus w K) (ρ x)) := by
  let M := fun x => krausComplement (flaggedKraus w K) (ρ x)
  let R := fun x => krausComplement (K 0) (ρ x)
  let Mavg := ∑ x, (p x : ℂ) • M x
  let Ravg := ∑ x, (p x : ℂ) • R x
  have hM : ∀ x, (M x).PosSemidef := fun x => krausComplement_posSemidef (flaggedKraus w K) (hρ x).1
  have hR : ∀ x, (R x).PosSemidef := fun x => krausComplement_posSemidef (K 0) (hρ x).1
  have hMavg : Mavg.PosSemidef :=
    posSemidef_sum Finset.univ _ fun x _ => (hM x).smul (Complex.zero_le_real.mpr (hp x))
  have hRavg : Ravg.PosSemidef :=
    posSemidef_sum Finset.univ _ fun x _ => (hR x).smul (Complex.zero_le_real.mpr (hp x))
  have hBlock (j : Fin 2) (x : X) : flagBlock (M x) j =
      (w j : ℂ) • krausComplement (K j) (ρ x) :=
    flaggedKraus_environment_block w hw K (ρ x) j
  have hFirst (x : X) : flagBlock (M x) 0 = (w 0 : ℂ) • R x := hBlock 0 x
  have hFirstAvg : flagBlock Mavg 0 = (w 0 : ℂ) • Ravg := by
    unfold Mavg Ravg
    rw [flagBlock_weighted_sum]
    simp only [hFirst, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]
  have hSecond (x : X) : (flagBlock (M x) 1).trace = (w 1 : ℂ) * branchTrace 1 := by
    rw [hBlock, Matrix.trace_smul, krausComplement_trace, hTrace, (hρ x).2, smul_eq_mul, mul_one]
  have hSecondAvg : (flagBlock Mavg 1).trace = (w 1 : ℂ) * branchTrace 1 := by
    unfold Mavg
    rw [flagBlock_weighted_sum, Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, hSecond]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hp1, Complex.ofReal_one, one_mul]
  change w 0 * holevoNat p R ≤ holevoNat p M
  unfold holevoNat
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases eq_or_lt_of_le (hp x) with hzero | hpos
  · simp [← hzero]
  · have h := environment_flag_relEnt_lower (hM x) hMavg
      (suppIncluded_positive_weight hp hM hpos) (hR x) hRavg
      (suppIncluded_positive_weight hp hR hpos) h₀ (hFirst x) hFirstAvg
      ((hSecond x).trans hSecondAvg.symm)
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left h hpos.le

/-- Dephasing an actual coherent Kraus flag retains the weighted reference
relative entropy of every supported input pair. -/
theorem relEntNat_flaggedKraus_lower (w : Fin 2 → ℝ) (hw : ∀ j, 0 ≤ w j) (h₀ : 0 < w 0)
    (K : Fin 2 → I → Matrix B A ℂ) (branchTrace : Fin 2 → ℂ)
    (hTrace : ∀ j Y, (krausLinear (K j) Y).trace = branchTrace j * Y.trace)
    {ρ σ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hSupport : suppIncluded ρ σ) :
    w 0 * relEntNat (krausComplement (K 0) ρ) (krausComplement (K 0) σ) ≤
      relEntNat (krausComplement (flaggedKraus w K) ρ) (krausComplement (flaggedKraus w K) σ) := by
  have hBlock (j : Fin 2) (Y : Matrix A A ℂ) :
      flagBlock (krausComplement (flaggedKraus w K) Y) j =
        (w j : ℂ) • krausComplement (K j) Y :=
    flaggedKraus_environment_block w hw K Y j
  have hSecond {Y : Matrix A A ℂ} (hY : Y.trace = 1) :
      (flagBlock (krausComplement (flaggedKraus w K) Y) 1).trace =
        (w 1 : ℂ) * branchTrace 1 := by
    rw [hBlock, Matrix.trace_smul, krausComplement_trace, hTrace, hY, smul_eq_mul, mul_one]
  exact environment_flag_relEnt_lower (krausComplement_posSemidef (flaggedKraus w K) hρ.1)
    (krausComplement_posSemidef (flaggedKraus w K) hσ.1)
    (suppIncluded_krausComplement (flaggedKraus w K) hσ.1 hSupport)
    (krausComplement_posSemidef (K 0) hρ.1) (krausComplement_posSemidef (K 0) hσ.1)
    (suppIncluded_krausComplement (K 0) hσ.1 hSupport) h₀ (hBlock 0 ρ) (hBlock 0 σ)
    ((hSecond hρ.2).trans (hSecond hσ.2).symm)

/-- Two finite Kraus descriptions of a full-Choi-rank channel give the same
complementary Holevo information. -/
theorem holevoNat_krausComplement_same_channel [Nonempty A]
    {J : Type*} [Fintype J] [DecidableEq J] (K : I → Matrix B A ℂ) (L : J → Matrix B A ℂ)
    (hSame : krausLinear K = krausLinear L) (hCho : (normalizedChoi (krausLinear K)).PosDef)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → Matrix A A ℂ) (hρ : ∀ x, (ρ x).PosSemidef) :
    holevoNat p (fun x => krausComplement K (ρ x)) =
      holevoNat p (fun x => krausComplement L (ρ x)) := by
  obtain ⟨M, hKM, hM⟩ := exists_krausColumns_isUnit K hCho
  obtain ⟨U, hU, hKU⟩ := krausComplement_isometric_embedding K M hKM hM
  obtain ⟨V, hV, hLV⟩ := krausComplement_isometric_embedding L M (hSame.symm.trans hKM) hM
  have hOut (x : X) : (krausComplement M (ρ x)).PosSemidef := by
    rw [krausComplement_eq_krausLinear]
    exact krausLinear_posSemidef _ (hρ x)
  simp_rw [hKU, hLV]
  exact (holevoNat_isometry_conj p _ hp hOut hU).trans
    (holevoNat_isometry_conj p _ hp hOut hV).symm

/-- Complementary relative entropy agrees across all Kraus descriptions of the
same full-Choi-rank receiver channel. -/
theorem relEntNat_krausComplement_same_channel [Nonempty A]
    {J : Type*} [Fintype J] [DecidableEq J] (K : I → Matrix B A ℂ) (L : J → Matrix B A ℂ)
    (hSame : krausLinear K = krausLinear L) (hCho : (normalizedChoi (krausLinear K)).PosDef)
    {ρ σ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hSupport : suppIncluded ρ σ) :
    relEntNat (krausComplement K ρ) (krausComplement K σ) =
      relEntNat (krausComplement L ρ) (krausComplement L σ) := by
  obtain ⟨M, hKM, hM⟩ := exists_krausColumns_isUnit K hCho
  obtain ⟨U, hU, hKU⟩ := krausComplement_isometric_embedding K M hKM hM
  obtain ⟨V, hV, hLV⟩ := krausComplement_isometric_embedding L M (hSame.symm.trans hKM) hM
  have hOut {Y : Matrix A A ℂ} (hY : Y.PosSemidef) : (krausComplement M Y).PosSemidef := by
    rw [krausComplement_eq_krausLinear]
    exact krausLinear_posSemidef _ hY
  have hs := suppIncluded_krausComplement M hσ hSupport
  simp_rw [hKU, hLV, relEntNat]
  rw [qRelEnt_isometry_conj hU (hOut hρ) (hOut hσ) hs,
    qRelEnt_isometry_conj hV (hOut hρ) (hOut hσ) hs]

run_cmd do
  for result in #[``pullback_environment_effect, ``environment_flag_relEnt_lower,
      ``holevoNat_flaggedKraus_lower, ``relEntNat_flaggedKraus_lower,
      ``holevoNat_krausComplement_same_channel, ``relEntNat_krausComplement_same_channel] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
