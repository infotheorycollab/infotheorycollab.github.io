import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderLimit

/-! Faithful outputs and the physical axes of the fourth-order BKM comparison. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open Filter Topology InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped BigOperators Matrix ComplexOrder Kronecker

noncomputable section

private lemma strictlyPos_of_posDef {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.PosDef) : IsStrictlyPos M :=
  isStrictlyPos_of_posSemidef_quad_pos hM.posSemidef fun _ hv =>
    (Complex.lt_def.mp (hM.dotProduct_mulVec_pos hv)).1

private lemma isStrictlyPos_map_of_identity
    {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O] [DecidableEq O]
    (M : Matrix I I ℂ → Matrix O O ℂ)
    (hadd : ∀ X Y, M (X + Y) = M X + M Y)
    (hsmul : ∀ (c : ℂ) X, M (c • X) = c • M X)
    (hpos : ∀ {X}, X.PosSemidef → (M X).PosSemidef)
    (hI : IsStrictlyPos (M 1)) {X : Matrix I I ℂ} (hX : IsStrictlyPos X) :
    IsStrictlyPos (M X) := by
  have hnegI : (-(1 : Matrix I I ℂ)).IsHermitian := Matrix.isHermitian_one.neg
  have hev : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ),
      IsStrictlyPos (X + (c : ℂ) • (-(1 : Matrix I I ℂ))) :=
    (eventually_isStrictlyPos_add_smul hX hnegI).filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hlow, hc⟩ := (hev.and self_mem_nhdsWithin).exists
  have hdecomp : M (X + (c : ℂ) • (-(1 : Matrix I I ℂ))) + (c : ℂ) • M 1 = M X := by
    rw [← hsmul, ← hadd, smul_neg, ← sub_eq_add_neg, sub_add_cancel]
  rw [← hdecomp]
  exact isStrictlyPos_add_psd_left (hpos hlow.posSemidef) (isStrictlyPos_smul hI hc)

private lemma pauliI_eq_one : pauliI = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliI]

private lemma depolRApply_one (p : ℝ) :
    depolRApply p (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
  have hD : depolApply p (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [depolApply_eq_eta_add_trace, Matrix.trace_one, smul_smul, ← add_smul]
    have hcoeff : (depolEta p : ℂ) + (((1 - depolEta p) / 2 : ℝ) : ℂ) *
        (Fintype.card (Fin 2) : ℂ) = 1 := by
      push_cast
      norm_num
    rw [hcoeff, one_smul]
  calc
    depolRApply p (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      depolRApply p ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [Matrix.one_kronecker_one]
    _ = 1 := by rw [depolRApply_kronecker, hD, Matrix.one_kronecker_one]

/-- The complementary output on the identity consists of the diagonal
`(2a, 2b, 2b, 2b)` in each reference block. -/
theorem depolCompRApply_one_eq_diagonal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolCompRApply p (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      Matrix.diagonal (fun x : Fin 2 × Fin 4 =>
        ((2 * (if x.2 = 0 then depolA p else depolB p) : ℝ) : ℂ)) := by
  have hId : ((2 : ℂ) • pauliI) ⊗ₖ (((1 / 2 : ℝ) : ℂ) • pauliI) =
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by norm_num, one_smul,
      pauliI_eq_one, Matrix.one_kronecker_one]
  have h := depolCompRApply_kronecker_halfI hp0 hp1 ((2 : ℂ) • pauliI)
  rw [hId] at h
  rw [h, pauliI_eq_one]
  ext ⟨r, e⟩ ⟨s, f⟩
  by_cases hrs : r = s
  · subst s
    by_cases hef : e = f
    · subst f
      by_cases he : e = 0 <;>
        simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, he]
    · simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, hef]
  · simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, hrs]

/-- The assisted receiver sends faithful input operators to faithful outputs
throughout the channel parameter range. -/
theorem depolRApply_isStrictlyPos_of_input {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσ : IsStrictlyPos σ) :
    IsStrictlyPos (depolRApply p σ) := by
  refine isStrictlyPos_map_of_identity (depolRApply p) (depolRApply_add p)
    (depolRApply_smul p) ?_ ?_ hσ
  · intro X hX
    rw [depolRApply_eq_kraus_sum hp0 hp1]
    exact posSemidef_finset_sum Finset.univ fun i _ => hX.mul_mul_conjTranspose_same _
  · rw [depolRApply_one]
    exact strictlyPos_of_posDef Matrix.PosDef.one

/-- The assisted complement sends every faithful input operator to a faithful
output for `0 < p < 1`. -/
theorem depolCompRApply_isStrictlyPos_of_input {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσ : IsStrictlyPos σ) :
    IsStrictlyPos (depolCompRApply p σ) := by
  refine isStrictlyPos_map_of_identity (depolCompRApply p) (depolCompRApply_add p)
    (depolCompRApply_smul p) (depolCompRApply_posSemidef p) ?_ hσ
  rw [depolCompRApply_one_eq_diagonal hp0.le hp1.le]
  apply strictlyPos_of_posDef
  apply Matrix.posDef_diagonal_iff.mpr
  have ha : 0 < depolA p := by unfold depolA; linarith
  have hb : 0 < depolB p := by unfold depolB; linarith
  intro i
  exact Complex.zero_lt_real.mpr (mul_pos (by norm_num) (by split_ifs <;> assumption))

/-- The common reference input at the origin is the faithful maximally
mixed state of the two qubits. -/
theorem sigmaEps_origin_isStrictlyPos : IsStrictlyPos (sigmaEps 0 0) := by
  have hOne : IsStrictlyPos (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
    strictlyPos_of_posDef Matrix.PosDef.one
  simpa [sigmaEps, pauliI_eq_one] using isStrictlyPos_smul hOne (by norm_num : 0 < (1 / 4 : ℝ))

private lemma one_add_psd_of_hermitian_involution
    {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℂ} (hK : K.IsHermitian) (hsq : K * K = 1) :
    (1 + K).PosSemidef := by
  have hprod : (1 + K)ᴴ * (1 + K) = (2 : ℂ) • (1 + K) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hK.eq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hsq]
    module
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 + K)
  rw [hprod] at h
  have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  have hscaled := h.smul hhalf
  rwa [smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by norm_num, one_smul] at hscaled

private theorem sigmaEps_commuting_axis_isStrictlyPos {ex : ℝ} (hx : |ex| < 1) :
    IsStrictlyPos (sigmaEps 0 ex) := by
  let K := pauliX ⊗ₖ pauliX
  have hxBounds := abs_lt.mp hx
  have hXsq : pauliX * pauliX = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hX : pauliX.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]
  have hK : K.IsHermitian := by
    change (pauliX ⊗ₖ pauliX)ᴴ = pauliX ⊗ₖ pauliX
    rw [Matrix.conjTranspose_kronecker, hX.eq]
  have hKsq : K * K = 1 := by
    unfold K
    rw [← Matrix.mul_kronecker_mul, hXsq, Matrix.one_kronecker_one]
  have hPlus := one_add_psd_of_hermitian_involution hK hKsq
  have hMinus : (1 - K).PosSemidef := by
    simpa only [sub_eq_add_neg] using one_add_psd_of_hermitian_involution hK.neg
      (by simpa only [neg_mul_neg] using hKsq)
  have hStrict : IsStrictlyPos (1 + (ex : ℂ) • K) := by
    by_cases hx0 : 0 ≤ ex
    · have heq : 1 + (ex : ℂ) • K =
          (ex : ℂ) • (1 + K) + ((1 - ex : ℝ) : ℂ) • 1 := by
        push_cast
        module
      rw [heq]
      exact posSemidef_add_smul_one_strictlyPos (hPlus.smul (Complex.zero_le_real.mpr hx0))
        (sub_pos.mpr hxBounds.2)
    · have heq : 1 + (ex : ℂ) • K =
          ((-ex : ℝ) : ℂ) • (1 - K) + ((1 + ex : ℝ) : ℂ) • 1 := by
        push_cast
        module
      rw [heq]
      exact posSemidef_add_smul_one_strictlyPos
        (hMinus.smul (Complex.zero_le_real.mpr (by linarith))) (by linarith [hxBounds.1])
  simpa [sigmaEps, pauliI_eq_one, K] using isStrictlyPos_smul hStrict (by norm_num : 0 < (1 / 4 : ℝ))

/-- The product axis has exactly zero BKM gap on its faithful input domain. -/
theorem deltaJ_ex_zero_physical {p ez : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hz : |ez| < 1) (β : ℝ) : deltaJ p ez 0 β = 0 :=
  deltaJ_ex_zero hp0 hp1 (abs_lt.mp hz).1 (abs_lt.mp hz).2 β

/-- The commuting axis has exactly zero BKM gap on its faithful input domain. -/
theorem deltaJ_ez_zero_physical {p ex : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx : |ex| < 1) (β : ℝ) : deltaJ p 0 ex β = 0 := by
  have hσ := sigmaEps_commuting_axis_isStrictlyPos hx
  exact deltaJ_ez_zero hp0.le hp1.le
    (depolRApply_isStrictlyPos_of_input hp0.le hp1.le hσ)
    (depolCompRApply_isStrictlyPos_of_input hp0 hp1 hσ) β

run_cmd do
  for result in #[``depolCompRApply_one_eq_diagonal, ``depolRApply_isStrictlyPos_of_input,
      ``depolCompRApply_isStrictlyPos_of_input, ``sigmaEps_origin_isStrictlyPos,
      ``deltaJ_ex_zero_physical, ``deltaJ_ez_zero_physical] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
