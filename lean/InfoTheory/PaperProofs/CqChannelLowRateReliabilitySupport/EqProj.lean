import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.Spectral

/-!
# Equal-eigenvalue spectral projections of product states

For a word `w`, `eqProj W w λ` is the orthogonal projection of `σ(w)` onto its `λ`-eigenspace,
written in the product eigenbasis: `P_{wλ} = U(w) diag(1[λ_w(a) = λ]) U(w)ᴴ`.  We prove
`σ(w) = ∑_{λ ∈ Ω_n} λ P_{wλ}` and coordinate formulas for the pair and triple traces.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

section Generic

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma trace_diag2 (A B : Matrix κ κ ℂ) (f g : κ → ℂ) :
    (Matrix.diagonal f * A * Matrix.diagonal g * B).trace =
      ∑ a, ∑ b, f a * A a b * g b * B b a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

lemma trace_diag3 (A B C : Matrix κ κ ℂ) (f g h : κ → ℂ) :
    (Matrix.diagonal f * A * Matrix.diagonal g * B * Matrix.diagonal h * C).trace =
      ∑ a, ∑ b, ∑ c, f a * A a b * g b * B b c * h c * C c a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

lemma trace_conj2 (U V : Matrix κ κ ℂ) (f g : κ → ℂ) :
    ((U * Matrix.diagonal f * Uᴴ) * (V * Matrix.diagonal g * Vᴴ)).trace =
      (Matrix.diagonal f * (Uᴴ * V) * Matrix.diagonal g * (Vᴴ * U)).trace := by
  calc _ = (U * (Matrix.diagonal f * Uᴴ * V * Matrix.diagonal g * Vᴴ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Matrix.diagonal f * Uᴴ * V * Matrix.diagonal g * Vᴴ) * U).trace :=
        Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

lemma trace_conj3 (U V Y : Matrix κ κ ℂ) (f g h : κ → ℂ) :
    ((U * Matrix.diagonal f * Uᴴ) * (V * Matrix.diagonal g * Vᴴ) *
      (Y * Matrix.diagonal h * Yᴴ)).trace =
      (Matrix.diagonal f * (Uᴴ * V) * Matrix.diagonal g * (Vᴴ * Y) * Matrix.diagonal h *
        (Yᴴ * U)).trace := by
  calc _ = (U * (Matrix.diagonal f * Uᴴ * V * Matrix.diagonal g * Vᴴ * Y *
        Matrix.diagonal h * Yᴴ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Matrix.diagonal f * Uᴴ * V * Matrix.diagonal g * Vᴴ * Y *
        Matrix.diagonal h * Yᴴ) * U).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

lemma conj_diag_herm (U : Matrix κ κ ℂ) (f : κ → ℝ) :
    (U * Matrix.diagonal (fun a => (f a : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun a => (f a : ℂ)) * Uᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2

lemma conj_diag_mul_gen (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1) (f g : κ → ℂ) :
    (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ) =
      U * Matrix.diagonal (f * g) * Uᴴ := by
  calc (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ)
      = U * Matrix.diagonal f * (Uᴴ * U) * Matrix.diagonal g * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]; rfl

end Generic

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} (W : CQChannel X d) {n : ℕ}

/-- Overlap matrix of the product eigenbases of two words. -/
noncomputable def pOv (w w' : Fin n → X) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  (pU W w)ᴴ * pU W w'

lemma pOv_eq (w w' : Fin n → X) : pOv W w w' = tensorMat (fun t => ov W (w t) (w' t)) := by
  rw [pOv, pU, pU, tensorMat_conjTranspose, tensorMat_mul]; rfl

lemma pOv_apply (w w' : Fin n → X) (a b : Fin n → Fin d) :
    pOv W w w' a b = ∏ t, ov W (w t) (w' t) (a t) (b t) := by
  rw [pOv_eq, tensorMat_apply]

lemma pOv_swap (w w' : Fin n → X) : pOv W w' w = (pOv W w w')ᴴ := by
  rw [pOv, pOv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma ov_swap (x y : X) : ov W y x = (ov W x y)ᴴ := by
  rw [ov, ov, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma ov_self (x : X) : ov W x x = 1 := eU_star_mul W x

/-- All eigenvalues of all product states of blocklength `n`. -/
noncomputable def evals (W : CQChannel X d) (n : ℕ) : Finset ℝ :=
  (Finset.univ : Finset ((Fin n → X) × (Fin n → Fin d))).image (fun p => pLam W p.1 p.2)

lemma pLam_mem_evals (w : Fin n → X) (a : Fin n → Fin d) : pLam W w a ∈ evals W n :=
  Finset.mem_image.mpr ⟨(w, a), Finset.mem_univ _, rfl⟩

lemma evals_nonneg {ω : ℝ} (h : ω ∈ evals W n) : 0 ≤ ω := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h
  exact pLam_nonneg W _ _

/-- Indicator vector of the `λ`-eigenspace. -/
noncomputable def eqInd (w : Fin n → X) (lam : ℝ) (a : Fin n → Fin d) : ℝ :=
  if pLam W w a = lam then 1 else 0

/-- Equal-eigenvalue spectral projection. -/
noncomputable def eqProj (w : Fin n → X) (lam : ℝ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  pU W w * Matrix.diagonal (fun a => (eqInd W w lam a : ℂ)) * (pU W w)ᴴ

lemma eqProj_herm (w : Fin n → X) (lam : ℝ) : (eqProj W w lam)ᴴ = eqProj W w lam :=
  conj_diag_herm _ _

lemma eqProj_idem (w : Fin n → X) (lam : ℝ) : eqProj W w lam * eqProj W w lam = eqProj W w lam := by
  unfold eqProj
  have h : (fun a => (eqInd W w lam a : ℂ)) * (fun a => (eqInd W w lam a : ℂ)) =
      fun a => (eqInd W w lam a : ℂ) := by
    funext a; simp only [Pi.mul_apply, eqInd]; split_ifs <;> simp
  rw [conj_diag_mul_gen _ (pU_star_mul W w), h]

lemma prodState_eq_sum (w : Fin n → X) :
    prodState W w = ∑ ω ∈ evals W n, ((ω : ℂ)) • eqProj W w ω := by
  have hD : ∑ ω ∈ evals W n, ((ω : ℂ)) • Matrix.diagonal (fun a => (eqInd W w ω a : ℂ)) =
      Matrix.diagonal (fun a => (pLam W w a : ℂ)) := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, eqInd,
        apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (pLam_mem_evals W w a)]
    · simp [Matrix.diagonal_apply_ne _ hab]
  rw [prodState_eq, ← hD, Finset.mul_sum, Finset.sum_mul]
  simp only [eqProj, Matrix.mul_smul, Matrix.smul_mul]

/-- Coordinate formula for pair traces. -/
lemma trace_eqProj_pair (w w' : Fin n → X) (lam mu : ℝ) :
    (eqProj W w lam * eqProj W w' mu).trace.re =
      ∑ a, ∑ b, eqInd W w lam a * eqInd W w' mu b * ‖pOv W w w' a b‖ ^ 2 := by
  unfold eqProj
  rw [trace_conj2, trace_diag2, ← pOv, ← pOv, pOv_swap W w w', Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_apply]
  generalize pOv W w w' a b = z
  have hz := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq] at hz
  have hst : star z = (starRingEnd ℂ) z := rfl
  rw [hst]
  have : (eqInd W w lam a : ℂ) * z * (eqInd W w' mu b : ℂ) * (starRingEnd ℂ) z =
      ((eqInd W w lam a * eqInd W w' mu b * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at hz ⊢
    linear_combination ((eqInd W w lam a : ℂ) * (eqInd W w' mu b : ℂ)) * hz
  rw [this, Complex.ofReal_re]

/-- Pair statistic `A_{ww'} = ∑_λ λ Tr(P_{wλ} P_{w'λ})`. -/
lemma pairSum_eq (w w' : Fin n → X) :
    ∑ ω ∈ evals W n, ω * (eqProj W w ω * eqProj W w' ω).trace.re =
      ∑ a, ∑ b, if pLam W w a = pLam W w' b then pLam W w a * ‖pOv W w w' a b‖ ^ 2 else 0 := by
  simp only [trace_eqProj_pair, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [eqInd]
  have : ∀ ω, ω * ((if pLam W w a = ω then (1 : ℝ) else 0) *
      (if pLam W w' b = ω then 1 else 0) * ‖pOv W w w' a b‖ ^ 2) =
      if pLam W w a = ω then
        (if pLam W w a = pLam W w' b then pLam W w a * ‖pOv W w w' a b‖ ^ 2 else 0) else 0 := by
    intro ω
    by_cases h1 : pLam W w a = ω
    · subst h1
      by_cases h2 : pLam W w a = pLam W w' b
      · rw [if_pos rfl, if_pos h2.symm, if_pos rfl, if_pos h2]; ring
      · rw [if_pos rfl, if_neg (Ne.symm h2), if_pos rfl, if_neg h2]; ring
    · rw [if_neg h1, if_neg h1]; ring
  simp only [this]
  rw [Finset.sum_ite_eq, if_pos (pLam_mem_evals W w a)]

/-- Coordinate formula for triple traces. -/
lemma trace_eqProj_triple (w w' w'' : Fin n → X) (l1 l2 l3 : ℝ) :
    (eqProj W w l1 * eqProj W w' l2 * eqProj W w'' l3).trace =
      ∑ a, ∑ b, ∑ c, (eqInd W w l1 a * eqInd W w' l2 b * eqInd W w'' l3 c : ℝ) *
        (pOv W w w' a b * pOv W w' w'' b c * pOv W w'' w c a) := by
  unfold eqProj
  rw [trace_conj3, trace_diag3, ← pOv, ← pOv, ← pOv]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  push_cast; ring

end InfoTheory.PaperProofs.CqChannelLowRateReliability
