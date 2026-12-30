import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.Basic

/-!
# Spectral data of single-letter and product output states

* `tensorMat F`: the tensor product `F 0 ⊗ ⋯ ⊗ F (n-1)` as a matrix on `Fin n → κ`; it is
  multiplicative, commutes with `ᴴ`, and sends diagonal matrices to diagonal matrices.
* For each letter, the Mathlib eigen-decomposition `ρ x = U_x diag(λ_x) U_xᴴ`.
* `mpow A s = cfc (λ ↦ if λ = 0 then 0 else λ^s) A` (so `A^0` is the support projection) and the
  coordinate formulas for `√ρ_x`, `ρ_x^s` and the affinity `z_{xy}`.
* `√σ(x^n) = ⊗_t √ρ_{x_t}`, hence `Tr(√σ(u) √σ(v)) = ∏_t z_{u_t v_t}`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-! ## Tensor products of matrix families -/

section Tensor

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}

/-- Tensor product `⊗_t F t` of a family of square matrices, indexed by `Fin n → κ`. -/
def tensorMat (F : Fin n → Matrix κ κ ℂ) : Matrix (Fin n → κ) (Fin n → κ) ℂ :=
  Matrix.of fun a b => ∏ t, F t (a t) (b t)

lemma tensorMat_apply (F : Fin n → Matrix κ κ ℂ) (a b : Fin n → κ) :
    tensorMat F a b = ∏ t, F t (a t) (b t) := rfl

lemma tensorMat_mul (F G : Fin n → Matrix κ κ ℂ) :
    tensorMat F * tensorMat G = tensorMat (fun t => F t * G t) := by
  ext a b
  simp only [Matrix.mul_apply, tensorMat_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorMat_conjTranspose (F : Fin n → Matrix κ κ ℂ) :
    (tensorMat F)ᴴ = tensorMat (fun t => (F t)ᴴ) := by
  ext a b
  simp [Matrix.conjTranspose_apply, tensorMat_apply]

lemma tensorMat_diagonal (v : Fin n → κ → ℂ) :
    tensorMat (fun t => Matrix.diagonal (v t)) = Matrix.diagonal (fun a => ∏ t, v t (a t)) := by
  ext a b
  simp only [tensorMat_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab]
    obtain ⟨t, ht⟩ : ∃ t, a t ≠ b t := by
      by_contra h; push Not at h; exact hab (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg ht])

lemma tensorMat_one : tensorMat (fun _ : Fin n => (1 : Matrix κ κ ℂ)) = 1 := by
  have := tensorMat_diagonal (κ := κ) (n := n) (fun _ _ => (1 : ℂ))
  simp only [Matrix.diagonal_one, Finset.prod_const_one] at this
  exact this

lemma trace_tensorMat (F : Fin n → Matrix κ κ ℂ) :
    (tensorMat F).trace = ∏ t, (F t).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorMat_apply]
  rw [Fintype.prod_sum]

end Tensor

/-! ## Single-letter spectral data -/

section Generic

variable {k : Type*} [Fintype k] [DecidableEq k]

lemma herm_star_mul (A : Matrix k k ℂ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix k k ℂ)ᴴ * hA.eigenvectorUnitary = 1 := by
  have h := hA.eigenvectorUnitary.2
  rw [Matrix.mem_unitaryGroup_iff'] at h
  exact h

lemma herm_mul_star (A : Matrix k k ℂ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix k k ℂ) * (hA.eigenvectorUnitary : Matrix k k ℂ)ᴴ = 1 := by
  have h := hA.eigenvectorUnitary.2
  rw [Matrix.mem_unitaryGroup_iff] at h
  exact h

lemma herm_spectral (A : Matrix k k ℂ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix k k ℂ) *
      Matrix.diagonal (fun a => (hA.eigenvalues a : ℂ)) * (hA.eigenvectorUnitary : Matrix k k ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

lemma herm_cfc (A : Matrix k k ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix k k ℂ) *
      Matrix.diagonal (fun a => (f (hA.eigenvalues a) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix k k ℂ)ᴴ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

end Generic

section Letter

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} (W : CQChannel X d)

/-- The eigenvector unitary `U_x` of `ρ_x`. -/
noncomputable def eU (x : X) : Matrix (Fin d) (Fin d) ℂ :=
  ((W.psd x).1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)

/-- The eigenvalues `λ_x` of `ρ_x`. -/
noncomputable def eLam (x : X) : Fin d → ℝ := (W.psd x).1.eigenvalues

lemma eU_star_mul (x : X) : (eU W x)ᴴ * eU W x = 1 := by
  unfold eU; exact herm_star_mul _ _

lemma eU_mul_star (x : X) : eU W x * (eU W x)ᴴ = 1 := by
  unfold eU; exact herm_mul_star _ _

lemma eLam_nonneg (x : X) (a : Fin d) : 0 ≤ eLam W x a := by
  unfold eLam; exact (W.psd x).eigenvalues_nonneg a

lemma rho_eq (x : X) :
    W.ρ x = eU W x * Matrix.diagonal (fun a => (eLam W x a : ℂ)) * (eU W x)ᴴ := by
  unfold eU eLam; exact herm_spectral _ _

lemma cfc_rho (x : X) (f : ℝ → ℝ) :
    cfc f (W.ρ x) = eU W x * Matrix.diagonal (fun a => (f (eLam W x a) : ℂ)) * (eU W x)ᴴ := by
  unfold eU eLam; exact herm_cfc _ _ f

attribute [irreducible] eU eLam

lemma sum_eLam (x : X) : ∑ a, eLam W x a = 1 := by
  have h := W.trace_one x
  rw [rho_eq W x, Matrix.trace_mul_cycle, eU_star_mul, Matrix.one_mul, Matrix.trace_diagonal]
    at h
  exact_mod_cast h

/-- Conjugating a diagonal matrix by `U_x`. -/
lemma conj_diag_mul (x : X) (f g : Fin d → ℂ) :
    (eU W x * Matrix.diagonal f * (eU W x)ᴴ) * (eU W x * Matrix.diagonal g * (eU W x)ᴴ) =
      eU W x * Matrix.diagonal (f * g) * (eU W x)ᴴ := by
  have hu := eU_star_mul W x
  calc (eU W x * Matrix.diagonal f * (eU W x)ᴴ) * (eU W x * Matrix.diagonal g * (eU W x)ᴴ)
      = eU W x * Matrix.diagonal f * ((eU W x)ᴴ * eU W x) * Matrix.diagonal g * (eU W x)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu, Matrix.mul_one, Matrix.mul_assoc (eU W x), Matrix.diagonal_mul_diagonal]
                rfl

lemma posSemidef_conj_diag (x : X) (f : Fin d → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (eU W x * Matrix.diagonal (fun a => (f a : ℂ)) * (eU W x)ᴴ).PosSemidef := by
  have hD : (Matrix.diagonal (fun a => (f a : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun a => by simpa using hf a)
  exact hD.mul_mul_conjTranspose_same _

/-- `√ρ_x = U_x diag(√λ_x) U_xᴴ`. -/
lemma sqrt_rho (x : X) :
    CFC.sqrt (W.ρ x) =
      eU W x * Matrix.diagonal (fun a => (Real.sqrt (eLam W x a) : ℂ)) * (eU W x)ᴴ := by
  rw [CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (W.psd x))
    (Matrix.nonneg_iff_posSemidef.mpr
      (posSemidef_conj_diag W x _ fun a => Real.sqrt_nonneg _))]
  have hsq : (fun a => (Real.sqrt (eLam W x a) : ℂ)) * (fun a => (Real.sqrt (eLam W x a) : ℂ)) =
      fun a => (eLam W x a : ℂ) := by
    funext a
    rw [Pi.mul_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (eLam_nonneg W x a)]
  rw [conj_diag_mul, hsq]
  exact (rho_eq W x).symm

/-- Overlap matrix `O_{xy} = U_xᴴ U_y` of the two eigenbases. -/
noncomputable def ov (x y : X) : Matrix (Fin d) (Fin d) ℂ := (eU W x)ᴴ * eU W y

/-- Trace of a product of two "diagonal-in-own-eigenbasis" operators. -/
lemma trace_conj_diag_mul (x y : X) (f g : Fin d → ℝ) :
    ((eU W x * Matrix.diagonal (fun a => (f a : ℂ)) * (eU W x)ᴴ) *
      (eU W y * Matrix.diagonal (fun a => (g a : ℂ)) * (eU W y)ᴴ)).trace.re =
      ∑ r, ∑ s, f r * g s * ‖ov W x y r s‖ ^ 2 := by
  have hcyc : ((eU W x * Matrix.diagonal (fun a => (f a : ℂ)) * (eU W x)ᴴ) *
      (eU W y * Matrix.diagonal (fun a => (g a : ℂ)) * (eU W y)ᴴ)).trace =
      (Matrix.diagonal (fun a => (f a : ℂ)) * ov W x y * Matrix.diagonal (fun a => (g a : ℂ)) *
        (ov W x y)ᴴ).trace := by
    rw [ov, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = (eU W x * (Matrix.diagonal (fun a => (f a : ℂ)) * (eU W x)ᴴ * eU W y *
          Matrix.diagonal (fun a => (g a : ℂ)) * (eU W y)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun a => (f a : ℂ)) * (eU W x)ᴴ * eU W y *
          Matrix.diagonal (fun a => (g a : ℂ)) * (eU W y)ᴴ) * eU W x).trace :=
            Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have : (f r : ℂ) * ov W x y r s * (g s : ℂ) * star (ov W x y r s) =
      ((f r * g s * ‖ov W x y r s‖ ^ 2 : ℝ) : ℂ) := by
    generalize ov W x y r s = z
    have hz := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq] at hz
    push_cast at hz
    have hst : star z = (starRingEnd ℂ) z := rfl
    rw [hst]; push_cast
    linear_combination ((f r : ℂ) * (g s : ℂ)) * hz
  rw [this, Complex.ofReal_re]

/-- `z_{xy} = ∑_{r,s} √λ_{x r} √λ_{y s} |⟨e_{x r}|e_{y s}⟩|²`. -/
lemma affinity_eq (x y : X) :
    affinity W x y =
      ∑ r, ∑ s, Real.sqrt (eLam W x r) * Real.sqrt (eLam W y s) * ‖ov W x y r s‖ ^ 2 := by
  unfold affinity
  rw [sqrt_rho, sqrt_rho, trace_conj_diag_mul]

/-- Matrix power with the support-projection convention at exponent `0`. -/
noncomputable def pw (t s : ℝ) : ℝ := if t = 0 then 0 else t ^ s

/-- `A^s` via the continuous functional calculus, with `A^0 = Π_A` (support projection). -/
noncomputable def mpow {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (s : ℝ) :
    Matrix κ κ ℂ :=
  cfc (fun t => pw t s) A

lemma mpow_rho (x : X) (s : ℝ) :
    mpow (W.ρ x) s =
      eU W x * Matrix.diagonal (fun a => (pw (eLam W x a) s : ℂ)) * (eU W x)ᴴ := by
  unfold mpow
  exact cfc_rho W x _

/-- Petz–Chernoff moment `f_x^y(s) = Tr(ρ_x^{1-s} ρ_y^s)` in coordinates. -/
lemma trace_mpow_mpow (x y : X) (a b : ℝ) :
    (mpow (W.ρ x) a * mpow (W.ρ y) b).trace.re =
      ∑ r, ∑ s, pw (eLam W x r) a * pw (eLam W y s) b * ‖ov W x y r s‖ ^ 2 := by
  rw [mpow_rho, mpow_rho, trace_conj_diag_mul]

end Letter

/-! ## Product states -/

section Product

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} (W : CQChannel X d) {n : ℕ}

lemma prodState_eq_tensor (w : Fin n → X) : prodState W w = tensorMat (fun t => W.ρ (w t)) := rfl

/-- Product eigenvector unitary `U(w) = ⊗_t U_{w_t}`. -/
noncomputable def pU (w : Fin n → X) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  tensorMat (fun t => eU W (w t))

/-- Product eigenvalues `λ_w(a) = ∏_t λ_{w_t}(a_t)`. -/
noncomputable def pLam (w : Fin n → X) (a : Fin n → Fin d) : ℝ := ∏ t, eLam W (w t) (a t)

lemma pLam_nonneg (w : Fin n → X) (a : Fin n → Fin d) : 0 ≤ pLam W w a :=
  Finset.prod_nonneg fun t _ => eLam_nonneg W _ _

lemma pU_star_mul (w : Fin n → X) : (pU W w)ᴴ * pU W w = 1 := by
  rw [pU, tensorMat_conjTranspose, tensorMat_mul]
  simp only [eU_star_mul]; exact tensorMat_one

lemma pU_mul_star (w : Fin n → X) : pU W w * (pU W w)ᴴ = 1 := by
  rw [pU, tensorMat_conjTranspose, tensorMat_mul]
  simp only [eU_mul_star]; exact tensorMat_one

lemma tensor_conj_diag (w : Fin n → X) (f : X → Fin d → ℂ) :
    tensorMat (fun t => eU W (w t) * Matrix.diagonal (f (w t)) * (eU W (w t))ᴴ) =
      pU W w * Matrix.diagonal (fun a => ∏ t, f (w t) (a t)) * (pU W w)ᴴ := by
  rw [pU, tensorMat_conjTranspose, ← tensorMat_diagonal, tensorMat_mul, tensorMat_mul]

lemma prodState_eq (w : Fin n → X) :
    prodState W w = pU W w * Matrix.diagonal (fun a => (pLam W w a : ℂ)) * (pU W w)ᴴ := by
  rw [prodState_eq_tensor]
  have h1 : (fun t => W.ρ (w t)) = fun t => eU W (w t) *
      Matrix.diagonal (fun a => (eLam W (w t) a : ℂ)) * (eU W (w t))ᴴ :=
    funext fun t => rho_eq W (w t)
  have h2 : (fun a : Fin n → Fin d => ∏ t, (eLam W (w t) (a t) : ℂ)) =
      fun a => (pLam W w a : ℂ) := funext fun a => by simp [pLam]
  rw [h1, tensor_conj_diag W w (fun x a => (eLam W x a : ℂ)), h2]

lemma prodState_psd (w : Fin n → X) : (prodState W w).PosSemidef := by
  rw [prodState_eq]
  exact (Matrix.PosSemidef.diagonal (fun a => by simpa using pLam_nonneg W w a)).mul_mul_conjTranspose_same _

lemma prodState_trace (w : Fin n → X) : (prodState W w).trace = 1 := by
  rw [prodState_eq_tensor, trace_tensorMat]
  simp [W.trace_one]

/-- `√σ(w) = ⊗_t √ρ_{w_t}`. -/
lemma sqrt_prodState (w : Fin n → X) :
    CFC.sqrt (prodState W w) = tensorMat (fun t => CFC.sqrt (W.ρ (w t))) := by
  have hpsd : (tensorMat (fun t => CFC.sqrt (W.ρ (w t)))).PosSemidef := by
    have : tensorMat (fun t => CFC.sqrt (W.ρ (w t))) =
        pU W w * Matrix.diagonal (fun a => ∏ t, (Real.sqrt (eLam W (w t) (a t)) : ℂ)) *
          (pU W w)ᴴ := by
      have h1 : (fun t => CFC.sqrt (W.ρ (w t))) = fun t => eU W (w t) *
          Matrix.diagonal (fun a => (Real.sqrt (eLam W (w t) a) : ℂ)) * (eU W (w t))ᴴ :=
        funext fun t => sqrt_rho W (w t)
      rw [h1, tensor_conj_diag W w (fun x a => (Real.sqrt (eLam W x a) : ℂ))]
    rw [this]
    refine (Matrix.PosSemidef.diagonal (fun a => ?_)).mul_mul_conjTranspose_same _
    have : (0 : ℝ) ≤ ∏ t, Real.sqrt (eLam W (w t) (a t)) :=
      Finset.prod_nonneg fun t _ => Real.sqrt_nonneg _
    simpa [← Complex.ofReal_prod] using this
  rw [CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (prodState_psd W w))
    (Matrix.nonneg_iff_posSemidef.mpr hpsd), tensorMat_mul, prodState_eq_tensor]
  congr 1; funext t
  exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (W.psd _))

/-- `Tr(√σ(u) √σ(v)) = ∏_t z_{u_t v_t} = e^{-d(u,v)}`. -/
lemma trace_sqrt_prodState (u v : Fin n → X) :
    (CFC.sqrt (prodState W u) * CFC.sqrt (prodState W v)).trace.re = affProd W u v := by
  rw [sqrt_prodState, sqrt_prodState, tensorMat_mul, trace_tensorMat]
  have : ∀ t, (CFC.sqrt (W.ρ (u t)) * CFC.sqrt (W.ρ (v t))).trace =
      (affinity W (u t) (v t) : ℂ) := by
    intro t
    have hre : (CFC.sqrt (W.ρ (u t)) * CFC.sqrt (W.ρ (v t))).trace.im = 0 := by
      have := trace_mul_nonneg (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (W.ρ (u t))))
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (W.ρ (v t))))
      exact ((Complex.nonneg_iff.mp this).2).symm
    apply Complex.ext
    · simp [affinity]
    · simp [hre]
  simp only [this, affProd]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

end Product

end InfoTheory.PaperProofs.CqChannelLowRateReliability
