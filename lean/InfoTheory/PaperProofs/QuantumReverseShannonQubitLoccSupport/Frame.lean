import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Roof

/-!
# Framed Kraus representations of a qubit-input channel

A framed Kraus operator is `K = |b₀⟩⟨a₀| + |b₁⟩⟨a₁|` with `b₀, b₁` orthonormal.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

variable {D R : Type} [Fintype D] [Fintype R]

/-- The data `(b₀, b₁, a₀, a₁)` of a framed operator. -/
abbrev Dat (D : Type) := (D → ℂ) × (D → ℂ) × (Fin 2 → ℂ) × (Fin 2 → ℂ)

/-- `b₀, b₁` are orthonormal. -/
def Ortho (w : Dat D) : Prop :=
  star w.1 ⬝ᵥ w.1 = 1 ∧ star w.2.1 ⬝ᵥ w.2.1 = 1 ∧ star w.1 ⬝ᵥ w.2.1 = 0

/-- The operator `|b₀⟩⟨a₀| + |b₁⟩⟨a₁|`. -/
def op (w : Dat D) : Matrix D (Fin 2) ℂ :=
  Matrix.of fun d a => w.1 d * star (w.2.2.1 a) + w.2.1 d * star (w.2.2.2 a)

/-- The rank-one effect `|a⟩⟨a|`. -/
def out (a : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => a i * star (a j)

/-- The set `C(N)` of second-branch effects of framed Kraus representations of `N`. -/
def effSet (N : Chan (Fin 2) D) : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {Y | ∃ (ι : Type) (_ : Fintype ι) (w : ι → Dat D), (∀ i, Ortho (w i)) ∧
    SameFam N.K (fun i => op (w i)) ∧ Y = ∑ i, out (w i).2.2.2}

/-- `Tr(ρ Y)` for the input marginal of the vector `X` (in the transpose convention). -/
noncomputable def val (X : Matrix R (Fin 2) ℂ) (Y : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (∑ i, ∑ j, (Xᴴ * X) i j * Y i j).re

theorem val_sum {ι : Type} [Fintype ι] (X : Matrix R (Fin 2) ℂ)
    (Y : ι → Matrix (Fin 2) (Fin 2) ℂ) : val X (∑ i, Y i) = ∑ i, val X (Y i) := by
  simp only [val, Fin.sum_univ_two, Matrix.sum_apply, Finset.mul_sum, Complex.add_re,
    Complex.re_sum, Finset.sum_add_distrib]

theorem val_smul_one (X : Matrix R (Fin 2) ℂ) (s : ℝ) :
    val X ((s : ℂ) • 1) = s * hs X := by
  have h := trace_conjTranspose_mul X
  have h2 : (Xᴴ * X) 0 0 + (Xᴴ * X) 1 1 = (hs X : ℂ) := by
    rw [← h, Matrix.trace_fin_two]
  have : ∑ i, ∑ j, (Xᴴ * X) i j * ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j =
      (s : ℂ) * ((Xᴴ * X) 0 0 + (Xᴴ * X) 1 1) := by
    simp [Fin.sum_univ_two]; ring
  rw [val, this, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem val_out (X : Matrix R (Fin 2) ℂ) (a : Fin 2 → ℂ) :
    val X (out a) = hv (X *ᵥ star a) := by
  have h := hv_mulVec X (star a)
  have : ∑ i, ∑ j, (Xᴴ * X) i j * out a i j = (hv (X *ᵥ star a) : ℂ) := by
    rw [h, star_star]
    simp only [out, Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]
    ring
  rw [val, this, Complex.ofReal_re]

theorem op_gram {w : Dat D} (h : Ortho w) :
    (op w)ᴴ * op w = out w.2.2.1 + out w.2.2.2 := by
  classical
  obtain ⟨h0, h1, h01⟩ := h
  have h10 : star w.2.1 ⬝ᵥ w.1 = 0 := ortho_symm h01
  ext i j
  have e : ((op w)ᴴ * op w) i j =
      w.2.2.1 i * star (w.2.2.1 j) * (star w.1 ⬝ᵥ w.1) +
      w.2.2.2 i * star (w.2.2.2 j) * (star w.2.1 ⬝ᵥ w.2.1) +
      w.2.2.1 i * star (w.2.2.2 j) * (star w.1 ⬝ᵥ w.2.1) +
      w.2.2.2 i * star (w.2.2.1 j) * (star w.2.1 ⬝ᵥ w.1) := by
    simp only [Matrix.mul_apply, op, Matrix.conjTranspose_apply, Matrix.of_apply, star_add,
      star_mul', star_star, dotProduct, Pi.star_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, h0, h1, h01, h10]
  simp [out]

/-- For a framed operator the tail of the output vector is at most the second-branch weight. -/
theorem tail_op_le [DecidableEq D] [DecidableEq R] {w : Dat D} (h : Ortho w)
    (X : Matrix R (Fin 2) ℂ) : tail (X * (op w)ᵀ) ≤ val X (out w.2.2.2) := by
  have hhs : hs (X * (op w)ᵀ) = val X (out w.2.2.1) + val X (out w.2.2.2) := by
    have e1 : (hs (X * (op w)ᵀ) : ℂ) = ∑ i, ∑ j, (Xᴴ * X) i j * ((op w)ᴴ * op w) i j := by
      rw [← trace_conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        Matrix.trace_mul_comm]
      have : ((op w)ᵀᴴ : Matrix D (Fin 2) ℂ) = (op w).map star := rfl
      simp only [Matrix.trace, Matrix.diag_apply]
      have e2 : Xᴴ * (X * (op w)ᵀ) * (op w)ᵀᴴ = (Xᴴ * X) * ((op w)ᵀ * (op w)ᵀᴴ) := by
        simp only [Matrix.mul_assoc]
      simp only [e2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [op_gram h] at e1
    have e2 := congrArg Complex.re e1
    rw [Complex.ofReal_re] at e2
    rw [e2]
    have := val_sum X ![out w.2.2.1, out w.2.2.2]
    simpa [Fin.sum_univ_two, val] using this
  have hlam : val X (out w.2.2.1) ≤ lamMax (X * (op w)ᵀ) := by
    have h1 := hv_mulVec_le (X * (op w)ᵀ) (star w.1)
    have hb : hv (star w.1) = 1 := by
      have := star_dot_self (star w.1)
      rw [star_star, dotProduct_comm, h.1] at this
      exact_mod_cast this.symm
    have e : (X * (op w)ᵀ) *ᵥ star w.1 = X *ᵥ star w.2.2.1 := by
      rw [← Matrix.mulVec_mulVec]
      congr 1
      funext a
      have : ((op w)ᵀ *ᵥ star w.1) a =
          (star w.1 ⬝ᵥ w.1) * star (w.2.2.1 a) + (star w.1 ⬝ᵥ w.2.1) * star (w.2.2.2 a) := by
        simp only [Matrix.mulVec, dotProduct, op, Matrix.transpose_apply, Matrix.of_apply,
          Pi.star_apply, Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, h.1, h.2.2]; simp
    rw [e, hb, mul_one] at h1
    rwa [val_out]
  rw [tail, hhs]; linarith

/-! ### Constructing frames -/

/-- Every `K : ℂ² → ℂ^D` with `2 ≤ |D|` factors as an isometry times a `2 × 2` matrix. -/
theorem exists_polar [DecidableEq D] (hD : 2 ≤ Fintype.card D) (K : Matrix D (Fin 2) ℂ) :
    ∃ (U : Matrix D (Fin 2) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ), Uᴴ * U = 1 ∧ K = U * S := by
  obtain ⟨S, hS⟩ := psd_factor
    (Matrix.posSemidef_conjTranspose_mul_self K)
  obtain ⟨e⟩ : Nonempty (Fin 2 ↪ D) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hD)
  let E : Matrix D (Fin 2) ℂ := Matrix.of fun d i => if e i = d then 1 else 0
  have hE : Eᴴ * E = 1 := by
    ext i j
    simp [E, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff, eq_comm]
  obtain ⟨W, hW, hK⟩ := gram_freedom K (E * S) (by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul, hS])
  refine ⟨W * E, S, ?_, by rw [hK, Matrix.mul_assoc]⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hE]

/-- Frame with a prescribed second direction. -/
theorem exists_frame {U : Matrix D (Fin 2) ℂ} (S : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    {v : Fin 2 → ℂ} (hv1 : hv v = 1) :
    ∃ w : Dat D, Ortho w ∧ op w = U * S ∧ w.2.2.2 = Sᴴ *ᵥ v := by
  let u : Fin 2 → ℂ := ![-star (v 1), star (v 0)]
  have hvv : star (v 0) * v 0 + star (v 1) * v 1 = 1 := by
    have := star_dot_self v
    rw [hv1] at this
    simpa [dotProduct, Fin.sum_univ_two] using this
  have huu : star u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, star_star]
    linear_combination hvv
  have huv : star u ⬝ᵥ v = 0 := by
    simp only [u, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, star_star]
    ring
  have iso : ∀ x y : Fin 2 → ℂ, star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y := fun x y => by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  refine ⟨(U *ᵥ u, U *ᵥ v, Sᴴ *ᵥ u, Sᴴ *ᵥ v), ⟨?_, ?_, ?_⟩, ?_, rfl⟩
  · rw [iso, huu]
  · rw [iso, star_dot_self, hv1]; simp
  · rw [iso, huv]
  · have hcomp : ∀ i j : Fin 2, u i * star (u j) + v i * star (v j) = if i = j then 1 else 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [u, Fin.mk_zero, Fin.mk_one, Fin.zero_eta, Matrix.cons_val_zero,
          Matrix.cons_val_one, star_neg, star_star, if_true, if_false, Fin.isValue,
          zero_ne_one, one_ne_zero, reduceIte] <;>
        first
          | linear_combination hvv
          | ring
    ext d a
    simp only [op, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
    have h00 := hcomp 0 0
    have h01 := hcomp 0 1
    have h10 := hcomp 1 0
    have h11 := hcomp 1 1
    simp only [if_true, if_false, Fin.isValue, zero_ne_one, one_ne_zero, reduceIte] at h00 h01 h10 h11
    linear_combination U d 0 * S 0 a * h00 + U d 0 * S 1 a * h01 + U d 1 * S 0 a * h10 +
      U d 1 * S 1 a * h11

/-- A unit vector on which a two-column matrix is at most its tail. -/
theorem exists_tail_vector [DecidableEq R] (T : Matrix R (Fin 2) ℂ) :
    ∃ e : Fin 2 → ℂ, hv e = 1 ∧ hv (T *ᵥ e) ≤ tail T := by
  have hH : (Tᴴ * Tᴴᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Tᴴ
  obtain ⟨E, hEE, hEE', hYY, hrow, hcolE⟩ := exists_spectral Tᴴ hH
  let e : Fin 2 → Fin 2 → ℂ := fun j i => E i j
  let μ : Fin 2 → ℝ := fun j => hv (T *ᵥ e j)
  have hTE : (Eᴴ * Tᴴ)ᴴ = T * E := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  have hcol : ∀ j, (fun i => (T * E) i j) = T *ᵥ e j := fun j => by
    funext i; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, e]
  have hμ : ∀ j, hH.eigenvalues j = μ j := fun j => by
    rw [← hrow j]
    have : (Eᴴ * Tᴴ) j = star (T *ᵥ e j) := by
      rw [← hcol, ← hTE]; funext i; simp [Matrix.conjTranspose_apply]
    rw [this]; simp [hv, μ]
  have hdiag : (T * E)ᴴ * (T * E) = Matrix.diagonal fun j => (μ j : ℂ) := by
    rw [← hTE, Matrix.conjTranspose_conjTranspose, hYY]
    simp only [hμ]
  have hunit : ∀ j, hv (e j) = 1 := hcolE
  have hsT : hs T = μ 0 + μ 1 := by
    have h1 : hs (T * E) = hs T := by
      have h2 : (hs (T * E) : ℂ) = hs T := by
        rw [← trace_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc E, hEE', Matrix.one_mul, trace_mul_conjTranspose]
      exact_mod_cast h2
    rw [← h1, hs_eq_sum_col, Fin.sum_univ_two, hcol, hcol]
  have hlam : lamMax T ≤ max (μ 0) (μ 1) := by
    refine lamMax_le (le_max_of_le_left (hv_nonneg _)) fun x => ?_
    let y := Eᴴ *ᵥ x
    have hx : T *ᵥ x = (T * E) *ᵥ y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hEE', Matrix.mul_one]
    have hy : hv y = hv x := by
      have := hv_mulVec Eᴴ x
      rw [Matrix.conjTranspose_conjTranspose, hEE', Matrix.one_mulVec, star_dot_self] at this
      exact_mod_cast this
    have h1 : hv ((T * E) *ᵥ y) = μ 0 * ‖y 0‖ ^ 2 + μ 1 * ‖y 1‖ ^ 2 := by
      have := hv_mulVec (T * E) y
      rw [hdiag] at this
      have h2 : star y ⬝ᵥ (Matrix.diagonal (fun j => (μ j : ℂ)) *ᵥ y) =
          ((μ 0 * ‖y 0‖ ^ 2 + μ 1 * ‖y 1‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply,
          RCLike.star_def]
        push_cast
        rw [← Complex.conj_mul' (y 0), ← Complex.conj_mul' (y 1)]; ring
      rw [h2] at this
      exact_mod_cast this
    rw [hx, h1, ← hy, hv, Fin.sum_univ_two, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rcases le_total (μ 0) (μ 1) with h | h
  · refine ⟨e 0, hunit 0, ?_⟩
    rw [max_eq_right h] at hlam
    rw [tail, hsT]; change μ 0 ≤ _; linarith
  · refine ⟨e 1, hunit 1, ?_⟩
    rw [max_eq_left h] at hlam
    rw [tail, hsT]; change μ 1 ≤ _; linarith

theorem hv_star {A : Type} [Fintype A] (x : A → ℂ) : hv (star x) = hv x := by simp [hv]

theorem star_mulVec_star (S : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    star (Sᴴ *ᵥ v) = Sᵀ *ᵥ star v := by
  funext i; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Optimal frame for a given input vector. -/
theorem exists_frame_tail [DecidableEq D] [DecidableEq R] (hD : 2 ≤ Fintype.card D)
    (K : Matrix D (Fin 2) ℂ) (X : Matrix R (Fin 2) ℂ) :
    ∃ w : Dat D, Ortho w ∧ op w = K ∧ val X (out w.2.2.2) ≤ tail (X * Kᵀ) := by
  obtain ⟨U, S, hU, hK⟩ := exists_polar hD K
  obtain ⟨e, he, hle⟩ := exists_tail_vector (X * Sᵀ)
  obtain ⟨w, hw, hop, ha⟩ := exists_frame S hU (v := star e) (by rw [hv_star, he])
  refine ⟨w, hw, hop.trans hK.symm, ?_⟩
  rw [val_out, ha, star_mulVec_star, star_star, Matrix.mulVec_mulVec]
  refine hle.trans ?_
  have e1 : X * Kᵀ = X * Sᵀ * Uᵀ := by rw [hK, Matrix.transpose_mul, Matrix.mul_assoc]
  have hU' : ∑ _i : Unit, Uᴴ * U = 1 := by simpa using hU
  have h1 : hs (X * Kᵀ) = hs (X * Sᵀ) := by
    rw [e1]; simpa using sum_hs_mul_right (fun _ : Unit => U) hU' (X * Sᵀ)
  have h2 : lamMax (X * Kᵀ) ≤ lamMax (X * Sᵀ) := by
    rw [e1, ← lamMax_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← lamMax_transpose (X * Sᵀ)]
    refine lamMax_le (lamMax_nonneg _) fun x => ?_
    rw [← Matrix.mulVec_mulVec]
    have := sum_hv_mulVec (fun _ : Unit => U) hU' ((X * Sᵀ)ᵀ *ᵥ x)
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    rw [this]; exact hv_mulVec_le _ _
  rw [tail, tail, h1]; linarith

/-- If `X` is singular, some frame has zero second-branch weight. -/
theorem exists_frame_singular [DecidableEq D] (hD : 2 ≤ Fintype.card D)
    (K : Matrix D (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.det = 0) :
    ∃ w : Dat D, Ortho w ∧ op w = K ∧ val X (out w.2.2.2) = 0 := by
  obtain ⟨U, S, hU, hK⟩ := exists_polar hD K
  obtain ⟨z, hz, hz0⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (show (X * Sᵀ).det = 0 by rw [Matrix.det_mul, hX, zero_mul])
  have hp : 0 < hv z := lt_of_le_of_ne (hv_nonneg _) fun h => hz (hv_eq_zero h.symm)
  let c : ℂ := ((1 / Real.sqrt (hv z) : ℝ) : ℂ)
  have hc : hv (c • z) = 1 := by
    rw [hv_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hp.le]
    field_simp
  obtain ⟨w, hw, hop, ha⟩ := exists_frame S hU (v := star (c • z)) (by rw [hv_star, hc])
  refine ⟨w, hw, hop.trans hK.symm, ?_⟩
  rw [val_out, ha, star_mulVec_star, star_star, Matrix.mulVec_mulVec, Matrix.mulVec_smul, hz0]
  simp [hv]

/-- If a quadratic form is negative somewhere, some frame has nonpositive second-branch value. -/
theorem exists_frame_neg [DecidableEq D] (hD : 2 ≤ Fintype.card D)
    (K : Matrix D (Fin 2) ℂ) (q : (Fin 2 → ℂ) → ℝ)
    (hq : ∀ (c : ℂ) a, q (c • a) = ‖c‖ ^ 2 * q a) {z : Fin 2 → ℂ} (hz : q z < 0) :
    ∃ w : Dat D, Ortho w ∧ op w = K ∧ q w.2.2.2 ≤ 0 := by
  obtain ⟨U, S, hU, hK⟩ := exists_polar hD K
  obtain ⟨v, hv0, hqv⟩ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ q (Sᴴ *ᵥ v) ≤ 0 := by
    by_cases hdet : Sᴴ.det = 0
    · obtain ⟨v, hv0, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      refine ⟨v, hv0, ?_⟩
      have := hq 0 0
      rw [h0]; simp at this; exact this.le
    · refine ⟨Sᴴ⁻¹ *ᵥ z, ?_, ?_⟩
      · intro h0
        have h1 : Sᴴ *ᵥ (Sᴴ⁻¹ *ᵥ z) = z := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
            Matrix.one_mulVec]
        rw [h0, Matrix.mulVec_zero] at h1
        have := hq 0 0
        rw [← h1] at hz; simp at this; linarith
      · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
          Matrix.one_mulVec]
        exact hz.le
  have hp : 0 < hv v := lt_of_le_of_ne (hv_nonneg _) fun h => hv0 (hv_eq_zero h.symm)
  let c : ℂ := ((1 / Real.sqrt (hv v) : ℝ) : ℂ)
  have hc : hv (c • v) = 1 := by
    rw [hv_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hp.le]
    field_simp
  obtain ⟨w, hw, hop, ha⟩ := exists_frame S hU (v := c • v) hc
  refine ⟨w, hw, hop.trans hK.symm, ?_⟩
  rw [ha, Matrix.mulVec_smul, hq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hqv

/-! ### Elementary properties of `C(N)` -/

theorem effSet_complete {N : Chan (Fin 2) D} {ι : Type} [Fintype ι] {w : ι → Dat D}
    (hw : ∀ i, Ortho (w i)) (h : SameFam N.K fun i => op (w i)) :
    ∑ i, out (w i).2.2.1 + ∑ i, out (w i).2.2.2 = 1 := by
  rw [← h.complete N.tp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (op_gram (hw i)).symm

theorem out_smul (c : ℂ) (a : Fin 2 → ℂ) : out (c • a) = ((‖c‖ ^ 2 : ℝ) : ℂ) • out a := by
  ext i j
  simp only [out, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply]
  rw [show c * a i * (star c * star (a j)) = (c * star c) * (a i * star (a j)) by ring]
  congr 1
  rw [RCLike.star_def, Complex.mul_conj']; push_cast; rfl

/-- Scaling of the input rows. -/
def Dat.scale (c : ℝ) (w : Dat D) : Dat D := (w.1, w.2.1, (c : ℂ) • w.2.2.1, (c : ℂ) • w.2.2.2)

theorem op_scale (c : ℝ) (w : Dat D) : op (w.scale c) = (c : ℂ) • op w := by
  ext d a; simp [op, Dat.scale]; ring

theorem Ortho.scale {w : Dat D} (h : Ortho w) (c : ℝ) : Ortho (w.scale c) := h

theorem proj_op_scale (c : ℝ) (w : Dat D) :
    proj (op (w.scale c))ᵀ = ((c ^ 2 : ℝ) : ℂ) • proj (op w)ᵀ := by
  rw [op_scale, Matrix.transpose_smul, proj_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem out_scale (c : ℝ) (w : Dat D) :
    out (w.scale c).2.2.2 = ((c ^ 2 : ℝ) : ℂ) • out w.2.2.2 := by
  simp only [Dat.scale]
  rw [out_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `C(N)` is convex. -/
theorem effSet_convex (N : Chan (Fin 2) D) : Convex ℝ (effSet N) := by
  rintro _ ⟨ι, _, w, hw, hs', rfl⟩ _ ⟨κ, _, u, hu, ht, rfl⟩ a b ha hb hab
  refine ⟨ι ⊕ κ, inferInstance,
    Sum.elim (fun i => (w i).scale (Real.sqrt a)) (fun j => (u j).scale (Real.sqrt b)), ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hw i
    · exact hu j
  · unfold SameFam at *
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, proj_op_scale, Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← hs', ← ht, ← add_smul, ← Complex.ofReal_add, hab]
    simp
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, out_scale, Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [← Finset.smul_sum, ← Finset.smul_sum]
    ext i j; simp

/-- Half the identity belongs to `C(N)`. -/
theorem half_mem_effSet [DecidableEq D] (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ effSet N := by
  choose w hw hop _ using fun i => exists_frame_tail hD (N.K i) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let sw : Dat D → Dat D := fun w => (w.2.1, w.1, w.2.2.2, w.2.2.1)
  have hsw : ∀ w, op (sw w) = op w := fun w => by ext d a; simp [op, sw, add_comm]
  have hsw' : ∀ w, Ortho w → Ortho (sw w) := fun w h => ⟨h.2.1, h.1, ortho_symm h.2.2⟩
  have h1 : (∑ i, out (w i).2.2.2) ∈ effSet N :=
    ⟨_, inferInstance, w, hw, by unfold SameFam; simp [hop], rfl⟩
  have h2 : (∑ i, out (w i).2.2.1) ∈ effSet N :=
    ⟨_, inferInstance, fun i => sw (w i), fun i => hsw' _ (hw i),
      by unfold SameFam; simp [hsw, hop], rfl⟩
  have h3 := effSet_complete (N := N) hw (by unfold SameFam; simp [hop])
  have h4 := effSet_convex N h2 h1 (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [← smul_add, h3] at h4
  convert h4 using 1

end InfoTheory.PaperProofs.QubitLocc
