module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.TypeBound

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {J X : Type} {n : ℕ} [Fintype J] [DecidableEq J] [Fintype X]

def diagR (s : J → ℝ) := diagonal fun i => (s i : ℂ)

structure Spectral (A : Op J) where
  U : Op J
  s : J → ℝ
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  nonneg : ∀ i, 0 ≤ s i
  eq : A = U * diagR s * Uᴴ

variable {A : Op J}

def spectral (hA : A.PosSemidef) : Spectral A where
  U := hA.isHermitian.eigenvectorUnitary
  s := hA.isHermitian.eigenvalues
  left := hA.isHermitian.eigenvectorUnitary.property.1
  right := hA.isHermitian.eigenvectorUnitary.property.2
  nonneg := hA.eigenvalues_nonneg
  eq := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, diagR, Function.comp_def] using hA.isHermitian.spectral_theorem

def weights (a : J → ℂ) (j : J) := ‖a j‖^2

omit [DecidableEq J] in
theorem weights_sum (a : J → ℂ) : star a ⬝ᵥ a = ((∑ j, weights a j : ℝ) : ℂ) := by
  simp only [dotProduct, weights, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

omit [DecidableEq J] in
theorem quad_pullback (U A : Op J) (a : J → ℂ) :
    quad (U * A * Uᴴ) a = quad A (Uᴴ *ᵥ a) := by
  rw [quad, quad, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec]

theorem Spectral.weights_law (D : Spectral A) {a : J → ℂ} (ha : star a ⬝ᵥ a = 1) :
    law (weights (D.Uᴴ *ᵥ a)) := by
  refine ⟨fun j => sq_nonneg _, ?_⟩
  apply Complex.ofReal_injective
  rw [← weights_sum, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
    mulVec_mulVec, D.right, one_mulVec, ha, Complex.ofReal_one]

theorem Q_diagR (s : J → ℝ) (a : J → ℂ) :
    Q (diagR s) a = ∑ i, weights a i * s i := by
  simp only [Q, quad, diagR, mulVec_diagonal, dotProduct, Pi.star_apply, weights,
    Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

omit [Fintype J] in
theorem tensor_diagR (s : J → ℝ) :
    tensor n (diagR s) = diagR (fun i : Fin n → J => mass s i) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [tensor, diagR, mass]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  rw [diagR, diagR, diagonal_apply_ne _ h]
  exact prod_eq_zero (mem_univ k)
    (show diagonal (fun j => (s j : ℂ)) (i k) (j k) = 0 by simp [hk])

omit [DecidableEq J] in
theorem tensor_vec (A : Op J) (a : J → ℂ) :
    tensor n A *ᵥ copies n a = copies n (A *ᵥ a) := by
  funext i
  simp only [tensor, copies, mulVec, dotProduct, of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => J) fun k x => A (i k) x * a x).symm

omit [Fintype J] [DecidableEq J] in
theorem copies_weights (a : J → ℂ) (i : Fin n → J) :
    weights (copies n a) i = mass (weights a) i := by
  simp [copies, weights, mass, norm_prod, prod_pow]

def Spectral.lift (D : Spectral A) (n : ℕ) : Spectral (tensor n A) := by
  refine ⟨tensor n D.U, fun i => mass D.s i, ?_, ?_, mass_nonneg D.nonneg, ?_⟩
  · rw [← tensor_adjoint, ← tensor_mul, D.left, tensor_one]
  · rw [← tensor_adjoint, ← tensor_mul, D.right, tensor_one]
  · refine (congrArg (tensor n) D.eq).trans ?_
    rw [tensor_mul, tensor_mul, tensor_diagR, tensor_adjoint]

theorem Spectral.inverse_resolvent (D : Spectral A) {z : ℝ} (hz : 0 ≤ z) :
    (resolvent z A)⁻¹ = D.U * diagR (fun i => (1 + z * D.s i)⁻¹) * D.Uᴴ := by
  apply Matrix.inv_eq_left_inv
  conv_lhs => rhs; rw [resolvent, D.eq]
  rw [mul_add, mul_one, Matrix.mul_smul]
  have e : ∀ B C : Op J, D.U * B * D.Uᴴ * (D.U * C * D.Uᴴ) = D.U * (B * C) * D.Uᴴ := by
    intro B C
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D.Uᴴ D.U, D.left, one_mul]
  rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
  have k : diagR (fun i => (1 + z * D.s i)⁻¹) +
      (z : ℂ) • (diagR (fun i => (1 + z * D.s i)⁻¹) * diagR D.s) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      have hi := D.nonneg i
      have hn : (1 + (z : ℂ) * D.s i) ≠ 0 := by
        exact_mod_cast (show 1 + z * D.s i ≠ 0 by positivity)
      simp [diagR, diagonal_mul_diagonal]
      field_simp
    · simp [diagR, diagonal_mul_diagonal, h]
  rw [k, mul_one, D.right]

theorem Spectral.tensor_resolvent (D : Spectral A) (a : J → ℂ) {z : ℝ} (hz : 0 ≤ z) :
    Q (resolvent z (tensor n A))⁻¹ (copies n a) =
      ∑ i : Fin n → J, mass (weights (D.Uᴴ *ᵥ a)) i / (1 + z * mass D.s i) := by
  rw [(D.lift n).inverse_resolvent hz, Q, quad_pullback, ← Q, Q_diagR]
  simp only [Spectral.lift, ← tensor_adjoint, tensor_vec, copies_weights, div_eq_mul_inv]

theorem Spectral.bound (D : Spectral A) (hn : 0 < n) {a : J → ℂ} (ha : star a ⬝ᵥ a = 1)
    (R : ℝ) :
    Q (resolvent (exp (n*R)) (tensor n A))⁻¹ (copies n a) ≤
      (n + 1 : ℝ) ^ Fintype.card J * exp (-n * F (weights (D.Uᴴ *ᵥ a)) D.s R) := by
  rw [D.tensor_resolvent a (exp_pos _).le]
  exact type_bound hn (D.weights_law ha) D.nonneg R

/-- Lemma 1(b). The spectral bases may be different for different labels.
The penalty inside F vanishes at infinite cross entropy. -/
theorem quadratic_converse (hn : 0 < n) {a : J → ℂ} (ha : star a ⬝ᵥ a = 1)
    (ρ : X → Op J) (D : ∀ x, Spectral (ρ x)) (hρ : ∀ x, (ρ x).PosSemidef)
    {C R : ℝ} (hC : 0 < C)
    (he : optimal a ρ 1 (fun _ => 1) n ≤ C * exp (-n * R)) :
    Q ((((exp (-n * R) : ℝ) : ℂ) • (1 : Op (Fin n → J)) +
        (((1 + C) * (n + 1 : ℝ) ^ Fintype.card J : ℝ) : ℂ) •
        (∑ x, (exp (-n * F (weights ((D x).Uᴴ *ᵥ a)) (D x).s R) : ℂ) •
          (resolvent (exp (n*R)) (tensor n (ρ x)))⁻¹))⁻¹) (copies n a) ≤
      (Fintype.card X + 1 : ℝ) * (1 + C) := by
  obtain ⟨M, hm, hk, _⟩ := optimal_attained a ρ 1 (fun _ => 1) n
  have hr := hk.le.trans he
  rw [neg_mul, Real.exp_neg, mul_comm] at hr
  have hb := resolvent_converse hm (copies n a) (ρ := tensor n ∘ ρ)
    (fun x => tensor_psd (hρ x)) (exp_pos (n*R)) hC hr
    (fun x => (n + 1 : ℝ) ^ Fintype.card J *
      exp (-n * F (weights ((D x).Uᴴ *ᵥ a)) (D x).s R))
    (fun _ => by positivity) (fun x => (D x).bound hn ha R)
  rw [neg_mul, Real.exp_neg, smul_sum]
  simpa only [Function.comp_apply, smul_smul, Complex.ofReal_mul, mul_assoc] using hb

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
