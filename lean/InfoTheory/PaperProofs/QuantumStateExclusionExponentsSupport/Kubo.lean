module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Resolvent
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Tilt

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J] {A B : Op J}

def pair (A B : Op J) (x : Bool) := if x then A else B

def relative (A B : Op J) := CFC.sqrt A * B⁻¹ * CFC.sqrt A

def geometric (A B : Op J) (s : ℝ) :=
  CFC.sqrt A * (((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) ^ s) * CFC.sqrt A

theorem sqrt_pd (hA : A.PosDef) : (CFC.sqrt A).PosDef :=
  (IsStrictlyPositive.sqrt A hA.isStrictlyPositive).posDef

theorem sqrt_adj (A : Op J) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (CFC.sqrt_nonneg A).isSelfAdjoint

theorem relative_pd (hA : A.PosDef) (hB : B.PosDef) : (relative A B).PosDef := by
  have h := hB.inv.conjTranspose_mul_mul_same (sqrt_pd hA).mulVec_injective
  rw [sqrt_adj] at h
  exact h

theorem inv_invol (hA : A.PosDef) : A⁻¹⁻¹ = A :=
  inv_eq_right_inv (inv_mul_id hA)

theorem power_inverse (hA : A.PosDef) (s : ℝ) : A ^ (-s) = (A⁻¹) ^ s := by
  obtain ⟨u, hu⟩ := hA.isUnit
  have h := CFC.rpow_neg u s (by rw [hu]; exact hA.posSemidef.nonneg)
  rw [coe_units_inv, hu] at h
  exact h

theorem geometric_eq (hA : A.PosDef) (hB : B.PosDef) (s : ℝ) :
    geometric A B s = CFC.sqrt A * (relative A B ^ (-s)) * (CFC.sqrt A)ᴴ := by
  rw [power_inverse (relative_pd hA hB), relative, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    inv_invol hB, sqrt_adj, geometric, Matrix.mul_assoc (CFC.sqrt A)⁻¹]

theorem relative_factor (hA : A.PosDef) (B : Op J) (n : ℕ) :
    (inverseSum (pair A B) n)⁻¹ =
      tensor n (CFC.sqrt A) * (resolvent 1 (tensor n (relative A B)))⁻¹ *
        (tensor n (CFC.sqrt A))ᴴ := by
  let S := CFC.sqrt A
  have hs := sqrt_pd hA
  have hi := inv_mul_id hs
  have hj := mul_nonsing_inv S ((isUnit_iff_isUnit_det _).mp hs.isUnit)
  have hk : S * A⁻¹ * S = 1 := by
    have h : A = S * S := (CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg).symm
    conv_lhs => arg 1; rhs; rw [h]
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, hj, one_mul, hi]
  have he : tensor n S * inverseSum (pair A B) n * tensor n S =
      resolvent 1 (tensor n (relative A B)) := by
    simp only [inverseSum, Fintype.sum_bool, pair, ite_true, Bool.false_eq_true, ite_false,
      Matrix.mul_add, Matrix.add_mul, ← tensor_mul, hk, tensor_one, resolvent,
      Complex.ofReal_one, one_smul]
    rfl
  rw [← tensor_adjoint, sqrt_adj, ← he, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have hd := tensor_pd (n := n) hs
  rw [← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hd.isUnit),
    one_mul, Matrix.mul_assoc, inv_mul_id hd, mul_one]

/-- The spectral sum holds for every choice of orthonormal eigenbasis. -/
theorem harmonic_pair (hA : A.PosDef) (B : Op J) (D : Spectral (relative A B))
    (a : J → ℂ) (n : ℕ) :
    harmonic a (pair A B) n =
      ∑ i : Fin n → J, mass (weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a))) i / (1 + mass D.s i) := by
  rw [harmonic, relative_factor hA, Q, quad_pullback, ← tensor_adjoint, sqrt_adj, tensor_vec,
    ← Q, D.tensor_resolvent _ zero_le_one]
  simp

theorem spectral_negative_power (hA : A.PosDef) (s : ℝ) :
    A ^ (-s) = (spectral hA.posSemidef).U *
      diagR (fun j => exp (-s * log ((spectral hA.posSemidef).s j))) *
      (spectral hA.posSemidef).Uᴴ := by
  rw [CFC.rpow_eq_cfc_real hA.posSemidef.nonneg, hA.isHermitian.cfc_eq,
    IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hx j := rpow_def_of_pos (hA.eigenvalues_pos j) (-s)
  simp [spectral, diagR, Function.comp_def, Matrix.star_eq_conjTranspose, hx, mul_comm (-s)]

theorem geometric_partition (hA : A.PosDef) (hB : B.PosDef) (a : J → ℂ) (s : ℝ) :
    let D := spectral (relative_pd hA hB).posSemidef
    Q (geometric A B s) a =
      partitionSum (weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a))) (log ∘ D.s) s := by
  dsimp only
  rw [geometric_eq hA hB, Q, quad_pullback, sqrt_adj, spectral_negative_power (relative_pd hA hB),
    quad_pullback, ← Q, Q_diagR]
  rfl

theorem state_contraction (hA : A.PosSemidef) (ht : A.trace = 1) : A ≤ 1 := by
  let D := spectral hA
  have h : ∑ j, D.s j = 1 := by
    have he := congrArg Matrix.trace D.eq
    rw [trace_mul_cycle, D.left, one_mul, diagR, trace_diagonal, ← Complex.ofReal_sum, ht] at he
    exact_mod_cast he.symm
  have hk : (1 - diagR D.s).PosSemidef := by
    have he : 1 - diagR D.s = diagR (fun j => 1 - D.s j) := by
      ext i j
      by_cases hz : i = j
      · subst j; simp [diagR]
      · simp [diagR, hz]
    rw [he]
    exact PosSemidef.diagonal fun i => Complex.zero_le_real.mpr
      (sub_nonneg.mpr ((single_le_sum (f := D.s) (fun j _ => D.nonneg j)
        (mem_univ i)).trans_eq h))
  have hp := hk.mul_mul_conjTranspose_same D.U
  rw [Matrix.mul_sub, mul_one, Matrix.sub_mul, D.right, ← D.eq] at hp
  exact Matrix.le_iff.mpr hp

theorem pair_logistic (hA : A.PosDef) (hB : B.PosDef) (a : J → ℂ) :
    let D := spectral (relative_pd hA hB).posSemidef
    harmonic a (pair A B) =
      logistic (weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a))) (log ∘ D.s) := by
  let D := spectral (relative_pd hA hB).posSemidef
  have hd : ∀ i, 0 < D.s i := (relative_pd hA hB).eigenvalues_pos
  funext n
  rw [harmonic_pair hA B D a n, logistic]
  refine sum_congr rfl fun i _ => ?_
  have hx : exp (total (log ∘ D.s) i) = mass D.s i := by
    simp only [total, Function.comp_apply, exp_sum, mass, fun j => exp_log (hd j)]
  rw [hx]

/-- Theorem 2(b). The expression on the right is an attained maximum of
expectations of the weighted geometric mean with real matrix powers. -/
theorem kubo_ando (hA : A.PosDef) (hB : B.PosDef) (ha₁ : A ≤ 1) (hb₁ : B ≤ 1)
    {a : J → ℂ} (ha : star a ⬝ᵥ a = 1) :
    IsGreatest ((fun s => -log (Q (geometric A B s) a)) '' Set.Icc (0 : ℝ) 1)
      (exponentInf (harmonic a (pair A B))) := by
  let D := spectral (relative_pd hA hB).posSemidef
  have hv : a ≠ 0 := by intro hz; simp [hz] at ha
  have hw : 0 < ∑ j, weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a)) j := by
    have he : star (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a)) ⬝ᵥ (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a)) =
        quad A a := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
        D.right, one_mulVec, star_mulVec, sqrt_adj, ← dotProduct_mulVec, mulVec_mulVec,
        CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg, quad]
    rw [← Complex.zero_lt_real, ← weights_sum, he]
    exact hA.dotProduct_mulVec_pos hv
  have hp : ∀ x, (pair A B x).PosDef := by rintro (_|_) <;> assumption
  have hl : ∀ x, pair A B x ≤ 1 := by rintro (_|_) <;> assumption
  have hk := (rate_limit (harmonic_pos hp ha) (harmonic_le_one hp hl ha)
    (harmonic_mul hp a)).2
  have hh := pair_logistic hA hB a
  dsimp only at hh
  conv at hk => arg 1; rw [hh]
  simp_rw [geometric_partition hA hB]
  exact logistic_exponent (fun j => sq_nonneg _) hw (log ∘ D.s) hk

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
