import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealRecoveryOperational
import Mathlib.Analysis.Matrix.PosDef

/-! Integer coefficients and bit-size bounds for the exact real phase-retrieval lattice basis. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Entrywise determinant bound by the permutation formula. -/
private theorem real_det_abs_le_factorial_mul_pow {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {C : ℝ} (hG : ∀ i j, |G i j| ≤ C) :
    |G.det| ≤ (d.factorial : ℝ) * C^d := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin d), C^d := by
      refine Finset.sum_le_sum fun π _ => ?_
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i : Fin d => |G (π i) i|) (g := fun _ => C)
          (fun _ _ => abs_nonneg _) (fun i _ => hG (π i) i)
    _ = _ := by simp [nsmul_eq_mul, Fintype.card_perm]

/-- Magnitude of the integer basis denominator at the paper's overflow threshold. -/
theorem real_recovery_clearing_factor_abs_le {m d B : ℕ} (hdm : d ≤ m)
    (Ahat : Matrix (Fin m) (Fin d) ℝ) (hA : ∀ i j, |Ahat i j| ≤ (m : ℝ)^2) :
    let S := (2 : ℝ)^B
    let C := S • Ahat
    let Q := (Cᵀ * C).det * S
    |Q| ≤ S^(2*d + 1) * (m : ℝ)^(6*d) := by
  intro S C Q
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hCm (i : Fin m) (j : Fin d) : |C i j| ≤ S * (m : ℝ)^2 := by
    change |S * Ahat i j| ≤ _
    rw [abs_mul, abs_of_nonneg hS]
    exact mul_le_mul_of_nonneg_left (hA i j) hS
  have hG (i j : Fin d) : |(Cᵀ * C) i j| ≤ (m : ℝ) * (S * (m : ℝ)^2)^2 := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin m, (S * (m : ℝ)^2)^2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [transpose_apply, abs_mul, pow_two]
        exact mul_le_mul (hCm l i) (hCm l j) (abs_nonneg _) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]
  have hF : (d.factorial : ℝ) ≤ (m : ℝ)^d := by
    exact_mod_cast d.factorial_le_pow.trans (Nat.pow_le_pow_left hdm d)
  have hD := real_det_abs_le_factorial_mul_pow (Cᵀ * C) hG
  change |(Cᵀ * C).det * S| ≤ _
  rw [abs_mul, abs_of_nonneg hS]
  calc
    _ ≤ ((m : ℝ)^d * ((m : ℝ) * (S * (m : ℝ)^2)^2)^d) * S :=
      mul_le_mul_of_nonneg_right
        (hD.trans (mul_le_mul_of_nonneg_right hF (by positivity))) hS
    _ = ((m : ℝ) * ((m : ℝ) * (S * (m : ℝ)^2)^2))^d * S := by simp only [mul_pow]
    _ = (S^2 * (m : ℝ)^6)^d * S := by
      congr 2
      ring
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ]; ring



private theorem realNullProjector_nonzero_smul {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hA : IsUnit (Aᵀ * A).det) {c : ℝ} (hc : c ≠ 0) :
    realNullProjector (c • A) = realNullProjector A := by
  let _ : Invertible (c * c) := invertibleOfNonzero (mul_ne_zero hc hc)
  have hInv : ((c * c) • (Aᵀ * A))⁻¹ = (c * c)⁻¹ • (Aᵀ * A)⁻¹ := by
    rw [Matrix.inv_smul _ (c * c) hA, invOf_eq_inv]
  have hScaled : (c • A)ᵀ * (c • A) = (c * c) • (Aᵀ * A) := by
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  unfold realNullProjector
  rw [hScaled, hInv, transpose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hscalar : c * ((c * c)⁻¹ * c) = 1 := by field_simp [hc]
  rw [hscalar, one_smul]

private theorem real_gram_cleared_null_projector {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (hA : IsUnit (Aᵀ * A).det) :
    (Aᵀ * A).det • realNullProjector A =
      (Aᵀ * A).det • (1 : Matrix (Fin m) (Fin m) ℝ) - A * (Aᵀ * A).adjugate * Aᵀ := by
  let G := Aᵀ * A
  have hAdj : G.det • G⁻¹ = G.adjugate := by
    rw [Matrix.nonsing_inv_apply _ hA, smul_smul, IsUnit.mul_val_inv, one_smul]
  change G.det • (1 - A * G⁻¹ * Aᵀ) = _
  have hC : G.det • (A * G⁻¹ * Aᵀ) = A * G.adjugate * Aᵀ := by
    rw [← hAdj, Matrix.mul_smul, Matrix.smul_mul]
  rw [smul_sub, hC]

/-- Exact integer coefficients obtained by clearing the rational graph lattice denominator. -/
theorem real_dyadic_lattice_basis_integral {m d : ℕ} {S : ℕ} (hS : 0 < S)
    (M : Matrix (Fin m) (Fin d) ℤ) (v : Fin m → ℤ) (N : ℕ)
    (hGram : (Mᵀ * M).det ≠ 0) :
    let cast := Int.castRingHom ℝ
    let Atilde := (S : ℝ)⁻¹ • M.map cast
    let Dtilde := diagonal (fun i => (v i : ℝ) / S)
    let G := Mᵀ * M
    let Q := (G.det : ℝ) * S
    let U : Matrix (Fin m) (Fin m) ℤ := (G.det * (S : ℤ)) • 1
    let L := (N : ℤ) • ((G.det • (1 : Matrix (Fin m) (Fin m) ℤ) - M * G.adjugate * Mᵀ) * diagonal v)
    0 < Q ∧
      Q • (1 : Matrix (Fin m) (Fin m) ℝ) = cast.mapMatrix U ∧
      Q • ((N : ℝ) • (realNullProjector Atilde * Dtilde)) = cast.mapMatrix L := by
  intro cast Atilde Dtilde G Q U L
  let A := M.map cast
  let Gr := Aᵀ * A
  have hGmap : cast.mapMatrix G = Gr := by
    dsimp [G, Gr, A]
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map]
  have hdet : (G.det : ℝ) = Gr.det := by
    change cast G.det = _
    rw [cast.map_det, hGmap]
  have hGr : IsUnit Gr.det := by
    rw [← hdet, isUnit_iff_ne_zero]
    exact_mod_cast hGram
  have hdetpos : 0 < Gr.det := by
    refine lt_of_le_of_ne ?_ (Ne.symm hGr.ne_zero)
    rw [show Gr = Aᴴ * A by rw [Matrix.conjTranspose_eq_transpose_of_trivial]]
    exact (Matrix.posSemidef_conjTranspose_mul_self A).det_nonneg
  have hSreal : (0 : ℝ) < S := by exact_mod_cast hS
  have hMapSmul (q : ℤ) (X : Matrix (Fin m) (Fin m) ℤ) :
      (q • X).map cast = (q : ℝ) • X.map cast := by
    ext i j
    change ((q * X i j : ℤ) : ℝ) = (q : ℝ) * (X i j : ℝ)
    exact Int.cast_mul _ _
  refine ⟨by dsimp [Q]; rw [hdet]; positivity, ?_, ?_⟩
  · change Q • (1 : Matrix (Fin m) (Fin m) ℝ) = U.map cast
    rw [show U = (G.det * (S : ℤ)) • 1 by rfl, hMapSmul, Matrix.map_one cast (map_zero _) (map_one _)]
    congr 1
    change (G.det : ℝ) * (S : ℝ) = ((G.det * (S : ℤ) : ℤ) : ℝ)
    rw [Int.cast_mul, Int.cast_natCast]
  · have hPr : realNullProjector Atilde = realNullProjector A :=
      realNullProjector_nonzero_smul A hGr (inv_ne_zero hSreal.ne')
    have hD : Dtilde = (S : ℝ)⁻¹ • cast.mapMatrix (diagonal v) := by
      ext i j
      by_cases hij : i = j <;> simp [Dtilde, cast, hij, div_eq_mul_inv, mul_comm]
    have hCl := real_gram_cleared_null_projector A hGr
    change Gr.det • realNullProjector A =
      Gr.det • (1 : Matrix (Fin m) (Fin m) ℝ) - A * Gr.adjugate * Aᵀ at hCl
    have hMap : cast.mapMatrix (G.det • (1 : Matrix (Fin m) (Fin m) ℤ) -
        M * G.adjugate * Mᵀ) =
      Gr.det • (1 : Matrix (Fin m) (Fin m) ℝ) - A * Gr.adjugate * Aᵀ := by
      have hAdjMap : G.adjugate.map cast = Gr.adjugate := by
        change cast.mapMatrix G.adjugate = _
        rw [cast.map_adjugate, hGmap]
      change (_ - M * G.adjugate * Mᵀ).map cast = _
      rw [Matrix.map_sub cast (map_sub _), hMapSmul, Matrix.map_one cast (map_zero _) (map_one _),
        Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hAdjMap, hdet]
    rw [hPr, hD, Matrix.mul_smul, smul_smul, smul_smul]
    have hscalar : Q * (N : ℝ) * (S : ℝ)⁻¹ = (N : ℝ) * Gr.det := by
      dsimp [Q]
      rw [hdet]
      field_simp [hSreal.ne']
    rw [hscalar, ← smul_smul, ← Matrix.smul_mul, hCl, ← hMap]
    change _ = ((N : ℤ) • ((G.det • (1 : Matrix (Fin m) (Fin m) ℤ) -
      M * G.adjugate * Mᵀ) * diagonal v)).map cast
    rw [hMapSmul, Matrix.map_mul, Int.cast_natCast]
    rfl

private theorem real_matrix_entry_abs_le_opNorm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (i : Fin m) (j : Fin d) : |A i j| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  let f := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have he : ‖e‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e), EuclideanSpace.real_norm_sq_eq]
    have h : (∑ i : Fin d, (e i)^2) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro l _ hl
        simp [e, Pi.single_eq_of_ne hl]
      · simp
    rw [h, Real.sqrt_one]
  have hf (i : Fin m) : f e i = A i j := by
    change (A *ᵥ (Pi.single j 1)) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  have H := (PiLp.norm_apply_le (f e) i).trans (ContinuousLinearMap.le_opNorm f e)
  rw [hf, he, mul_one, Real.norm_eq_abs] at H
  exact H

/-- Magnitudes of both blocks of the cleared lattice basis, before integer encoding. -/
theorem real_recovery_cleared_basis_entry_bound {m d B b : ℕ} (hm : 1 ≤ m) (hdm : d ≤ m)
    (Ahat : Matrix (Fin m) (Fin d) ℝ) (Dhat : Fin m → ℝ) {N : ℝ}
    (hA : ∀ i j, |Ahat i j| ≤ (m : ℝ)^2) (hD : ∀ i, |Dhat i| ≤ (m : ℝ)^3)
    (hGram : IsUnit (Ahatᵀ * Ahat).det)
    (hN : 0 ≤ N) (hNS : N ≤ (2 : ℝ)^B) (hmb : (m : ℝ) ≤ (2 : ℝ)^b) :
    let S := (2 : ℝ)^B
    let C := S • Ahat
    let Q := (Cᵀ * C).det * S
    let U := Q • (1 : Matrix (Fin m) (Fin m) ℝ)
    let L := Q • (N • (realNullProjector Ahat * diagonal Dhat))
    ∀ i j, |U i j| ≤ (2 : ℝ)^((2*d + 2)*B + (6*d + 3)*b) ∧
      |L i j| ≤ (2 : ℝ)^((2*d + 2)*B + (6*d + 3)*b) := by
  intro S C Q U L i j
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num)
  have hQ : |Q| ≤ S^(2*d+1) * (m : ℝ)^(6*d) :=
    real_recovery_clearing_factor_abs_le (B := B) hdm Ahat hA
  have hMono : (1 : ℝ) ≤ S * (m : ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le hS (one_le_pow₀ hmR)
  have hProj : |(realNullProjector Ahat * diagonal Dhat) i j| ≤ (m : ℝ)^3 := by
    rw [Matrix.mul_diagonal, abs_mul]
    have hP := (real_matrix_entry_abs_le_opNorm (realNullProjector Ahat) i j).trans
      (realNullProjector_opNorm_le_one Ahat hGram)
    exact (mul_le_mul hP (hD j) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hUp : |U i j| ≤ |Q| * S * (m : ℝ)^3 := by
    change |Q * (1 : Matrix (Fin m) (Fin m) ℝ) i j| ≤ _
    rw [abs_mul]
    have hEntry : |(1 : Matrix (Fin m) (Fin m) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hEntry.trans hMono) (abs_nonneg Q)
  have hLow : |L i j| ≤ |Q| * S * (m : ℝ)^3 := by
    change |Q * (N * (realNullProjector Ahat * diagonal Dhat) i j)| ≤ _
    rw [abs_mul Q, abs_mul N, abs_of_nonneg hN]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hNS hProj (abs_nonneg _) (by linarith)) (abs_nonneg Q)).trans_eq
      (by ring)
  have hPow : |Q| * S * (m : ℝ)^3 ≤ (2 : ℝ)^((2*d + 2)*B + (6*d + 3)*b) := by
    calc
      _ ≤ (S^(2*d+1) * (m : ℝ)^(6*d)) * S * (m : ℝ)^3 := by gcongr
      _ = S^(2*d+2) * (m : ℝ)^(6*d+3) := by rw [pow_succ, pow_add _ (6*d) 3]; ring
      _ ≤ S^(2*d+2) * ((2 : ℝ)^b)^(6*d+3) := by gcongr
      _ = _ := by
        dsimp [S]
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
  exact ⟨hUp.trans hPow, hLow.trans hPow⟩

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
