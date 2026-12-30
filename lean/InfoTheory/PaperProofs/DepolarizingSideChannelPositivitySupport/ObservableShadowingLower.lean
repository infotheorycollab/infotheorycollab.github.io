import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ObservableShadowingUpper

/-!
# Theorem 4 Lower Bound & Exact Identification of `t_*(D_p)` (`thm:shadowing`)

Proves the converse (lower bound) half of Theorem 4 (`thm:shadowing`) via a finite 24-element
single-qubit Clifford twirl factored into three elementary averages (`4 → 3 → 2`, 9 terms total):
1. Pauli subgroup `P_4 = {I, X, Y, Z}` (4 terms)
2. Cyclic axis-rotation subgroup `C_3 = {I, C, C†}` (3 terms)
3. Hadamard swap subgroup `C_2 = {I, H}` (2 terms)

This finite twirl requires zero Haar measure, preserves `OpNormLe`, `IsHermitianPreserving`, and
`SatisfiesLiftConstraints (V_depol p)`, and projects every `8 × 8` operator `T` onto the exact
5-dimensional `SU(2)` commutant `span{V V†, V U_1†, U_1 V†, U_1 U_1†, P_{3/2}}`.

Combining the 4-entry Hermitian elimination identity for `(I_2 ⊗ J(Z)) V` with the upper bounds
in `ObservableShadowingUpper.lean` yields the complete Theorem 4 (`thm_shadowing_exact`):
- `tStarInf p = 1` for `p ∈ [1/4, 1]`
- `tStarInf p = tStarClosed p > 1` for `p ∈ (0, 1/4)`
- `lim_{δ → 0⁺} (tStarInf (1/4 - δ) - 1) / δ = 7 / 2`.
-/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix ComplexOrder BigOperators Kronecker
open Filter Topology

noncomputable section

/-! ### Section 1: The Three Elementary Clifford Subgroups (`P_4`, `C_3`, `C_2`) -/

private def clifPauliU : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliI | 1 => pauliX | 2 => pauliY | 3 => pauliZ

private def clifPauliSign : Fin 4 → Fin 4 → ℂ
  | 0, _ => 1
  | 1, 0 => 1 | 2, 0 => 1 | 3, 0 => 1
  | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -1
  | 2, 1 => -1 | 2, 2 => 1 | 2, 3 => -1
  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1

private def clifPauliR (g : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (clifPauliSign g)

private def clifCycU : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliI
  | 1 => ((1 / 2 : ℝ) : ℂ) • (pauliI - Complex.I • pauliX - Complex.I • pauliY - Complex.I • pauliZ)
  | 2 => ((1 / 2 : ℝ) : ℂ) • (pauliI + Complex.I • pauliX + Complex.I • pauliY + Complex.I • pauliZ)

private def cycPerm : Fin 4 → Fin 4
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1

private def clifCycR : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => 1
  | 1 => Matrix.of fun e e' => if e = cycPerm e' then 1 else 0
  | 2 => Matrix.of fun e e' => if cycPerm e = e' then 1 else 0

private def clifHadU : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliI
  | 1 => ((1 / Real.sqrt 2 : ℝ) : ℂ) • (pauliX + pauliZ)

private def clifHadR : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => 1
  | 1 => Matrix.of fun e e' =>
      match e, e' with
      | 0, 0 => 1 | 1, 3 => 1 | 2, 2 => -1 | 3, 1 => 1 | _, _ => 0

/-- Generic finite-group twirl on operators `T ∈ M_8(ℂ)` and maps `J : M_2(ℂ) → M_4(ℂ)`. -/
private def avgOp {G : Type*} [Fintype G]
    (U : G → Matrix (Fin 2) (Fin 2) ℂ) (R : G → Matrix (Fin 4) (Fin 4) ℂ)
    (T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g : G, (U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ

private def avgMap {G : Type*} [Fintype G]
    (U : G → Matrix (Fin 2) (Fin 2) ℂ) (R : G → Matrix (Fin 4) (Fin 4) ℂ)
    (J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun Y := (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g : G, R g * J ((U g)ᴴ * Y * U g) * (R g)ᴴ
  map_add' Y1 Y2 := by
    simp only [Matrix.mul_add, Matrix.add_mul, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c Y := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun g _ => smul_comm _ _ _

private lemma kronecker_conjTranspose {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩
  simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, star_mul, mul_comm]

private lemma kronecker_smul_right {m n p q : Type*}
    (A : Matrix m n ℂ) (c : ℂ) (B : Matrix p q ℂ) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩
  simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm]

private lemma kronecker_sum_right {m n p q ι : Type*}
    (A : Matrix m n ℂ) (s : Finset ι) (f : ι → Matrix p q ℂ) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, A ⊗ₖ f i := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private lemma kronecker_neg_left {m n p q : Type*}
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩; simp [Matrix.kroneckerMap_apply]

private lemma kronecker_neg_right {m n p q : Type*}
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩; simp [Matrix.kroneckerMap_apply]

/-- Convexity of `OpNormLe` under unitary averaging. -/
private lemma opNormLe_avgOp {G : Type*} [Fintype G] [Nonempty G]
    {U : G → Matrix (Fin 2) (Fin 2) ℂ} {R : G → Matrix (Fin 4) (Fin 4) ℂ}
    (hU : ∀ g, (U g)ᴴ * U g = 1) (hU2 : ∀ g, U g * (U g)ᴴ = 1)
    (hR : ∀ g, (R g)ᴴ * R g = 1) (hR2 : ∀ g, R g * (R g)ᴴ = 1)
    {T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} {u : ℝ} (hT : OpNormLe T u) :
    OpNormLe (avgOp U R T) u := by
  intro v
  set n : ℝ := (Fintype.card G : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hW_unit : ∀ g : G, (U g ⊗ₖ R g)ᴴ * (U g ⊗ₖ R g) = 1 := fun g => by
    rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, hU g, hR g, Matrix.one_kronecker_one]
  have hW_unit2 : ∀ g : G, (U g ⊗ₖ R g) * (U g ⊗ₖ R g)ᴴ = 1 := fun g => by
    rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, hU2 g, hR2 g, Matrix.one_kronecker_one]
  have hW_iso : ∀ (g : G) (w : Fin 2 × Fin 4 → ℂ), vecNormSq ((U g ⊗ₖ R g).mulVec w) = vecNormSq w := fun g w => by
    apply Complex.ofReal_injective
    rw [vecNormSq_eq_dot, vecNormSq_eq_dot]
    calc star ((U g ⊗ₖ R g).mulVec w) ⬝ᵥ (U g ⊗ₖ R g).mulVec w
        = (star w ᵥ* (U g ⊗ₖ R g)ᴴ) ⬝ᵥ (U g ⊗ₖ R g).mulVec w := by rw [Matrix.star_mulVec]
      _ = star w ⬝ᵥ ((U g ⊗ₖ R g)ᴴ * (U g ⊗ₖ R g)).mulVec w := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      _ = star w ⬝ᵥ w := by rw [hW_unit g, Matrix.one_mulVec]
  have hWh_iso : ∀ (g : G) (w : Fin 2 × Fin 4 → ℂ), vecNormSq ((U g ⊗ₖ R g)ᴴ.mulVec w) = vecNormSq w := fun g w => by
    apply Complex.ofReal_injective
    rw [vecNormSq_eq_dot, vecNormSq_eq_dot]
    calc star ((U g ⊗ₖ R g)ᴴ.mulVec w) ⬝ᵥ (U g ⊗ₖ R g)ᴴ.mulVec w
        = (star w ᵥ* (U g ⊗ₖ R g)ᴴᴴ) ⬝ᵥ (U g ⊗ₖ R g)ᴴ.mulVec w := by rw [Matrix.star_mulVec]
      _ = star w ⬝ᵥ ((U g ⊗ₖ R g) * (U g ⊗ₖ R g)ᴴ).mulVec w := by
          rw [Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      _ = star w ⬝ᵥ w := by rw [hW_unit2 g, Matrix.one_mulVec]
  -- Cauchy–Schwarz on `‖(1/n) ∑_g x_g‖^2 ≤ (1/n) ∑_g ‖x_g‖^2`:
  have hcs : vecNormSq ((avgOp U R T).mulVec v) ≤
      n⁻¹ * ∑ g : G, vecNormSq (((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v) := by
    unfold avgOp vecNormSq
    simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), mul_pow]
    have hpt : ∀ p : Fin 2 × Fin 4,
        (n⁻¹) ^ 2 * ‖∑ g : G, ((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ^ 2 ≤
        n⁻¹ * ∑ g : G, ‖((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ^ 2 := fun p => by
      have h1 : ‖∑ g : G, ((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ≤
          ∑ g : G, (1 : ℝ) * ‖((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ := by
        simpa using norm_sum_le Finset.univ (fun g => ((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p)
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G) (fun _ => (1 : ℝ))
        (fun g => ‖((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖)
      have h3 : (∑ _ : G, (1 : ℝ) ^ 2) = n := by simp [n]
      rw [h3] at h2
      have hsq : ‖∑ g : G, ((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ^ 2 ≤
          n * ∑ g : G, ‖((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
      calc (n⁻¹) ^ 2 * ‖∑ g : G, ((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ^ 2
          ≤ (n⁻¹) ^ 2 * (n * ∑ g : G, ‖((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = n⁻¹ * ∑ g : G, ‖((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ^ 2 := by
            field_simp [hn.ne']
    have hinv_eq : ((Fintype.card G : ℝ)⁻¹ : ℝ) = n⁻¹ := rfl
    simp only [hinv_eq, abs_of_pos (inv_pos.mpr hn)]
    calc ∑ p : Fin 2 × Fin 4, (n⁻¹) ^ 2 * ‖∑ g : G, ((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ^ 2
        ≤ ∑ p : Fin 2 × Fin 4, n⁻¹ * ∑ g : G, ‖((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ^ 2 :=
          Finset.sum_le_sum fun p _ => hpt p
      _ = n⁻¹ * ∑ g : G, ∑ p : Fin 2 × Fin 4, ‖((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v p‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  calc vecNormSq ((avgOp U R T).mulVec v)
      ≤ n⁻¹ * ∑ g : G, vecNormSq (((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ).mulVec v) := hcs
    _ ≤ n⁻¹ * ∑ _ : G, u ^ 2 * vecNormSq v := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_) (inv_nonneg.mpr hn.le)
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hW_iso g]
        exact (hT _).trans (by rw [hWh_iso g])
    _ = u ^ 2 * vecNormSq v := by simp [n, inv_mul_cancel_left₀ hn.ne']

/-- Covariance preservation of `SatisfiesLiftConstraints` and `IsHermitianPreserving` under `avgOp`/`avgMap`. -/
private lemma avg_preserves_lift {G : Type*} [Fintype G] [Nonempty G]
    {U : G → Matrix (Fin 2) (Fin 2) ℂ} {R : G → Matrix (Fin 4) (Fin 4) ℂ}
    (hU1 : ∀ g, (U g)ᴴ * U g = 1) (hU2 : ∀ g, U g * (U g)ᴴ = 1)
    (hR1 : ∀ g, (R g)ᴴ * R g = 1) (hR2 : ∀ g, R g * (R g)ᴴ = 1)
    {p : ℝ} (hcov : ∀ g, (U g ⊗ₖ R g) * V_depol p = V_depol p * U g)
    {T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    {J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hJ : IsHermitianPreserving J) (hL : SatisfiesLiftConstraints (V_depol p) T J) :
    IsHermitianPreserving (avgMap U R J) ∧
      SatisfiesLiftConstraints (V_depol p) (avgOp U R T) (avgMap U R J) := by
  have hcov' : ∀ g, (U g ⊗ₖ R g)ᴴ * V_depol p = V_depol p * (U g)ᴴ := fun g => by
    have h1 := congrArg (fun M => (U g ⊗ₖ R g)ᴴ * M * (U g)ᴴ) (hcov g)
    have hW1 : (U g ⊗ₖ R g)ᴴ * (U g ⊗ₖ R g) = 1 := by
      rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, hU1 g, hR1 g, Matrix.one_kronecker_one]
    simp only [← Matrix.mul_assoc, hW1, Matrix.one_mul] at h1
    simp only [Matrix.mul_assoc, hU2 g, Matrix.mul_one] at h1
    exact h1.symm
  have hcovH : ∀ g, (V_depol p)ᴴ * (U g ⊗ₖ R g) = U g * (V_depol p)ᴴ := fun g => by
    have := congrArg Matrix.conjTranspose (hcov' g)
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using this
  have hn_ne : ((Fintype.card G : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro Y
    simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_assoc, ← hJ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · intro Y
    unfold avgOp
    simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.sum_mul,
      kronecker_smul_right, kronecker_sum_right, Matrix.smul_mul, Matrix.sum_mul]
    refine congrArg ((((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) • ·) (Finset.sum_congr rfl fun g _ => ?_)
    have h1 : (U g ⊗ₖ R g)ᴴ * (Y ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p =
        (((U g)ᴴ * Y * U g) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p * (U g)ᴴ := by
      calc (U g ⊗ₖ R g)ᴴ * (Y ⊗ₖ 1) * V_depol p
          = (((U g)ᴴ * Y) ⊗ₖ (R g)ᴴ) * V_depol p := by
            rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        _ = (((U g)ᴴ * Y * U g) ⊗ₖ 1) * ((U g)ᴴ ⊗ₖ (R g)ᴴ) * V_depol p := by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc, hU2 g, Matrix.mul_one, Matrix.one_mul]
        _ = (((U g)ᴴ * Y * U g) ⊗ₖ 1) * ((U g ⊗ₖ R g)ᴴ * V_depol p) := by
            rw [← kronecker_conjTranspose, Matrix.mul_assoc]
        _ = (((U g)ᴴ * Y * U g) ⊗ₖ 1) * V_depol p * (U g)ᴴ := by rw [hcov' g, ← Matrix.mul_assoc]
    calc (U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ * (Y ⊗ₖ 1) * V_depol p
        = (U g ⊗ₖ R g) * T * ((U g ⊗ₖ R g)ᴴ * (Y ⊗ₖ 1) * V_depol p) := by simp only [Matrix.mul_assoc]
      _ = (U g ⊗ₖ R g) * (T * (((U g)ᴴ * Y * U g) ⊗ₖ 1) * V_depol p) * (U g)ᴴ := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = (U g ⊗ₖ R g) * (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ J ((U g)ᴴ * Y * U g)) * V_depol p) * (U g)ᴴ := by
          rw [hL.1]
      _ = (U g ⊗ₖ (R g * J ((U g)ᴴ * Y * U g))) * V_depol p * (U g)ᴴ := by
          rw [← Matrix.mul_assoc (U g ⊗ₖ R g), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (R g * J ((U g)ᴴ * Y * U g) * (R g)ᴴ)) * ((U g ⊗ₖ R g) * V_depol p) * (U g)ᴴ := by
          rw [← Matrix.mul_assoc ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ _), ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_assoc (R g * J _), hR1 g, Matrix.mul_one]
      _ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (R g * J ((U g)ᴴ * Y * U g) * (R g)ᴴ)) * V_depol p := by
          rw [hcov g]; simp only [Matrix.mul_assoc, hU2 g, Matrix.mul_one]
  · intro Y
    unfold avgOp
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ g : G,
        (V_depol p)ᴴ * ((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ) * (Y ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p =
          (V_depol p)ᴴ * (Y ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p := fun g => by
      have h1 : (U g ⊗ₖ R g)ᴴ * (Y ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p =
          (((U g)ᴴ * Y * U g) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p * (U g)ᴴ := by
        calc (U g ⊗ₖ R g)ᴴ * (Y ⊗ₖ 1) * V_depol p
            = (((U g)ᴴ * Y) ⊗ₖ (R g)ᴴ) * V_depol p := by
              rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
          _ = (((U g)ᴴ * Y * U g) ⊗ₖ 1) * ((U g)ᴴ ⊗ₖ (R g)ᴴ) * V_depol p := by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc, hU2 g, Matrix.mul_one, Matrix.one_mul]
          _ = (((U g)ᴴ * Y * U g) ⊗ₖ 1) * ((U g ⊗ₖ R g)ᴴ * V_depol p) := by
              rw [← kronecker_conjTranspose, Matrix.mul_assoc]
          _ = (((U g)ᴴ * Y * U g) ⊗ₖ 1) * V_depol p * (U g)ᴴ := by rw [hcov' g, ← Matrix.mul_assoc]
      calc (V_depol p)ᴴ * ((U g ⊗ₖ R g) * T * (U g ⊗ₖ R g)ᴴ) * (Y ⊗ₖ 1) * V_depol p
          = ((V_depol p)ᴴ * (U g ⊗ₖ R g)) * T * ((U g ⊗ₖ R g)ᴴ * (Y ⊗ₖ 1) * V_depol p) := by
            simp only [Matrix.mul_assoc]
        _ = U g * ((V_depol p)ᴴ * T * (((U g)ᴴ * Y * U g) ⊗ₖ 1) * V_depol p) * (U g)ᴴ := by
            rw [hcovH g, h1]; simp only [Matrix.mul_assoc]
        _ = U g * ((V_depol p)ᴴ * (((U g)ᴴ * Y * U g) ⊗ₖ 1) * V_depol p) * (U g)ᴴ := by rw [hL.2]
        _ = (U g * (V_depol p)ᴴ) * (((U g)ᴴ * Y * U g) ⊗ₖ 1) * (V_depol p * (U g)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = (V_depol p)ᴴ * (U g ⊗ₖ R g) * (((U g)ᴴ * Y * U g) ⊗ₖ 1) * ((U g ⊗ₖ R g)ᴴ * V_depol p) := by
            rw [← hcovH g, ← hcov' g]
        _ = (V_depol p)ᴴ * (((U g * ((U g)ᴴ * Y * U g)) * (U g)ᴴ) ⊗ₖ ((R g * 1) * (R g)ᴴ)) * V_depol p := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (U g ⊗ₖ R g), ← Matrix.mul_kronecker_mul,
              kronecker_conjTranspose, ← Matrix.mul_assoc ((U g * _) ⊗ₖ _), ← Matrix.mul_kronecker_mul]
            simp only [Matrix.mul_assoc]
        _ = (V_depol p)ᴴ * (Y ⊗ₖ 1) * V_depol p := by
            simp only [Matrix.mul_one, hR2 g, Matrix.mul_assoc, hU2 g]
            rw [← Matrix.mul_assoc (U g) (U g)ᴴ, hU2 g, Matrix.one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hmul : (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) * ((Fintype.card G : ℕ) : ℂ) = 1 := by
      push_cast; exact inv_mul_cancel₀ hn_ne
    rw [hmul, one_smul]

/-! ### Section 2: Unitarity & Covariance of `P_4`, `C_3`, `C_2`, and Sequential Twirl -/

set_option maxHeartbeats 800000 in
private lemma clifPauli_unit_cov (p : ℝ) (g : Fin 4) :
    (clifPauliU g)ᴴ * clifPauliU g = 1 ∧ clifPauliU g * (clifPauliU g)ᴴ = 1 ∧
    (clifPauliR g)ᴴ * clifPauliR g = 1 ∧ clifPauliR g * (clifPauliR g)ᴴ = 1 ∧
    (clifPauliU g ⊗ₖ clifPauliR g) * V_depol p = V_depol p * clifPauliU g := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · fin_cases g <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [clifPauliU, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.I_sq])
  · fin_cases g <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [clifPauliU, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.I_sq])
  · fin_cases g <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [clifPauliR, clifPauliSign, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])
  · fin_cases g <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [clifPauliR, clifPauliSign, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])
  · ext ⟨b, e⟩ a
    fin_cases g <;> fin_cases b <;> fin_cases e <;> fin_cases a <;>
      simp [clifPauliU, clifPauliR, clifPauliSign, V_depol, pauliI, pauliX, pauliY, pauliZ,
        Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_four, Complex.I_sq] <;> ring

set_option maxHeartbeats 800000 in
private lemma clifCyc_unit_cov (p : ℝ) (k : Fin 3) :
    (clifCycU k)ᴴ * clifCycU k = 1 ∧ clifCycU k * (clifCycU k)ᴴ = 1 ∧
    (clifCycR k)ᴴ * clifCycR k = 1 ∧ clifCycR k * (clifCycR k)ᴴ = 1 ∧
    (clifCycU k ⊗ₖ clifCycR k) * V_depol p = V_depol p * clifCycU k := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
      (simp [clifCycU, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.conj_I, map_ofNat]; (try ring_nf); (try simp [Complex.I_sq]); (try ring)))
  · fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
      (simp [clifCycU, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.conj_I, map_ofNat]; (try ring_nf); (try simp [Complex.I_sq]); (try ring)))
  · fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [clifCycR, cycPerm, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])
  · fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [clifCycR, cycPerm, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])
  · ext ⟨b, e⟩ a
    fin_cases k <;> fin_cases b <;> fin_cases e <;> fin_cases a <;>
      simp [clifCycU, clifCycR, cycPerm, V_depol, pauliI, pauliX, pauliY, pauliZ,
        Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma clifHad_unit_cov (p : ℝ) (h : Fin 2) :
    (clifHadU h)ᴴ * clifHadU h = 1 ∧ clifHadU h * (clifHadU h)ᴴ = 1 ∧
    (clifHadR h)ᴴ * clifHadR h = 1 ∧ clifHadR h * (clifHadR h)ᴴ = 1 ∧
    (clifHadU h ⊗ₖ clifHadR h) * V_depol p = V_depol p * clifHadU h := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · fin_cases h <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [clifHadU, pauliI, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.conj_ofReal] <;> (try linear_combination 2 * hsq2))
  · fin_cases h <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [clifHadU, pauliI, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.conj_ofReal] <;> (try linear_combination 2 * hsq2))
  · fin_cases h <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [clifHadR, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])
  · fin_cases h <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [clifHadR, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])
  · ext ⟨b, e⟩ a
    fin_cases h <;> fin_cases b <;> fin_cases e <;> fin_cases a <;>
      simp [clifHadU, clifHadR, V_depol, pauliI, pauliX, pauliY, pauliZ,
        Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_four] <;> ring

/-- Sequential 24-element Clifford twirl `T ↦ avgHad (avgCyc (avgPauli T))`. -/
private def twirlOp (T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (avgOp clifPauliU clifPauliR T))

private def twirlMap (J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  avgMap clifHadU clifHadR (avgMap clifCycU clifCycR (avgMap clifPauliU clifPauliR J))

/-! ### Section 3: Exact 5-Dimensional Commutant Structure of `twirlOp T` -/

private def xor4 : Fin 4 → Fin 4 → Fin 4
  | 0, k => k
  | 1, 0 => 1 | 2, 0 => 2 | 3, 0 => 3
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0

private def blockPauli (e1 e2 : Fin 4) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  clifPauliU (xor4 e1 e2) ⊗ₖ Matrix.single e1 e2 1

set_option maxHeartbeats 800000 in
/-- After `avgPauli`, every `(e1, e2)` block is a scalar multiple of `pauli_{e1 ⊕ e2}`. -/
private lemma avgPauli_eq_sum (T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    ∃ c : Fin 4 → Fin 4 → ℂ,
      avgOp clifPauliU clifPauliR T = ∑ e1 : Fin 4, ∑ e2 : Fin 4, c e1 e2 • blockPauli e1 e2 := by
  refine ⟨fun e1 e2 => ((1 / 2 : ℝ) : ℂ) * ∑ b1 : Fin 2, ∑ b2 : Fin 2,
      clifPauliU (xor4 e1 e2) b2 b1 * T (b1, e1) (b2, e2), ?_⟩
  ext ⟨b1, e1⟩ ⟨b2, e2⟩
  simp only [avgOp, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, blockPauli,
    Matrix.kroneckerMap_apply, Matrix.single_apply, Fintype.card_fin]
  have hR : ∑ x : Fin 4, ∑ y : Fin 4,
      (((1 / 2 : ℝ) : ℂ) * ∑ a1 : Fin 2, ∑ a2 : Fin 2, clifPauliU (xor4 x y) a2 a1 * T (a1, x) (a2, y)) *
        (clifPauliU (xor4 x y) b1 b2 * if x = e1 ∧ y = e2 then 1 else 0) =
      (((1 / 2 : ℝ) : ℂ) * ∑ a1 : Fin 2, ∑ a2 : Fin 2, clifPauliU (xor4 e1 e2) a2 a1 * T (a1, e1) (a2, e2)) *
        clifPauliU (xor4 e1 e2) b1 b2 := by
    rw [Finset.sum_eq_single e1]
    · rw [Finset.sum_eq_single e2]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR]
  have hL : (∑ g : Fin 4, ((clifPauliU g ⊗ₖ clifPauliR g) * T * (clifPauliU g ⊗ₖ clifPauliR g)ᴴ) (b1, e1) (b2, e2)) =
      ∑ g : Fin 4, clifPauliSign g e1 * clifPauliSign g e2 *
        ∑ a1 : Fin 2, ∑ a2 : Fin 2, clifPauliU g b1 a1 * T (a1, e1) (a2, e2) * star (clifPauliU g b2 a2) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, clifPauliR, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_eq_single e2]
    · rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_mul, Finset.sum_eq_single e1]
      · simp only [↓reduceIte, mul_one, star_mul, Complex.star_def]
        have hs : star (clifPauliSign g e2) = clifPauliSign g e2 := by
          fin_cases g <;> fin_cases e2 <;> simp [clifPauliSign]
        rw [← Complex.star_def, hs]; ring
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL]
  fin_cases e1 <;> fin_cases e2 <;> fin_cases b1 <;> fin_cases b2 <;>
    (simp [Fin.sum_univ_four, Fin.sum_univ_two, clifPauliU, clifPauliSign, xor4,
      pauliI, pauliX, pauliY, pauliZ, Complex.conj_I]; (try ring_nf); (try simp [Complex.I_sq]); (try ring))

private lemma avgOp_add {G : Type*} [Fintype G]
    (U : G → Matrix (Fin 2) (Fin 2) ℂ) (R : G → Matrix (Fin 4) (Fin 4) ℂ)
    (A B : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    avgOp U R (A + B) = avgOp U R A + avgOp U R B := by
  unfold avgOp; simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]

private lemma avgOp_smul {G : Type*} [Fintype G]
    (U : G → Matrix (Fin 2) (Fin 2) ℂ) (R : G → Matrix (Fin 4) (Fin 4) ℂ)
    (z : ℂ) (A : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    avgOp U R (z • A) = z • avgOp U R A := by
  unfold avgOp; simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => smul_comm _ _ _

private lemma avgOp_sum {G ι : Type*} [Fintype G]
    (U : G → Matrix (Fin 2) (Fin 2) ℂ) (R : G → Matrix (Fin 4) (Fin 4) ℂ)
    (s : Finset ι) (f : ι → Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    avgOp U R (∑ i ∈ s, f i) = ∑ i ∈ s, avgOp U R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold avgOp; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, avgOp_add, ih]

set_option maxHeartbeats 1200000 in
private lemma avgCyc_blockPauli (e1 e2 : Fin 4) :
    avgOp clifCycU clifCycR (blockPauli e1 e2) =
      ((1 / 3 : ℝ) : ℂ) • (blockPauli e1 e2 + blockPauli (cycPerm e1) (cycPerm e2) +
        blockPauli (cycPerm (cycPerm e1)) (cycPerm (cycPerm e2))) := by
  have hstep : ∀ k : Fin 3,
      (clifCycU k ⊗ₖ clifCycR k) * blockPauli e1 e2 * (clifCycU k ⊗ₖ clifCycR k)ᴴ =
        match k with
        | 0 => blockPauli e1 e2
        | 1 => blockPauli (cycPerm e1) (cycPerm e2)
        | 2 => blockPauli (cycPerm (cycPerm e1)) (cycPerm (cycPerm e2)) := by
    intro k
    have hkron : (clifCycU k ⊗ₖ clifCycR k) * blockPauli e1 e2 * (clifCycU k ⊗ₖ clifCycR k)ᴴ =
        (clifCycU k * clifPauliU (xor4 e1 e2) * (clifCycU k)ᴴ) ⊗ₖ
        (clifCycR k * Matrix.single e1 e2 1 * (clifCycR k)ᴴ) := by
      unfold blockPauli
      rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [hkron]
    have hU : ∀ e : Fin 4, clifCycU k * clifPauliU e * (clifCycU k)ᴴ =
        match k with
        | 0 => clifPauliU e
        | 1 => clifPauliU (cycPerm e)
        | 2 => clifPauliU (cycPerm (cycPerm e)) := fun e => by
      fin_cases k <;> fin_cases e <;>
        (ext a b; fin_cases a <;> fin_cases b <;>
          (simp [clifCycU, clifPauliU, cycPerm, pauliI, pauliX, pauliY, pauliZ,
            Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_I, map_ofNat];
           (try ring_nf); (try simp [Complex.I_sq]); (try ring)))
    have hR : clifCycR k * Matrix.single e1 e2 (1 : ℂ) * (clifCycR k)ᴴ =
        match k with
        | 0 => Matrix.single e1 e2 (1 : ℂ)
        | 1 => Matrix.single (cycPerm e1) (cycPerm e2) (1 : ℂ)
        | 2 => Matrix.single (cycPerm (cycPerm e1)) (cycPerm (cycPerm e2)) (1 : ℂ) := by
      fin_cases k <;> fin_cases e1 <;> fin_cases e2 <;>
        (ext a b; fin_cases a <;> fin_cases b <;>
          simp [clifCycR, cycPerm, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.single_apply, Fin.sum_univ_four])
    have hxor1 : cycPerm (xor4 e1 e2) = xor4 (cycPerm e1) (cycPerm e2) := by
      fin_cases e1 <;> fin_cases e2 <;> rfl
    have hxor2 : cycPerm (cycPerm (xor4 e1 e2)) = xor4 (cycPerm (cycPerm e1)) (cycPerm (cycPerm e2)) := by
      fin_cases e1 <;> fin_cases e2 <;> rfl
    rw [hU, hR]
    fin_cases k
    · rfl
    · unfold blockPauli; rw [hxor1]
    · unfold blockPauli; rw [hxor2]
  unfold avgOp
  simp only [Fintype.card_fin, Fin.sum_univ_three, hstep]
  have h3inv : ((((3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
  rw [h3inv]

set_option maxHeartbeats 1600000 in
/-- Exact 5-dimensional commutant decomposition of `twirlOp T` in the `(V_depol p, U1_depol p, P32)` basis. -/
private lemma twirlOp_mem_span5 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    ∃ (p11 p12 r t s : ℂ),
      let V := V_depol p
      let U1 := U1_depol p
      let P32 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := 1 - V * Vᴴ - U1 * U1ᴴ
      twirlOp T = p11 • (V * Vᴴ) + p12 • (V * U1ᴴ) + r • (U1 * Vᴴ) + t • (U1 * U1ᴴ) + s • P32 := by
  obtain ⟨c, hc⟩ := avgPauli_eq_sum T
  have hcyc_block := avgCyc_blockPauli
  -- Define the 5 `p`-independent basis matrices:
  set B00 := blockPauli 0 0
  set B01 := blockPauli 0 1 + blockPauli 0 2 + blockPauli 0 3
  set B10 := blockPauli 1 0 + blockPauli 2 0 + blockPauli 3 0
  set Bdiag := blockPauli 1 1 + blockPauli 2 2 + blockPauli 3 3
  set Boff := (blockPauli 1 2 + blockPauli 2 3 + blockPauli 3 1) -
              (blockPauli 2 1 + blockPauli 3 2 + blockPauli 1 3)
  -- Action of `avgHad` on the 6 cyclic orbits:
  have hhad_block : ∀ e1 e2 : Fin 4,
      (clifHadU 1 ⊗ₖ clifHadR 1) * blockPauli e1 e2 * (clifHadU 1 ⊗ₖ clifHadR 1)ᴴ =
        (clifHadU 1 * clifPauliU (xor4 e1 e2) * (clifHadU 1)ᴴ) ⊗ₖ
        (clifHadR 1 * Matrix.single e1 e2 1 * (clifHadR 1)ᴴ) := fun e1 e2 => by
    unfold blockPauli
    rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hhadU : ∀ e : Fin 4, clifHadU 1 * clifPauliU e * (clifHadU 1)ᴴ =
      match e with | 0 => pauliI | 1 => pauliZ | 2 => -pauliY | 3 => pauliX := by
    have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    intro e; fin_cases e <;>
      (ext a b; fin_cases a <;> fin_cases b <;>
        simp [clifHadU, clifPauliU, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal, Complex.conj_I] <;>
        (try linear_combination 2 * hsq2) <;> (try linear_combination -2 * hsq2) <;>
        (try linear_combination 2 * Complex.I * hsq2) <;> (try linear_combination -2 * Complex.I * hsq2))
  have hhad_eval : ∀ (M : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      avgOp clifHadU clifHadR M =
        ((1 / 2 : ℝ) : ℂ) • (M + (clifHadU 1 ⊗ₖ clifHadR 1) * M * (clifHadU 1 ⊗ₖ clifHadR 1)ᴴ) := fun M => by
    unfold avgOp
    simp only [Fintype.card_fin, Fin.sum_univ_two]
    have h0 : (clifHadU 0 ⊗ₖ clifHadR 0) = 1 := by
      ext ⟨a1, e1⟩ ⟨a2, e2⟩; fin_cases a1 <;> fin_cases a2 <;> fin_cases e1 <;> fin_cases e2 <;>
        simp [clifHadU, clifHadR, pauliI, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [h0, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; norm_num
  -- Action of `W_had 1` on the 6 cyclic sums:
  have hhad_B00 : avgOp clifHadU clifHadR B00 = B00 := by
    rw [hhad_eval]; unfold B00; rw [hhad_block, hhadU]
    have hR : clifHadR 1 * Matrix.single (0 : Fin 4) 0 1 * (clifHadR 1)ᴴ = Matrix.single 0 0 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [clifHadR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four]
    rw [hR]; change ((1 / 2 : ℝ) : ℂ) • (blockPauli 0 0 + blockPauli 0 0) = blockPauli 0 0
    ext p q; simp; ring
  have hhad_B01 : avgOp clifHadU clifHadR B01 = B01 := by
    have h1 : ∀ k : Fin 4, clifHadR 1 * Matrix.single (0 : Fin 4) k (1 : ℂ) * (clifHadR 1)ᴴ =
        match k with | 0 => Matrix.single 0 0 1 | 1 => Matrix.single 0 3 1 | 2 => -(Matrix.single 0 2 1) | 3 => Matrix.single 0 1 1 := fun k => by
      fin_cases k <;> (ext a b; fin_cases a <;> fin_cases b <;>
        simp [clifHadR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four])
    rw [hhad_eval]; unfold B01
    simp only [Matrix.mul_add, Matrix.add_mul, hhad_block, hhadU, h1, xor4,
      kronecker_neg_left, kronecker_neg_right, neg_neg]
    ext p q
    simp [blockPauli, clifPauliU, xor4]
    ring
  have hhad_B10 : avgOp clifHadU clifHadR B10 = B10 := by
    have h1 : ∀ k : Fin 4, clifHadR 1 * Matrix.single k (0 : Fin 4) (1 : ℂ) * (clifHadR 1)ᴴ =
        match k with | 0 => Matrix.single 0 0 1 | 1 => Matrix.single 3 0 1 | 2 => -(Matrix.single 2 0 1) | 3 => Matrix.single 1 0 1 := fun k => by
      fin_cases k <;> (ext a b; fin_cases a <;> fin_cases b <;>
        simp [clifHadR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four])
    rw [hhad_eval]; unfold B10
    simp only [Matrix.mul_add, Matrix.add_mul, hhad_block, hhadU, h1, xor4,
      kronecker_neg_left, kronecker_neg_right, neg_neg]
    ext p q
    simp [blockPauli, clifPauliU, xor4]
    ring
  have hhad_Bdiag : avgOp clifHadU clifHadR Bdiag = Bdiag := by
    have h1 : ∀ k : Fin 4, clifHadR 1 * Matrix.single k k (1 : ℂ) * (clifHadR 1)ᴴ =
        match k with | 0 => Matrix.single 0 0 1 | 1 => Matrix.single 3 3 1 | 2 => Matrix.single 2 2 1 | 3 => Matrix.single 1 1 1 := fun k => by
      fin_cases k <;> (ext a b; fin_cases a <;> fin_cases b <;>
        simp [clifHadR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four])
    rw [hhad_eval]; unfold Bdiag
    simp only [Matrix.mul_add, Matrix.add_mul, hhad_block, hhadU, h1, xor4]
    ext p q
    simp [blockPauli, clifPauliU, xor4]
    ring
  have hhad_pos : avgOp clifHadU clifHadR (blockPauli 1 2 + blockPauli 2 3 + blockPauli 3 1) =
      ((1 / 2 : ℝ) : ℂ) • Boff := by
    have hR : (clifHadR 1 * Matrix.single (1 : Fin 4) 2 (1 : ℂ) * (clifHadR 1)ᴴ = -(Matrix.single 3 2 1)) ∧
              (clifHadR 1 * Matrix.single (2 : Fin 4) 3 (1 : ℂ) * (clifHadR 1)ᴴ = -(Matrix.single 2 1 1)) ∧
              (clifHadR 1 * Matrix.single (3 : Fin 4) 1 (1 : ℂ) * (clifHadR 1)ᴴ = Matrix.single 1 3 1) := by
      refine ⟨?_, ?_, ?_⟩ <;> (ext a b; fin_cases a <;> fin_cases b <;>
        simp [clifHadR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four])
    rw [hhad_eval]
    simp only [Matrix.mul_add, Matrix.add_mul, hhad_block, hhadU, hR.1, hR.2.1, hR.2.2, xor4,
      kronecker_neg_left, kronecker_neg_right]
    unfold Boff; ext p q
    simp [blockPauli, clifPauliU, xor4]
    ring
  have hhad_neg : avgOp clifHadU clifHadR (blockPauli 2 1 + blockPauli 3 2 + blockPauli 1 3) =
      ((-1 / 2 : ℝ) : ℂ) • Boff := by
    have hR : (clifHadR 1 * Matrix.single (2 : Fin 4) 1 (1 : ℂ) * (clifHadR 1)ᴴ = -(Matrix.single 2 3 1)) ∧
              (clifHadR 1 * Matrix.single (3 : Fin 4) 2 (1 : ℂ) * (clifHadR 1)ᴴ = -(Matrix.single 1 2 1)) ∧
              (clifHadR 1 * Matrix.single (1 : Fin 4) 3 (1 : ℂ) * (clifHadR 1)ᴴ = Matrix.single 3 1 1) := by
      refine ⟨?_, ?_, ?_⟩ <;> (ext a b; fin_cases a <;> fin_cases b <;>
        simp [clifHadR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four])
    rw [hhad_eval]
    simp only [Matrix.mul_add, Matrix.add_mul, hhad_block, hhadU, hR.1, hR.2.1, hR.2.2, xor4,
      kronecker_neg_left, kronecker_neg_right]
    unfold Boff; ext p q
    simp [blockPauli, clifPauliU, xor4]
    ring
  -- Combine all 16 `(e1, e2)` terms to show `twirlOp T ∈ span{B00, B01, B10, Bdiag, Boff}`!
  have hspanB : ∃ k00 k01 k10 kd ko : ℂ,
      twirlOp T = k00 • B00 + k01 • B01 + k10 • B10 + kd • Bdiag + ko • Boff := by
    have hT_eq : twirlOp T = ∑ e1 : Fin 4, ∑ e2 : Fin 4,
        c e1 e2 • avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli e1 e2)) := by
      unfold twirlOp; rw [hc]
      simp_rw [avgOp_sum, avgOp_smul]
    -- Compute each of the 16 terms explicitly in terms of `B00, B01, B10, Bdiag, Boff`:
    have h00 : avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli 0 0)) = B00 := by
      rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
      rw [avgOp_add, avgOp_add, hhad_B00]; ext p q; simp; ring
    have h01 : ∀ k : Fin 4, k ≠ 0 → avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli 0 k)) =
        ((1 / 3 : ℝ) : ℂ) • B01
      | 0, hk => absurd rfl hk
      | 1, _ => by rw [hcyc_block, avgOp_smul]; simp only [cycPerm]; exact congrArg _ hhad_B01
      | 2, _ => by
          rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
          have hperm : blockPauli 0 2 + blockPauli 0 3 + blockPauli 0 1 = B01 := by unfold B01; abel
          rw [hperm, hhad_B01]
      | 3, _ => by
          rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
          have hperm : blockPauli 0 3 + blockPauli 0 1 + blockPauli 0 2 = B01 := by unfold B01; abel
          rw [hperm, hhad_B01]
    have h10 : ∀ k : Fin 4, k ≠ 0 → avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli k 0)) =
        ((1 / 3 : ℝ) : ℂ) • B10
      | 0, hk => absurd rfl hk
      | 1, _ => by rw [hcyc_block, avgOp_smul]; simp only [cycPerm]; exact congrArg _ hhad_B10
      | 2, _ => by
          rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
          have hperm : blockPauli 2 0 + blockPauli 3 0 + blockPauli 1 0 = B10 := by unfold B10; abel
          rw [hperm, hhad_B10]
      | 3, _ => by
          rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
          have hperm : blockPauli 3 0 + blockPauli 1 0 + blockPauli 2 0 = B10 := by unfold B10; abel
          rw [hperm, hhad_B10]
    have hdd : ∀ k : Fin 4, k ≠ 0 → avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli k k)) =
        ((1 / 3 : ℝ) : ℂ) • Bdiag
      | 0, hk => absurd rfl hk
      | 1, _ => by rw [hcyc_block, avgOp_smul]; simp only [cycPerm]; exact congrArg _ hhad_Bdiag
      | 2, _ => by
          rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
          have hperm : blockPauli 2 2 + blockPauli 3 3 + blockPauli 1 1 = Bdiag := by unfold Bdiag; abel
          rw [hperm, hhad_Bdiag]
      | 3, _ => by
          rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
          have hperm : blockPauli 3 3 + blockPauli 1 1 + blockPauli 2 2 = Bdiag := by unfold Bdiag; abel
          rw [hperm, hhad_Bdiag]
    have hpos12 : avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli 1 2)) = ((1 / 6 : ℝ) : ℂ) • Boff := by
      rw [hcyc_block, avgOp_smul]; simp only [cycPerm, hhad_pos, smul_smul]; norm_num
    have hpos23 : avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli 2 3)) = ((1 / 6 : ℝ) : ℂ) • Boff := by
      rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
      have hperm : blockPauli 2 3 + blockPauli 3 1 + blockPauli 1 2 = blockPauli 1 2 + blockPauli 2 3 + blockPauli 3 1 := by abel
      rw [hperm, hhad_pos, smul_smul]; norm_num
    have hpos31 : avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli 3 1)) = ((1 / 6 : ℝ) : ℂ) • Boff := by
      rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
      have hperm : blockPauli 3 1 + blockPauli 1 2 + blockPauli 2 3 = blockPauli 1 2 + blockPauli 2 3 + blockPauli 3 1 := by abel
      rw [hperm, hhad_pos, smul_smul]; norm_num
    have hneg21 : avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli 2 1)) = ((-1 / 6 : ℝ) : ℂ) • Boff := by
      rw [hcyc_block, avgOp_smul]; simp only [cycPerm, hhad_neg, smul_smul]; norm_num
    have hneg32 : avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli 3 2)) = ((-1 / 6 : ℝ) : ℂ) • Boff := by
      rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
      have hperm : blockPauli 3 2 + blockPauli 1 3 + blockPauli 2 1 = blockPauli 2 1 + blockPauli 3 2 + blockPauli 1 3 := by abel
      rw [hperm, hhad_neg, smul_smul]; norm_num
    have hneg13 : avgOp clifHadU clifHadR (avgOp clifCycU clifCycR (blockPauli 1 3)) = ((-1 / 6 : ℝ) : ℂ) • Boff := by
      rw [hcyc_block, avgOp_smul]; simp only [cycPerm]
      have hperm : blockPauli 1 3 + blockPauli 2 1 + blockPauli 3 2 = blockPauli 2 1 + blockPauli 3 2 + blockPauli 1 3 := by abel
      rw [hperm, hhad_neg, smul_smul]; norm_num
    refine ⟨c 0 0, (c 0 1 + c 0 2 + c 0 3) * ((1 / 3 : ℝ) : ℂ),
      (c 1 0 + c 2 0 + c 3 0) * ((1 / 3 : ℝ) : ℂ),
      (c 1 1 + c 2 2 + c 3 3) * ((1 / 3 : ℝ) : ℂ),
      (c 1 2 + c 2 3 + c 3 1 - c 2 1 - c 3 2 - c 1 3) * ((1 / 6 : ℝ) : ℂ), ?_⟩
    rw [hT_eq]
    simp only [Fin.sum_univ_four, h00, h01 1 (by decide), h01 2 (by decide), h01 3 (by decide),
      h10 1 (by decide), h10 2 (by decide), h10 3 (by decide),
      hdd 1 (by decide), hdd 2 (by decide), hdd 3 (by decide),
      hpos12, hpos23, hpos31, hneg21, hneg32, hneg13]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  -- Step 2: Express `B00, B01, B10, Bdiag, Boff` in the `(V_0, U_0, P32)` basis, then rotate `(V_0, U_0)` to `(V, U1)`!
  obtain ⟨k00, k01, k10, kd, ko, hT5⟩ := hspanB
  set V0 := V_depol 0
  set U0 := U1_depol 0
  set P32_0 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := 1 - V0 * V0ᴴ - U0 * U0ᴴ
  have hB00_eq : B00 = V0 * V0ᴴ := by
    ext ⟨a1, e1⟩ ⟨a2, e2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases e1 <;> fin_cases e2 <;>
      simp [B00, blockPauli, V0, V_depol, depolA, depolB, clifPauliU, xor4, pauliI,
        Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hB01_eq : B01 = (Real.sqrt 3 : ℂ) • (V0 * U0ᴴ) := by
    have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne')
    ext ⟨a1, e1⟩ ⟨a2, e2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases e1 <;> fin_cases e2 <;>
      simp [B01, blockPauli, V0, U0, V_depol, U1_depol, depolA, depolB, clifPauliU, xor4,
        pauliI, pauliX, pauliY, pauliZ, Matrix.kroneckerMap_apply, Matrix.single_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal, Complex.conj_I] <;>
      (try linear_combination hsq3) <;> (try linear_combination -hsq3) <;>
      (try linear_combination Complex.I * hsq3) <;> (try linear_combination -Complex.I * hsq3)
  have hB10_eq : B10 = (Real.sqrt 3 : ℂ) • (U0 * V0ᴴ) := by
    have h := congrArg Matrix.conjTranspose hB01_eq
    have hB10H : B01ᴴ = B10 := by
      ext ⟨a1, e1⟩ ⟨a2, e2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases e1 <;> fin_cases e2 <;>
        simp [B01, B10, blockPauli, clifPauliU, xor4, pauliX, pauliY, pauliZ,
          Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Complex.conj_I]
    simpa [hB10H, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Complex.star_def,
      Complex.conj_ofReal] using h
  have hU0U0 : U0 * U0ᴴ = ((1 / 3 : ℝ) : ℂ) • (Bdiag + Complex.I • Boff) := by
    have hsq3 : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = (1 / 3 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    ext ⟨a1, e1⟩ ⟨a2, e2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases e1 <;> fin_cases e2 <;>
      simp [Bdiag, Boff, blockPauli, U0, U1_depol, depolA, depolB, clifPauliU, xor4,
        pauliI, pauliX, pauliY, pauliZ, Matrix.kroneckerMap_apply, Matrix.single_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal,
        Complex.conj_I, Complex.I_sq] <;>
      (try (ring_nf; simp only [Complex.I_sq])) <;>
      (try linear_combination hsq3) <;> (try linear_combination -hsq3) <;>
      (try linear_combination Complex.I * hsq3) <;> (try linear_combination -Complex.I * hsq3)
  have hBdiag_eq : Bdiag = U0 * U0ᴴ + P32_0 := by
    have hsum : B00 + Bdiag = 1 := by
      ext ⟨a1, e1⟩ ⟨a2, e2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases e1 <;> fin_cases e2 <;>
        simp [B00, Bdiag, blockPauli, clifPauliU, xor4, pauliI,
          Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
    unfold P32_0; rw [← hB00_eq, ← hsum]; abel
  have hBoff_eq : Boff = (-Complex.I) • ((2 : ℂ) • (U0 * U0ᴴ) - P32_0) := by
    have h1 : Complex.I • Boff = (3 : ℂ) • (U0 * U0ᴴ) - Bdiag := by
      rw [hU0U0]; ext x y; simp
    rw [hBdiag_eq] at h1
    have h2 : (-Complex.I) • (Complex.I • Boff) = Boff := by
      rw [smul_smul]; simp [Complex.I_sq]
    rw [← h2, h1]; ext x y; simp; ring
  -- Now rotate `(V0, U0)` to `(V_depol p, U1_depol p)`!
  set V := V_depol p
  set U1 := U1_depol p
  set ca : ℂ := (Real.sqrt (depolA p) : ℂ)
  set cb : ℂ := (Real.sqrt (3 * depolB p) : ℂ)
  have ha : 0 ≤ depolA p := by unfold depolA; linarith
  have hb : 0 ≤ depolB p := by unfold depolB; linarith
  have hcsq : ca ^ 2 + cb ^ 2 = 1 := by
    unfold ca cb; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt ha, Real.sq_sqrt (by linarith)]
    unfold depolA depolB; push_cast; ring
  have ha0 : depolA 0 = 1 := by unfold depolA; norm_num
  have hb0 : depolB 0 = 0 := by unfold depolB; norm_num
  have h3invC : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne')
  have hV_rot : V = ca • V0 + cb • U0 := by
    ext ⟨bi, e⟩ ai
    fin_cases bi <;> fin_cases e <;> fin_cases ai <;>
      simp [V, V0, U0, V_depol, U1_depol, ha0, hb0, ca, cb, pauliI, pauliX, pauliY, pauliZ] <;>
      (try linear_combination -(Real.sqrt (depolB p) : ℂ) * h3invC) <;>
      (try linear_combination -(Real.sqrt (depolB p) : ℂ) * Complex.I * h3invC)
  have hU1_rot : U1 = (-cb) • V0 + ca • U0 := by
    ext ⟨bi, e⟩ ai
    fin_cases bi <;> fin_cases e <;> fin_cases ai <;>
      simp [U1, V0, U0, V_depol, U1_depol, ha0, hb0, ca, cb, pauliI, pauliX, pauliY, pauliZ,
        Real.sqrt_div ha, div_eq_mul_inv] <;>
      ring
  -- Invert the orthogonal rotation: `V0 = ca • V - cb • U1`, `U0 = cb • V + ca • U1`, and `P32_0 = P32`!
  have hV0_eq : V0 = ca • V - cb • U1 := by
    rw [hV_rot, hU1_rot]; ext x y; simp; linear_combination -V0 x y * hcsq
  have hU0_eq : U0 = cb • V + ca • U1 := by
    rw [hV_rot, hU1_rot]; ext x y; simp; linear_combination -U0 x y * hcsq
  have hca_star : star ca = ca := by simp [ca, Complex.star_def]
  have hcb_star : star cb = cb := by simp [cb, Complex.star_def]
  have hP32_eq : P32_0 = 1 - V * Vᴴ - U1 * U1ᴴ := by
    unfold P32_0
    rw [hV0_eq, hU0_eq]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hca_star, hcb_star, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((V * Vᴴ) x y + (U1 * U1ᴴ) x y) * hcsq
  -- Substitute `hB00_eq, hB01_eq, hB10_eq, hBdiag_eq, hBoff_eq` and `hV0_eq, hU0_eq, hP32_eq` into `hT5`!
  set a00 : ℂ := k00
  set a01 : ℂ := k01 * (Real.sqrt 3 : ℂ)
  set a10 : ℂ := k10 * (Real.sqrt 3 : ℂ)
  set a11 : ℂ := kd - 2 * Complex.I * ko
  set a32 : ℂ := kd + Complex.I * ko
  have hT0 : twirlOp T = a00 • (V0 * V0ᴴ) + a01 • (V0 * U0ᴴ) + a10 • (U0 * V0ᴴ) +
      a11 • (U0 * U0ᴴ) + a32 • P32_0 := by
    rw [hT5, hB00_eq, hB01_eq, hB10_eq, hBdiag_eq, hBoff_eq]
    ext x y; simp only [a00, a01, a10, a11, a32, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨a00 * ca ^ 2 + (a01 + a10) * ca * cb + a11 * cb ^ 2,
    (-a00 + a11) * ca * cb + a01 * ca ^ 2 - a10 * cb ^ 2,
    (-a00 + a11) * ca * cb - a01 * cb ^ 2 + a10 * ca ^ 2,
    a00 * cb ^ 2 - (a01 + a10) * ca * cb + a11 * ca ^ 2,
    a32, ?_⟩
  dsimp only
  rw [hT0, hV0_eq, hU0_eq, hP32_eq]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    hca_star, hcb_star, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-! ### Section 4: 4-Entry Hermitian Elimination & Lower Bound (`tStarClosed p ≤ u`) -/

/-- **4-entry Hermitian elimination identity**: for ANY Hermitian `M : Matrix (Fin 4) (Fin 4) ℂ`,
letting `L := (1_2 ⊗ M) * V_depol p`, we have
`Re ((L (0, 0) 0 - L (1, 0) 1) * √a - (L (0, 3) 0 + L (1, 3) 1) * √b) = 0`. -/
private lemma hermitian_four_entry_elim (p : ℝ) {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M.IsHermitian) :
    let L := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * V_depol p
    ((L (0, 0) 0 - L (1, 0) 1) * (Real.sqrt (depolA p) : ℂ) -
     (L (0, 3) 0 + L (1, 3) 1) * (Real.sqrt (depolB p) : ℂ)).re = 0 := by
  dsimp only
  have hM30 : (M 3 0).re = (M 0 3).re := by
    have h := congrFun (congrFun hM.eq 3) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    rw [← h, Complex.conj_re]
  have hval :
      ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * V_depol p) (0, 0) 0 -
       (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * V_depol p) (1, 0) 1) * (Real.sqrt (depolA p) : ℂ) -
      ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * V_depol p) (0, 3) 0 +
       (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * V_depol p) (1, 3) 1) * (Real.sqrt (depolB p) : ℂ) =
      2 * (Real.sqrt (depolA p) : ℂ) * (Real.sqrt (depolB p) : ℂ) * (M 0 3 - M 3 0) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.kroneckerMap_apply, Matrix.one_apply, V_depol, Matrix.of_apply,
      pauliI, pauliX, pauliY, pauliZ]
    ring
  rw [hval]
  have hre : (2 * (Real.sqrt (depolA p) : ℂ) * (Real.sqrt (depolB p) : ℂ) * (M 0 3 - M 3 0)).re =
      2 * Real.sqrt (depolA p) * Real.sqrt (depolB p) * ((M 0 3).re - (M 3 0).re) := by
    have hcoef : (2 : ℂ) * (Real.sqrt (depolA p) : ℂ) * (Real.sqrt (depolB p) : ℂ) =
        ((2 * Real.sqrt (depolA p) * Real.sqrt (depolB p) : ℝ) : ℂ) := by push_cast; ring
    rw [hcoef, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
  rw [hre, hM30, sub_self, mul_zero]

set_option maxHeartbeats 800000 in
/-- **Theorem 4 Lower Bound (`p ∈ (0, 1/4)`)**:
Any Hermiticity-preserving lift `(T, J)` satisfying `SatisfiesLiftConstraints (V_depol p) T J`
and `OpNormLe T u` (with `0 ≤ u`) must satisfy `tStarClosed p ≤ u`. -/
theorem thm_shadowing_lower_lt_quarter {p u : ℝ} (hp0 : 0 < p) (hp14 : p < 1 / 4) (hu0 : 0 ≤ u)
    {T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    {J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hJ : IsHermitianPreserving J) (hL : SatisfiesLiftConstraints (V_depol p) T J)
    (hT : OpNormLe T u) :
    tStarClosed p ≤ u := by
  have hp1 : p < 1 := by linarith
  -- Step 1: Twirl `(T, J)` to `(T', J')`, preserving `OpNormLe`, `IsHermitianPreserving`, and `SatisfiesLiftConstraints`.
  set T' := twirlOp T
  set J' := twirlMap J
  have hT'_norm : OpNormLe T' u :=
    opNormLe_avgOp (fun h => (clifHad_unit_cov p h).1) (fun h => (clifHad_unit_cov p h).2.1)
      (fun h => (clifHad_unit_cov p h).2.2.1) (fun h => (clifHad_unit_cov p h).2.2.2.1)
      (opNormLe_avgOp (fun k => (clifCyc_unit_cov p k).1) (fun k => (clifCyc_unit_cov p k).2.1)
        (fun k => (clifCyc_unit_cov p k).2.2.1) (fun k => (clifCyc_unit_cov p k).2.2.2.1)
        (opNormLe_avgOp (fun g => (clifPauli_unit_cov p g).1) (fun g => (clifPauli_unit_cov p g).2.1)
          (fun g => (clifPauli_unit_cov p g).2.2.1) (fun g => (clifPauli_unit_cov p g).2.2.2.1) hT))
  have ⟨hJ1, hL1⟩ := avg_preserves_lift (fun g => (clifPauli_unit_cov p g).1) (fun g => (clifPauli_unit_cov p g).2.1)
    (fun g => (clifPauli_unit_cov p g).2.2.1) (fun g => (clifPauli_unit_cov p g).2.2.2.1)
    (fun g => (clifPauli_unit_cov p g).2.2.2.2) hJ hL
  have ⟨hJ2, hL2⟩ := avg_preserves_lift (fun k => (clifCyc_unit_cov p k).1) (fun k => (clifCyc_unit_cov p k).2.1)
    (fun k => (clifCyc_unit_cov p k).2.2.1) (fun k => (clifCyc_unit_cov p k).2.2.2.1)
    (fun k => (clifCyc_unit_cov p k).2.2.2.2) hJ1 hL1
  have ⟨hJ', hL'⟩ := avg_preserves_lift (fun h => (clifHad_unit_cov p h).1) (fun h => (clifHad_unit_cov p h).2.1)
    (fun h => (clifHad_unit_cov p h).2.2.1) (fun h => (clifHad_unit_cov p h).2.2.2.1)
    (fun h => (clifHad_unit_cov p h).2.2.2.2) hJ2 hL2
  -- Step 2: Decompose `T'` in the 5D commutant basis.
  obtain ⟨p11, p12, rC, tC, sC, hT'_eq⟩ := twirlOp_mem_span5 hp0 hp1 T
  set V := V_depol p
  set U1 := U1_depol p
  set P32 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := 1 - V * Vᴴ - U1 * U1ᴴ
  have hVV : Vᴴ * V = 1 := V_depol_isometry hp0.le hp1.le
  have hUU : U1ᴴ * U1 = 1 := U1_depol_isometry hp0.le hp1.le
  have hUV : U1ᴴ * V = 0 := U1_depol_orth_V hp0.le hp1.le
  have hVU : Vᴴ * U1 = 0 := by have := congrArg Matrix.conjTranspose hUV; simpa [Matrix.conjTranspose_mul] using this
  have hVP32 : Vᴴ * P32 = 0 := by
    simp [P32, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hVV, hVU]
  -- Step 3: `p11 = 1` and `p12 = 0` from `hL'.2` at `Y = 1` and `Y = pauliZ`!
  dsimp only at hT'_eq
  change T' = p11 • (V * Vᴴ) + p12 • (V * U1ᴴ) + rC • (U1 * Vᴴ) + tC • (U1 * U1ᴴ) + sC • P32 at hT'_eq
  have hVT' : Vᴴ * T' = p11 • Vᴴ + p12 • U1ᴴ := by
    rw [hT'_eq]
    simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hVV, hVU, hVP32,
      Matrix.one_mul, Matrix.zero_mul, smul_zero, add_zero]
  have hp11 : p11 = 1 := by
    have hI := hL'.2 1
    change Vᴴ * T' * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V =
      Vᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V at hI
    rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, hVT', Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, hVV, hUV, smul_zero, add_zero] at hI
    have h00 := congrFun (congrFun hI 0) 0
    simpa using h00
  have hp12 : p12 = 0 := by
    have hZ := hL'.2 (pauliVec 2)
    change Vᴴ * T' * (pauliVec 2 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V =
      Vᴴ * (pauliVec 2 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V at hZ
    rw [hVT', Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hp11, one_smul,
      Matrix.add_mul, Matrix.smul_mul] at hZ
    simp only [Matrix.mul_assoc] at hZ
    have hOV2 : Vᴴ * ((pauliVec 2 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V) = (depolEta p : ℂ) • pauliVec 2 := by
      rw [← Matrix.mul_assoc]; exact V_depol_pauli_overlap hp0.le hp1.le 2
    have hOU2 : U1ᴴ * ((pauliVec 2 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V) =
        ((-4 * Real.sqrt (depolA p * depolB p / 3) : ℝ) : ℂ) • pauliVec 2 := by
      rw [← Matrix.mul_assoc]; exact U1_depol_pauli_overlap hp0.le hp1.le 2
    rw [hOV2, hOU2] at hZ
    have h00 := congrFun (congrFun hZ 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliVec, pauliZ, Matrix.of_apply,
      Matrix.cons_val_zero, mul_one] at h00
    have hcoef_ne : ((-4 * Real.sqrt (depolA p * depolB p / 3) : ℝ) : ℂ) ≠ 0 := by
      have ha : 0 < depolA p := by unfold depolA; linarith
      have hb : 0 < depolB p := by unfold depolB; linarith
      have hpos : 0 < 4 * Real.sqrt (depolA p * depolB p / 3) := by positivity
      have hneR : (-4 * Real.sqrt (depolA p * depolB p / 3) : ℝ) ≠ 0 := by linarith
      exact_mod_cast hneR
    have hmul0 : p12 * ((-4 * Real.sqrt (depolA p * depolB p / 3) : ℝ) : ℂ) = 0 := by linear_combination h00
    exact (mul_eq_zero.mp hmul0).resolve_right hcoef_ne
  rw [hp11, hp12, one_smul, zero_smul, add_zero] at hT'_eq
  -- Step 4: 4-entry Hermitian elimination gives `sC.re - 4 a tC.re + √(3 a / b) η rC.re = shadowD p`!
  set a := depolA p
  set b := depolB p
  set η := depolEta p
  set d := shadowD p
  have ha : 0 < a := by unfold a depolA; linarith
  have hb : 0 < b := by unfold b depolB; linarith
  have hη : 0 < η := by unfold η depolEta; linarith
  have haff : sC.re - 4 * a * tC.re + Real.sqrt (3 * a / b) * η * rC.re = d := by
    have hZ_eq := hL'.1 pauliZ
    change T' * (pauliZ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ J' pauliZ) * V_depol p at hZ_eq
    have hJZ_H : (J' pauliZ).IsHermitian := by
      have hZH : pauliZᴴ = pauliZ := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
      have := hJ' pauliZ; rw [hZH] at this; exact this.symm
    have helim := hermitian_four_entry_elim p hJZ_H
    rw [← hZ_eq] at helim
    -- Compute `T' * (Z ⊗ 1) * V` using `V†(Z⊗1)V = η Z` and `U1†(Z⊗1)V = -4√(ab/3) Z`!
    have hTZV : T' * (pauliZ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V =
        ((η : ℂ) * (1 - sC)) • (V * pauliZ) +
        (rC * (η : ℂ) - tC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) +
          sC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ)) • (U1 * pauliZ) +
        sC • ((pauliZ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V) := by
      rw [hT'_eq]
      have h1 : (V * Vᴴ) * (pauliZ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V = (η : ℂ) • (V * pauliZ) := by
        calc (V * Vᴴ) * (pauliZ ⊗ₖ 1) * V = V * (Vᴴ * (pauliVec 2 ⊗ₖ 1) * V) := by simp only [Matrix.mul_assoc]; rfl
          _ = V * ((η : ℂ) • pauliZ) := by rw [V_depol_pauli_overlap hp0.le hp1.le 2]; rfl
          _ = (η : ℂ) • (V * pauliZ) := by rw [Matrix.mul_smul]
      have h2 : (U1 * Vᴴ) * (pauliZ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V = (η : ℂ) • (U1 * pauliZ) := by
        calc (U1 * Vᴴ) * (pauliZ ⊗ₖ 1) * V = U1 * (Vᴴ * (pauliVec 2 ⊗ₖ 1) * V) := by simp only [Matrix.mul_assoc]; rfl
          _ = U1 * ((η : ℂ) • pauliZ) := by rw [V_depol_pauli_overlap hp0.le hp1.le 2]; rfl
          _ = (η : ℂ) • (U1 * pauliZ) := by rw [Matrix.mul_smul]
      have h3 : (U1 * U1ᴴ) * (pauliZ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V =
          ((-4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) • (U1 * pauliZ) := by
        calc (U1 * U1ᴴ) * (pauliZ ⊗ₖ 1) * V = U1 * (U1ᴴ * (pauliVec 2 ⊗ₖ 1) * V) := by simp only [Matrix.mul_assoc]; rfl
          _ = U1 * (((-4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) • pauliZ) := by rw [U1_depol_pauli_overlap hp0.le hp1.le 2]; rfl
          _ = ((-4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) • (U1 * pauliZ) := by rw [Matrix.mul_smul]
      simp only [P32, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h1, h2, h3,
        smul_add, smul_sub, smul_smul]
      ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    dsimp only [a, b, η, V, U1] at hTZV
    rw [hTZV] at helim
    -- Evaluate the 4 entries `(0,0,0), (1,0,1), (0,3,0), (1,3,1)` of `hTZV`!
    have h4 : ((((η : ℂ) * (1 - sC)) • (V * pauliZ) +
        (rC * (η : ℂ) - tC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) +
          sC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ)) • (U1 * pauliZ) +
        sC • ((pauliZ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V)) (0, 0) 0 -
       (((η : ℂ) * (1 - sC)) • (V * pauliZ) +
        (rC * (η : ℂ) - tC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) +
          sC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ)) • (U1 * pauliZ) +
        sC • ((pauliZ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V)) (1, 0) 1) * (Real.sqrt a : ℂ) -
      ((((η : ℂ) * (1 - sC)) • (V * pauliZ) +
        (rC * (η : ℂ) - tC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) +
          sC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ)) • (U1 * pauliZ) +
        sC • ((pauliZ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V)) (0, 3) 0 +
       (((η : ℂ) * (1 - sC)) • (V * pauliZ) +
        (rC * (η : ℂ) - tC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) +
          sC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ)) • (U1 * pauliZ) +
        sC • ((pauliZ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V)) (1, 3) 1) * (Real.sqrt b : ℂ) =
      2 * ((η : ℂ) * (1 - sC) * ((Real.sqrt a : ℂ) ^ 2 - (Real.sqrt b : ℂ) ^ 2) -
        (rC * (η : ℂ) - tC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) +
          sC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ)) *
          ((Real.sqrt (3 * b) : ℂ) * (Real.sqrt a : ℂ) + (Real.sqrt (a / 3) : ℂ) * (Real.sqrt b : ℂ)) +
        sC * ((Real.sqrt a : ℂ) ^ 2 - (Real.sqrt b : ℂ) ^ 2)) := by
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V, U1, V_depol, U1_depol, Matrix.of_apply, pauliI, pauliZ, a, b]
      ring
    dsimp only [a, b, η, V, U1] at h4
    have helim2 : (2 * ((depolEta p : ℂ) * (1 - sC) * ((Real.sqrt (depolA p) : ℂ) ^ 2 - (Real.sqrt (depolB p) : ℂ) ^ 2) -
        (rC * (depolEta p : ℂ) - tC * ((4 * Real.sqrt (depolA p * depolB p / 3) : ℝ) : ℂ) +
          sC * ((4 * Real.sqrt (depolA p * depolB p / 3) : ℝ) : ℂ)) *
          ((Real.sqrt (3 * depolB p) : ℂ) * (Real.sqrt (depolA p) : ℂ) + (Real.sqrt (depolA p / 3) : ℂ) * (Real.sqrt (depolB p) : ℂ)) +
        sC * ((Real.sqrt (depolA p) : ℂ) ^ 2 - (Real.sqrt (depolB p) : ℂ) ^ 2))).re = 0 := by
      rw [← h4]; exact helim
    -- Take real parts and simplify using `√a^2 = a`, `√b^2 = b`, `a - b = η`, `a + 3b = 1`!
    have hsqA : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsqB : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsum_sq : Real.sqrt (3 * b) * Real.sqrt a + Real.sqrt (a / 3) * Real.sqrt b =
        4 * Real.sqrt a * Real.sqrt b / Real.sqrt 3 := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div ha.le]; field_simp [h3_ne]
      ring_nf; rw [hsq3]; ring
    have hab3 : Real.sqrt (a * b / 3) = Real.sqrt a * Real.sqrt b / Real.sqrt 3 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul ha.le]
    have h3ab : Real.sqrt (3 * a / b) = Real.sqrt 3 * Real.sqrt a / Real.sqrt b := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
    have hre_eq : (2 * ((η : ℂ) * (1 - sC) * ((Real.sqrt a : ℂ) ^ 2 - (Real.sqrt b : ℂ) ^ 2) -
        (rC * (η : ℂ) - tC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) +
          sC * ((4 * Real.sqrt (a * b / 3) : ℝ) : ℂ)) *
          ((Real.sqrt (3 * b) : ℂ) * (Real.sqrt a : ℂ) + (Real.sqrt (a / 3) : ℂ) * (Real.sqrt b : ℂ)) +
        sC * ((Real.sqrt a : ℂ) ^ 2 - (Real.sqrt b : ℂ) ^ 2))).re =
      2 * (η * (1 - sC.re) * (a - b) -
        (rC.re * η - tC.re * (4 * Real.sqrt (a * b / 3)) + sC.re * (4 * Real.sqrt (a * b / 3))) *
          (4 * Real.sqrt a * Real.sqrt b / Real.sqrt 3) +
        sC.re * (a - b)) := by
      have hA2 : ((Real.sqrt a : ℂ) ^ 2 - (Real.sqrt b : ℂ) ^ 2) = ((a - b : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hsqA, hsqB]; push_cast; rfl
      have hS2 : ((Real.sqrt (3 * b) : ℂ) * (Real.sqrt a : ℂ) + (Real.sqrt (a / 3) : ℂ) * (Real.sqrt b : ℂ)) =
          ((4 * Real.sqrt a * Real.sqrt b / Real.sqrt 3 : ℝ) : ℂ) := by exact_mod_cast hsum_sq
      rw [hA2, hS2]
      simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero]
    dsimp only [a, b, η] at hre_eq
    rw [hre_eq] at helim2
    change 2 * (η * (1 - sC.re) * (a - b) -
        (rC.re * η - tC.re * (4 * Real.sqrt (a * b / 3)) + sC.re * (4 * Real.sqrt (a * b / 3))) *
          (4 * Real.sqrt a * Real.sqrt b / Real.sqrt 3) +
        sC.re * (a - b)) = 0 at helim2
    rw [hab3] at helim2
    -- Now `helim` is `2 * (η^2 - (4/3) b * (sC.re - 4 a tC.re + √(3a/b) η rC.re)) = 0`!
    rw [h3ab]; unfold d shadowD
    have ha_b : a - b = η := by unfold a b η depolA depolB depolEta; ring
    have ha3b : a + 3 * b = 1 := by unfold a b depolA depolB; ring
    have hη_eq : 1 - η = 4 * b := by unfold η b depolEta depolB; ring
    have hb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    have hclean : η ^ 2 - (4 * b / 3) * (sC.re - 4 * a * tC.re +
        (Real.sqrt 3 * Real.sqrt a / Real.sqrt b) * η * rC.re) = 0 := by
      have h1' : (Real.sqrt a * Real.sqrt b / Real.sqrt 3) * (4 * Real.sqrt a * Real.sqrt b / Real.sqrt 3) =
          4 * a * b / 3 := by
        calc _ = 4 * (Real.sqrt a ^ 2) * (Real.sqrt b ^ 2) / (Real.sqrt 3 ^ 2) := by ring
          _ = 4 * a * b / 3 := by rw [hsqA, hsqB, hsq3]
      have h2' : (4 * b / 3) * (Real.sqrt 3 * Real.sqrt a / Real.sqrt b) =
          4 * Real.sqrt a * Real.sqrt b / Real.sqrt 3 := by
        field_simp [hb_ne, h3_ne]
        ring_nf; rw [hsqB, hsq3]
      have hsimp : η * (1 - sC.re) * (a - b) -
          (rC.re * η - tC.re * (4 * (Real.sqrt a * Real.sqrt b / Real.sqrt 3)) +
            sC.re * (4 * (Real.sqrt a * Real.sqrt b / Real.sqrt 3))) *
            (4 * Real.sqrt a * Real.sqrt b / Real.sqrt 3) +
          sC.re * (a - b) =
          η ^ 2 - (4 * b / 3) * (sC.re - 4 * a * tC.re +
            (Real.sqrt 3 * Real.sqrt a / Real.sqrt b) * η * rC.re) := by
        rw [ha_b]
        calc η * (1 - sC.re) * η -
            (rC.re * η - tC.re * (4 * (Real.sqrt a * Real.sqrt b / Real.sqrt 3)) +
              sC.re * (4 * (Real.sqrt a * Real.sqrt b / Real.sqrt 3))) *
              (4 * Real.sqrt a * Real.sqrt b / Real.sqrt 3) + sC.re * η
            = η ^ 2 + sC.re * (η - η ^ 2) - rC.re * η * (4 * Real.sqrt a * Real.sqrt b / Real.sqrt 3) +
              4 * (tC.re - sC.re) * ((Real.sqrt a * Real.sqrt b / Real.sqrt 3) * (4 * Real.sqrt a * Real.sqrt b / Real.sqrt 3)) := by ring
          _ = η ^ 2 + sC.re * (η * (1 - η)) - rC.re * η * ((4 * b / 3) * (Real.sqrt 3 * Real.sqrt a / Real.sqrt b)) +
              4 * (tC.re - sC.re) * (4 * a * b / 3) := by rw [h1', h2']; ring
          _ = η ^ 2 + sC.re * (η * (4 * b)) - (4 * b / 3) * ((Real.sqrt 3 * Real.sqrt a / Real.sqrt b) * η * rC.re) +
              (4 * b / 3) * (4 * a * tC.re) - (4 * b / 3) * (4 * a * sC.re) := by rw [hη_eq]; ring
          _ = η ^ 2 - (4 * b / 3) * (sC.re - 4 * a * tC.re +
              (Real.sqrt 3 * Real.sqrt a / Real.sqrt b) * η * rC.re) := by
              have h4 : 4 * b * η - 4 * b / 3 * (4 * a) = -(4 * b / 3) := by
                have : 3 * η - 4 * a = -1 := by unfold η a depolEta depolA; ring
                linear_combination (4 * b / 3) * this
              linear_combination sC.re * h4
      linarith [helim2, hsimp]
    change sC.re - 4 * a * tC.re + Real.sqrt 3 * Real.sqrt a / Real.sqrt b * η * rC.re = 3 * η ^ 2 / (4 * b)
    have h4b : (4 * b : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff h4b]
    linarith [hclean]
  -- Step 5: Extract `|sC.re| ≤ u` and `∀ x y : ℝ, x^2 + (rC.re * x + tC.re * y)^2 ≤ u^2 * (x^2 + y^2)` from `hT'_norm`!
  have hs_le : |sC.re| ≤ u := by
    let w0 : Fin 2 × Fin 4 → ℂ := fun ⟨bi, e⟩ =>
      if bi = 0 ∧ e = 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else if bi = 0 ∧ e = 2 then (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))
      else 0
    have hw_norm : vecNormSq w0 = 1 := by
      unfold vecNormSq
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, w0, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, and_false, and_true, norm_zero, sq, mul_zero,
        add_zero, zero_add, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)]
      have : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      linarith
    have hVw : Vᴴ.mulVec w0 = 0 := by
      ext ai; fin_cases ai <;>
        (simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
          Matrix.conjTranspose_apply, V, V_depol, w0, pauliI, pauliX, pauliY, pauliZ,
          Complex.conj_I, Complex.conj_ofReal, map_ofNat]; (try ring_nf); (try simp [Complex.I_sq]); (try ring))
    have hUw : U1ᴴ.mulVec w0 = 0 := by
      ext ai; fin_cases ai <;>
        (simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
          Matrix.conjTranspose_apply, U1, U1_depol, w0, pauliI, pauliX, pauliY, pauliZ,
          Complex.conj_I, Complex.conj_ofReal, map_ofNat]; (try ring_nf); (try simp [Complex.I_sq]); (try ring))
    have hTw : T'.mulVec w0 = sC • w0 := by
      rw [hT'_eq]
      simp only [P32, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hVw, hUw, Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero]
    have hbd := hT'_norm w0
    rw [hTw, hw_norm, mul_one] at hbd
    have hsm : vecNormSq (sC • w0) = ‖sC‖ ^ 2 := by
      unfold vecNormSq
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [show ∑ i : Fin 2 × Fin 4, ‖w0 i‖ ^ 2 = vecNormSq w0 from rfl, hw_norm, mul_one]
    rw [hsm] at hbd
    have hns : ‖sC‖ ≤ u := by nlinarith [norm_nonneg sC]
    exact (Complex.abs_re_le_norm sC).trans hns
  have hM_le : ∀ x y : ℝ, x ^ 2 + (rC.re * x + tC.re * y) ^ 2 ≤ u ^ 2 * (x ^ 2 + y ^ 2) := by
    intro x y
    let e0 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
    let v : Fin 2 × Fin 4 → ℂ := (x : ℂ) • V.mulVec e0 + (y : ℂ) • U1.mulVec e0
    have he0 : vecNormSq e0 = 1 := by simp [vecNormSq, e0, Fin.sum_univ_two]
    have hVv : Vᴴ.mulVec v = (x : ℂ) • e0 := by
      simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hVV, hVU,
        Matrix.one_mulVec, Matrix.zero_mulVec, smul_zero, add_zero]
    have hUv : U1ᴴ.mulVec v = (y : ℂ) • e0 := by
      simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUV, hUU,
        Matrix.one_mulVec, Matrix.zero_mulVec, smul_zero, zero_add]
    have hPv : P32.mulVec v = 0 := by
      simp only [P32, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hVv, hUv,
        Matrix.mulVec_smul, v]; abel
    have hTv : T'.mulVec v = (x : ℂ) • V.mulVec e0 + (rC * (x : ℂ) + tC * (y : ℂ)) • U1.mulVec e0 := by
      rw [hT'_eq]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hVv, hUv, hPv,
        Matrix.mulVec_smul, smul_zero, add_zero, smul_smul, add_smul]
      rw [add_assoc]
    have horth : ∀ (α β : ℂ), vecNormSq (α • V.mulVec e0 + β • U1.mulVec e0) = ‖α‖ ^ 2 + ‖β‖ ^ 2 := fun α β => by
      apply Complex.ofReal_injective
      push_cast; rw [vecNormSq_eq_dot]
      have hcross : ∀ (M1 M2 : Matrix (Fin 2 × Fin 4) (Fin 2) ℂ),
          star (M1.mulVec e0) ⬝ᵥ M2.mulVec e0 = star e0 ⬝ᵥ (M1ᴴ * M2).mulVec e0 := fun M1 M2 => by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      have hdot : star (α • V.mulVec e0 + β • U1.mulVec e0) ⬝ᵥ (α • V.mulVec e0 + β • U1.mulVec e0) =
          (star α * α) * (star e0 ⬝ᵥ (Vᴴ * V).mulVec e0) +
          (star α * β) * (star e0 ⬝ᵥ (Vᴴ * U1).mulVec e0) +
          (star β * α) * (star e0 ⬝ᵥ (U1ᴴ * V).mulVec e0) +
          (star β * β) * (star e0 ⬝ᵥ (U1ᴴ * U1).mulVec e0) := by
        rw [star_add, star_smul, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
          dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          hcross V V, hcross V U1, hcross U1 V, hcross U1 U1]
        simp only [smul_eq_mul]; ring
      rw [hdot, hVV, hVU, hUV, hUU, Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_zero,
        mul_zero, mul_zero, add_zero, add_zero]
      have he1 : star e0 ⬝ᵥ e0 = 1 := by simp [dotProduct, e0, Fin.sum_univ_two]
      rw [he1, mul_one, mul_one]
      have hna : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hnb : star β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hna, hnb]; push_cast; rfl
    have hbd := hT'_norm v
    rw [hTv, horth, horth] at hbd
    have hre_le : (rC.re * x + tC.re * y) ^ 2 ≤ ‖rC * (x : ℂ) + tC * (y : ℂ)‖ ^ 2 := by
      have hre : (rC * (x : ℂ) + tC * (y : ℂ)).re = rC.re * x + tC.re * y := by
        simp [Complex.add_re, Complex.mul_re]
      rw [← hre]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _)
    have hxC : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hyC : ‖(y : ℂ)‖ ^ 2 = y ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hxC, hyC] at hbd
    linarith
  -- Step 6: Conclude `tStarClosed p ≤ u` via `shadowD p ≤ shadowPhi u p`!
  have hu1 : 1 ≤ u := by
    have h := hM_le 1 0
    have hnn : 0 ≤ (rC.re * 1 + tC.re * 0) ^ 2 := sq_nonneg _
    nlinarith
  have hd_gt : 1 + 4 * a < d := by
    have hdiff := shadowD_sub_one_add_fourA hp0
    have h1 : 0 < 1 - 12 * b := by unfold b depolB; linarith
    have h2 : 0 < 3 - 8 * b := by unfold b depolB; linarith
    have hpos : 0 < (1 - 12 * b) * (3 - 8 * b) / (4 * b) := by positivity
    linarith
  have hu_gt1 : 1 < u := by
    by_contra hle
    have hu_eq1 : u = 1 := le_antisymm (not_lt.mp hle) hu1
    have h1 := hM_le 1 0
    have hr0 : rC.re = 0 := by nlinarith [hu_eq1]
    have h2 := hM_le 0 1
    have ht1 : |tC.re| ≤ 1 := by
      have : tC.re ^ 2 ≤ 1 := by nlinarith [hu_eq1]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hs1 : sC.re ≤ 1 := by linarith [(abs_le.mp hs_le).2, hu_eq1]
    have ht_neg : -4 * a * tC.re ≤ 4 * a := by nlinarith [(abs_le.mp ht1).1]
    rw [hr0, mul_zero, add_zero] at haff
    linarith [haff, hs1, ht_neg, hd_gt]
  have hphi_ge : d ≤ shadowPhi u p := by
    -- From `hM_le` at `x = (√(3a/b) η) / (u^2 - 1)`, `y = (-4 a) / u^2`:
    set c_r := Real.sqrt (3 * a / b) * η
    set c_t := -4 * a
    have hcr_sq : c_r ^ 2 = 4 * a * d := by
      unfold c_r; rw [mul_pow, Real.sq_sqrt (by positivity)]
      change 3 * a / b * depolEta p ^ 2 = 4 * a * (3 * depolEta p ^ 2 / (4 * b))
      field_simp [hb.ne']
    have hu2_1 : 0 < u ^ 2 - 1 := by nlinarith
    have hu2_pos : 0 < u ^ 2 := by positivity
    -- Cauchy–Schwarz: for any `x, y`, `|rC.re x + tC.re y|^2 ≤ (u^2 - 1) x^2 + u^2 y^2`.
    -- Actually dual bound: `(c_r rC.re + c_t tC.re)^2 ≤ (c_r^2 (u^2 - 1) + c_t^2 u^2)`!
    -- Proof: plug `x = c_r`? No, plug `x = rC.re / (u^2 - 1)` and `y = tC.re / u^2` into `hM_le`!
    -- Wait: `(rC.re * (rC.re / (u^2 - 1)) + tC.re * (tC.re / u^2))^2 ≤ (u^2 - 1) (rC.re/(u^2-1))^2 + u^2 (tC.re/u^2)^2`
    -- gives `E^2 ≤ E`, hence `E := rC.re^2 / (u^2 - 1) + tC.re^2 / u^2 ≤ 1`!!
    set E := rC.re ^ 2 / (u ^ 2 - 1) + tC.re ^ 2 / u ^ 2
    have hE_le1 : E ≤ 1 := by
      have h := hM_le (rC.re / (u ^ 2 - 1)) (tC.re / u ^ 2)
      have hL : rC.re * (rC.re / (u ^ 2 - 1)) + tC.re * (tC.re / u ^ 2) = E := by unfold E; ring
      have hR : (u ^ 2 - 1) * (rC.re / (u ^ 2 - 1)) ^ 2 + u ^ 2 * (tC.re / u ^ 2) ^ 2 = E := by
        unfold E; field_simp [hu2_1.ne', hu2_pos.ne']
      have hsq : E ^ 2 ≤ E := by nlinarith [h, hL, hR]
      nlinarith [show 0 ≤ E by unfold E; positivity]
    have hcs : (c_r * rC.re + c_t * tC.re) ^ 2 ≤ (c_r ^ 2 * (u ^ 2 - 1) + c_t ^ 2 * u ^ 2) * E := by
      have hmul : 0 ≤ ((c_r ^ 2 * (u ^ 2 - 1) + c_t ^ 2 * u ^ 2) * E -
          (c_r * rC.re + c_t * tC.re) ^ 2) * ((u ^ 2 - 1) * u ^ 2) := by
        have hid : ((c_r ^ 2 * (u ^ 2 - 1) + c_t ^ 2 * u ^ 2) * E -
            (c_r * rC.re + c_t * tC.re) ^ 2) * ((u ^ 2 - 1) * u ^ 2) =
            (c_r * tC.re * (u ^ 2 - 1) - c_t * rC.re * u ^ 2) ^ 2 := by
          unfold E; field_simp [hu2_1.ne', hu2_pos.ne']; ring
        rw [hid]; exact sq_nonneg _
      have hpos : 0 < (u ^ 2 - 1) * u ^ 2 := by positivity
      nlinarith
    have hrad_eq : c_r ^ 2 * (u ^ 2 - 1) + c_t ^ 2 * u ^ 2 = (16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d := by
      rw [hcr_sq]; unfold c_t; ring
    have hsq_le : (c_r * rC.re + c_t * tC.re) ^ 2 ≤ (16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d := by
      have hnn : 0 ≤ c_r ^ 2 * (u ^ 2 - 1) + c_t ^ 2 * u ^ 2 := by positivity
      calc _ ≤ (c_r ^ 2 * (u ^ 2 - 1) + c_t ^ 2 * u ^ 2) * E := hcs
        _ ≤ (c_r ^ 2 * (u ^ 2 - 1) + c_t ^ 2 * u ^ 2) * 1 := mul_le_mul_of_nonneg_left hE_le1 hnn
        _ = _ := by rw [mul_one, hrad_eq]
    have hlin_le : c_r * rC.re + c_t * tC.re ≤ Real.sqrt ((16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d) :=
      Real.le_sqrt_of_sq_le hsq_le
    have hs_ub : sC.re ≤ u := (abs_le.mp hs_le).2
    unfold shadowPhi; dsimp only
    linarith [haff]
  -- Since `shadowPhi · p` is strictly increasing on `(1, ∞)` and `shadowPhi (tStarClosed p) p = d`, `tStarClosed p ≤ u`!
  obtain ⟨ht1, hphi_t, _⟩ := thm_shadowing_tStar_unique hp0 hp14
  by_contra hlt
  push Not at hlt
  have hmono : shadowPhi u p < shadowPhi (tStarClosed p) p := by
    unfold shadowPhi; dsimp only
    have hcoef_pos : 0 < 16 * a ^ 2 + 4 * a * d := by
      have hd_pos : 0 < d := by unfold d shadowD; positivity
      positivity
    have h1 : (16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d <
        (16 * a ^ 2 + 4 * a * d) * (tStarClosed p) ^ 2 - 4 * a * d := by
      have hsq : u ^ 2 < (tStarClosed p) ^ 2 := by nlinarith
      nlinarith
    have hnn : 0 ≤ (16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d := by
      have hd_pos : 0 < d := by unfold d shadowD; positivity
      have hu2 : 0 < u ^ 2 - 1 := by nlinarith
      have h1 : 0 < 16 * a ^ 2 * u ^ 2 := by positivity
      have h2 : 0 < 4 * a * d * (u ^ 2 - 1) := by positivity
      linarith
    linarith [Real.sqrt_lt_sqrt hnn h1]
  linarith

/-! ### Section 5: Complete Theorem 4 (`tStarInf` Identification & Near-Boundary Slope) -/

/-- Exact shadowing relaxation threshold `t_*(D_p)` defined as the infimum of operator norms
`u ≥ 0` over all Hermiticity-preserving lift pairs `(T, J)` satisfying Eq. (29). -/
def tStarInf (p : ℝ) : ℝ :=
  sInf { u : ℝ | 0 ≤ u ∧ ∃ (T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ),
    IsHermitianPreserving J ∧ SatisfiesLiftConstraints (V_depol p) T J ∧ OpNormLe T u }

/-- **Theorem 4, Part 1 (Exact complete shadowing on `[1/4, 1]`)**:
For every `p ∈ [1/4, 1]`, `tStarInf p = 1`. -/
theorem thm_shadowing_exact_closed_ge_quarter {p : ℝ} (hp14 : 1 / 4 ≤ p) (hp1 : p ≤ 1) :
    tStarInf p = 1 := by
  set S := { u : ℝ | 0 ≤ u ∧ ∃ (T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ),
    IsHermitianPreserving J ∧ SatisfiesLiftConstraints (V_depol p) T J ∧ OpNormLe T u }
  have h1_mem : (1 : ℝ) ∈ S := by
    obtain ⟨T, J, hJ, hL, hT⟩ := thm_shadowing_upper_closed_ge_quarter hp14 hp1
    exact ⟨zero_le_one, T, J, hJ, hL, hT⟩
  have hlb : ∀ u ∈ S, (1 : ℝ) ≤ u := by
    rintro u ⟨hu0, T, J, _, hL, hT⟩
    have hVTV : (V_depol p)ᴴ * T * V_depol p = 1 := by
      have h := hL.2 1
      rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, V_depol_isometry (by linarith) hp1] at h
      exact h
    exact lem_shadow_lift_norm_ge_one (V_depol_isometry (by linarith) hp1) hVTV hu0 hT
  exact le_antisymm (csInf_le ⟨1, hlb⟩ h1_mem) (le_csInf ⟨1, h1_mem⟩ hlb)

/-- The unit lift norm on the open upper end of the noise interval. -/
theorem thm_shadowing_exact_ge_quarter {p : ℝ} (hp14 : 1 / 4 ≤ p) (hp1 : p < 1) :
    tStarInf p = 1 :=
  thm_shadowing_exact_closed_ge_quarter hp14 hp1.le

/-- **Theorem 4, Part 2 (Exact closed radical form for `p ∈ (0, 1/4)`)**:
For every `p ∈ (0, 1/4)`, `tStarInf p = tStarClosed p` and `1 < tStarInf p`. -/
theorem thm_shadowing_exact_lt_quarter {p : ℝ} (hp0 : 0 < p) (hp14 : p < 1 / 4) :
    tStarInf p = tStarClosed p ∧ 1 < tStarInf p := by
  set S := { u : ℝ | 0 ≤ u ∧ ∃ (T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ),
    IsHermitianPreserving J ∧ SatisfiesLiftConstraints (V_depol p) T J ∧ OpNormLe T u }
  obtain ⟨ht1, _, _⟩ := thm_shadowing_tStar_unique hp0 hp14
  have hmem : tStarClosed p ∈ S := by
    obtain ⟨T, J, hJ, hL, hT⟩ := thm_shadowing_upper_lt_quarter hp0 hp14
    exact ⟨by linarith, T, J, hJ, hL, hT⟩
  have hlb : ∀ u ∈ S, tStarClosed p ≤ u := by
    rintro u ⟨hu0, T, J, hJ, hL, hT⟩
    exact thm_shadowing_lower_lt_quarter hp0 hp14 hu0 hJ hL hT
  have heq : tStarInf p = tStarClosed p :=
    le_antisymm (csInf_le ⟨tStarClosed p, hlb⟩ hmem) (le_csInf ⟨tStarClosed p, hmem⟩ hlb)
  exact ⟨heq, by rw [heq]; exact ht1⟩

/-- **Theorem 4, Part 2c (Exact near-boundary slope of `tStarInf`)**:
`lim_{δ → 0⁺} (tStarInf (1/4 - δ) - 1) / δ = 7 / 2`. -/
theorem thm_shadowing_exact_slope :
    Tendsto (fun δ : ℝ => (tStarInf (1 / 4 - δ) - 1) / δ) (𝓝[>] 0) (𝓝 (7 / 2)) := by
  refine thm_shadowing_slope.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with δ hδ
  rw [(thm_shadowing_exact_lt_quarter (by linarith [hδ.2]) (by linarith [hδ.1])).1]

/-- The complete shadowing threshold expressed on the unbiased observable maps. -/
theorem thm_shadowing_iff_quarter_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∃ J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsHermitianPreserving J ∧ IsUnbiasedLift (V_depol p) J ∧
        RelaxedSecondMomentBound (V_depol p) J 1) ↔ 1 / 4 ≤ p := by
  constructor
  · rintro ⟨J, hJ, hunbiased, hMoment⟩
    by_contra! hp
    obtain ⟨T, hNorm, hLift⟩ := (lem_shadow_lift_iff hJ).1 ⟨hunbiased, hMoment⟩
    have hbound := thm_shadowing_lower_lt_quarter hp0 hp zero_le_one hJ hLift hNorm
    linarith [(thm_shadowing_tStar_unique hp0 hp).1]
  · intro hp
    obtain ⟨T, J, hJ, hLift, hNorm⟩ := thm_shadowing_upper_closed_ge_quarter hp hp1
    exact ⟨J, hJ, (lem_shadow_lift_iff hJ).2 ⟨T, hNorm, hLift⟩⟩

run_cmd do
  for result in #[``thm_shadowing_exact_closed_ge_quarter, ``thm_shadowing_exact_lt_quarter,
      ``thm_shadowing_iff_quarter_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
