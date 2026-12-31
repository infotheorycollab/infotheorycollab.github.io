module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Kubo

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X]
variable {A B D : Op J} {a : J → ℂ}

def sandwich (D : Op J) (A : Op J) := D * A * D

omit [DecidableEq J] in
theorem sandwich_pos (hD : D.IsHermitian) (hA : A.PosSemidef) :
    (sandwich D A).PosSemidef := by
  simpa only [sandwich, hD.eq] using hA.mul_mul_conjTranspose_same D

omit [DecidableEq J] in
theorem sandwich_pd (hD : D.PosDef) (hA : A.PosDef) :
    (sandwich D A).PosDef := by
  simpa only [sandwich, hD.isHermitian.eq] using
    hA.conjTranspose_mul_mul_same hD.mulVec_injective

omit [DecidableEq J] in
theorem sandwich_mono (hD : D.IsHermitian) (h : A ≤ B) :
    sandwich D A ≤ sandwich D B := by
  have h' := sandwich_pos hD (Matrix.le_iff.mp h)
  rw [sandwich, Matrix.mul_sub, Matrix.sub_mul] at h'
  exact Matrix.le_iff.mpr h'

theorem sandwich_le_one (hD : D.PosSemidef) (hle : D ≤ 1) (hA : A ≤ 1) :
    sandwich D A ≤ 1 := by
  refine (sandwich_mono hD.isHermitian hA).trans ?_
  rw [sandwich, mul_one]
  exact (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hD.nonneg
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hD.nonneg).mpr hle)).trans hle

omit [DecidableEq J] in
theorem sandwich_sum (D : Op J) (M : X → Op J) :
    sandwich D (∑ x, M x) = ∑ x, sandwich D (M x) := by
  simp only [sandwich, Finset.mul_sum, Finset.sum_mul]

omit [DecidableEq J] in
theorem sandwich_fixes (hD : D.IsHermitian) (ha : D *ᵥ a = a) (A : Op J) :
    quad (sandwich D A) a = quad A a := by
  simpa only [sandwich, hD.eq, ha] using quad_pullback D A a

omit [DecidableEq J] in
theorem sandwich_trace (A B D : Op J) :
    (sandwich D A * B).trace = (A * sandwich D B).trace := by
  simp only [sandwich, Matrix.mul_assoc]
  rw [trace_mul_comm D, Matrix.mul_assoc, Matrix.mul_assoc]

theorem sandwich_feasible (hD : D.PosSemidef) (hle : D ≤ 1)
    {M : X → Op J} (hM : M ∈ feasible X J) : (sandwich D ∘ M) ∈ feasible X J := by
  refine ⟨fun x => (sandwich_pos hD.isHermitian (hM.1 x).posSemidef).nonneg, ?_⟩
  simpa only [sandwich_sum, Function.comp_def] using sandwich_le_one hD hle hM.2

theorem sandwich_risk (hD : D.IsHermitian) (ha : D *ᵥ a = a)
    (ρ : X → Op J) (w : ℝ) (p : X → ℝ) (M : X → Op J) :
    risk a ρ w p (sandwich D ∘ M) = risk a (sandwich D ∘ ρ) w p M := by
  simp only [risk, remainder_quad, Function.comp_apply, sandwich_fixes hD ha, sandwich_trace]

omit [DecidableEq J] in
theorem tensor_sandwich (D A : Op J) (n : ℕ) :
    tensor n (sandwich D A) = sandwich (tensor n D) (tensor n A) := by
  rw [sandwich, sandwich, tensor_mul, tensor_mul]

/-- Theorem 3(a), including arbitrary priors and possibly singular contractions. -/
theorem congruence_optimal (hD : D.PosSemidef) (hle : D ≤ 1) (ha : D *ᵥ a = a)
    (ρ : X → Op J) (w : ℝ) (p : X → ℝ) (n : ℕ) :
    optimal a ρ w p n ≤ optimal a (sandwich D ∘ ρ) w p n := by
  have hd := tensor_psd (n := n) hD
  have hu := tensor_mono (n := n) hD hle
  rw [tensor_one] at hu
  have hf : tensor n D *ᵥ copies n a = copies n a := by rw [tensor_vec, ha]
  obtain ⟨M, hm, he, _⟩ := optimal_attained a (sandwich D ∘ ρ) w p n
  obtain ⟨_, _, _, hk⟩ := optimal_attained a ρ w p n
  refine (hk _ (sandwich_feasible hd hu hm)).trans_eq ?_
  rw [sandwich_risk hd.isHermitian hf, ← he]
  simp only [Function.comp_def, tensor_sandwich]

theorem inverse_sandwich (D A : Op J) :
    (sandwich D A)⁻¹ = sandwich D⁻¹ A⁻¹ := by
  rw [sandwich, sandwich, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]

theorem congruence_harmonic (hD : D.PosDef) (ha : D *ᵥ a = a)
    (ρ : X → Op J) (n : ℕ) :
    harmonic a (sandwich D ∘ ρ) n = harmonic a ρ n := by
  have he : inverseSum (sandwich D ∘ ρ) n =
      sandwich (tensor n D⁻¹) (inverseSum ρ n) := by
    simp only [inverseSum, sandwich_sum, Function.comp_apply, inverse_sandwich, tensor_sandwich]
  have hf : tensor n D *ᵥ copies n a = copies n a := by rw [tensor_vec, ha]
  rw [harmonic, he, inverse_sandwich, tensor_inverse hD.inv, inv_invol hD, Q,
    sandwich_fixes (tensor_pd hD).isHermitian hf]
  rfl

theorem square_fixes (hD : D.PosDef) (h : (D * D) *ᵥ a = a) :
    D *ᵥ a = a := by
  apply (PosDef.one.add hD).mulVec_injective
  rw [add_mulVec, one_mulVec, mulVec_mulVec, h, add_mulVec, one_mulVec, add_comm]

theorem sqrt_fixes (hD : D.PosDef) (h : D *ᵥ a = a) :
    CFC.sqrt D *ᵥ a = a :=
  square_fixes (sqrt_pd hD) (by rw [CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg, h])

theorem contraction_iff (A : Op J) : ‖A‖ ≤ 1 ↔ A * Aᴴ ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_self_mul_conjTranspose A).nonneg,
    ← Matrix.star_eq_conjTranspose, CStarRing.norm_self_mul_star, ← sq, sq_le_one_iff₀ (norm_nonneg _)]

theorem fixed_product (h : A * Aᴴ ≤ 1) (ha : Aᴴ *ᵥ a = a) : (A * Aᴴ) *ᵥ a = a := by
  have k := Matrix.le_iff.mp h
  have hz : star a ⬝ᵥ (1 - A * Aᴴ) *ᵥ a = 0 := by
    have he : star a ⬝ᵥ (A * Aᴴ) *ᵥ a = star a ⬝ᵥ a := by
      have hx := quad_pullback A 1 a
      simpa only [quad, mul_one, one_mulVec, ha] using hx
    rw [sub_mulVec, dotProduct_sub, one_mulVec, he, sub_self]
  have hv := k.dotProduct_mulVec_zero_iff.mp hz
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
  exact hv.symm

theorem commute_inv_iff (hB : B.PosDef) : Commute A B⁻¹ ↔ Commute A B := by
  change A * B⁻¹ = B⁻¹ * A ↔ A * B = B * A
  rw [← hB.isUnit.mul_left_inj, ← hB.isUnit.mul_right_inj]
  have hk := mul_nonsing_inv B ((isUnit_iff_isUnit_det _).mp hB.isUnit)
  rw [Matrix.mul_assoc A, inv_mul_id hB, mul_one, Matrix.mul_assoc B⁻¹, ← Matrix.mul_assoc B B⁻¹, hk, one_mul, eq_comm]

def compatible (ρ : X → Op J) (D : Op J) :=
  ∀ x y, ρ x * D * ρ y = ρ y * D * ρ x

omit [Fintype X] in
theorem image_commutes (ρ : X → Op J) (hA : IsUnit A) :
    (∀ x y, Commute (Aᴴ * ρ x * A) (Aᴴ * ρ y * A)) ↔ compatible ρ (A * Aᴴ) := by
  unfold compatible
  refine forall_congr' fun x => forall_congr' fun y => ?_
  change _ * _ = _ * _ ↔ _
  have hk : IsUnit Aᴴ := isUnit_star.mpr hA
  conv_rhs => rw [← hk.mul_right_inj, ← hA.mul_left_inj]
  simp only [Matrix.mul_assoc]

omit [Fintype X] in
theorem positive_commutes (ρ : X → Op J) (hD : D.PosDef) :
    (∀ x y, Commute (sandwich D (ρ x)) (sandwich D (ρ y))) ↔ compatible ρ (D * D) := by
  simpa only [hD.isHermitian.eq, sandwich] using image_commutes ρ hD.isUnit

omit [Fintype X] in
/-- Theorem 3(b). A Hermitian M fixing a unit vector acts as identity
there and restricts to its orthogonal complement. -/
theorem contraction_classification (ρ : X → Op J) (a : J → ℂ) :
    (∃ A : Op J, IsUnit A ∧ ‖A‖ ≤ 1 ∧ Aᴴ *ᵥ a = a ∧
      ∀ x y, Commute (Aᴴ * ρ x * A) (Aᴴ * ρ y * A)) ↔
    ∃ M : Op J, M.PosDef ∧ M ≤ 1 ∧ M *ᵥ a = a ∧ compatible ρ M := by
  constructor
  · rintro ⟨A,hA,h₁,h₂,h₃⟩
    have h := (contraction_iff A).mp h₁
    exact ⟨A * Aᴴ, PosDef.mul_conjTranspose_self A (vecMul_injective_iff_isUnit.mpr hA),
      h, fixed_product h h₂, (image_commutes ρ hA).mp h₃⟩
  · rintro ⟨M,hM,h₁,h₂,h₃⟩
    refine ⟨CFC.sqrt M, (sqrt_pd hM).isUnit, ?_, ?_, (image_commutes _ (sqrt_pd hM).isUnit).mpr ?_⟩
    · rw [contraction_iff, sqrt_adj, CFC.sqrt_mul_sqrt_self _ hM.posSemidef.nonneg]
      exact h₁
    · rw [sqrt_adj]
      exact sqrt_fixes hM h₂
    · rw [sqrt_adj, CFC.sqrt_mul_sqrt_self _ hM.posSemidef.nonneg]
      exact h₃

theorem sandwich_cancel (hD : D.PosDef) (A : Op J) :
    sandwich D⁻¹ (sandwich D A) = A := by
  have hk := mul_nonsing_inv D ((isUnit_iff_isUnit_det _).mp hD.isUnit)
  rw [sandwich, sandwich, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_mul_id hD, one_mul,
    Matrix.mul_assoc, hk, mul_one]

theorem square_sandwich (hD : D.PosDef) : sandwich D⁻¹ (D * D) = 1 := by
  rw [sandwich, ← Matrix.mul_assoc, inv_mul_id hD, one_mul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hD.isUnit)]

/-- The three-state commutant test. -/
theorem commutant_test (hA : A.PosDef) (hB : B.PosDef) (M : Op J) :
    Commute (sandwich (CFC.sqrt A) M) (relative A B) ↔ A * M * B = B * M * A := by
  let S := CFC.sqrt A
  have hs : S.PosDef := sqrt_pd hA
  have hk := mul_nonsing_inv S ((isUnit_iff_isUnit_det _).mp hs.isUnit)
  have he : relative A B = (sandwich S⁻¹ B)⁻¹ := by
    rw [inverse_sandwich, inv_invol hs]
    rfl
  rw [he, commute_inv_iff (sandwich_pd hs.inv hB)]
  change sandwich S M * sandwich S⁻¹ B = sandwich S⁻¹ B * sandwich S M ↔ _
  rw [← hs.isUnit.mul_left_inj, ← hs.isUnit.mul_right_inj]
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hi : S⁻¹ * S = 1 := inv_mul_id hs
  simp only [sandwich, Matrix.mul_assoc, ← Matrix.mul_assoc S S⁻¹, hk,
    ← Matrix.mul_assoc S⁻¹ S, hi, one_mul, mul_one, ← Matrix.mul_assoc S S, hsq]

theorem commutant_equivalence (hA : A.PosDef) (hB : B.PosDef) (M : Op J) (a : J → ℂ) :
    let S := CFC.sqrt A
    let T := sandwich S M
    (M.PosDef ∧ M ≤ 1 ∧ M *ᵥ a = a ∧ A * M * B = B * M * A) ↔
      T.PosDef ∧ T ≤ A ∧ T *ᵥ (S⁻¹ *ᵥ a) = S *ᵥ a ∧ Commute T (relative A B) := by
  let S := CFC.sqrt A
  have hs : S.PosDef := sqrt_pd hA
  have hk := mul_nonsing_inv S ((isUnit_iff_isUnit_det _).mp hs.isUnit)
  have hi : S * S = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hu : sandwich S⁻¹ A = 1 := by
    have h := square_sandwich hs
    rw [hi] at h
    exact h
  have he : sandwich S M *ᵥ (S⁻¹ *ᵥ a) = S *ᵥ (M *ᵥ a) := by
    rw [sandwich, mulVec_mulVec, Matrix.mul_assoc, hk, mul_one, mulVec_mulVec]
  dsimp only
  rw [commutant_test hA hB, he, hs.mulVec_injective.eq_iff]
  constructor
  · rintro ⟨hM,hl,hf,hc⟩
    exact ⟨sandwich_pd hs hM, (sandwich_mono hs.isHermitian hl).trans_eq
      (by rw [sandwich, mul_one, hi]), hf, hc⟩
  · rintro ⟨hM,hl,hf,hc⟩
    have hp := sandwich_pd hs.inv hM
    have hv := sandwich_mono hs.inv.isHermitian hl
    rw [sandwich_cancel hs] at hp hv
    rw [hu] at hv
    exact ⟨hp,hv,hf,hc⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
