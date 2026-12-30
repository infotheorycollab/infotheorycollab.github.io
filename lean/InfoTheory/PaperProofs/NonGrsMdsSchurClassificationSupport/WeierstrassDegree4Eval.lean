import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.QuadricHull
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/-!
# Weierstrass Degree-4 Evaluation and Coplanarity (Lemma 3(a), (b)(i)–(ii))

Pure polynomial-algebra formalization of Lemma 3(a), (b)(i), and (b)(ii) from Appendix B:
- `psiZero`: `(1,0,0,0)` at `O_W` and `(x^2, x, y, 1)` at `(x, y)`, with coplanarity whenever
  four distinct points sum to `O_W`.
- `psiPstar`: degree-4 evaluation associated to `P_* = (x₀, 0)` and target `t = -P_*`, cut out
  projectively by the two independent quadrics `Q1Star` and `Q2Star`, with coplanarity whenever
  four distinct points sum to `t`.
-/

open scoped BigOperators
open Polynomial

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

section Helpers

/-- If a nonzero linear functional vanishes on four vectors in `F^4`, they are linearly dependent. -/
theorem not_linearIndependent_four_of_orth {F : Type*} [Field F] (v : Fin 4 → Fin 4 → F)
    (c : Fin 4 → F) (hc : c ≠ 0) (horth : ∀ i : Fin 4, ∑ j : Fin 4, c j * v i j = 0) :
    ¬ LinearIndependent F v := by
  intro hli
  have hspan : Submodule.span F (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
  let φ : (Fin 4 → F) →ₗ[F] F :=
    { toFun := fun u => ∑ j : Fin 4, c j * u j
      map_add' := fun u₁ u₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a u => by simp [Finset.mul_sum, mul_left_comm] }
  have hle : Submodule.span F (Set.range v) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact horth i
  apply hc
  funext r
  have hr : Pi.single r (1 : F) ∈ LinearMap.ker φ := hle (by rw [hspan]; trivial)
  simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hr
  exact hr

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)

/-- Linear coefficient `α(X) = a₁ X + a₃` of `W(X, Y) = Y² + α(X) Y - β(X)`. -/
noncomputable def alphaPoly : F[X] := C W.a₁ * X + C W.a₃

/-- Cubic term `β(X) = X³ + a₂ X² + a₄ X + a₆` of `W(X, Y) = Y² + α(X) Y - β(X)`. -/
noncomputable def betaPoly : F[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

@[simp] theorem eval_alphaPoly (x : F) : (alphaPoly W).eval x = W.a₁ * x + W.a₃ := by
  simp [alphaPoly]

@[simp] theorem eval_betaPoly (x : F) :
    (betaPoly W).eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  simp [betaPoly]

theorem addPolynomial_eq_eval_W (x y ℓ : F) :
    W.toAffine.addPolynomial x y ℓ =
      (WeierstrassCurve.Affine.linePolynomial x y ℓ) ^ 2 +
        alphaPoly W * WeierstrassCurve.Affine.linePolynomial x y ℓ - betaPoly W := by
  rw [WeierstrassCurve.Affine.addPolynomial, WeierstrassCurve.Affine.polynomial,
    alphaPoly, betaPoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]

/-- The chord/tangent line `y = L(x)` through two affine points `P₁, P₂` with `P₁ + P₂ = Q ≠ 0`. -/
theorem chordLine_spec {x₁ y₁ x₂ y₂ xQ yQ : F}
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂}
    {hQ : W.toAffine.Nonsingular xQ yQ}
    (hsum : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some xQ yQ hQ) :
    let ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
    let L := WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ
    L.eval x₁ = y₁ ∧ L.eval x₂ = y₂ ∧ L.eval xQ = W.toAffine.negY xQ yQ ∧
    L ^ 2 + alphaPoly W * L - betaPoly W = -((X - C x₁) * (X - C x₂) * (X - C xQ)) := by
  have hxy : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
    rintro ⟨hx, hy⟩
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy] at hsum
    exact WeierstrassCurve.Affine.Point.some_ne_zero hQ hsum.symm
  rw [WeierstrassCurve.Affine.Point.add_some hxy] at hsum
  injection hsum with hxQ hyQ
  -- `hxQ : W.toAffine.addX x₁ x₂ ℓ = xQ` and `hyQ : W.toAffine.addY x₁ x₂ y₁ ℓ = yQ`
  dsimp only
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  set L := WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [L, WeierstrassCurve.Affine.linePolynomial]
  · simp only [L, WeierstrassCurve.Affine.linePolynomial, eval_add, eval_mul, eval_sub, eval_C, eval_X]
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have heq_y := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
      subst hx; subst heq_y; ring
    · simp only [ℓ, WeierstrassCurve.Affine.slope_of_X_ne hx]
      have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      have hne' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      field_simp
      ring
  · simp only [L, WeierstrassCurve.Affine.linePolynomial, eval_add, eval_mul, eval_sub, eval_C, eval_X]
    rw [← hxQ, ← hyQ, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY_negY,
      WeierstrassCurve.Affine.negAddY]
  · rw [← addPolynomial_eq_eval_W, ← hxQ]
    exact WeierstrassCurve.Affine.addPolynomial_slope h₁.1 h₂.1 hxy

/-- Polynomial division helper: if `(X - C r) ∣ P` and `P.natDegree ≤ 1`, then `P = C c * (X - C r)`. -/
private theorem eq_C_mul_X_sub_C_of_natDegree_le_one {P : F[X]} {r : F}
    (hdeg : P.natDegree ≤ 1) (hroot : P.eval r = 0) :
    ∃ c : F, P = C c * (X - C r) := by
  have hdvd : (X - C r) ∣ P := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨Q, hQ⟩ := hdvd
  by_cases hQ0 : Q = 0
  · exact ⟨0, by simp [hQ, hQ0]⟩
  · have hdegQ : Q.natDegree = 0 := by
      have h := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ0
      rw [Polynomial.natDegree_X_sub_C, ← hQ] at h
      omega
    exact ⟨Q.coeff 0, by (conv_lhs => rw [hQ, Polynomial.eq_C_of_natDegree_eq_zero hdegQ]); ring⟩

end Helpers

/-! ### Part (a): `psiZero` and coplanarity when `P₁ + P₂ + P₃ + P₄ = 0` -/

section PartA

variable {F : Type*} [Field F] [DecidableEq F]

/-- The map `ψ₀ : W(F) → F⁴` from Lemma 3(a): `O_W ↦ (1,0,0,0)` and `(x, y) ↦ (x², x, y, 1)`. -/
def psiZero (W : WeierstrassCurve F) : W.toAffine.Point → (Fin 4 → F)
  | 0 => ![1, 0, 0, 0]
  | .some x y _ => ![x ^ 2, x, y, 1]

/-- **Lemma 3(a):** If `P₁, P₂, P₃, P₄ ∈ W(F)` are distinct with `P₁ + P₂ + P₃ + P₄ = 0`,
then `psiZero W P₁, ..., psiZero W P₄` are linearly dependent over `F`. -/
theorem psiZero_dep_of_sum_eq_zero (W : WeierstrassCurve F)
    (P₁ P₂ P₃ P₄ : W.toAffine.Point)
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h14 : P₁ ≠ P₄)
    (h23 : P₂ ≠ P₃) (h24 : P₂ ≠ P₄) (h34 : P₃ ≠ P₄)
    (hsum : P₁ + P₂ + P₃ + P₄ = 0) :
    ¬ LinearIndependent F ![psiZero W P₁, psiZero W P₂, psiZero W P₃, psiZero W P₄] := by
  -- Helper for the case where the 4th point is `0` and the first three are affine summing to `0`
  have h_one_zero : ∀ (A B C : W.toAffine.Point),
      A ≠ 0 → B ≠ 0 → C ≠ 0 → A + B + C = 0 →
      ∃ c : Fin 4 → F, c ≠ 0 ∧ c 0 = 0 ∧
        (∑ j : Fin 4, c j * psiZero W A j = 0) ∧
        (∑ j : Fin 4, c j * psiZero W B j = 0) ∧
        (∑ j : Fin 4, c j * psiZero W C j = 0) := by
    intro A B C hA hB hC hABC
    cases A with
    | zero => exact (hA rfl).elim
    | some x₁ y₁ h₁ =>
    cases B with
    | zero => exact (hB rfl).elim
    | some x₂ y₂ h₂ =>
    cases C with
    | zero => exact (hC rfl).elim
    | some x₃ y₃ h₃ =>
      have hAB : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
          -WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
        rw [eq_neg_iff_add_eq_zero]; exact hABC
      rw [WeierstrassCurve.Affine.Point.neg_some] at hAB
      obtain ⟨hL1, hL2, hL3, _⟩ := chordLine_spec W hAB
      set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
      -- Line `y - ℓ(x - x₁) - y₁ = 0`, i.e., `(-ℓ) x + 1 * y + (ℓ * x₁ - y₁) = 0`
      refine ⟨![0, -ℓ, 1, ℓ * x₁ - y₁], ?_, rfl, ?_, ?_, ?_⟩
      · intro h0; have := congrFun h0 2; simp at this
      · simp [Fin.sum_univ_four, psiZero]
      · simp only [WeierstrassCurve.Affine.linePolynomial, eval_add, eval_mul, eval_sub,
          eval_C, eval_X] at hL2
        simp [Fin.sum_univ_four, psiZero]
        linear_combination -hL2
      · simp only [WeierstrassCurve.Affine.linePolynomial, eval_add, eval_mul, eval_sub,
          eval_C, eval_X, WeierstrassCurve.Affine.negY_negY] at hL3
        simp [Fin.sum_univ_four, psiZero]
        linear_combination -hL3
  -- Case split on whether any of P₁, P₂, P₃, P₄ is `0`
  by_cases hP4 : P₄ = 0
  · subst hP4
    obtain ⟨c, hc, hc0, h1, h2, h3⟩ := h_one_zero P₁ P₂ P₃ h14 h24 h34 (by simpa using hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · simp [psiZero, Fin.sum_univ_four, hc0]
  by_cases hP3 : P₃ = 0
  · subst hP3
    obtain ⟨c, hc, hc0, h1, h2, h4⟩ := h_one_zero P₁ P₂ P₄ h13 h23 h34.symm (by
      rw [add_zero] at hsum; exact hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · exact h1
    · exact h2
    · simp [psiZero, Fin.sum_univ_four, hc0]
    · exact h4
  by_cases hP2 : P₂ = 0
  · subst hP2
    obtain ⟨c, hc, hc0, h1, h3, h4⟩ := h_one_zero P₁ P₃ P₄ h12 h23.symm h24.symm (by
      rw [add_zero] at hsum; exact hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · exact h1
    · simp [psiZero, Fin.sum_univ_four, hc0]
    · exact h3
    · exact h4
  by_cases hP1 : P₁ = 0
  · subst hP1
    obtain ⟨c, hc, hc0, h2, h3, h4⟩ := h_one_zero P₂ P₃ P₄ h12.symm h13.symm h14.symm (by
      rw [zero_add] at hsum; exact hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · simp [psiZero, Fin.sum_univ_four, hc0]
    · exact h2
    · exact h3
    · exact h4
  -- All four points are affine
  cases P₁ with
  | zero => exact (hP1 rfl).elim
  | some x₁ y₁ h₁ =>
  cases P₂ with
  | zero => exact (hP2 rfl).elim
  | some x₂ y₂ h₂ =>
  cases P₃ with
  | zero => exact (hP3 rfl).elim
  | some x₃ y₃ h₃ =>
  cases P₄ with
  | zero => exact (hP4 rfl).elim
  | some x₄ y₄ h₄ =>
    set Q := WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
    have hQ34 : WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ +
        WeierstrassCurve.Affine.Point.some x₄ y₄ h₄ = -Q := by
      rw [eq_neg_iff_add_eq_zero]
      have : Q + (WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ +
          WeierstrassCurve.Affine.Point.some x₄ y₄ h₄) = 0 := by
        simpa [Q, add_assoc] using hsum
      rw [add_comm] at this; exact this
    cases hQ : Q with
    | zero =>
      -- `P₁ = -P₂` and `P₃ = -P₄`, so `x₁ = x₂` and `x₃ = x₄`
      have hx12 : x₁ = x₂ := by
        have h12' : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
            -WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := eq_neg_of_add_eq_zero_left hQ
        rw [WeierstrassCurve.Affine.Point.neg_some] at h12'
        injection h12'
      have hx34 : x₃ = x₄ := by
        rw [hQ, ← WeierstrassCurve.Affine.Point.zero_def, neg_zero] at hQ34
        have h34' : WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ =
            -WeierstrassCurve.Affine.Point.some x₄ y₄ h₄ := eq_neg_of_add_eq_zero_left hQ34
        rw [WeierstrassCurve.Affine.Point.neg_some] at h34'
        injection h34'
      refine not_linearIndependent_four_of_orth _ ![1, -(x₁ + x₃), 0, x₁ * x₃]
        (fun h => one_ne_zero (congrFun h 0)) fun i => ?_
      fin_cases i <;> simp [Fin.sum_univ_four, psiZero, hx12, hx34] <;> ring
    | some xQ yQ hQns =>
      have h12Q : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
          WeierstrassCurve.Affine.Point.some xQ yQ hQns := hQ
      have h34Q : WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ +
          WeierstrassCurve.Affine.Point.some x₄ y₄ h₄ =
          WeierstrassCurve.Affine.Point.some xQ (W.toAffine.negY xQ yQ)
            ((WeierstrassCurve.Affine.nonsingular_neg xQ yQ).mpr hQns) := by
        simpa [WeierstrassCurve.Affine.Point.neg_some, hQ] using hQ34
      obtain ⟨hL1_1, hL1_2, hL1_Q, hW1⟩ := chordLine_spec W h12Q
      obtain ⟨hL2_3, hL2_4, hL2_Q, hW2⟩ := chordLine_spec W h34Q
      rw [WeierstrassCurve.Affine.negY_negY] at hL2_Q
      set L₁ := WeierstrassCurve.Affine.linePolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)
      set L₂ := WeierstrassCurve.Affine.linePolynomial x₃ y₃ (W.toAffine.slope x₃ x₄ y₃ y₄)
      -- Define `A(X) = -(L₁ + L₂ + α)` and `B(X) = β + L₁ * L₂`
      let A : F[X] := -(L₁ + L₂ + alphaPoly W)
      let B : F[X] := betaPoly W + L₁ * L₂
      have hA_deg : A.natDegree ≤ 1 := by
        have h1 : L₁.natDegree ≤ 1 := by
          dsimp [L₁, WeierstrassCurve.Affine.linePolynomial]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
        have h2 : L₂.natDegree ≤ 1 := by
          dsimp [L₂, WeierstrassCurve.Affine.linePolynomial]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
        have h3 : (alphaPoly W).natDegree ≤ 1 := by
          dsimp [alphaPoly]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
        dsimp [A]
        rw [natDegree_neg]
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
      have hA_root : A.eval xQ = 0 := by
        simp only [A, eval_neg, eval_add, hL1_Q, hL2_Q, eval_alphaPoly, WeierstrassCurve.Affine.negY]
        ring
      obtain ⟨c₂, hc₂⟩ := eq_C_mul_X_sub_C_of_natDegree_le_one hA_deg hA_root
      -- `A * L₁ + B = -(L₁^2 + α L₁ - β) = (X - x₁)(X - x₂)(X - xQ)`
      have hG1 : A * L₁ + B = (X - C x₁) * (X - C x₂) * (X - C xQ) := by
        have : A * L₁ + B = -(L₁ ^ 2 + alphaPoly W * L₁ - betaPoly W) := by dsimp [A, B]; ring
        rw [this, hW1, neg_neg]
      have hG2 : A * L₂ + B = (X - C x₃) * (X - C x₄) * (X - C xQ) := by
        have : A * L₂ + B = -(L₂ ^ 2 + alphaPoly W * L₂ - betaPoly W) := by dsimp [A, B]; ring
        rw [this, hW2, neg_neg]
      have hB_root : B.eval xQ = 0 := by
        have h1 := congrArg (eval xQ) hG1
        simp only [eval_add, eval_mul, hA_root, zero_mul, zero_add, eval_sub, eval_X, eval_C,
          sub_self, mul_zero] at h1
        exact h1
      obtain ⟨B', hB'⟩ := Polynomial.dvd_iff_isRoot.mpr hB_root
      -- Show `B'` is monic of degree 2, i.e., `B' = X^2 + C c₁ * X + C c₃`
      have hB_deg : B.natDegree ≤ 3 ∧ B.coeff 3 = 1 := by
        have h1 : L₁.natDegree ≤ 1 := by
          dsimp [L₁, WeierstrassCurve.Affine.linePolynomial]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
        have h2 : L₂.natDegree ≤ 1 := by
          dsimp [L₂, WeierstrassCurve.Affine.linePolynomial]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
        have hL12_deg : (L₁ * L₂).natDegree ≤ 2 := (natDegree_mul_le).trans (by omega)
        have hbeta_deg : (betaPoly W).natDegree ≤ 3 := by
          dsimp [betaPoly]
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp))))
            ((natDegree_mul_le).trans (by simp)))) (by simp))
        refine ⟨(natDegree_add_le _ _).trans (max_le hbeta_deg (by omega)), ?_⟩
        show (betaPoly W + L₁ * L₂).coeff 3 = 1
        rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : (L₁ * L₂).natDegree < 3), add_zero]
        dsimp [betaPoly]
        simp [coeff_X_pow]
      have hB'_deg : B'.natDegree = 2 ∧ B'.coeff 2 = 1 := by
        have hB'0 : B' ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hB'; have := hB_deg.2; rw [hB', coeff_zero] at this; exact one_ne_zero this.symm
        have hdeg_mul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero xQ) hB'0
        rw [Polynomial.natDegree_X_sub_C, ← hB'] at hdeg_mul
        have hB_natdeg3 : B.natDegree = 3 := le_antisymm hB_deg.1 (le_natDegree_of_ne_zero (by rw [hB_deg.2]; exact one_ne_zero))
        have hd2 : B'.natDegree = 2 := by omega
        refine ⟨hd2, ?_⟩
        have hlc := congrArg Polynomial.leadingCoeff hB'
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul] at hlc
        rw [Polynomial.leadingCoeff, hB_natdeg3, hB_deg.2, Polynomial.leadingCoeff, hd2] at hlc
        exact hlc.symm
      set c₁ := B'.coeff 1
      set c₃ := B'.coeff 0
      have hB'_eq : B' = X ^ 2 + C c₁ * X + C c₃ := by
        ext n
        rcases n with _ | _ | _ | n
        · simp [c₃]
        · simp [c₁]
        · simp [hB'_deg.2]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : B'.natDegree < n + 3)]
          simp [coeff_X_pow, coeff_C_mul_X, coeff_C]
      -- Cancel `(X - C xQ)` from `hG1` and `hG2`
      have hcancel1 : C c₂ * L₁ + B' = (X - C x₁) * (X - C x₂) := by
        apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero xQ)
        have h1 : (X - C xQ) * (C c₂ * L₁ + B') = A * L₁ + B := by
          rw [hc₂, hB']; ring
        rw [h1, hG1]; ring
      have hcancel2 : C c₂ * L₂ + B' = (X - C x₃) * (X - C x₄) := by
        apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero xQ)
        have h2 : (X - C xQ) * (C c₂ * L₂ + B') = A * L₂ + B := by
          rw [hc₂, hB']; ring
        rw [h2, hG2]; ring
      -- The nonzero form `v₀ + c₁ v₁ + c₂ v₂ + c₃ v₃` vanishes at all four `psiZero W P_i`
      refine not_linearIndependent_four_of_orth _ ![1, c₁, c₂, c₃]
        (fun h => one_ne_zero (congrFun h 0)) fun i => ?_
      fin_cases i
      · have he := congrArg (eval x₁) hcancel1
        simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, hL1_1,
          hB'_eq, eval_pow] at he
        simp [Fin.sum_univ_four, psiZero]; linear_combination he
      · have he := congrArg (eval x₂) hcancel1
        simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, hL1_2,
          hB'_eq, eval_pow] at he
        simp [Fin.sum_univ_four, psiZero]; linear_combination he
      · have he := congrArg (eval x₃) hcancel2
        simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, hL2_3,
          hB'_eq, eval_pow] at he
        simp [Fin.sum_univ_four, psiZero]; linear_combination he
      · have he := congrArg (eval x₄) hcancel2
        simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, hL2_4,
          hB'_eq, eval_pow] at he
        simp [Fin.sum_univ_four, psiZero]; linear_combination he

end PartA

/-! ### Part (b)(i)–(ii): `psiPstar`, quadrics `Q1Star, Q2Star`, and coplanarity -/

section PartB

variable {F : Type*} [Field F] [DecidableEq F]

/-- Quotient quadratic coefficients `u = x₀ + a₂` and `v = x₀² + a₂ x₀ + a₄` such that
`β(X) = (X - x₀)(X² + u X + v)` when `(x₀, 0)` lies on `W`. -/
def qCoeffU (W : WeierstrassCurve F) (x₀ : F) : F := x₀ + W.a₂
def qCoeffV (W : WeierstrassCurve F) (x₀ : F) : F := x₀ ^ 2 + W.a₂ * x₀ + W.a₄

/-- The quotient quadratic polynomial `q(X) = X² + u X + v`. -/
noncomputable def qPoly (W : WeierstrassCurve F) (x₀ : F) : F[X] :=
  X ^ 2 + C (qCoeffU W x₀) * X + C (qCoeffV W x₀)

@[simp] theorem eval_qPoly (W : WeierstrassCurve F) (x₀ x : F) :
    (qPoly W x₀).eval x = x ^ 2 + qCoeffU W x₀ * x + qCoeffV W x₀ := by
  simp [qPoly]

theorem betaPoly_eq_factor (W : WeierstrassCurve F) {x₀ : F} (heq : W.toAffine.Equation x₀ 0) :
    betaPoly W = (X - C x₀) * qPoly W x₀ := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  dsimp [WeierstrassCurve.toAffine] at heq
  have ha6 : W.a₆ = -(x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀) := by linear_combination -heq
  dsimp [betaPoly, qPoly, qCoeffU, qCoeffV]
  rw [ha6]
  simp only [map_neg, map_add, map_mul, map_pow]
  ring

/-- Smoothness at `P_* = (x₀, 0)` means `α(x₀)` and `q(x₀)` do not both vanish. -/
theorem alpha_or_q_ne_zero (W : WeierstrassCurve F) {x₀ : F}
    (hPstar : W.toAffine.Nonsingular x₀ 0) :
    W.a₁ * x₀ + W.a₃ ≠ 0 ∨ (qPoly W x₀).eval x₀ ≠ 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hPstar
  rcases hPstar.2 with hx | hy
  · right
    intro hq0
    apply hx
    simp only [eval_qPoly, qCoeffU, qCoeffV] at hq0
    linear_combination -hq0
  · left
    intro ha0
    apply hy
    linear_combination ha0

/-- The target point `t = -P_* = -(x₀, 0)`. -/
def targetPoint (W : WeierstrassCurve F) (x₀ : F) (hPstar : W.toAffine.Nonsingular x₀ 0) :
    W.toAffine.Point :=
  -(WeierstrassCurve.Affine.Point.some x₀ 0 hPstar)

/-- The map `ψ_{P_*} : W(F) → F⁴` from Lemma 3(b). -/
def psiPstar (W : WeierstrassCurve F) (x₀ : F) (hPstar : W.toAffine.Nonsingular x₀ 0)
    (P : W.toAffine.Point) : Fin 4 → F :=
  match P with
  | 0 => ![1, 0, 0, 0]
  | .some x y h =>
    if WeierstrassCurve.Affine.Point.some x y h = targetPoint W x₀ hPstar then
      ![0, 0, 1, 0]
    else if x = x₀ then
      ![0, 1, (x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀) / (W.a₁ * x₀ + W.a₃), x₀]
    else
      ![y, 1, y / (x - x₀), x]

@[simp] theorem psiPstar_zero (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0) :
    psiPstar W x₀ hPstar 0 = ![1, 0, 0, 0] := rfl

@[simp] theorem psiPstar_target (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0) :
    psiPstar W x₀ hPstar (targetPoint W x₀ hPstar) = ![0, 0, 1, 0] := by
  simp [psiPstar, targetPoint]

theorem psiPstar_some_of_ne (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0) {x y : F} (h : W.toAffine.Nonsingular x y)
    (hx : x ≠ x₀) :
    psiPstar W x₀ hPstar (.some x y h) = ![y, 1, y / (x - x₀), x] := by
  have hnt : WeierstrassCurve.Affine.Point.some x y h ≠ targetPoint W x₀ hPstar := by
    intro heq
    simp only [targetPoint, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq] at heq
    exact hx heq.1
  simp [psiPstar, hnt, hx]

theorem psiPstar_Pstar_of_ne (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0)
    (hne : WeierstrassCurve.Affine.Point.some x₀ 0 hPstar ≠ targetPoint W x₀ hPstar) :
    psiPstar W x₀ hPstar (.some x₀ 0 hPstar) =
      ![0, 1, (x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀) / (W.a₁ * x₀ + W.a₃), x₀] := by
  simp [psiPstar, hne]

/-- The first defining quadric `Q₁*(v) = v₀ v₁ - v₂ v₃ + x₀ v₁ v₂`. -/
def Q1Star (W : WeierstrassCurve F) (x₀ : F) : Quadric F 4 := fun m =>
  match m.1 with
  | (0, 1) => 1
  | (1, 2) => x₀
  | (2, 3) => -1
  | _ => 0

/-- The second defining quadric
`Q₂*(v) = v₀ v₂ + a₁ v₂ v₃ + a₃ v₁ v₂ - v₃² - u v₁ v₃ - v v₁²`. -/
def Q2Star (W : WeierstrassCurve F) (x₀ : F) : Quadric F 4 := fun m =>
  match m.1 with
  | (0, 2) => 1
  | (2, 3) => W.a₁
  | (1, 2) => W.a₃
  | (3, 3) => -1
  | (1, 3) => -qCoeffU W x₀
  | (1, 1) => -qCoeffV W x₀
  | _ => 0

private theorem sum_quadraticMonomial_four {R : Type*} [AddCommMonoid R]
    (f : QuadraticMonomial 4 → R) :
    ∑ m : QuadraticMonomial 4, f m =
      f ⟨(0, 0), by decide⟩ + f ⟨(0, 1), by decide⟩ + f ⟨(0, 2), by decide⟩ +
      f ⟨(0, 3), by decide⟩ + f ⟨(1, 1), by decide⟩ + f ⟨(1, 2), by decide⟩ +
      f ⟨(1, 3), by decide⟩ + f ⟨(2, 2), by decide⟩ + f ⟨(2, 3), by decide⟩ +
      f ⟨(3, 3), by decide⟩ := by
  let L : List (QuadraticMonomial 4) :=
    [⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
     ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 2), by decide⟩,
     ⟨(2, 3), by decide⟩, ⟨(3, 3), by decide⟩]
  have hnodup : L.Nodup := by decide
  have huniv : (Finset.univ : Finset (QuadraticMonomial 4)) = L.toFinset := by
    ext ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | (simp [L]; done) | exact absurd hab (by decide)
  rw [huniv, List.sum_toFinset _ hnodup]
  simp [L, add_assoc]

theorem evalQuadric_Q1Star (W : WeierstrassCurve F) (x₀ : F) (v : Fin 4 → F) :
    evalQuadric (Q1Star W x₀) v = v 0 * v 1 - v 2 * (v 3 - x₀ * v 1) := by
  simp only [evalQuadric, sum_quadraticMonomial_four, Q1Star]
  ring

theorem evalQuadric_Q2Star (W : WeierstrassCurve F) (x₀ : F) (v : Fin 4 → F) :
    evalQuadric (Q2Star W x₀) v =
      v 0 * v 2 + (W.a₁ * v 3 + W.a₃ * v 1) * v 2 -
        (v 3 ^ 2 + qCoeffU W x₀ * v 3 * v 1 + qCoeffV W x₀ * v 1 ^ 2) := by
  simp only [evalQuadric, sum_quadraticMonomial_four, Q2Star]
  ring

/-- `Q1Star` and `Q2Star` are linearly independent over `F`. -/
theorem Q1Star_Q2Star_li (W : WeierstrassCurve F) (x₀ : F) :
    LinearIndependent F ![Q1Star W x₀, Q2Star W x₀] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h01 := congrFun hc ⟨(0, 1), by decide⟩
  have h02 := congrFun hc ⟨(0, 2), by decide⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Q1Star, Q2Star] at h01 h02
  fin_cases i
  · simpa using h01
  · simpa using h02

theorem psiPstar_ne_zero (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0) (P : W.toAffine.Point) :
    psiPstar W x₀ hPstar P ≠ 0 := by
  cases P with
  | zero => intro h; exact one_ne_zero (congrFun h 0)
  | some x y h =>
    dsimp [psiPstar]
    split_ifs
    · intro h0; exact one_ne_zero (congrFun h0 2)
    · intro h0; exact one_ne_zero (congrFun h0 1)
    · intro h0; exact one_ne_zero (congrFun h0 1)

theorem evalQuadric_Q1Star_psiPstar (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0) (P : W.toAffine.Point) :
    evalQuadric (Q1Star W x₀) (psiPstar W x₀ hPstar P) = 0 := by
  rw [evalQuadric_Q1Star]
  cases P with
  | zero => simp [psiPstar]
  | some x y h =>
    dsimp [psiPstar]
    split_ifs with ht hx
    · simp
    · simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
      simp; field_simp; ring

theorem evalQuadric_Q2Star_psiPstar (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0) (P : W.toAffine.Point) :
    evalQuadric (Q2Star W x₀) (psiPstar W x₀ hPstar P) = 0 := by
  rw [evalQuadric_Q2Star]
  cases P with
  | zero => simp [psiPstar]
  | some x y h =>
    dsimp [psiPstar]
    split_ifs with ht hx
    · simp
    · have hαne : W.a₁ * x₀ + W.a₃ ≠ 0 := by
        intro hα0
        apply ht
        have hy : y = 0 := by
          rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 hPstar.1 hx with rfl | hy
          · rfl
          · simp only [WeierstrassCurve.Affine.negY] at hy; dsimp [WeierstrassCurve.toAffine] at hy
            linear_combination hy - hα0
        rcases hx.symm with rfl; rcases hy.symm with rfl
        simp only [targetPoint, WeierstrassCurve.Affine.Point.neg_some,
          WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, true_and]
        dsimp [WeierstrassCurve.toAffine]; linear_combination hα0
      simp; field_simp; ring
    · have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
      have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
      dsimp [WeierstrassCurve.toAffine] at heq
      have hfac := congrArg (eval x) (betaPoly_eq_factor W hPstar.1)
      simp only [eval_betaPoly, eval_mul, eval_sub, eval_X, eval_C, eval_qPoly] at hfac
      simp; field_simp
      linear_combination heq + hfac

/-- **Lemma 3(b)(i) (injectivity up to scaling):** Distinct points of `W(F)` map to
non-proportional vectors under `psiPstar`. -/
theorem psiPstar_not_proportional (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0) {P Q : W.toAffine.Point} {c : F} (hc : c ≠ 0)
    (h : psiPstar W x₀ hPstar P = c • psiPstar W x₀ hPstar Q) : P = Q := by
  have h1_zero : ∀ R : W.toAffine.Point, psiPstar W x₀ hPstar R 1 = 0 ↔
      R = 0 ∨ R = targetPoint W x₀ hPstar := by
    intro R; cases R with
    | zero => simp [psiPstar, WeierstrassCurve.Affine.Point.zero_def]
    | some x y hR =>
      dsimp [psiPstar]; split_ifs with ht hx
      · simp [ht]
      · simp [ht, WeierstrassCurve.Affine.Point.some_ne_zero]
      · simp [ht, WeierstrassCurve.Affine.Point.some_ne_zero]
  by_cases hP1 : psiPstar W x₀ hPstar P 1 = 0
  · have hQ1 : psiPstar W x₀ hPstar Q 1 = 0 := by
      have := congrFun h 1; simp only [hP1, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hc
    rcases (h1_zero P).mp hP1 with rfl | rfl <;> rcases (h1_zero Q).mp hQ1 with rfl | rfl
    · rfl
    · exfalso; have := congrFun h 0; simp [psiPstar_target] at this
    · exfalso; have := congrFun h 2; simp [psiPstar_target] at this
    · rfl
  · have hQ1 : psiPstar W x₀ hPstar Q 1 ≠ 0 := fun h0 => by
      have := congrFun h 1; simp [h0] at this; exact hP1 this
    have hP_ne : P ≠ 0 ∧ P ≠ targetPoint W x₀ hPstar :=
      ⟨fun h0 => hP1 ((h1_zero P).mpr (Or.inl h0)), fun ht => hP1 ((h1_zero P).mpr (Or.inr ht))⟩
    have hQ_ne : Q ≠ 0 ∧ Q ≠ targetPoint W x₀ hPstar :=
      ⟨fun h0 => hQ1 ((h1_zero Q).mpr (Or.inl h0)), fun ht => hQ1 ((h1_zero Q).mpr (Or.inr ht))⟩
    cases P with
    | zero => exact (hP_ne.1 rfl).elim
    | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact (hQ_ne.1 rfl).elim
    | some x₂ y₂ h₂ =>
      have hv1 : ∀ {x y : F} (h' : W.toAffine.Nonsingular x y),
          WeierstrassCurve.Affine.Point.some x y h' ≠ targetPoint W x₀ hPstar →
          psiPstar W x₀ hPstar (.some x y h') 1 = 1 ∧
          psiPstar W x₀ hPstar (.some x y h') 3 = x ∧
          psiPstar W x₀ hPstar (.some x y h') 0 = y := by
        intro x y h' hnt
        dsimp [psiPstar]; rw [ite_eq_right hnt]; split_ifs with hx
        · have hy : y = 0 := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h'.1 hPstar.1 hx with rfl | hy
            · rfl
            · exfalso; apply hnt; rcases hx.symm with rfl; rcases hy.symm with rfl
              rw [targetPoint, WeierstrassCurve.Affine.Point.neg_some]
          simp [hx, hy]
        · simp
      obtain ⟨hP_1, hP_3, hP_0⟩ := hv1 h₁ hP_ne.2
      obtain ⟨hQ_1, hQ_3, hQ_0⟩ := hv1 h₂ hQ_ne.2
      have hc1 : c = 1 := by
        have := congrFun h 1; simp [hP_1, hQ_1] at this; exact this.symm
      subst hc1
      have hx : x₁ = x₂ := by have := congrFun h 3; simpa [hP_3, hQ_3] using this
      have hy : y₁ = y₂ := by have := congrFun h 0; simpa [hP_0, hQ_0] using this
      subst hx; subst hy; rfl

/-- **Lemma 3(b)(i) (exact quadric zero locus):** For a smooth (elliptic) Weierstrass curve `W`,
the cone over `psiPstar(W(F))` is the exact common zero locus in `F⁴ \ {0}` of `Q1Star` and `Q2Star`. -/
theorem psiPstar_quadrics_iff (W : WeierstrassCurve F) [W.IsElliptic] (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0) (v : Fin 4 → F) (hv : v ≠ 0) :
    (evalQuadric (Q1Star W x₀) v = 0 ∧ evalQuadric (Q2Star W x₀) v = 0) ↔
      ∃ (P : W.toAffine.Point) (c : F), c ≠ 0 ∧ v = c • psiPstar W x₀ hPstar P := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [evalQuadric_Q1Star] at h1
    rw [evalQuadric_Q2Star] at h2
    by_cases hv1 : v 1 = 0
    · rw [hv1] at h1 h2
      have h23 : v 2 * v 3 = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp h23 with hv2 | hv3
      · have hv3' : v 3 = 0 := by
          have : v 3 ^ 2 = 0 := by rw [hv2] at h2; linear_combination -h2
          exact sq_eq_zero_iff.mp this
        have hv0 : v 0 ≠ 0 := by
          intro h0; apply hv; funext i; fin_cases i <;> assumption
        refine ⟨0, v 0, hv0, ?_⟩
        funext i; fin_cases i <;> simp [psiPstar, hv1, hv2, hv3']
      · have h02 : v 0 * v 2 = 0 := by rw [hv3] at h2; linear_combination h2
        rcases mul_eq_zero.mp h02 with hv0 | hv2
        · have hv2' : v 2 ≠ 0 := by
            intro h2'; apply hv; funext i; fin_cases i <;> assumption
          refine ⟨targetPoint W x₀ hPstar, v 2, hv2', ?_⟩
          funext i; fin_cases i <;> simp [psiPstar_target, hv0, hv1, hv3]
        · have hv0' : v 0 ≠ 0 := by
            intro h0'; apply hv; funext i; fin_cases i <;> assumption
          refine ⟨0, v 0, hv0', ?_⟩
          funext i; fin_cases i <;> simp [psiPstar, hv1, hv2, hv3]
    · -- `v 1 ≠ 0`: scale by `v 1`
      let x := v 3 / v 1
      let y := v 0 / v 1
      let w := v 2 / v 1
      have hw1 : y = w * (x - x₀) := by
        dsimp [x, y, w]; field_simp; linear_combination h1
      have hw2 : y * w + (W.a₁ * x + W.a₃) * w - (x ^ 2 + qCoeffU W x₀ * x + qCoeffV W x₀) = 0 := by
        dsimp [x, y, w]; field_simp; linear_combination h2
      by_cases hx : x ≠ x₀
      · have hw_eq : w = y / (x - x₀) := by
          rw [hw1]; field_simp [sub_ne_zero.mpr hx]
        have heq_W : W.toAffine.Equation x y := by
          rw [WeierstrassCurve.Affine.equation_iff]
          dsimp [WeierstrassCurve.toAffine]
          have hfac := congrArg (eval x) (betaPoly_eq_factor W hPstar.1)
          simp only [eval_betaPoly, eval_mul, eval_sub, eval_X, eval_C, eval_qPoly] at hfac
          have hmul : (x - x₀) * (y * w + (W.a₁ * x + W.a₃) * w -
              (x ^ 2 + qCoeffU W x₀ * x + qCoeffV W x₀)) = 0 := by rw [hw2, mul_zero]
          have hxw : (x - x₀) * w = y := by rw [hw1]; ring
          linear_combination hmul - hfac - (y + W.a₁ * x + W.a₃) * hxw
        have hns : W.toAffine.Nonsingular x y := W.toAffine.equation_iff_nonsingular.mp heq_W
        refine ⟨.some x y hns, v 1, hv1, ?_⟩
        rw [psiPstar_some_of_ne W x₀ hPstar hns hx]
        funext i; fin_cases i
        · simp [y, mul_div_cancel₀ _ hv1]
        · simp
        · simp [← hw_eq, w, mul_div_cancel₀ _ hv1]
        · simp [x, mul_div_cancel₀ _ hv1]
      · push_neg at hx
        have hy0 : y = 0 := by rw [hw1, hx, sub_self, mul_zero]
        have hαw : (W.a₁ * x₀ + W.a₃) * w = x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀ := by
          rw [hy0, hx] at hw2; linear_combination hw2
        have hαne : W.a₁ * x₀ + W.a₃ ≠ 0 := by
          intro hα0
          rw [hα0, zero_mul] at hαw
          rcases alpha_or_q_ne_zero W hPstar with hα | hq
          · exact hα hα0
          · simp only [eval_qPoly] at hq; exact hq hαw.symm
        have hne_t : WeierstrassCurve.Affine.Point.some x₀ 0 hPstar ≠ targetPoint W x₀ hPstar := by
          intro heq
          simp only [targetPoint, WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY] at heq
          dsimp [WeierstrassCurve.toAffine] at heq
          apply hαne; linear_combination heq.2
        have hw_eq : w = (x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀) / (W.a₁ * x₀ + W.a₃) := by
          rw [eq_div_iff hαne, mul_comm]; exact hαw
        refine ⟨.some x₀ 0 hPstar, v 1, hv1, ?_⟩
        rw [psiPstar_Pstar_of_ne W x₀ hPstar hne_t]
        funext i; fin_cases i
        · have : v 0 = 0 := by
            have := congrArg (v 1 * ·) hy0
            simpa [y, mul_div_cancel₀ _ hv1] using this
          simp [this]
        · simp
        · simp [← hw_eq, w, mul_div_cancel₀ _ hv1]
        · have : v 3 = v 1 * x₀ := by
            have := congrArg (v 1 * ·) hx
            simpa [x, mul_div_cancel₀ _ hv1] using this
          simp [this]
  · rintro ⟨P, c, _, rfl⟩
    have hscale : ∀ (Q : Quadric F 4), evalQuadric Q (c • psiPstar W x₀ hPstar P) =
        c ^ 2 * evalQuadric Q (psiPstar W x₀ hPstar P) := fun Q => by
      simp only [evalQuadric, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hscale, hscale, evalQuadric_Q1Star_psiPstar, evalQuadric_Q2Star_psiPstar, mul_zero]
    exact ⟨rfl, rfl⟩

/-- Helper for Subcase B2: `P₁, P₂, P₃` distinct affine points with `P₁ + P₂ + P₃ = t = -P_*`
and none of them equal to `t`. Produces a nonzero form `c₁ v₁ + c₂ v₂ + c₃ v₃` (so vanishing at
`psiPstar 0 = ![1,0,0,0]`) that vanishes at `psiPstar P₁, psiPstar P₂, psiPstar P₃`. -/
private theorem subcase_B2_form (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0)
    (P₁ P₂ P₃ : W.toAffine.Point)
    (h1ne0 : P₁ ≠ 0) (h2ne0 : P₂ ≠ 0) (h3ne0 : P₃ ≠ 0)
    (h1net : P₁ ≠ targetPoint W x₀ hPstar) (h2net : P₂ ≠ targetPoint W x₀ hPstar)
    (h3net : P₃ ≠ targetPoint W x₀ hPstar)
    (h1neP : P₁ ≠ .some x₀ 0 hPstar) (h2neP : P₂ ≠ .some x₀ 0 hPstar)
    (hsum : P₁ + P₂ + P₃ = targetPoint W x₀ hPstar) :
    ∃ c : Fin 4 → F, c ≠ 0 ∧ c 0 = 0 ∧
      (∑ j : Fin 4, c j * psiPstar W x₀ hPstar P₁ j = 0) ∧
      (∑ j : Fin 4, c j * psiPstar W x₀ hPstar P₂ j = 0) ∧
      (∑ j : Fin 4, c j * psiPstar W x₀ hPstar P₃ j = 0) := by
  cases P₁ with
  | zero => exact (h1ne0 rfl).elim
  | some x₁ y₁ h₁ =>
  cases P₂ with
  | zero => exact (h2ne0 rfl).elim
  | some x₂ y₂ h₂ =>
  cases P₃ with
  | zero => exact (h3ne0 rfl).elim
  | some x₃ y₃ h₃ =>
    have hx1 : x₁ ≠ x₀ := by
      intro hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 hPstar.1 hx with rfl | hy
      · exact h1neP (by subst hx; rfl)
      · exact h1net (by rcases hx.symm with rfl; rcases hy.symm with rfl; rw [targetPoint, WeierstrassCurve.Affine.Point.neg_some])
    have hx2 : x₂ ≠ x₀ := by
      intro hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₂.1 hPstar.1 hx with rfl | hy
      · exact h2neP (by subst hx; rfl)
      · exact h2net (by rcases hx.symm with rfl; rcases hy.symm with rfl; rw [targetPoint, WeierstrassCurve.Affine.Point.neg_some])
    set Q := WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
    have hQne0 : Q ≠ 0 := by
      intro hQ0; rw [hQ0, zero_add] at hsum; exact h3net hsum
    cases hQ : Q with
    | zero => exact (hQne0 hQ).elim
    | some xQ yQ hQns =>
      obtain ⟨hL1_1, hL1_2, hL1_Q, hW1⟩ := chordLine_spec W hQ
      -- `P₃ + P_* = -Q`
      have h3P : WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ +
          WeierstrassCurve.Affine.Point.some x₀ 0 hPstar =
          -WeierstrassCurve.Affine.Point.some xQ yQ hQns := by
        rw [eq_neg_iff_add_eq_zero, ← hQ]
        have : Q + WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ +
            WeierstrassCurve.Affine.Point.some x₀ 0 hPstar = 0 := by
          rw [hsum, targetPoint, neg_add_cancel]
        simpa [add_comm, add_left_comm, add_assoc] using this
      rw [WeierstrassCurve.Affine.Point.neg_some] at h3P
      -- Use `P_* + P₃ = -Q` so `linePolynomial x₀ 0 m₂ = C m₂ * (X - C x₀)` directly!
      rw [add_comm] at h3P
      obtain ⟨hL2_0, hL2_3, hL2_Q, hW2⟩ := chordLine_spec W h3P
      rw [WeierstrassCurve.Affine.negY_negY] at hL2_Q
      set L₁ := WeierstrassCurve.Affine.linePolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)
      set m₂ := W.toAffine.slope x₀ x₃ 0 y₃
      set L₂ := WeierstrassCurve.Affine.linePolynomial x₀ 0 m₂
      have hL2_eq : L₂ = C m₂ * (X - C x₀) := by
        simp [L₂, WeierstrassCurve.Affine.linePolynomial]
      let A : F[X] := -(L₁ + L₂ + alphaPoly W)
      let B : F[X] := betaPoly W + L₁ * L₂
      have hA_deg : A.natDegree ≤ 1 := by
        have h1 : L₁.natDegree ≤ 1 := by
          dsimp [L₁, WeierstrassCurve.Affine.linePolynomial]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
        have h2 : L₂.natDegree ≤ 1 := by
          rw [hL2_eq]; exact (natDegree_mul_le).trans (by simp)
        have h3 : (alphaPoly W).natDegree ≤ 1 := by
          dsimp [alphaPoly]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
        dsimp [A]; rw [natDegree_neg]
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
      have hA_root : A.eval xQ = 0 := by
        simp only [A, eval_neg, eval_add, hL1_Q, hL2_Q, eval_alphaPoly, WeierstrassCurve.Affine.negY]
        ring
      obtain ⟨c₂, hc₂⟩ := eq_C_mul_X_sub_C_of_natDegree_le_one hA_deg hA_root
      have hG1 : A * L₁ + B = (X - C x₁) * (X - C x₂) * (X - C xQ) := by
        have : A * L₁ + B = -(L₁ ^ 2 + alphaPoly W * L₁ - betaPoly W) := by dsimp [A, B]; ring
        rw [this, hW1, neg_neg]
      have hG2 : A * L₂ + B = (X - C x₀) * (X - C x₃) * (X - C xQ) := by
        have : A * L₂ + B = -(L₂ ^ 2 + alphaPoly W * L₂ - betaPoly W) := by dsimp [A, B]; ring
        rw [this, hW2, neg_neg]
      -- Show `(X - C xQ) * (X - C x₀) ∣ B`
      have hB_dvd : (X - C xQ) * (X - C x₀) ∣ B := by
        have hB_eq : B = (X - C x₀) * (X - C x₃) * (X - C xQ) - A * L₂ := by
          linear_combination hG2
        rw [hB_eq, hc₂, hL2_eq]
        exact ⟨(X - C x₃) - C (c₂ * m₂), by simp only [map_mul]; ring⟩
      obtain ⟨B₁, hB₁⟩ := hB_dvd
      -- `B` has degree 3 and leading coeff 1, so `B₁ = X + C c₁`
      have hB_deg : B.natDegree = 3 ∧ B.coeff 3 = 1 := by
        have h1 : L₁.natDegree ≤ 1 := by
          dsimp [L₁, WeierstrassCurve.Affine.linePolynomial]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
        have h2 : L₂.natDegree ≤ 1 := by
          rw [hL2_eq]; exact (natDegree_mul_le).trans (by simp)
        have hL12_deg : (L₁ * L₂).natDegree ≤ 2 := (natDegree_mul_le).trans (by omega)
        have hbeta_deg : (betaPoly W).natDegree ≤ 3 := by
          dsimp [betaPoly]
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp))))
            ((natDegree_mul_le).trans (by simp)))) (by simp))
        have hc3 : B.coeff 3 = 1 := by
          show (betaPoly W + L₁ * L₂).coeff 3 = 1
          rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : (L₁ * L₂).natDegree < 3), add_zero]
          dsimp [betaPoly]; simp [coeff_X_pow]
        exact ⟨le_antisymm ((natDegree_add_le _ _).trans (max_le hbeta_deg (by omega)))
          (le_natDegree_of_ne_zero (by rw [hc3]; exact one_ne_zero)), hc3⟩
      have hB₁_eq : ∃ c₁ : F, B₁ = X + C c₁ := by
        have hB₁0 : B₁ ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hB₁; have := hB_deg.2; rw [hB₁, coeff_zero] at this
          exact one_ne_zero this.symm
        have hmul_ne : (X - C xQ) * (X - C x₀) ≠ 0 :=
          mul_ne_zero (X_sub_C_ne_zero xQ) (X_sub_C_ne_zero x₀)
        have hdeg_f : ((X - C xQ) * (X - C x₀)).natDegree = 2 := by
          rw [natDegree_mul (X_sub_C_ne_zero xQ) (X_sub_C_ne_zero x₀), natDegree_X_sub_C, natDegree_X_sub_C]
        have hdeg_mul := natDegree_mul hmul_ne hB₁0
        rw [hdeg_f, ← hB₁, hB_deg.1] at hdeg_mul
        have hd1 : B₁.natDegree = 1 := by omega
        have hlc := congrArg Polynomial.leadingCoeff hB₁
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_X_sub_C, leadingCoeff_X_sub_C,
          one_mul, one_mul, leadingCoeff, hB_deg.1, hB_deg.2, leadingCoeff, hd1] at hlc
        refine ⟨B₁.coeff 0, ?_⟩
        ext n
        rcases n with _ | _ | n
        · simp
        · simp [hlc.symm]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : B₁.natDegree < n + 2)]
          simp [coeff_X, coeff_C]
      obtain ⟨c₁, hc₁⟩ := hB₁_eq
      -- Cancel `(X - C xQ)` from `hG1`
      have hcancel1 : C c₂ * L₁ + (X - C x₀) * (X + C c₁) = (X - C x₁) * (X - C x₂) := by
        apply mul_left_cancel₀ (X_sub_C_ne_zero xQ)
        have h1 : (X - C xQ) * (C c₂ * L₁ + (X - C x₀) * (X + C c₁)) = A * L₁ + B := by
          rw [hc₂, hB₁, hc₁]; ring
        rw [h1, hG1]; ring
      -- Cancel `(X - C xQ) * (X - C x₀)` from `hG2`
      have hcancel2 : C (c₂ * m₂) + (X + C c₁) = X - C x₃ := by
        apply mul_left_cancel₀ (mul_ne_zero (X_sub_C_ne_zero xQ) (X_sub_C_ne_zero x₀))
        have h2 : (X - C xQ) * (X - C x₀) * (C (c₂ * m₂) + (X + C c₁)) = A * L₂ + B := by
          rw [hc₂, hL2_eq, hB₁, hc₁, map_mul]; ring
        rw [h2, hG2]; ring
      -- Form `![0, c₁, c₂, 1]` vanishes at `psiPstar P₁, P₂, P₃`
      refine ⟨![0, c₁, c₂, 1], fun h => one_ne_zero (congrFun h 3), rfl, ?_, ?_, ?_⟩
      · rw [psiPstar_some_of_ne W x₀ hPstar h₁ hx1]
        have he := congrArg (eval x₁) hcancel1
        simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, hL1_1] at he
        have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx1
        simp [Fin.sum_univ_four]; field_simp; linear_combination he
      · rw [psiPstar_some_of_ne W x₀ hPstar h₂ hx2]
        have he := congrArg (eval x₂) hcancel1
        simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, hL1_2] at he
        have hne : x₂ - x₀ ≠ 0 := sub_ne_zero.mpr hx2
        simp [Fin.sum_univ_four]; field_simp; linear_combination he
      · have he := congrArg (eval x₃) hcancel2
        simp only [eval_add, eval_C, eval_X, eval_sub, sub_self] at he
        by_cases hx3 : x₃ ≠ x₀
        · rw [psiPstar_some_of_ne W x₀ hPstar h₃ hx3]
          have hm2 : m₂ = y₃ / (x₃ - x₀) := by
            simp only [m₂, WeierstrassCurve.Affine.slope_of_X_ne (Ne.symm hx3)]
            have hne1 : x₀ - x₃ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx3)
            have hne2 : x₃ - x₀ ≠ 0 := sub_ne_zero.mpr hx3
            field_simp; ring
          simp [Fin.sum_univ_four, ← hm2]; linear_combination he
        · push Not at hx3
          have hy3 : y₃ = 0 := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₃.1 hPstar.1 hx3 with rfl | hy
            · rfl
            · exfalso; apply h3net
              rcases hx3.symm with rfl; rcases hy.symm with rfl
              rw [targetPoint, WeierstrassCurve.Affine.Point.neg_some]
          rcases hx3.symm with rfl; rcases hy3.symm with rfl
          have hαne : W.a₁ * x₀ + W.a₃ ≠ 0 := by
            intro hα0; apply h3net
            simp only [targetPoint, WeierstrassCurve.Affine.Point.neg_some,
              WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, true_and]
            dsimp [WeierstrassCurve.toAffine]; linear_combination hα0
          have hm2 : m₂ = (x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀) / (W.a₁ * x₀ + W.a₃) := by
            have hyne : (0 : F) ≠ W.toAffine.negY x₀ 0 := by
              simp only [WeierstrassCurve.Affine.negY]; dsimp [WeierstrassCurve.toAffine]
              intro h; apply hαne; linear_combination h
            simp only [m₂, WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne,
              WeierstrassCurve.Affine.negY, qCoeffU, qCoeffV]
            dsimp [WeierstrassCurve.toAffine]
            field_simp; ring
          rw [psiPstar_Pstar_of_ne W x₀ hPstar h3net]
          simp [Fin.sum_univ_four, ← hm2]; linear_combination he

/-- Helper for Subcase B3: all four `P₁, P₂, P₃, P₄` are affine, none equals `t`,
`Q = P₁ + P₂ ∉ {0, t}`, `R = P₃ + P₄ ≠ 0`, `P₂, P₃, P₄ ≠ P_*`, and if `P₁ = P_*` then `R ≠ P_*`. -/
private theorem subcase_B3_form (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0)
    (P₁ P₂ P₃ P₄ : W.toAffine.Point)
    (h1ne0 : P₁ ≠ 0) (h2ne0 : P₂ ≠ 0) (h3ne0 : P₃ ≠ 0) (h4ne0 : P₄ ≠ 0)
    (h1net : P₁ ≠ targetPoint W x₀ hPstar) (h2net : P₂ ≠ targetPoint W x₀ hPstar)
    (h3net : P₃ ≠ targetPoint W x₀ hPstar) (h4net : P₄ ≠ targetPoint W x₀ hPstar)
    (h2neP : P₂ ≠ .some x₀ 0 hPstar) (h3neP : P₃ ≠ .some x₀ 0 hPstar)
    (h4neP : P₄ ≠ .some x₀ 0 hPstar)
    (hQne0 : P₁ + P₂ ≠ 0) (hQnet : P₁ + P₂ ≠ targetPoint W x₀ hPstar)
    (hRneP : P₁ = .some x₀ 0 hPstar → P₃ + P₄ ≠ .some x₀ 0 hPstar)
    (hsum : P₁ + P₂ + P₃ + P₄ = targetPoint W x₀ hPstar) :
    ∃ c : Fin 4 → F, c ≠ 0 ∧
      (∑ j : Fin 4, c j * psiPstar W x₀ hPstar P₁ j = 0) ∧
      (∑ j : Fin 4, c j * psiPstar W x₀ hPstar P₂ j = 0) ∧
      (∑ j : Fin 4, c j * psiPstar W x₀ hPstar P₃ j = 0) ∧
      (∑ j : Fin 4, c j * psiPstar W x₀ hPstar P₄ j = 0) := by
  cases P₁ with
  | zero => exact (h1ne0 rfl).elim
  | some x₁ y₁ h₁ =>
  cases P₂ with
  | zero => exact (h2ne0 rfl).elim
  | some x₂ y₂ h₂ =>
  cases P₃ with
  | zero => exact (h3ne0 rfl).elim
  | some x₃ y₃ h₃ =>
  cases P₄ with
  | zero => exact (h4ne0 rfl).elim
  | some x₄ y₄ h₄ =>
    have hx_ne : ∀ {x y : F} (h : W.toAffine.Nonsingular x y),
        WeierstrassCurve.Affine.Point.some x y h ≠ .some x₀ 0 hPstar →
        WeierstrassCurve.Affine.Point.some x y h ≠ targetPoint W x₀ hPstar → x ≠ x₀ := by
      intro x y h hneP hnet hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 hPstar.1 hx with rfl | hy
      · exact hneP (by subst hx; rfl)
      · exact hnet (by rcases hx with rfl; rcases hy with rfl; rw [targetPoint, WeierstrassCurve.Affine.Point.neg_some])
    have hx2 : x₂ ≠ x₀ := hx_ne h₂ h2neP h2net
    have hx3 : x₃ ≠ x₀ := hx_ne h₃ h3neP h3net
    have hx4 : x₄ ≠ x₀ := hx_ne h₄ h4neP h4net
    set Q := WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
    set R := WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ +
      WeierstrassCurve.Affine.Point.some x₄ y₄ h₄
    have hRne0 : R ≠ 0 := by
      intro hR0
      have : Q + R = targetPoint W x₀ hPstar := by simpa [Q, R, add_assoc] using hsum
      rw [hR0, add_zero] at this; exact hQnet this
    cases hQ : Q with
    | zero => exact (hQne0 hQ).elim
    | some xQ yQ hQns =>
    cases hR : R with
    | zero => exact (hRne0 hR).elim
    | some xR yR hRns =>
      obtain ⟨hL1_1, hL1_2, hL1_Q, hW1⟩ := chordLine_spec W hQ
      obtain ⟨hL2_3, hL2_4, hL2_R, hW2⟩ := chordLine_spec W hR
      -- `P_* + Q = -R` (so `L₃ = linePolynomial x₀ 0 λ = C λ * (X - C x₀)`)
      have hPQ : WeierstrassCurve.Affine.Point.some x₀ 0 hPstar +
          WeierstrassCurve.Affine.Point.some xQ yQ hQns =
          -WeierstrassCurve.Affine.Point.some xR yR hRns := by
        rw [eq_neg_iff_add_eq_zero, ← hQ, ← hR]
        have : Q + R + WeierstrassCurve.Affine.Point.some x₀ 0 hPstar = 0 := by
          have : Q + R = targetPoint W x₀ hPstar := by simpa [Q, R, add_assoc] using hsum
          rw [this, targetPoint, neg_add_cancel]
        simpa [add_comm, add_left_comm, add_assoc] using this
      rw [WeierstrassCurve.Affine.Point.neg_some] at hPQ
      obtain ⟨hL3_0, hL3_Q, hL3_R, hW3⟩ := chordLine_spec W hPQ
      rw [WeierstrassCurve.Affine.negY_negY] at hL3_R
      set L₁ := WeierstrassCurve.Affine.linePolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)
      set L₂ := WeierstrassCurve.Affine.linePolynomial x₃ y₃ (W.toAffine.slope x₃ x₄ y₃ y₄)
      set lam := W.toAffine.slope x₀ xQ 0 yQ
      set L₃ := WeierstrassCurve.Affine.linePolynomial x₀ 0 lam
      have hL3_eq : L₃ = C lam * (X - C x₀) := by simp [L₃, WeierstrassCurve.Affine.linePolynomial]
      -- Degree bounds for L₁, L₂, L₃, α, β
      have hdegL1 : L₁.natDegree ≤ 1 := by
        dsimp [L₁, WeierstrassCurve.Affine.linePolynomial]
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
      have hdegL2 : L₂.natDegree ≤ 1 := by
        dsimp [L₂, WeierstrassCurve.Affine.linePolynomial]
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
      have hdegL3 : L₃.natDegree ≤ 1 := by
        rw [hL3_eq]; exact (natDegree_mul_le).trans (by simp)
      have hdegα : (alphaPoly W).natDegree ≤ 1 := by
        dsimp [alphaPoly]
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
      -- Define u₁, u₂, u₃, A, B as in Appendix B
      let u₁ : F[X] := -(L₁ + L₂ + L₃)
      let u₂ : F[X] := L₁ * L₂ + L₁ * L₃ + L₂ * L₃
      let u₃ : F[X] := -(L₁ * L₂ * L₃)
      let A : F[X] := u₂ + betaPoly W - alphaPoly W * (u₁ - alphaPoly W)
      let B : F[X] := u₃ + betaPoly W * (u₁ - alphaPoly W)
      -- Fundamental substitution identities for `K(X, L_i) = A * L_i + B`
      have hK1 : A * L₁ + B = -(L₂ + L₃ + alphaPoly W) * ((X - C x₁) * (X - C x₂) * (X - C xQ)) := by
        have hid : A * L₁ + B = (L₂ + L₃ + alphaPoly W) * (L₁ ^ 2 + alphaPoly W * L₁ - betaPoly W) := by
          dsimp [A, B, u₁, u₂, u₃]; ring
        rw [hid, hW1]; ring
      have hK2 : A * L₂ + B = -(L₁ + L₃ + alphaPoly W) * ((X - C x₃) * (X - C x₄) * (X - C xR)) := by
        have hid : A * L₂ + B = (L₁ + L₃ + alphaPoly W) * (L₂ ^ 2 + alphaPoly W * L₂ - betaPoly W) := by
          dsimp [A, B, u₁, u₂, u₃]; ring
        rw [hid, hW2]; ring
      have hK3 : A * L₃ + B = -(L₁ + L₂ + alphaPoly W) * ((X - C x₀) * (X - C xQ) * (X - C xR)) := by
        have hid : A * L₃ + B = (L₁ + L₂ + alphaPoly W) * (L₃ ^ 2 + alphaPoly W * L₃ - betaPoly W) := by
          dsimp [A, B, u₁, u₂, u₃]; ring
        rw [hid, hW3]; ring
      -- `L₂ + L₃ + α` vanishes at `xR`, and `L₁ + L₃ + α` vanishes at `xQ`
      have hL23_root : (L₂ + L₃ + alphaPoly W).eval xR = 0 := by
        simp only [eval_add, hL2_R, hL3_R, eval_alphaPoly, WeierstrassCurve.Affine.negY]; ring
      have hL13_root : (L₁ + L₃ + alphaPoly W).eval xQ = 0 := by
        simp only [eval_add, hL1_Q, hL3_Q, eval_alphaPoly, WeierstrassCurve.Affine.negY]; ring
      obtain ⟨μ₁, hμ₁⟩ := eq_C_mul_X_sub_C_of_natDegree_le_one
        ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hdegL2 hdegL3)) hdegα))
        hL23_root
      obtain ⟨μ₂, hμ₂⟩ := eq_C_mul_X_sub_C_of_natDegree_le_one
        ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hdegL1 hdegL3)) hdegα))
        hL13_root
      -- Roots of `A` and `B` at `xQ` and `xR`
      have hAQ_BQ : A.eval xQ = 0 ∧ B.eval xQ = 0 := by
        have h1 := congrArg (eval xQ) hK1
        have h3 := congrArg (eval xQ) hK3
        simp only [eval_add, eval_mul, eval_neg, eval_sub, eval_X, eval_C, sub_self,
          mul_zero, zero_mul, hL1_Q, hL3_Q] at h1 h3
        by_cases hyQ : yQ = W.toAffine.negY xQ yQ
        · have hA0 : A.eval xQ = 0 := by
            have heqQ := (WeierstrassCurve.Affine.equation_iff xQ yQ).mp hQns.1
            simp only [A, u₁, u₂, eval_sub, eval_add, eval_mul, eval_neg, eval_alphaPoly,
              eval_betaPoly, hL1_Q, hL3_Q]
            rw [← hyQ]
            simp only [WeierstrassCurve.Affine.negY] at hyQ
            linear_combination -heqQ + (L₂.eval xQ + W.a₁ * xQ + W.a₃ + yQ) * hyQ
          exact ⟨hA0, by rw [hA0, zero_mul, zero_add] at h3; exact h3⟩
        · have hdiff : A.eval xQ * (yQ - W.toAffine.negY xQ yQ) = 0 := by linear_combination h3 - h1
          have hA0 : A.eval xQ = 0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hyQ)
          exact ⟨hA0, by rw [hA0, zero_mul, zero_add] at h3; exact h3⟩
      have hAR_BR : A.eval xR = 0 ∧ B.eval xR = 0 := by
        have h2 := congrArg (eval xR) hK2
        have h3 := congrArg (eval xR) hK3
        simp only [eval_add, eval_mul, eval_neg, eval_sub, eval_X, eval_C, sub_self,
          mul_zero, zero_mul, hL2_R, hL3_R] at h2 h3
        by_cases hyR : yR = W.toAffine.negY xR yR
        · have hA0 : A.eval xR = 0 := by
            have heqR := (WeierstrassCurve.Affine.equation_iff xR yR).mp hRns.1
            simp only [A, u₁, u₂, eval_sub, eval_add, eval_mul, eval_neg, eval_alphaPoly,
              eval_betaPoly, hL2_R, hL3_R]
            rw [← hyR]
            simp only [WeierstrassCurve.Affine.negY] at hyR
            linear_combination -heqR + (L₁.eval xR + W.a₁ * xR + W.a₃ + yR) * hyR
          exact ⟨hA0, by rw [hA0, zero_mul, zero_add] at h3; exact h3⟩
        · have hdiff : A.eval xR * (yR - W.toAffine.negY xR yR) = 0 := by linear_combination h3 - h2
          have hA0 : A.eval xR = 0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hyR)
          exact ⟨hA0, by rw [hA0, zero_mul, zero_add] at h3; exact h3⟩
      -- `(X - C xQ) * (X - C xR)` divides both `A` and `B`
      have hdvd_AB : (X - C xQ) * (X - C xR) ∣ A ∧ (X - C xQ) * (X - C xR) ∣ B := by
        by_cases hQR : xQ = xR
        · subst hQR
          -- `Q = R` and `yQ ≠ negY xQ yQ` (else `P_* = 0`, impossible)
          have hyne : yQ ≠ W.toAffine.negY xQ yQ := by
            intro hy
            have hQeqR : WeierstrassCurve.Affine.Point.some xQ yQ hQns =
                WeierstrassCurve.Affine.Point.some xQ yR hRns := by
              rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hQns.1 hRns.1 rfl with h | h
              · subst h; rfl
              · have : yQ = yR := by
                  have h' := congrArg (W.toAffine.negY xQ) h
                  rw [WeierstrassCurve.Affine.negY_negY, ← hy] at h'
                  exact h'
                subst this; rfl
            have h2Q : WeierstrassCurve.Affine.Point.some xQ yQ hQns +
                WeierstrassCurve.Affine.Point.some xQ yR hRns = 0 := by
              rw [← hQeqR]; exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
            have : WeierstrassCurve.Affine.Point.some x₀ 0 hPstar = 0 := by
              have h1 := congrArg (· + WeierstrassCurve.Affine.Point.some xQ yR hRns) hPQ
              have hneg : WeierstrassCurve.Affine.Point.some xQ (W.toAffine.negY xQ yR)
                  ((WeierstrassCurve.Affine.nonsingular_neg xQ yR).mpr hRns) =
                  -WeierstrassCurve.Affine.Point.some xQ yR hRns := rfl
              rw [hneg, neg_add_cancel, add_assoc, h2Q, add_zero] at h1
              exact h1
            exact WeierstrassCurve.Affine.Point.some_ne_zero hPstar this
          obtain ⟨A₁, hA₁⟩ := Polynomial.dvd_iff_isRoot.mpr hAQ_BQ.1
          obtain ⟨B₁, hB₁⟩ := Polynomial.dvd_iff_isRoot.mpr hAQ_BQ.2
          have hc1 : A₁ * L₁ + B₁ = -C μ₁ * ((X - C x₁) * (X - C x₂) * (X - C xQ)) := by
            apply mul_left_cancel₀ (X_sub_C_ne_zero xQ)
            have : (X - C xQ) * (A₁ * L₁ + B₁) = A * L₁ + B := by rw [hA₁, hB₁]; ring
            rw [this, hK1, hμ₁]; ring
          have hc3 : A₁ * L₃ + B₁ = -(L₁ + L₂ + alphaPoly W) * ((X - C x₀) * (X - C xQ)) := by
            apply mul_left_cancel₀ (X_sub_C_ne_zero xQ)
            have : (X - C xQ) * (A₁ * L₃ + B₁) = A * L₃ + B := by rw [hA₁, hB₁]; ring
            rw [this, hK3]; ring
          have he1 := congrArg (eval xQ) hc1
          have he3 := congrArg (eval xQ) hc3
          simp only [eval_add, eval_mul, eval_neg, eval_C, eval_sub, eval_X, sub_self,
            mul_zero, hL1_Q, hL3_Q] at he1 he3
          have hA10 : A₁.eval xQ = 0 :=
            (mul_eq_zero.mp (by linear_combination he3 - he1 :
              A₁.eval xQ * (yQ - W.toAffine.negY xQ yQ) = 0)).resolve_right (sub_ne_zero.mpr hyne)
          have hB10 : B₁.eval xQ = 0 := by rw [hA10, zero_mul, zero_add] at he3; exact he3
          obtain ⟨A₂, hA₂⟩ := Polynomial.dvd_iff_isRoot.mpr hA10
          obtain ⟨B₂, hB₂⟩ := Polynomial.dvd_iff_isRoot.mpr hB10
          exact ⟨⟨A₂, by rw [hA₁, hA₂]; ring⟩, ⟨B₂, by rw [hB₁, hB₂]; ring⟩⟩
        · -- `xQ ≠ xR`: distinct linear factors divide both `A` and `B`
          have hcop : ∀ P : F[X], P.eval xQ = 0 → P.eval xR = 0 → (X - C xQ) * (X - C xR) ∣ P := by
            intro P hP1 hP2
            obtain ⟨P₁, hP₁⟩ := Polynomial.dvd_iff_isRoot.mpr hP1
            have hP₁_root : P₁.eval xR = 0 := by
              have h := congrArg (eval xR) hP₁
              simp only [hP2, eval_mul, eval_sub, eval_X, eval_C] at h
              exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr (Ne.symm hQR))
            obtain ⟨P₂, hP₂⟩ := Polynomial.dvd_iff_isRoot.mpr hP₁_root
            exact ⟨P₂, by rw [hP₁, hP₂]; ring⟩
          exact ⟨hcop A hAQ_BQ.1 hAR_BR.1, hcop B hAQ_BQ.2 hAR_BR.2⟩
      obtain ⟨A', hA'⟩ := hdvd_AB.1
      obtain ⟨B', hB'⟩ := hdvd_AB.2
      -- `A` is monic of degree 3, so `A' = X - C x₀ + C c₂`
      have hA_deg : A.natDegree = 3 ∧ A.coeff 3 = 1 := by
        have hdeg_u1 : (u₁ - alphaPoly W).natDegree ≤ 1 := by
          dsimp [u₁]
          refine (natDegree_sub_le _ _).trans (max_le ?_ hdegα)
          rw [natDegree_neg]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hdegL1 hdegL2)) hdegL3)
        have hdeg_u2 : u₂.natDegree ≤ 2 := by
          dsimp [u₂]
          exact (natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by omega))
              ((natDegree_mul_le).trans (by omega))))
            ((natDegree_mul_le).trans (by omega)))
        have hdeg_αu : (alphaPoly W * (u₁ - alphaPoly W)).natDegree ≤ 2 :=
          (natDegree_mul_le).trans (by omega)
        have hbeta_deg : (betaPoly W).natDegree ≤ 3 := by
          dsimp [betaPoly]
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp))))
            ((natDegree_mul_le).trans (by simp)))) (by simp))
        have hc3 : A.coeff 3 = 1 := by
          show (u₂ + betaPoly W - alphaPoly W * (u₁ - alphaPoly W)).coeff 3 = 1
          rw [coeff_sub, coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : u₂.natDegree < 3),
            coeff_eq_zero_of_natDegree_lt (by omega : (alphaPoly W * (u₁ - alphaPoly W)).natDegree < 3),
            zero_add, sub_zero]
          dsimp [betaPoly]; simp [coeff_X_pow]
        exact ⟨le_antisymm ((natDegree_sub_le _ _).trans (max_le
          ((natDegree_add_le _ _).trans (max_le (by omega) hbeta_deg)) (by omega)))
          (le_natDegree_of_ne_zero (by rw [hc3]; exact one_ne_zero)), hc3⟩
      have hA'_eq : ∃ c₂ : F, A' = X - C x₀ + C c₂ := by
        have hA'0 : A' ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hA'; have := hA_deg.2; rw [hA', coeff_zero] at this
          exact one_ne_zero this.symm
        have hmul_ne : (X - C xQ) * (X - C xR) ≠ 0 :=
          mul_ne_zero (X_sub_C_ne_zero xQ) (X_sub_C_ne_zero xR)
        have hdeg_f : ((X - C xQ) * (X - C xR)).natDegree = 2 := by
          rw [natDegree_mul (X_sub_C_ne_zero xQ) (X_sub_C_ne_zero xR), natDegree_X_sub_C, natDegree_X_sub_C]
        have hdeg_mul := natDegree_mul hmul_ne hA'0
        rw [hdeg_f, ← hA', hA_deg.1] at hdeg_mul
        have hd1 : A'.natDegree = 1 := by omega
        have hlc := congrArg Polynomial.leadingCoeff hA'
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_X_sub_C, leadingCoeff_X_sub_C,
          one_mul, one_mul, leadingCoeff, hA_deg.1, hA_deg.2, leadingCoeff, hd1] at hlc
        refine ⟨A'.coeff 0 + x₀, ?_⟩
        ext n
        rcases n with _ | _ | n
        · simp
        · simp [hlc.symm]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : A'.natDegree < n + 2)]
          simp [coeff_X, coeff_C]
      obtain ⟨c₂, hc₂⟩ := hA'_eq
      -- `B` has degree ≤ 4, so `B'` has degree ≤ 2; and `B'.eval x₀ = 0`, so `B' = (X - C x₀) * (C c₃ * X + C c₁)`
      have hB_deg : B.natDegree ≤ 4 := by
        have hdeg_u1 : (u₁ - alphaPoly W).natDegree ≤ 1 := by
          dsimp [u₁]
          refine (natDegree_sub_le _ _).trans (max_le ?_ hdegα)
          rw [natDegree_neg]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hdegL1 hdegL2)) hdegL3)
        have hdeg_u3 : u₃.natDegree ≤ 3 := by
          dsimp [u₃]; rw [natDegree_neg]
          exact (natDegree_mul_le).trans (by have := (natDegree_mul_le (p := L₁) (q := L₂)); omega)
        have hbeta_deg : (betaPoly W).natDegree ≤ 3 := by
          dsimp [betaPoly]
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp))))
            ((natDegree_mul_le).trans (by simp)))) (by simp))
        dsimp [B]
        exact (natDegree_add_le _ _).trans (max_le (by omega) ((natDegree_mul_le).trans (by omega)))
      have hB'_deg : B'.natDegree ≤ 2 := by
        by_cases hB'0 : B' = 0
        · simp [hB'0]
        · have hmul_ne : (X - C xQ) * (X - C xR) ≠ 0 :=
            mul_ne_zero (X_sub_C_ne_zero xQ) (X_sub_C_ne_zero xR)
          have hdeg_f : ((X - C xQ) * (X - C xR)).natDegree = 2 := by
            rw [natDegree_mul (X_sub_C_ne_zero xQ) (X_sub_C_ne_zero xR), natDegree_X_sub_C, natDegree_X_sub_C]
          have hdeg_mul := natDegree_mul hmul_ne hB'0
          rw [hdeg_f, ← hB'] at hdeg_mul
          omega
      have hB'_root : B'.eval x₀ = 0 := by
        have hc3 : A' * L₃ + B' = -(L₁ + L₂ + alphaPoly W) * (X - C x₀) := by
          apply mul_left_cancel₀ (mul_ne_zero (X_sub_C_ne_zero xQ) (X_sub_C_ne_zero xR))
          have : (X - C xQ) * (X - C xR) * (A' * L₃ + B') = A * L₃ + B := by rw [hA', hB']; ring
          rw [this, hK3]; ring
        have he := congrArg (eval x₀) hc3
        simp only [eval_add, eval_mul, eval_neg, eval_sub, eval_X, eval_C, sub_self, mul_zero,
          hL3_0, zero_add] at he
        exact he
      obtain ⟨B₂, hB₂⟩ := Polynomial.dvd_iff_isRoot.mpr hB'_root
      have hB₂_deg : B₂.natDegree ≤ 1 := by
        by_cases hB₂0 : B₂ = 0
        · simp [hB₂0]
        · have h := natDegree_mul (X_sub_C_ne_zero x₀) hB₂0
          rw [natDegree_X_sub_C, ← hB₂] at h
          omega
      set c₃ := B₂.coeff 1
      set c₁ := B₂.coeff 0
      have hB₂_eq : B₂ = C c₃ * X + C c₁ := by
        ext n
        rcases n with _ | _ | n
        · simp [c₁]
        · simp [c₃]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : B₂.natDegree < n + 2)]
          simp [coeff_C_mul_X, coeff_C]
      -- Cancel `(X - C xQ) * (X - C xR)` from `hK1` and `hK2`
      have hB3_L1 : (X - C x₀ + C c₂) * L₁ + (X - C x₀) * (C c₃ * X + C c₁) =
          -C μ₁ * ((X - C x₁) * (X - C x₂)) := by
        apply mul_left_cancel₀ (mul_ne_zero (X_sub_C_ne_zero xQ) (X_sub_C_ne_zero xR))
        have h1 : (X - C xQ) * (X - C xR) *
            ((X - C x₀ + C c₂) * L₁ + (X - C x₀) * (C c₃ * X + C c₁)) = A * L₁ + B := by
          rw [hA', hc₂, hB', hB₂, hB₂_eq]; ring
        rw [h1, hK1, hμ₁]; ring
      have hB3_L2 : (X - C x₀ + C c₂) * L₂ + (X - C x₀) * (C c₃ * X + C c₁) =
          -C μ₂ * ((X - C x₃) * (X - C x₄)) := by
        apply mul_left_cancel₀ (mul_ne_zero (X_sub_C_ne_zero xQ) (X_sub_C_ne_zero xR))
        have h2 : (X - C xQ) * (X - C xR) *
            ((X - C x₀ + C c₂) * L₂ + (X - C x₀) * (C c₃ * X + C c₁)) = A * L₂ + B := by
          rw [hA', hc₂, hB', hB₂, hB₂_eq]; ring
        rw [h2, hK2, hμ₂]; ring
      -- The nonzero form `![1, c₁, c₂, c₃]` vanishes at all four `psiPstar P_i`
      refine ⟨![1, c₁, c₂, c₃], fun h => one_ne_zero (congrFun h 0), ?_, ?_, ?_, ?_⟩
      · -- Point `P₁`: either `x₁ ≠ x₀` or `P₁ = P_*`
        by_cases hx1 : x₁ ≠ x₀
        · rw [psiPstar_some_of_ne W x₀ hPstar h₁ hx1]
          have he := congrArg (eval x₁) hB3_L1
          simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_neg, sub_self,
            zero_mul, mul_zero, hL1_1] at he
          have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx1
          simp [Fin.sum_univ_four]; field_simp; linear_combination he
        · push Not at hx1
          have hy1 : y₁ = 0 := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 hPstar.1 hx1 with rfl | hy
            · rfl
            · exfalso; apply h1net
              rcases hx1.symm with rfl; rcases hy.symm with rfl
              rw [targetPoint, WeierstrassCurve.Affine.Point.neg_some]
          rcases hx1.symm with rfl; rcases hy1.symm with rfl
          have hP1eq : WeierstrassCurve.Affine.Point.some x₀ 0 h₁ = .some x₀ 0 hPstar := rfl
          have hαne : W.a₁ * x₀ + W.a₃ ≠ 0 := by
            intro hα0; apply h1net
            simp only [targetPoint, WeierstrassCurve.Affine.Point.neg_some,
              WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, true_and]
            dsimp [WeierstrassCurve.toAffine]; linear_combination hα0
          -- `xQ ≠ x₀` and `xR ≠ x₀`
          have hxQ : xQ ≠ x₀ := by
            intro hx
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hQns.1 hPstar.1 hx with hy | hy
            · have hQeqP : Q = .some x₀ 0 hPstar := by rw [hQ]; rcases hx.symm with rfl; rcases hy.symm with rfl; rfl
              have hP20 : WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 := by
                have : WeierstrassCurve.Affine.Point.some x₀ 0 hPstar +
                    WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
                    WeierstrassCurve.Affine.Point.some x₀ 0 hPstar := hQeqP
                simpa using congrArg (· - WeierstrassCurve.Affine.Point.some x₀ 0 hPstar) this
              exact h2ne0 hP20
            · apply hQnet
              rw [hQ, targetPoint, WeierstrassCurve.Affine.Point.neg_some]
              rcases hx.symm with rfl; rcases hy.symm with rfl; rfl
          have hxR : xR ≠ x₀ := by
            intro hx
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hRns.1 hPstar.1 hx with hy | hy
            · exact hRneP hP1eq (by rw [hR]; rcases hx.symm with rfl; rcases hy.symm with rfl; rfl)
            · have hReq : R = targetPoint W x₀ hPstar := by
                rw [hR, targetPoint, WeierstrassCurve.Affine.Point.neg_some]
                rcases hx.symm with rfl; rcases hy.symm with rfl; rfl
              have hQ0 : Q = 0 := by
                have : Q + R = targetPoint W x₀ hPstar := by simpa [Q, R, add_assoc] using hsum
                rw [hReq] at this
                simpa using congrArg (· - targetPoint W x₀ hPstar) this
              exact hQne0 hQ0
          set m₁ := W.toAffine.slope x₀ x₂ 0 y₂
          have hL1_eq : L₁ = C m₁ * (X - C x₀) := by simp [L₁, m₁, WeierstrassCurve.Affine.linePolynomial]
          -- Divide `hB3_L1` by `(X - C x₀)` and evaluate at `x₀`
          have hdiv1 : (X - C x₀ + C c₂) * C m₁ + (C c₃ * X + C c₁) = -C μ₁ * (X - C x₂) := by
            apply mul_left_cancel₀ (X_sub_C_ne_zero x₀)
            have : (X - C x₀) * ((X - C x₀ + C c₂) * C m₁ + (C c₃ * X + C c₁)) =
                (X - C x₀ + C c₂) * L₁ + (X - C x₀) * (C c₃ * X + C c₁) := by rw [hL1_eq]; ring
            rw [this, hB3_L1]; ring
          have hev1 := congrArg (eval x₀) hdiv1
          simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_neg, sub_self, zero_add] at hev1
          -- Divide `hW1` by `(X - C x₀)` and evaluate at `x₀`
          have hdivW : C m₁ ^ 2 * (X - C x₀) + alphaPoly W * C m₁ - qPoly W x₀ =
              -((X - C x₂) * (X - C xQ)) := by
            apply mul_left_cancel₀ (X_sub_C_ne_zero x₀)
            have : (X - C x₀) * (C m₁ ^ 2 * (X - C x₀) + alphaPoly W * C m₁ - qPoly W x₀) =
                L₁ ^ 2 + alphaPoly W * L₁ - betaPoly W := by
              rw [hL1_eq, betaPoly_eq_factor W hPstar.1]; ring
            rw [this, hW1]; ring
          have hevW := congrArg (eval x₀) hdivW
          simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_neg,
            eval_alphaPoly, eval_qPoly, sub_self, mul_zero, zero_add] at hevW
          -- Evaluate `A` at `x₀` directly
          have hevA1 := congrArg (eval x₀) hA'
          rw [hc₂] at hevA1
          simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, sub_self, zero_add] at hevA1
          have hevA2 : A.eval x₀ = (W.a₁ * x₀ + W.a₃) * (μ₁ * (x₀ - xR)) := by
            have hL2_eval : L₂.eval x₀ + (W.a₁ * x₀ + W.a₃) = μ₁ * (x₀ - xR) := by
              have h := congrArg (eval x₀) hμ₁
              simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, hL3_0, add_zero,
                eval_alphaPoly] at h
              exact h
            have hbeta0 : (betaPoly W).eval x₀ = 0 := by
              rw [betaPoly_eq_factor W hPstar.1]; simp
            simp only [A, u₁, u₂, eval_sub, eval_add, eval_mul, eval_neg, eval_alphaPoly,
              hbeta0, hL1_1, hL3_0]
            linear_combination (W.a₁ * x₀ + W.a₃) * hL2_eval
          have hc2_rel : (x₀ - xQ) * c₂ = (W.a₁ * x₀ + W.a₃) * μ₁ := by
            apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hxR))
            linear_combination hevA2 - hevA1
          rw [psiPstar_Pstar_of_ne W x₀ hPstar h1net]
          have hneQ : x₀ - xQ ≠ 0 := sub_ne_zero.mpr (Ne.symm hxQ)
          simp only [Fin.sum_univ_four]
          change 1 * 0 + c₁ * 1 + c₂ * ((x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀) / (W.a₁ * x₀ + W.a₃)) + c₃ * x₀ = 0
          rw [mul_zero, zero_add, mul_one]
          apply mul_left_cancel₀ hαne
          rw [mul_zero]
          have hdiv : (W.a₁ * x₀ + W.a₃) *
              ((x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀) / (W.a₁ * x₀ + W.a₃)) =
              x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀ := mul_div_cancel₀ _ hαne
          have hexp : (W.a₁ * x₀ + W.a₃) *
              (c₁ + c₂ * ((x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀) / (W.a₁ * x₀ + W.a₃)) + c₃ * x₀) =
              (W.a₁ * x₀ + W.a₃) * (c₁ + c₃ * x₀) + c₂ * (x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀) := by
            linear_combination c₂ * hdiv
          rw [hexp]
          linear_combination (W.a₁ * x₀ + W.a₃) * hev1 - c₂ * hevW + (x₀ - x₂) * hc2_rel
      · rw [psiPstar_some_of_ne W x₀ hPstar h₂ hx2]
        have he := congrArg (eval x₂) hB3_L1
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_neg, sub_self,
          mul_zero, hL1_2] at he
        have hne : x₂ - x₀ ≠ 0 := sub_ne_zero.mpr hx2
        simp [Fin.sum_univ_four]; field_simp; linear_combination he
      · rw [psiPstar_some_of_ne W x₀ hPstar h₃ hx3]
        have he := congrArg (eval x₃) hB3_L2
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_neg, sub_self,
          zero_mul, mul_zero, hL2_3] at he
        have hne : x₃ - x₀ ≠ 0 := sub_ne_zero.mpr hx3
        simp [Fin.sum_univ_four]; field_simp; linear_combination he
      · rw [psiPstar_some_of_ne W x₀ hPstar h₄ hx4]
        have he := congrArg (eval x₄) hB3_L2
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_neg, sub_self,
          mul_zero, hL2_4] at he
        have hne : x₄ - x₀ ≠ 0 := sub_ne_zero.mpr hx4
        simp [Fin.sum_univ_four]; field_simp; linear_combination he

/-- **Lemma 3(b)(ii):** Whenever `P₁, P₂, P₃, P₄ ∈ W(F)` are distinct and satisfy
`P₁ + P₂ + P₃ + P₄ = t = -P_*`, the vectors `psiPstar W x₀ hPstar P₁, ..., P₄` are
linearly dependent over `F`. -/
theorem psiPstar_dep_of_sum_eq_target (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0)
    (P₁ P₂ P₃ P₄ : W.toAffine.Point)
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h14 : P₁ ≠ P₄)
    (h23 : P₂ ≠ P₃) (h24 : P₂ ≠ P₄) (h34 : P₃ ≠ P₄)
    (hsum : P₁ + P₂ + P₃ + P₄ = targetPoint W x₀ hPstar) :
    ¬ LinearIndependent F ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂,
      psiPstar W x₀ hPstar P₃, psiPstar W x₀ hPstar P₄] := by
  -- Helper: Subcase B1 (`t` is among the 4 points, so the other 3 sum to `0`)
  have hB1 : ∀ (A B C : W.toAffine.Point), A ≠ B → A ≠ C → B ≠ C → A + B + C = 0 →
      ∃ c : Fin 4 → F, c ≠ 0 ∧ c 2 = 0 ∧
        (∑ j : Fin 4, c j * psiPstar W x₀ hPstar A j = 0) ∧
        (∑ j : Fin 4, c j * psiPstar W x₀ hPstar B j = 0) ∧
        (∑ j : Fin 4, c j * psiPstar W x₀ hPstar C j = 0) := by
    intro A B C hAB hAC hBC hABC
    have h_v : ∀ (U V : W.toAffine.Point), U ≠ 0 → V ≠ 0 → U + V = 0 →
        ∃ c : Fin 4 → F, c ≠ 0 ∧ c 0 = 0 ∧ c 2 = 0 ∧
          (∑ j : Fin 4, c j * psiPstar W x₀ hPstar U j = 0) ∧
          (∑ j : Fin 4, c j * psiPstar W x₀ hPstar V j = 0) := by
      intro U V hU hV hUV
      cases U with
      | zero => exact (hU rfl).elim
      | some x₁ y₁ h₁ =>
      cases V with
      | zero => exact (hV rfl).elim
      | some x₂ y₂ h₂ =>
        have hUV' : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
            -WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := eq_neg_of_add_eq_zero_left hUV
        rw [WeierstrassCurve.Affine.Point.neg_some] at hUV'
        injection hUV' with hx
        refine ⟨![0, -x₁, 0, 1], fun h => one_ne_zero (congrFun h 3), rfl, rfl, ?_, ?_⟩
        · dsimp [psiPstar]; split_ifs with ht hx1
          · simp [Fin.sum_univ_four]
          · simp [Fin.sum_univ_four, hx1]
          · simp [Fin.sum_univ_four]
        · dsimp [psiPstar]; split_ifs with ht hx2
          · simp [Fin.sum_univ_four]
          · simp [Fin.sum_univ_four, hx, hx2]
          · simp [Fin.sum_univ_four, hx]
    by_cases hC0 : C = 0
    · subst hC0
      obtain ⟨c, hc, hc0, hc2, hA, hB⟩ := h_v A B hAC hBC (by simpa using hABC)
      exact ⟨c, hc, hc2, hA, hB, by simp [Fin.sum_univ_four, psiPstar, hc0]⟩
    by_cases hB0 : B = 0
    · subst hB0
      obtain ⟨c, hc, hc0, hc2, hA, hC⟩ := h_v A C hAB hBC.symm (by simpa using hABC)
      exact ⟨c, hc, hc2, hA, by simp [Fin.sum_univ_four, psiPstar, hc0], hC⟩
    by_cases hA0 : A = 0
    · subst hA0
      obtain ⟨c, hc, hc0, hc2, hB, hC⟩ := h_v B C hAB.symm hAC.symm (by simpa using hABC)
      exact ⟨c, hc, hc2, by simp [Fin.sum_univ_four, psiPstar, hc0], hB, hC⟩
    cases A with
    | zero => exact (hA0 rfl).elim
    | some x₁ y₁ h₁ =>
    cases B with
    | zero => exact (hB0 rfl).elim
    | some x₂ y₂ h₂ =>
    cases C with
    | zero => exact (hC0 rfl).elim
    | some x₃ y₃ h₃ =>
      have hAB' : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
          -WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := eq_neg_of_add_eq_zero_left hABC
      rw [WeierstrassCurve.Affine.Point.neg_some] at hAB'
      obtain ⟨hL1, hL2, hL3, _⟩ := chordLine_spec W hAB'
      rw [WeierstrassCurve.Affine.negY_negY] at hL3
      set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
      -- Form `v₀ + (ℓ x₁ - y₁) v₁ - ℓ v₃` (note `c 2 = 0`, vanishes on `t` too!)
      refine ⟨![1, ℓ * x₁ - y₁, 0, -ℓ], fun h => one_ne_zero (congrFun h 0), rfl, ?_, ?_, ?_⟩
      · dsimp [psiPstar]
        split_ifs with ht hx
        · simp [Fin.sum_univ_four]
        · have hy : y₁ = 0 := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 hPstar.1 hx with rfl | hy
            · rfl
            · exact (ht (by rcases hx.symm with rfl; rcases hy.symm with rfl; rw [targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
          simp [Fin.sum_univ_four, hx, hy]
        · simp [Fin.sum_univ_four]
      · simp only [WeierstrassCurve.Affine.linePolynomial, eval_add, eval_mul, eval_sub,
          eval_C, eval_X] at hL2
        dsimp [psiPstar]
        split_ifs with ht hx
        · simp [Fin.sum_univ_four]
        · have hy : y₂ = 0 := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₂.1 hPstar.1 hx with rfl | hy
            · rfl
            · exact (ht (by rcases hx.symm with rfl; rcases hy.symm with rfl; rw [targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
          rw [hx, hy] at hL2
          simp [Fin.sum_univ_four]; linear_combination -hL2
        · simp [Fin.sum_univ_four]; linear_combination -hL2
      · simp only [WeierstrassCurve.Affine.linePolynomial, eval_add, eval_mul, eval_sub,
          eval_C, eval_X] at hL3
        dsimp [psiPstar]
        split_ifs with ht hx
        · simp [Fin.sum_univ_four]
        · have hy : y₃ = 0 := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₃.1 hPstar.1 hx with rfl | hy
            · rfl
            · exact (ht (by rcases hx.symm with rfl; rcases hy.symm with rfl; rw [targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
          rw [hx, hy] at hL3
          simp [Fin.sum_univ_four]; linear_combination -hL3
        · simp [Fin.sum_univ_four]; linear_combination -hL3
  -- Subcase B1: any of `P₁, P₂, P₃, P₄` equals `t`
  set t := targetPoint W x₀ hPstar
  by_cases h4t : P₄ = t
  · subst h4t
    obtain ⟨c, hc, hc2, h1, h2, h3⟩ := hB1 P₁ P₂ P₃ h12 h13 h23 (by
      have := congrArg (· - t) hsum; rw [sub_self] at this; rw [← this]; abel)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · simp [Fin.sum_univ_four, t, psiPstar_target, hc2]
  by_cases h3t : P₃ = t
  · subst h3t
    obtain ⟨c, hc, hc2, h1, h2, h4⟩ := hB1 P₁ P₂ P₄ h12 h14 h24 (by
      have := congrArg (· - t) hsum; rw [sub_self] at this; rw [← this]; abel)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · exact h1
    · exact h2
    · simp [Fin.sum_univ_four, t, psiPstar_target, hc2]
    · exact h4
  by_cases h2t : P₂ = t
  · subst h2t
    obtain ⟨c, hc, hc2, h1, h3, h4⟩ := hB1 P₁ P₃ P₄ h13 h14 h34 (by
      have := congrArg (· - t) hsum; rw [sub_self] at this; rw [← this]; abel)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · exact h1
    · simp [Fin.sum_univ_four, t, psiPstar_target, hc2]
    · exact h3
    · exact h4
  by_cases h1t : P₁ = t
  · subst h1t
    obtain ⟨c, hc, hc2, h2, h3, h4⟩ := hB1 P₂ P₃ P₄ h23 h24 h34 (by
      have := congrArg (· - t) hsum; rw [sub_self] at this; rw [← this]; abel)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · simp [Fin.sum_univ_four, t, psiPstar_target, hc2]
    · exact h2
    · exact h3
    · exact h4
  -- Subcase B2: `0 ∈ {P₁, P₂, P₃, P₄}` (and `t ∉ {P₁, P₂, P₃, P₄}`)
  have hB2_symm : ∀ (A B C : W.toAffine.Point),
      A ≠ B → A ≠ C → B ≠ C →
      A ≠ 0 → B ≠ 0 → C ≠ 0 → A ≠ t → B ≠ t → C ≠ t → A + B + C = t →
      ∃ c : Fin 4 → F, c ≠ 0 ∧ c 0 = 0 ∧
        (∑ j : Fin 4, c j * psiPstar W x₀ hPstar A j = 0) ∧
        (∑ j : Fin 4, c j * psiPstar W x₀ hPstar B j = 0) ∧
        (∑ j : Fin 4, c j * psiPstar W x₀ hPstar C j = 0) := by
    intro A B C hAB hAC hBC hA0 hB0 hC0 hAt hBt hCt hABC
    by_cases hAP : A = .some x₀ 0 hPstar
    · obtain ⟨c, hc, hc0, hB, hC, hA⟩ := subcase_B2_form W x₀ hPstar B C A
        hB0 hC0 hA0 hBt hCt hAt (fun h => hAB (hAP.trans h.symm)) (fun h => hAC (hAP.trans h.symm))
        (by simpa [add_comm, add_left_comm, add_assoc] using hABC)
      exact ⟨c, hc, hc0, hA, hB, hC⟩
    by_cases hBP : B = .some x₀ 0 hPstar
    · obtain ⟨c, hc, hc0, hA, hC, hB⟩ := subcase_B2_form W x₀ hPstar A C B
        hA0 hC0 hB0 hAt hCt hBt hAP (fun h => hBC (hBP.trans h.symm))
        (by simpa [add_comm, add_left_comm, add_assoc] using hABC)
      exact ⟨c, hc, hc0, hA, hB, hC⟩
    exact subcase_B2_form W x₀ hPstar A B C hA0 hB0 hC0 hAt hBt hCt hAP hBP hABC
  by_cases h40 : P₄ = 0
  · subst h40
    obtain ⟨c, hc, hc0, h1, h2, h3⟩ := hB2_symm P₁ P₂ P₃ h12 h13 h23 h14 h24 h34 h1t h2t h3t
      (by simpa using hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · simp [Fin.sum_univ_four, psiPstar, hc0]
  by_cases h30 : P₃ = 0
  · subst h30
    obtain ⟨c, hc, hc0, h1, h2, h4⟩ := hB2_symm P₁ P₂ P₄ h12 h14 h24 h13 h23 h34.symm h1t h2t h4t
      (by rw [add_zero] at hsum; exact hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · exact h1
    · exact h2
    · simp [Fin.sum_univ_four, psiPstar, hc0]
    · exact h4
  by_cases h20 : P₂ = 0
  · subst h20
    obtain ⟨c, hc, hc0, h1, h3, h4⟩ := hB2_symm P₁ P₃ P₄ h13 h14 h34 h12 h23.symm h24.symm h1t h3t h4t
      (by rw [add_zero] at hsum; exact hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · exact h1
    · simp [Fin.sum_univ_four, psiPstar, hc0]
    · exact h3
    · exact h4
  by_cases h10 : P₁ = 0
  · subst h10
    obtain ⟨c, hc, hc0, h2, h3, h4⟩ := hB2_symm P₂ P₃ P₄ h23 h24 h34 h12.symm h13.symm h14.symm h2t h3t h4t
      (by rw [zero_add] at hsum; exact hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i
    · simp [Fin.sum_univ_four, psiPstar, hc0]
    · exact h2
    · exact h3
    · exact h4
  -- Subcase B3: all four points are affine and none equals `t`
  -- Reorder so that if `P_*` is among them it is first, and choose the second element to avoid
  -- `A + B ∈ {0, t}` and (if `A = P_*`) `C + D = P_*` (i.e. `B = t - 2 P_*`).
  have hB3_reorder : ∀ (A B C D : W.toAffine.Point),
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
      A ≠ 0 → B ≠ 0 → C ≠ 0 → D ≠ 0 →
      A ≠ t → B ≠ t → C ≠ t → D ≠ t →
      B ≠ .some x₀ 0 hPstar → C ≠ .some x₀ 0 hPstar → D ≠ .some x₀ 0 hPstar →
      A + B + C + D = t →
      ∃ c : Fin 4 → F, c ≠ 0 ∧
        (∑ j : Fin 4, c j * psiPstar W x₀ hPstar A j = 0) ∧
        (∑ j : Fin 4, c j * psiPstar W x₀ hPstar B j = 0) ∧
        (∑ j : Fin 4, c j * psiPstar W x₀ hPstar C j = 0) ∧
        (∑ j : Fin 4, c j * psiPstar W x₀ hPstar D j = 0) := by
    intro A B C D hAB hAC hAD hBC hBD hCD hA0 hB0 hC0 hD0 hAt hBt hCt hDt hBP hCP hDP hABCD
    -- Check if `B` works as second point
    by_cases hB_ok : A + B ≠ 0 ∧ A + B ≠ t ∧ (A = .some x₀ 0 hPstar → C + D ≠ .some x₀ 0 hPstar)
    · exact subcase_B3_form W x₀ hPstar A B C D hA0 hB0 hC0 hD0 hAt hBt hCt hDt
        hBP hCP hDP hB_ok.1 hB_ok.2.1 hB_ok.2.2 hABCD
    -- Check if `C` works as second point
    by_cases hC_ok : A + C ≠ 0 ∧ A + C ≠ t ∧ (A = .some x₀ 0 hPstar → B + D ≠ .some x₀ 0 hPstar)
    · obtain ⟨c, hc, h1, h3, h2, h4⟩ := subcase_B3_form W x₀ hPstar A C B D
        hA0 hC0 hB0 hD0 hAt hCt hBt hDt hCP hBP hDP hC_ok.1 hC_ok.2.1 hC_ok.2.2
        (by simpa [add_comm, add_left_comm, add_assoc] using hABCD)
      exact ⟨c, hc, h1, h2, h3, h4⟩
    -- Otherwise `D` MUST work!
    have hD_ok : A + D ≠ 0 ∧ A + D ≠ t ∧ (A = .some x₀ 0 hPstar → B + C ≠ .some x₀ 0 hPstar) := by
      -- Each bad condition uniquely determines the partner in `{B, C, D}`, and if `A = P_*`
      -- then `A + X = 0 ↔ X = t` (impossible since `B, C, D ≠ t`), so at most 2 of `{B, C, D}` are bad!
      have hbad : ∀ X Y Z : W.toAffine.Point, X ≠ Y → X ≠ Z → Y ≠ Z → X ≠ t → Y ≠ t → Z ≠ t →
          A + X + Y + Z = t →
          ¬ (A + X ≠ 0 ∧ A + X ≠ t ∧ (A = .some x₀ 0 hPstar → Y + Z ≠ .some x₀ 0 hPstar)) →
          (A ≠ .some x₀ 0 hPstar ∧ (X = -A ∨ X = t - A)) ∨
          (A = .some x₀ 0 hPstar ∧ (X = t - A ∨ X = t - A - A)) := by
        intro X Y Z _ _ _ hXt _ _ hsumX hnot
        push_neg at hnot
        by_cases hAP : A = .some x₀ 0 hPstar
        · right; refine ⟨hAP, ?_⟩
          by_cases h1 : A + X = 0
          · exfalso; apply hXt
            have : X = -A := eq_neg_of_add_eq_zero_right h1
            rw [this, hAP]; rfl
          · by_cases h2 : A + X = t
            · left; exact eq_sub_of_add_eq' h2
            · right
              have h3 := (hnot h1 h2).2
              have : A + X + A = t := by
                have h4 : A + X + (Y + Z) = t := by simpa [add_assoc] using hsumX
                rw [h3, ← hAP] at h4; exact h4
              exact eq_sub_of_add_eq (eq_sub_of_add_eq' (by simpa [add_assoc, add_comm, add_left_comm] using this))
        · left; refine ⟨hAP, ?_⟩
          by_cases h1 : A + X = 0
          · left; exact eq_neg_of_add_eq_zero_right h1
          · right
            by_cases h2 : A + X = t
            · exact eq_sub_of_add_eq' h2
            · exact absurd (hnot h1 h2).1 hAP
      have hb1 := hbad B C D hBC hBD hCD hBt hCt hDt hABCD hB_ok
      have hb2 := hbad C B D hBC.symm hCD hBD hCt hBt hDt
        (by simpa [add_comm, add_left_comm, add_assoc] using hABCD) hC_ok
      by_contra hD_not
      have hb3 := hbad D B C hBD.symm hCD.symm hBC hDt hBt hCt
        (by simpa [add_comm, add_left_comm, add_assoc] using hABCD) hD_not
      -- Pigeonhole: 3 distinct elements `B, C, D` cannot all lie in a 2-element set!
      rcases hb1 with ⟨hAP, hB1 | hB1⟩ | ⟨hAP, hB1 | hB1⟩ <;>
      rcases hb2 with ⟨_, hC1 | hC1⟩ | ⟨_, hC1 | hC1⟩ <;>
      rcases hb3 with ⟨_, hD1 | hD1⟩ | ⟨_, hD1 | hD1⟩ <;>
      first
        | exact hBC (hB1.trans hC1.symm)
        | exact hBD (hB1.trans hD1.symm)
        | exact hCD (hC1.trans hD1.symm)
        | exact absurd ‹_› hAP
        | exact absurd hAP ‹_›
    obtain ⟨c, hc, h1, h4, h2, h3⟩ := subcase_B3_form W x₀ hPstar A D B C
      hA0 hD0 hB0 hC0 hAt hDt hBt hCt hDP hBP hCP hD_ok.1 hD_ok.2.1 hD_ok.2.2
      (by simpa [add_comm, add_left_comm, add_assoc] using hABCD)
    exact ⟨c, hc, h1, h2, h3, h4⟩
  -- Move `P_*` (if present) to first position
  by_cases h2P : P₂ = .some x₀ 0 hPstar
  · obtain ⟨c, hc, h2, h1, h3, h4⟩ := hB3_reorder P₂ P₁ P₃ P₄ h12.symm h23 h24 h13 h14 h34
      h20 h10 h30 h40 h2t h1t h3t h4t (fun h => h12 (h.trans h2P.symm))
      (fun h => h23 (h2P.trans h.symm)) (fun h => h24 (h2P.trans h.symm))
      (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i <;> assumption
  by_cases h3P : P₃ = .some x₀ 0 hPstar
  · obtain ⟨c, hc, h3, h1, h2, h4⟩ := hB3_reorder P₃ P₁ P₂ P₄ h13.symm h23.symm h34 h12 h14 h24
      h30 h10 h20 h40 h3t h1t h2t h4t (fun h => h13 (h.trans h3P.symm))
      h2P (fun h => h34 (h3P.trans h.symm))
      (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i <;> assumption
  by_cases h4P : P₄ = .some x₀ 0 hPstar
  · obtain ⟨c, hc, h4, h1, h2, h3⟩ := hB3_reorder P₄ P₁ P₂ P₃ h14.symm h24.symm h34.symm h12 h13 h23
      h40 h10 h20 h30 h4t h1t h2t h3t (fun h => h14 (h.trans h4P.symm)) h2P h3P
      (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
    refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
    fin_cases i <;> assumption
  obtain ⟨c, hc, h1, h2, h3, h4⟩ := hB3_reorder P₁ P₂ P₃ P₄ h12 h13 h14 h23 h24 h34
    h10 h20 h30 h40 h1t h2t h3t h4t h2P h3P h4P hsum
  refine not_linearIndependent_four_of_orth _ c hc fun i => ?_
  fin_cases i <;> assumption

end PartB

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
