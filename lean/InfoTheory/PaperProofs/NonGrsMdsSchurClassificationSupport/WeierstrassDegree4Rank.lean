import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.WeierstrassDegree4Eval
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SecantAvoidance
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Index

/-!
# Hyperplane Intersection Bound, Arc Property, and Schur Rank 8 (Lemma 3(b)(iii)–(iv))

Proves Lemma 3(b)(iii) and Lemma 3(b)(iv):
- Every hyperplane in `F⁴` meets `psiPstar(W(F))` in at most `4` points (over any field `F`).
- No `3` distinct points of `psiPstar(W(F))` are linearly dependent (via `AlgebraicClosure F`).
- For finite `F`, an index-two subgroup `H ≤ W(F)` with `t ∉ H`, and any `A ⊆ H` with `|A| ≥ 23`:
  `psiPstar(A)` is an `|A|`-arc in `F⁴` with Schur-square dimension `h = 8`.
-/

open scoped BigOperators
open Polynomial

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

section HyperplaneBound

variable {F : Type*} [Field F] [DecidableEq F]

/-- Number of roots of a nonzero polynomial of degree `≤ d` in any finset is at most `d`. -/
private theorem card_finset_roots_le {P : F[X]} (hP : P ≠ 0) {d : ℕ} (hdeg : P.natDegree ≤ d)
    (Xset : Finset F) (hroots : ∀ x ∈ Xset, P.eval x = 0) : Xset.card ≤ d := by
  have hsub : Xset.val ≤ P.roots := by
    rw [Multiset.le_iff_subset Xset.nodup]
    intro x hx
    rw [Polynomial.mem_roots hP, Polynomial.IsRoot]
    exact hroots x hx
  calc Xset.card = Xset.val.card := rfl
    _ ≤ P.roots.card := Multiset.card_le_card hsub
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ d := hdeg

/-- At most 2 affine points of `W(F)` share a given `x`-coordinate. -/
private theorem card_affine_with_x_eq_le_two (W : WeierstrassCurve F) (x₁ : F)
    (S : Finset W.toAffine.Point)
    (hS : ∀ P ∈ S, ∃ y h, P = WeierstrassCurve.Affine.Point.some x₁ y h) : S.card ≤ 2 := by
  by_cases hemp : S.Nonempty
  · obtain ⟨P₀, hP₀⟩ := hemp
    obtain ⟨y₀, h₀, rfl⟩ := hS P₀ hP₀
    have hsub : S ⊆ {WeierstrassCurve.Affine.Point.some x₁ y₀ h₀,
        -(WeierstrassCurve.Affine.Point.some x₁ y₀ h₀)} := by
      intro P hP
      obtain ⟨y, hy, rfl⟩ := hS P hP
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hy.1 h₀.1 rfl with rfl | hneg
      · exact Or.inl rfl
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some]
        congr 1
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp

/-- If every point `P ∈ S` is affine, `P ↦ x(P)` is injective on `S`, and every `x(P)` is a root
of a nonzero polynomial `R` of degree `≤ d`, then `S.card ≤ d`. -/
private theorem card_affine_of_inj_x_roots (W : WeierstrassCurve F) (S : Finset W.toAffine.Point)
    (R : F[X]) (hR : R ≠ 0) {d : ℕ} (hdeg : R.natDegree ≤ d)
    (haff : ∀ P ∈ S, P ≠ 0)
    (hinj : ∀ P ∈ S, ∀ Q ∈ S, ∀ x₁ y₁ h₁ x₂ y₂ h₂,
      P = .some x₁ y₁ h₁ → Q = .some x₂ y₂ h₂ → x₁ = x₂ → P = Q)
    (hroot : ∀ P ∈ S, ∀ x y h, P = .some x y h → R.eval x = 0) :
    S.card ≤ d := by
  let xCoord : W.toAffine.Point → F := fun P =>
    match P with
    | 0 => 0
    | .some x _ _ => x
  have hx_inj : Set.InjOn xCoord (S : Set W.toAffine.Point) := by
    intro P hP Q hQ hxy
    cases P with
    | zero => exact (haff 0 hP rfl).elim
    | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact (haff 0 hQ rfl).elim
    | some x₂ y₂ h₂ =>
      exact hinj _ hP _ hQ x₁ y₁ h₁ x₂ y₂ h₂ rfl rfl hxy
  rw [← Finset.card_image_of_injOn hx_inj]
  refine card_finset_roots_le hR hdeg (S.image xCoord) fun x hx => ?_
  obtain ⟨P, hPS, rfl⟩ := Finset.mem_image.mp hx
  cases P with
  | zero => exact (haff 0 hPS rfl).elim
  | some x₁ y₁ h₁ => exact hroot _ hPS x₁ y₁ h₁ rfl

set_option maxHeartbeats 800000 in
/-- **Lemma 3(b)(iii), Part 1 (hyperplane bound):** Over ANY field `F`, every hyperplane in `F⁴`
contains at most `4` points of `psiPstar(W(F))`. -/
theorem psiPstar_hyperplane_card_le_four (W : WeierstrassCurve F) (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0)
    (c : Fin 4 → F) (hc : c ≠ 0) (S : Finset W.toAffine.Point)
    (hS : ∀ P ∈ S, ∑ j : Fin 4, c j * psiPstar W x₀ hPstar P j = 0) :
    S.card ≤ 4 := by
  set t := targetPoint W x₀ hPstar
  by_cases hc2 : c 2 = 0
  · -- Case `c 2 = 0`
    by_cases hc0 : c 0 = 0
    · -- Subcase `c 2 = 0, c 0 = 0`: `0, t` contribute ≤ 2, remaining satisfy `c 3 * x + c 1 = 0`
      let S₀ := (S.erase 0).erase t
      have hcard_split : S.card ≤ S₀.card + 2 := by
        have h1 := Finset.pred_card_le_card_erase (s := S) (a := 0)
        have h2 := Finset.pred_card_le_card_erase (s := S.erase 0) (a := t)
        dsimp only [S₀]; omega
      have hS₀_le : S₀.card ≤ 2 := by
        by_cases hc3 : c 3 = 0
        · have hc1 : c 1 ≠ 0 := by
            intro h1; apply hc; funext j; fin_cases j <;> assumption
          have hemp : S₀ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro P hP
            have hPt : P ≠ t := (Finset.mem_erase.mp hP).1
            have hP0 : P ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1
            have hPS : P ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).2
            have heval := hS P hPS
            cases P with
            | zero => exact hP0 rfl
            | some x y h =>
              dsimp [psiPstar] at heval
              rw [ite_eq_right hPt] at heval
              split_ifs at heval <;> simp [Fin.sum_univ_four, hc0, hc2, hc3] at heval <;>
                exact hc1 heval
          simp [hemp]
        · refine card_affine_with_x_eq_le_two W (-c 1 / c 3) S₀ fun P hP => ?_
          have hPt : P ≠ t := (Finset.mem_erase.mp hP).1
          have hP0 : P ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1
          have hPS : P ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).2
          have heval := hS P hPS
          cases P with
          | zero => exact (hP0 rfl).elim
          | some x y h =>
            have hx : x = -c 1 / c 3 := by
              dsimp [psiPstar] at heval
              rw [ite_eq_right hPt] at heval
              have hlin : c 1 + c 3 * x = 0 := by
                split_ifs at heval with hx0
                · simp only [Fin.sum_univ_four, hc0, hc2, zero_mul, zero_add, add_zero, mul_one,
                    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_fin_one] at heval
                  rwa [hx0]
                · simp only [Fin.sum_univ_four, hc0, hc2, zero_mul, zero_add, add_zero, mul_one,
                    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_fin_one] at heval
                  exact heval
              rw [eq_div_iff hc3]; linear_combination hlin
            subst hx; exact ⟨y, h, rfl⟩
      omega
    · -- Subcase `c 2 = 0, c 0 ≠ 0`: `0 ∉ S`, `t` contributes ≤ 1, rest have `y = -(c 3 x + c 1)/c 0`
      have h0not : (0 : W.toAffine.Point) ∉ S := by
        intro h0
        have heval := hS 0 h0
        simp [Fin.sum_univ_four, psiPstar] at heval
        exact hc0 heval
      let S₀ := S.erase t
      have hcard_split : S.card ≤ S₀.card + 1 := by
        have h1 := Finset.pred_card_le_card_erase (s := S) (a := t)
        dsimp only [S₀]; omega
      let L : F[X] := C (-c 3 / c 0) * X + C (-c 1 / c 0)
      let R : F[X] := L ^ 2 + alphaPoly W * L - betaPoly W
      have hLdeg : L.natDegree ≤ 1 := by
        dsimp [L]
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
      have hαdeg : (alphaPoly W).natDegree ≤ 1 := by
        dsimp [alphaPoly]
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
      have hR3 : R.coeff 3 = -1 := by
        have h1 : (L ^ 2).natDegree ≤ 2 := (natDegree_pow_le).trans (by omega)
        have h2 : (alphaPoly W * L).natDegree ≤ 2 := (natDegree_mul_le).trans (by omega)
        show (L ^ 2 + alphaPoly W * L - betaPoly W).coeff 3 = -1
        rw [coeff_sub, coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : (L ^ 2).natDegree < 3),
          coeff_eq_zero_of_natDegree_lt (by omega : (alphaPoly W * L).natDegree < 3), zero_add, zero_sub]
        dsimp [betaPoly]; simp [coeff_X_pow]
      have hRne : R ≠ 0 := fun h0 => by rw [h0, coeff_zero] at hR3; exact neg_ne_zero.mpr one_ne_zero hR3.symm
      have hRdeg : R.natDegree ≤ 3 := by
        have h1 : (L ^ 2).natDegree ≤ 2 := (natDegree_pow_le).trans (by omega)
        have h2 : (alphaPoly W * L).natDegree ≤ 2 := (natDegree_mul_le).trans (by omega)
        have hbeta : (betaPoly W).natDegree ≤ 3 := by
          dsimp [betaPoly]
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp))))
            ((natDegree_mul_le).trans (by simp)))) (by simp))
        dsimp [R]
        exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) hbeta)
      have hy_eq : ∀ P ∈ S₀, ∀ x y h, P = .some x y h → y = L.eval x := by
        intro P hP x y h hPeq
        have hPt : P ≠ t := (Finset.mem_erase.mp hP).1
        have hPS : P ∈ S := (Finset.mem_erase.mp hP).2
        have heval := hS P hPS
        subst hPeq
        dsimp [psiPstar] at heval
        rw [ite_eq_right hPt] at heval
        have hlin : c 0 * y + c 1 + c 3 * x = 0 := by
          split_ifs at heval with hx0
          · have hy0 : y = 0 := by
              rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 hPstar.1 hx0 with rfl | hy
              · rfl
              · exact (hPt (by rcases hx0.symm with rfl; rcases hy.symm with rfl; simp [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
            simp only [Fin.sum_univ_four, hc2, zero_mul, add_zero, mul_one, mul_zero, zero_add,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_fin_one] at heval
            rw [hx0, hy0, mul_zero, zero_add]; exact heval
          · simp only [Fin.sum_univ_four, hc2, zero_mul, add_zero, mul_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_fin_one] at heval
            exact heval
        simp only [L, eval_add, eval_mul, eval_C, eval_X]
        field_simp; linear_combination hlin
      have hS₀_le : S₀.card ≤ 3 := by
        refine card_affine_of_inj_x_roots W S₀ R hRne hRdeg
          (fun P hP h0 => h0not (h0 ▸ (Finset.mem_erase.mp hP).2)) ?_ ?_
        · intro P hP Q hQ x₁ y₁ h₁ x₂ y₂ h₂ hPeq hQeq hx
          have hy1 := hy_eq P hP x₁ y₁ h₁ hPeq
          have hy2 := hy_eq Q hQ x₂ y₂ h₂ hQeq
          rw [hPeq, hQeq]
          have hy : y₁ = y₂ := by rw [hy1, hy2, hx]
          subst hx; subst hy; rfl
        · intro P hP x y h hPeq
          have hy := hy_eq P hP x y h hPeq
          have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
          dsimp [WeierstrassCurve.toAffine] at heq
          simp only [R, eval_sub, eval_add, eval_pow, eval_mul, eval_alphaPoly, eval_betaPoly, ← hy]
          linear_combination heq
      omega
  · -- Case `c 2 ≠ 0`: rescale to `c 2 = 1`
    let c' : Fin 4 → F := fun j => (c 2)⁻¹ * c j
    have hc'2 : c' 2 = 1 := inv_mul_cancel₀ hc2
    have hS' : ∀ P ∈ S, ∑ j : Fin 4, c' j * psiPstar W x₀ hPstar P j = 0 := by
      intro P hP
      have : ∑ j : Fin 4, c' j * psiPstar W x₀ hPstar P j =
          (c 2)⁻¹ * ∑ j : Fin 4, c j * psiPstar W x₀ hPstar P j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp [c']; ring
      rw [this, hS P hP, mul_zero]
    have htnot : t ∉ S := by
      intro ht
      have heval := hS' t ht
      simp [Fin.sum_univ_four, t, psiPstar_target, hc'2] at heval
    by_cases hc'0 : c' 0 = 0
    · -- Subcase `c' 2 = 1, c' 0 = 0`
      let S₀ := S.erase 0
      have hcard_split : S.card ≤ S₀.card + 1 := by
        have h1 := Finset.pred_card_le_card_erase (s := S) (a := 0)
        dsimp only [S₀]; omega
      let R₀ : F[X] := (C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀) -
        alphaPoly W * (C (c' 3) * X + C (c' 1)) - qPoly W x₀
      have hR₀_deg : R₀.natDegree ≤ 3 := by
        have hlin : (C (c' 3) * X + C (c' 1)).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
        have hα : (alphaPoly W).natDegree ≤ 1 := by
          dsimp [alphaPoly]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
        have hq : (qPoly W x₀).natDegree ≤ 2 := by
          dsimp [qPoly]
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
            ((natDegree_mul_le).trans (by simp)))) (by simp))
        have h1 : ((C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀)).natDegree ≤ 3 :=
          (natDegree_mul_le).trans (by have := natDegree_pow_le (p := C (c' 3) * X + C (c' 1)) (n := 2); rw [natDegree_X_sub_C]; omega)
        have h2 : (alphaPoly W * (C (c' 3) * X + C (c' 1))).natDegree ≤ 2 :=
          (natDegree_mul_le).trans (by omega)
        dsimp [R₀]
        exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le h1 (by omega))) (by omega))
      have hR₀_ne : R₀ ≠ 0 := by
        by_cases hc'3 : c' 3 = 0
        · intro h0
          have hc2_eq := congrArg (fun p : F[X] => p.coeff 2) h0
          have h1 : (C (c' 1) ^ 2 * (X - C x₀)).natDegree ≤ 1 :=
            (natDegree_mul_le).trans (by rw [← C_pow, natDegree_C, natDegree_X_sub_C])
          have h2 : (alphaPoly W * C (c' 1)).natDegree ≤ 1 := by
            have hα : (alphaPoly W).natDegree ≤ 1 := by
              dsimp [alphaPoly]
              exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
            exact (natDegree_mul_le).trans (by rw [natDegree_C]; omega)
          have hR₀_s : R₀ = C (c' 1) ^ 2 * (X - C x₀) - alphaPoly W * C (c' 1) - qPoly W x₀ := by
            dsimp [R₀]; rw [hc'3]; simp
          rw [hR₀_s, coeff_sub, coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega : _ < 2),
            coeff_eq_zero_of_natDegree_lt (by omega : _ < 2), sub_zero, zero_sub, coeff_zero] at hc2_eq
          dsimp [qPoly] at hc2_eq
          simp [coeff_X_pow] at hc2_eq
        · intro h0
          have hc3_eq := congrArg (fun p : F[X] => p.coeff 3) h0
          have h2 : (alphaPoly W * (C (c' 3) * X + C (c' 1))).natDegree ≤ 2 := by
            have hα : (alphaPoly W).natDegree ≤ 1 := by
              dsimp [alphaPoly]
              exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
            have hlin : (C (c' 3) * X + C (c' 1)).natDegree ≤ 1 :=
              (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
            exact (natDegree_mul_le).trans (by omega)
          have hq : (qPoly W x₀).natDegree ≤ 2 := by
            dsimp [qPoly]
            exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
              ((natDegree_mul_le).trans (by simp)))) (by simp))
          change ((C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀) - alphaPoly W * (C (c' 3) * X + C (c' 1)) - qPoly W x₀).coeff 3 = 0 at hc3_eq
          have hq0 : (qPoly W x₀).coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          have h20 : (alphaPoly W * (C (c' 3) * X + C (c' 1))).coeff 3 = 0 :=
            coeff_eq_zero_of_natDegree_lt (by omega)
          rw [coeff_sub, coeff_sub, hq0, h20, sub_zero, sub_zero] at hc3_eq
          have hlin_deg : (C (c' 3) * X + C (c' 1)).natDegree = 1 := by
            rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X _ hc'3]
            rw [natDegree_C_mul_X _ hc'3, natDegree_C]; omega
          have hlin_lc : (C (c' 3) * X + C (c' 1)).leadingCoeff = c' 3 := by
            rw [leadingCoeff, hlin_deg]; simp
          have hmul_lc : ((C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀)).coeff 3 = c' 3 ^ 2 := by
            have hdeg3 : ((C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀)).natDegree = 3 := by
              have hne1 : (C (c' 3) * X + C (c' 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (by
                intro h; rw [h, leadingCoeff_zero] at hlin_lc; exact hc'3 hlin_lc.symm)
              rw [natDegree_mul hne1 (X_sub_C_ne_zero x₀), natDegree_pow, hlin_deg, natDegree_X_sub_C]
            have hcoeff : ((C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀)).coeff 3 =
                ((C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀)).leadingCoeff := by
              rw [leadingCoeff, hdeg3]
            rw [hcoeff, leadingCoeff_mul, leadingCoeff_pow, hlin_lc, leadingCoeff_X_sub_C, mul_one]
          rw [hmul_lc] at hc3_eq
          exact hc'3 (sq_eq_zero_iff.mp hc3_eq)
      have hS₀_le : S₀.card ≤ 3 := by
        refine card_affine_of_inj_x_roots W S₀ R₀ hR₀_ne hR₀_deg
          (fun P hP => (Finset.mem_erase.mp hP).1) ?_ ?_
        · intro P hP Q hQ x₁ y₁ h₁ x₂ y₂ h₂ hPeq hQeq hx
          have hPS : P ∈ S := (Finset.mem_erase.mp hP).2
          have hQS : Q ∈ S := (Finset.mem_erase.mp hQ).2
          have hPt : P ≠ t := fun h => htnot (h ▸ hPS)
          have hQt : Q ≠ t := fun h => htnot (h ▸ hQS)
          have he1 := hS' P hPS
          have he2 := hS' Q hQS
          subst hPeq; subst hQeq
          subst hx
          by_cases hx0 : x₁ ≠ x₀
          · rw [psiPstar_some_of_ne W x₀ hPstar h₁ hx0] at he1
            rw [psiPstar_some_of_ne W x₀ hPstar h₂ hx0] at he2
            simp [Fin.sum_univ_four, hc'0, hc'2] at he1 he2
            have hy : y₁ = y₂ := by
              have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx0
              have : (y₁ - y₂) / (x₁ - x₀) = 0 := by linear_combination he1 - he2
              exact sub_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hne)
            subst hy; rfl
          · push Not at hx0
            have hy1 : y₁ = 0 := by
              rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 hPstar.1 hx0 with rfl | hy
              · rfl
              · exact (hPt (by rcases hx0.symm with rfl; rcases hy.symm with rfl; simp [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
            have hy2 : y₂ = 0 := by
              rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₂.1 hPstar.1 hx0 with rfl | hy
              · rfl
              · exact (hQt (by rcases hx0.symm with rfl; rcases hy.symm with rfl; simp [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
            subst hy1; subst hy2; rfl
        · intro P hP x y h hPeq
          have hPS : P ∈ S := (Finset.mem_erase.mp hP).2
          have hPt : P ≠ t := fun h => htnot (h ▸ hPS)
          have he := hS' P hPS
          subst hPeq
          by_cases hx0 : x ≠ x₀
          · rw [psiPstar_some_of_ne W x₀ hPstar h hx0] at he
            simp [Fin.sum_univ_four, hc'0, hc'2] at he
            have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx0
            have hy : y = -(c' 3 * x + c' 1) * (x - x₀) := by
              field_simp at he; linear_combination he
            have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
            dsimp [WeierstrassCurve.toAffine] at heq
            have hfac := congrArg (eval x) (betaPoly_eq_factor W hPstar.1)
            simp only [eval_betaPoly, eval_mul, eval_sub, eval_X, eval_C, eval_qPoly] at hfac
            apply mul_left_cancel₀ hne
            simp only [R₀, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X,
              eval_alphaPoly, eval_qPoly, mul_zero]
            rw [hy] at heq
            linear_combination heq + hfac
          · push Not at hx0
            have hy : y = 0 := by
              rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 hPstar.1 hx0 with rfl | hy'
              · rfl
              · exact (hPt (by rcases hx0.symm with rfl; rcases hy'.symm with rfl; simp [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
            rcases hx0.symm with rfl; rcases hy.symm with rfl
            have hαne : W.a₁ * x₀ + W.a₃ ≠ 0 := by
              intro hα0; apply hPt
              simp only [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some,
                WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, true_and]
              dsimp [WeierstrassCurve.toAffine]
              linear_combination hα0
            rw [psiPstar_Pstar_of_ne W x₀ hPstar hPt] at he
            simp [Fin.sum_univ_four, hc'0, hc'2] at he
            simp only [R₀, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X,
              eval_alphaPoly, eval_qPoly, sub_self, mul_zero, zero_sub]
            have hmul := congrArg ((W.a₁ * x₀ + W.a₃) * ·) he
            rw [mul_zero, mul_add, mul_add, mul_div_cancel₀ _ hαne] at hmul
            linear_combination -hmul
      omega
    · -- Subcase `c' 2 = 1, c' 0 ≠ 0`: `0 ∉ S`, `t ∉ S`
      have h0not : (0 : W.toAffine.Point) ∉ S := by
        intro h0
        have he := hS' 0 h0
        simp [Fin.sum_univ_four, psiPstar] at he
        exact hc'0 he
      set x₁ := x₀ - (c' 0)⁻¹
      have hx₁_ne : x₁ ≠ x₀ := by
        intro h; have : (c' 0)⁻¹ = 0 := by linear_combination -h
        exact inv_ne_zero hc'0 this
      by_cases hres : c' 3 * x₁ + c' 1 ≠ 0
      · -- No point of `S` has `x = x₁`, and every point gives a root of a degree-4 polynomial `R`
        let R : F[X] := (C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀) -
          alphaPoly W * C (c' 0) * (X - C x₁) * (C (c' 3) * X + C (c' 1)) -
          C (c' 0 ^ 2) * (X - C x₁) ^ 2 * qPoly W x₀
        have hR4 : R.coeff 4 = -(c' 0 ^ 2) := by
          have hlin : (C (c' 3) * X + C (c' 1)).natDegree ≤ 1 :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
          have hα : (alphaPoly W).natDegree ≤ 1 := by
            dsimp [alphaPoly]
            exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
          have h1 : ((C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀)).natDegree ≤ 3 :=
            (natDegree_mul_le).trans (by have := natDegree_pow_le (p := C (c' 3) * X + C (c' 1)) (n := 2); rw [natDegree_X_sub_C]; omega)
          have h2 : (alphaPoly W * C (c' 0) * (X - C x₁) * (C (c' 3) * X + C (c' 1))).natDegree ≤ 3 := by
            have ha := natDegree_mul_le (p := alphaPoly W) (q := C (c' 0))
            have hb := natDegree_mul_le (p := alphaPoly W * C (c' 0)) (q := X - C x₁)
            have hc' := natDegree_mul_le (p := alphaPoly W * C (c' 0) * (X - C x₁)) (q := C (c' 3) * X + C (c' 1))
            rw [natDegree_C] at ha
            rw [natDegree_X_sub_C] at hb
            omega
          have h10 : ((C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀)).coeff 4 = 0 :=
            coeff_eq_zero_of_natDegree_lt (by omega)
          have h20 : (alphaPoly W * C (c' 0) * (X - C x₁) * (C (c' 3) * X + C (c' 1))).coeff 4 = 0 :=
            coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [R, coeff_sub, h10, h20, sub_zero, zero_sub]
          have hlead : (C (c' 0 ^ 2) * (X - C x₁) ^ 2 * qPoly W x₀).coeff 4 = c' 0 ^ 2 := by
            have hq_tail : (C (qCoeffU W x₀) * X + C (qCoeffV W x₀)).natDegree ≤ 1 :=
              (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
            have hq_lt : (C (qCoeffU W x₀) * X + C (qCoeffV W x₀)).natDegree < (X ^ 2 : F[X]).natDegree := by
              rw [natDegree_X_pow]; omega
            have hq_mon : (qPoly W x₀).Monic := by
              dsimp [qPoly]; rw [add_assoc]
              exact (monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hq_lt)
            have hq_deg : (qPoly W x₀).natDegree = 2 := by
              dsimp [qPoly]; rw [add_assoc]
              rw [natDegree_add_eq_left_of_natDegree_lt hq_lt, natDegree_X_pow]
            have hmon : ((X - C x₁) ^ 2 * qPoly W x₀).Monic :=
              ((monic_X_sub_C x₁).pow 2).mul hq_mon
            have hdeg : ((X - C x₁) ^ 2 * qPoly W x₀).natDegree = 4 := by
              rw [Monic.natDegree_mul ((monic_X_sub_C x₁).pow 2) hq_mon,
                Monic.natDegree_pow (monic_X_sub_C x₁), natDegree_X_sub_C, hq_deg]
            have hcoeff : ((X - C x₁) ^ 2 * qPoly W x₀).coeff 4 =
                ((X - C x₁) ^ 2 * qPoly W x₀).leadingCoeff := by
              rw [leadingCoeff, hdeg]
            rw [mul_assoc, coeff_C_mul, hcoeff, hmon.leadingCoeff, mul_one]
          rw [hlead]
        have hRne : R ≠ 0 := fun h0 => by
          rw [h0, coeff_zero] at hR4
          exact neg_ne_zero.mpr (pow_ne_zero 2 hc'0) hR4.symm
        have hRdeg : R.natDegree ≤ 4 := by
          have hlin : (C (c' 3) * X + C (c' 1)).natDegree ≤ 1 :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
          have hα : (alphaPoly W).natDegree ≤ 1 := by
            dsimp [alphaPoly]
            exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
          have hq : (qPoly W x₀).natDegree ≤ 2 := by
            dsimp [qPoly]
            exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
              ((natDegree_mul_le).trans (by simp)))) (by simp))
          have h1 : ((C (c' 3) * X + C (c' 1)) ^ 2 * (X - C x₀)).natDegree ≤ 3 :=
            (natDegree_mul_le).trans (by have := natDegree_pow_le (p := C (c' 3) * X + C (c' 1)) (n := 2); rw [natDegree_X_sub_C]; omega)
          have h2 : (alphaPoly W * C (c' 0) * (X - C x₁) * (C (c' 3) * X + C (c' 1))).natDegree ≤ 3 := by
            have ha := natDegree_mul_le (p := alphaPoly W) (q := C (c' 0))
            have hb := natDegree_mul_le (p := alphaPoly W * C (c' 0)) (q := X - C x₁)
            have hc' := natDegree_mul_le (p := alphaPoly W * C (c' 0) * (X - C x₁)) (q := C (c' 3) * X + C (c' 1))
            rw [natDegree_C] at ha
            rw [natDegree_X_sub_C] at hb
            omega
          have h3 : (C (c' 0 ^ 2) * (X - C x₁) ^ 2 * qPoly W x₀).natDegree ≤ 4 := by
            have ha := natDegree_mul_le (p := C (c' 0 ^ 2)) (q := (X - C x₁) ^ 2)
            have hb := natDegree_mul_le (p := C (c' 0 ^ 2) * (X - C x₁) ^ 2) (q := qPoly W x₀)
            have hp := natDegree_pow_le (p := X - C x₁) (n := 2)
            rw [natDegree_C] at ha
            rw [natDegree_X_sub_C] at hp
            omega
          dsimp [R]
          exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le (by omega) (by omega))) h3)
        have hx_ne_x1 : ∀ P ∈ S, ∀ x y h, P = .some x y h → x ≠ x₁ := by
          intro P hP x y h hPeq hx
          have he := hS' P hP
          subst hPeq; subst hx
          rw [psiPstar_some_of_ne W x₀ hPstar h hx₁_ne] at he
          simp [Fin.sum_univ_four, hc'2] at he
          have hsub : x₁ - x₀ = -(c' 0)⁻¹ := by dsimp [x₁]; ring
          rw [hsub] at he
          apply hres
          field_simp at he
          linear_combination he
        refine card_affine_of_inj_x_roots W S R hRne hRdeg (fun P hP h0 => h0not (h0 ▸ hP)) ?_ ?_
        · intro P hP Q hQ x y₁ h₁ x' y₂ h₂ hPeq hQeq hx
          have hPt : P ≠ t := fun h => htnot (h ▸ hP)
          have hQt : Q ≠ t := fun h => htnot (h ▸ hQ)
          have he1 := hS' P hP
          have he2 := hS' Q hQ
          have hx1 := hx_ne_x1 P hP x y₁ h₁ hPeq
          subst hPeq; subst hQeq
          subst hx
          by_cases hx0 : x ≠ x₀
          · rw [psiPstar_some_of_ne W x₀ hPstar h₁ hx0] at he1
            rw [psiPstar_some_of_ne W x₀ hPstar h₂ hx0] at he2
            simp [Fin.sum_univ_four, hc'2] at he1 he2
            have hne0 : x - x₀ ≠ 0 := sub_ne_zero.mpr hx0
            have hne1 : c' 0 * (x - x₁) ≠ 0 := mul_ne_zero hc'0 (sub_ne_zero.mpr hx1)
            have hcoef : c' 0 * (x - x₀) + 1 = c' 0 * (x - x₁) := by dsimp [x₁]; field_simp; ring
            have hdiff : (c' 0 * (x - x₀) + 1) * (y₁ - y₂) = 0 := by
              have h1' : (c' 0 * (x - x₀) + 1) * y₁ + (c' 3 * x + c' 1) * (x - x₀) = 0 := by
                field_simp at he1; linear_combination he1
              have h2' : (c' 0 * (x - x₀) + 1) * y₂ + (c' 3 * x + c' 1) * (x - x₀) = 0 := by
                field_simp at he2; linear_combination he2
              linear_combination h1' - h2'
            rw [hcoef] at hdiff
            have hy : y₁ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne1)
            subst hy; rfl
          · push Not at hx0
            have hy1 : y₁ = 0 := by
              rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 hPstar.1 hx0 with rfl | hy
              · rfl
              · exact (hPt (by rcases hx0.symm with rfl; rcases hy.symm with rfl; simp [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
            have hy2 : y₂ = 0 := by
              rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₂.1 hPstar.1 hx0 with rfl | hy
              · rfl
              · exact (hQt (by rcases hx0.symm with rfl; rcases hy.symm with rfl; simp [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
            subst hy1; subst hy2; rfl
        · intro P hP x y h hPeq
          have hPt : P ≠ t := fun h => htnot (h ▸ hP)
          have he := hS' P hP
          subst hPeq
          by_cases hx0 : x ≠ x₀
          · rw [psiPstar_some_of_ne W x₀ hPstar h hx0] at he
            simp [Fin.sum_univ_four, hc'2] at he
            have hne0 : x - x₀ ≠ 0 := sub_ne_zero.mpr hx0
            have hcoef : c' 0 * (x - x₀) + 1 = c' 0 * (x - x₁) := by dsimp [x₁]; field_simp; ring
            have hlin : c' 0 * (x - x₁) * y = -(c' 3 * x + c' 1) * (x - x₀) := by
              field_simp at he
              have : (c' 0 * (x - x₀) + 1) * y + (c' 3 * x + c' 1) * (x - x₀) = 0 := by
                linear_combination he
              rw [hcoef] at this; linear_combination this
            have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
            dsimp [WeierstrassCurve.toAffine] at heq
            have hfac := congrArg (eval x) (betaPoly_eq_factor W hPstar.1)
            simp only [eval_betaPoly, eval_mul, eval_sub, eval_X, eval_C, eval_qPoly] at hfac
            apply mul_left_cancel₀ hne0
            simp only [R, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X,
              eval_alphaPoly, eval_qPoly, mul_zero]
            have hsq : (c' 0 * (x - x₁)) ^ 2 * (y ^ 2 + (W.a₁ * x + W.a₃) * y -
                (x - x₀) * (x ^ 2 + qCoeffU W x₀ * x + qCoeffV W x₀)) = 0 := by
              linear_combination (c' 0 * (x - x₁)) ^ 2 * (heq + hfac)
            linear_combination hsq - (c' 0 * (x - x₁) * y - (c' 3 * x + c' 1) * (x - x₀)) * hlin -
              (W.a₁ * x + W.a₃) * (c' 0 * (x - x₁)) * hlin
          · push Not at hx0
            have hy : y = 0 := by
              rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 hPstar.1 hx0 with rfl | hy'
              · rfl
              · exact (hPt (by rcases hx0.symm with rfl; rcases hy'.symm with rfl; simp [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
            rcases hx0.symm with rfl; rcases hy.symm with rfl
            have hαne : W.a₁ * x₀ + W.a₃ ≠ 0 := by
              intro hα0; apply hPt
              simp only [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some,
                WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, true_and]
              dsimp [WeierstrassCurve.toAffine]
              linear_combination hα0
            rw [psiPstar_Pstar_of_ne W x₀ hPstar hPt] at he
            simp [Fin.sum_univ_four, hc'2] at he
            have hdx : c' 0 * (x₀ - x₁) = 1 := by dsimp [x₁]; field_simp; ring
            simp only [R, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X,
              eval_alphaPoly, eval_qPoly, sub_self, mul_zero, zero_sub]
            have hsq1 : c' 0 ^ 2 * (x₀ - x₁) ^ 2 = 1 := by
              have := congrArg (· ^ 2) hdx; simpa [mul_pow] using this
            have hmul := congrArg ((W.a₁ * x₀ + W.a₃) * ·) he
            rw [mul_zero, mul_add, mul_add, mul_div_cancel₀ _ hαne] at hmul
            linear_combination -(W.a₁ * x₀ + W.a₃) * (c' 3 * x₀ + c' 1) * hdx -
              (x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀) * hsq1 - hmul
      · -- `c' 3 * x₁ + c' 1 = 0`: split `S` into `x = x₁` (≤ 2) and `x ≠ x₁` (≤ 2)
        push Not at hres
        let isX1 : W.toAffine.Point → Prop := fun P =>
          match P with
          | 0 => False
          | .some x _ _ => x = x₁
        haveI : DecidablePred isX1 := fun P => by
          cases P with
          | zero => exact isFalse id
          | some x _ _ => exact inferInstanceAs (Decidable (x = x₁))
        let S1 := S.filter isX1
        let S2 := S.filter (fun P => ¬ isX1 P)
        have hS_card : S.card = S1.card + S2.card :=
          (Finset.card_filter_add_card_filter_not (s := S) isX1).symm
        have hS1_le : S1.card ≤ 2 := by
          refine card_affine_with_x_eq_le_two W x₁ S1 fun P hP => ?_
          have h1 := (Finset.mem_filter.mp hP).2
          cases P with
          | zero => exact h1.elim
          | some x y h => dsimp [isX1] at h1; subst h1; exact ⟨y, h, rfl⟩
        -- For `S2`, `R₂(x) = (c' 3 / c' 0)^2 (x - x₀) - α(x) (c' 3 / c' 0) - q(x)` has degree 2!
        let m := c' 3 / c' 0
        let R₂ : F[X] := C (m ^ 2) * (X - C x₀) - alphaPoly W * C m - qPoly W x₀
        have hR₂_2 : R₂.coeff 2 = -1 := by
          have h1 : (C (m ^ 2) * (X - C x₀)).natDegree ≤ 1 :=
            (natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X_sub_C])
          have h2 : (alphaPoly W * C m).natDegree ≤ 1 := by
            have hα : (alphaPoly W).natDegree ≤ 1 := by
              dsimp [alphaPoly]
              exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
            exact (natDegree_mul_le).trans (by rw [natDegree_C]; omega)
          have h10 : (C (m ^ 2) * (X - C x₀)).coeff 2 = 0 :=
            coeff_eq_zero_of_natDegree_lt (by omega)
          have h20 : (alphaPoly W * C m).coeff 2 = 0 :=
            coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [R₂, coeff_sub, h10, h20, sub_zero, zero_sub]
          dsimp [qPoly]; simp [coeff_X_pow]
        have hR₂_ne : R₂ ≠ 0 := fun h0 => by
          rw [h0, coeff_zero] at hR₂_2; exact neg_ne_zero.mpr one_ne_zero hR₂_2.symm
        have hR₂_deg : R₂.natDegree ≤ 2 := by
          have h1 : (C (m ^ 2) * (X - C x₀)).natDegree ≤ 1 :=
            (natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X_sub_C])
          have h2 : (alphaPoly W * C m).natDegree ≤ 1 := by
            have hα : (alphaPoly W).natDegree ≤ 1 := by
              dsimp [alphaPoly]
              exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
            exact (natDegree_mul_le).trans (by rw [natDegree_C]; omega)
          have hq : (qPoly W x₀).natDegree ≤ 2 := by
            dsimp [qPoly]
            exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
              ((natDegree_mul_le).trans (by simp)))) (by simp))
          dsimp [R₂]
          exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le (by omega) (by omega))) hq)
        have hS2_le : S2.card ≤ 2 := by
          refine card_affine_of_inj_x_roots W S2 R₂ hR₂_ne hR₂_deg
            (fun P hP h0 => h0not (h0 ▸ (Finset.mem_filter.mp hP).1)) ?_ ?_
          · intro P hP Q hQ x y₁ h₁ x' y₂ h₂ hPeq hQeq hx
            have hPS : P ∈ S := (Finset.mem_filter.mp hP).1
            have hQS : Q ∈ S := (Finset.mem_filter.mp hQ).1
            have hPt : P ≠ t := fun h => htnot (h ▸ hPS)
            have hQt : Q ≠ t := fun h => htnot (h ▸ hQS)
            have hx1 : x ≠ x₁ := by
              have := (Finset.mem_filter.mp hP).2; rw [hPeq] at this; exact this
            have he1 := hS' P hPS
            have he2 := hS' Q hQS
            subst hPeq; subst hQeq
            subst hx
            by_cases hx0 : x ≠ x₀
            · rw [psiPstar_some_of_ne W x₀ hPstar h₁ hx0] at he1
              rw [psiPstar_some_of_ne W x₀ hPstar h₂ hx0] at he2
              simp [Fin.sum_univ_four, hc'2] at he1 he2
              have hne0 : x - x₀ ≠ 0 := sub_ne_zero.mpr hx0
              have hne1 : c' 0 * (x - x₁) ≠ 0 := mul_ne_zero hc'0 (sub_ne_zero.mpr hx1)
              have hcoef : c' 0 * (x - x₀) + 1 = c' 0 * (x - x₁) := by dsimp [x₁]; field_simp; ring
              have hdiff : c' 0 * (x - x₁) * (y₁ - y₂) = 0 := by
                have h1' : (c' 0 * (x - x₀) + 1) * y₁ + (c' 3 * x + c' 1) * (x - x₀) = 0 := by
                  field_simp at he1; linear_combination he1
                have h2' : (c' 0 * (x - x₀) + 1) * y₂ + (c' 3 * x + c' 1) * (x - x₀) = 0 := by
                  field_simp at he2; linear_combination he2
                rw [hcoef] at h1' h2'; linear_combination h1' - h2'
              have hy : y₁ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne1)
              subst hy; rfl
            · push Not at hx0
              have hy1 : y₁ = 0 := by
                rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 hPstar.1 hx0 with rfl | hy
                · rfl
                · exact (hPt (by rcases hx0.symm with rfl; rcases hy.symm with rfl; simp [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
              have hy2 : y₂ = 0 := by
                rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₂.1 hPstar.1 hx0 with rfl | hy
                · rfl
                · exact (hQt (by rcases hx0.symm with rfl; rcases hy.symm with rfl; simp [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
              subst hy1; subst hy2; rfl
          · intro P hP x y h hPeq
            have hPS : P ∈ S := (Finset.mem_filter.mp hP).1
            have hPt : P ≠ t := fun h => htnot (h ▸ hPS)
            have hx1 : x ≠ x₁ := by
              have := (Finset.mem_filter.mp hP).2; rw [hPeq] at this; exact this
            have he := hS' P hPS
            subst hPeq
            by_cases hx0 : x ≠ x₀
            · rw [psiPstar_some_of_ne W x₀ hPstar h hx0] at he
              simp [Fin.sum_univ_four, hc'2] at he
              have hne0 : x - x₀ ≠ 0 := sub_ne_zero.mpr hx0
              have hne1 : x - x₁ ≠ 0 := sub_ne_zero.mpr hx1
              have hcoef : c' 0 * (x - x₀) + 1 = c' 0 * (x - x₁) := by dsimp [x₁]; field_simp; ring
              have hc31 : c' 3 * x + c' 1 = c' 3 * (x - x₁) := by linear_combination hres
              have hy : y = -m * (x - x₀) := by
                field_simp at he
                have h1' : c' 0 * (x - x₁) * y + c' 3 * (x - x₁) * (x - x₀) = 0 := by
                  rw [← hcoef, ← hc31]; linear_combination he
                have h2' : (x - x₁) * (c' 0 * y + c' 3 * (x - x₀)) = 0 := by linear_combination h1'
                have h3' := (mul_eq_zero.mp h2').resolve_left hne1
                dsimp [m]; field_simp; linear_combination h3'
              have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
              dsimp [WeierstrassCurve.toAffine] at heq
              have hfac := congrArg (eval x) (betaPoly_eq_factor W hPstar.1)
              simp only [eval_betaPoly, eval_mul, eval_sub, eval_X, eval_C, eval_qPoly] at hfac
              apply mul_left_cancel₀ hne0
              simp only [R₂, eval_sub, eval_mul, eval_C, eval_X, eval_alphaPoly, eval_qPoly, mul_zero]
              rw [hy] at heq
              linear_combination heq + hfac
            · push Not at hx0
              have hy : y = 0 := by
                rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 hPstar.1 hx0 with rfl | hy'
                · rfl
                · exact (hPt (by rcases hx0.symm with rfl; rcases hy'.symm with rfl; simp [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some])).elim
              rcases hx0.symm with rfl; rcases hy.symm with rfl
              have hαne : W.a₁ * x₀ + W.a₃ ≠ 0 := by
                intro hα0; apply hPt
                simp only [t, targetPoint, WeierstrassCurve.Affine.Point.neg_some,
                  WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, true_and]
                dsimp [WeierstrassCurve.toAffine]
                linear_combination hα0
              rw [psiPstar_Pstar_of_ne W x₀ hPstar hPt] at he
              simp [Fin.sum_univ_four, hc'2] at he
              have hm_eq : c' 3 * x₀ + c' 1 = m := by
                have : c' 3 * x₀ + c' 1 = c' 3 * (x₀ - x₁) := by linear_combination hres
                rw [this]; dsimp [x₁, m]; field_simp; ring
              simp only [R₂, eval_sub, eval_mul, eval_C, eval_X, eval_alphaPoly, eval_qPoly,
                sub_self, mul_zero, zero_sub]
              have hmul := congrArg ((W.a₁ * x₀ + W.a₃) * ·) he
              rw [mul_zero, mul_add, mul_add, mul_div_cancel₀ _ hαne] at hmul
              linear_combination -hmul + (W.a₁ * x₀ + W.a₃) * hm_eq
        omega

/-- **Lemma 3(b)(iii), Part 2:** No 3 distinct points of `psiPstar(W(F))` are linearly dependent. -/
theorem psiPstar_three_li (W : WeierstrassCurve F) [W.IsElliptic] (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0)
    (P₁ P₂ P₃ : W.toAffine.Point) (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h23 : P₂ ≠ P₃) :
    LinearIndependent F ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂,
      psiPstar W x₀ hPstar P₃] := by
  classical
  by_contra hdep
  -- Pass to `K = AlgebraicClosure F` (which is infinite!)
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  let WK : WeierstrassCurve K := W.map f
  haveI hWK : WK.IsElliptic := by
    have hΔ : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
    have hΔK : WK.Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero f).mpr hΔ
    exact ⟨Units.mk0 WK.Δ hΔK, rfl⟩
  have hPstarK : WK.toAffine.Nonsingular (f x₀) 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at hPstar ⊢
    refine ⟨?_, ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff] at hPstar ⊢
      have := congrArg f hPstar.1
      simpa [WK] using this
    · rcases hPstar.2 with h1 | h2
      · left; intro h0; apply h1; apply f.injective
        simpa [WK, map_ofNat] using h0
      · right; intro h0; apply h2; apply f.injective
        simpa [WK, map_ofNat] using h0
  let v : Fin 3 → Fin 4 → F := ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂,
    psiPstar W x₀ hPstar P₃]
  -- Two of the 3 vectors are linearly independent (by `psiPstar_not_proportional`), so `v 0, v 1`
  -- span a 2D subspace containing `v 2` (since `v 0, v 1, v 2` are dependent)
  have h01_li : LinearIndependent F ![v 0, v 1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hrel : c 0 • psiPstar W x₀ hPstar P₁ + c 1 • psiPstar W x₀ hPstar P₂ = 0 := by
      simpa [Fin.sum_univ_two, v] using hc
    by_cases hc0 : c 0 = 0
    · have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at hrel
        exact (smul_eq_zero.mp hrel).resolve_right (psiPstar_ne_zero W x₀ hPstar P₂)
      fin_cases i <;> assumption
    · exfalso
      have hc1 : c 1 ≠ 0 := by
        intro h1; rw [h1, zero_smul, add_zero] at hrel
        exact hc0 ((smul_eq_zero.mp hrel).resolve_right (psiPstar_ne_zero W x₀ hPstar P₁))
      have hprop : psiPstar W x₀ hPstar P₁ = (-(c 0)⁻¹ * c 1) • psiPstar W x₀ hPstar P₂ := by
        have h1 : c 0 • psiPstar W x₀ hPstar P₁ = (-c 1) • psiPstar W x₀ hPstar P₂ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hrel
        have := congrArg ((c 0)⁻¹ • ·) h1
        simpa [smul_smul, inv_mul_cancel₀ hc0, neg_mul] using this
      exact h12 (psiPstar_not_proportional W x₀ hPstar (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc0)) hc1) hprop)
  -- Express `v 2 = a • v 0 + b • v 1` with `a ≠ 0` and `b ≠ 0`
  have h2_comb : ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ v 2 = a • v 0 + b • v 1 := by
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨c, hc, i, hci⟩ := hdep
    have hc2 : c 2 ≠ 0 := by
      intro h2
      have h01 : c 0 • v 0 + c 1 • v 1 = 0 := by
        simpa [Fin.sum_univ_three, h2, v] using hc
      have h0 := Fintype.linearIndependent_iff.mp h01_li ![c 0, c 1] (by simpa [Fin.sum_univ_two] using h01)
      fin_cases i
      · exact hci (h0 0)
      · exact hci (h0 1)
      · exact hci h2
    let a := -(c 2)⁻¹ * c 0
    let b := -(c 2)⁻¹ * c 1
    have hv2 : v 2 = a • v 0 + b • v 1 := by
      have hrel : c 2 • v 2 = (-c 0) • v 0 + (-c 1) • v 1 := by
        have h3 : c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = 0 := by simpa [Fin.sum_univ_three, v] using hc
        funext j; have := congrFun h3 j; simp at this ⊢; linear_combination this
      have := congrArg ((c 2)⁻¹ • ·) hrel
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hc2, one_smul] at this
      simpa [a, b, neg_mul, mul_neg] using this
    have ha : a ≠ 0 := by
      intro ha0; rw [ha0, zero_smul, zero_add] at hv2
      have hb0 : b ≠ 0 := fun hb => psiPstar_ne_zero W x₀ hPstar P₃ (by simpa [hb, v] using hv2)
      exact h23 (psiPstar_not_proportional W x₀ hPstar hb0 hv2).symm
    have hb : b ≠ 0 := by
      intro hb0; rw [hb0, zero_smul, add_zero] at hv2
      exact h13 (psiPstar_not_proportional W x₀ hPstar ha hv2).symm
    exact ⟨a, b, ha, hb, hv2⟩
  obtain ⟨a, b, ha, hb, hv2⟩ := h2_comb
  -- Lift `v 0, v 1` to `u₀, u₁ ∈ K⁴`
  let u₀ : Fin 4 → K := fun j => f (v 0 j)
  let u₁ : Fin 4 → K := fun j => f (v 1 j)
  -- Helper: `Q1Star` and `Q2Star` over `K` vanish on `s • u₀ + t • u₁` for ALL `s, t ∈ K`
  have hQ_van : ∀ (Q : Quadric F 4),
      evalQuadric Q (v 0) = 0 → evalQuadric Q (v 1) = 0 → evalQuadric Q (v 2) = 0 →
      ∀ s t : K, evalQuadric (fun m => f (Q m)) (s • u₀ + t • u₁) = 0 := by
    intro Q hQ0 hQ1 hQ2 s t
    have hbilin_F : ∀ (p q : F),
        evalQuadric Q (p • v 0 + q • v 1) =
          p ^ 2 * evalQuadric Q (v 0) +
          p * q * (∑ m : QuadraticMonomial 4, Q m * (v 0 m.1.1 * v 1 m.1.2 + v 1 m.1.1 * v 0 m.1.2)) +
          q ^ 2 * evalQuadric Q (v 1) := by
      intro p q
      simp only [evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hbilin_K :
        evalQuadric (fun m => f (Q m)) (s • u₀ + t • u₁) =
          s ^ 2 * evalQuadric (fun m => f (Q m)) u₀ +
          s * t * (∑ m : QuadraticMonomial 4, f (Q m) * (u₀ m.1.1 * u₁ m.1.2 + u₁ m.1.1 * u₀ m.1.2)) +
          t ^ 2 * evalQuadric (fun m => f (Q m)) u₁ := by
      simp only [evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hcross_F : ∑ m : QuadraticMonomial 4, Q m * (v 0 m.1.1 * v 1 m.1.2 + v 1 m.1.1 * v 0 m.1.2) = 0 := by
      have h := hbilin_F a b
      rw [← hv2, hQ2, hQ0, hQ1, mul_zero, mul_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero ha hb)
    rw [hbilin_K]
    have h0K : evalQuadric (fun m => f (Q m)) u₀ = 0 := by
      have := congrArg f hQ0; simpa [evalQuadric, u₀, map_sum, map_mul] using this
    have h1K : evalQuadric (fun m => f (Q m)) u₁ = 0 := by
      have := congrArg f hQ1; simpa [evalQuadric, u₁, map_sum, map_mul] using this
    have hcK : ∑ m : QuadraticMonomial 4, f (Q m) * (u₀ m.1.1 * u₁ m.1.2 + u₁ m.1.1 * u₀ m.1.2) = 0 := by
      have := congrArg f hcross_F; simpa [u₀, u₁, map_sum, map_add, map_mul] using this
    rw [h0K, h1K, hcK]; ring
  have hQ1K : ∀ s t : K, evalQuadric (Q1Star WK (f x₀)) (s • u₀ + t • u₁) = 0 := by
    have heq : Q1Star WK (f x₀) = fun m => f (Q1Star W x₀ m) := by
      funext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp [Q1Star, WK]
    rw [heq]
    exact hQ_van (Q1Star W x₀) (evalQuadric_Q1Star_psiPstar W x₀ hPstar P₁)
      (evalQuadric_Q1Star_psiPstar W x₀ hPstar P₂) (evalQuadric_Q1Star_psiPstar W x₀ hPstar P₃)
  have hQ2K : ∀ s t : K, evalQuadric (Q2Star WK (f x₀)) (s • u₀ + t • u₁) = 0 := by
    have heq : Q2Star WK (f x₀) = fun m => f (Q2Star W x₀ m) := by
      funext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp [Q2Star, WK, qCoeffU, qCoeffV]
    rw [heq]
    exact hQ_van (Q2Star W x₀) (evalQuadric_Q2Star_psiPstar W x₀ hPstar P₁)
      (evalQuadric_Q2Star_psiPstar W x₀ hPstar P₂) (evalQuadric_Q2Star_psiPstar W x₀ hPstar P₃)
  -- `u₀, u₁` are linearly independent over `K` (since `v 0, v 1` are linearly independent over `F`)
  have hu01_li : LinearIndependent K ![u₀, u₁] := by
    -- Pick two coordinates where the 2×2 minor of `v 0, v 1` is nonzero
    have hnot_prop : ∀ c : K, u₀ ≠ c • u₁ := by
      intro c hc
      -- Find `i` with `v 1 i ≠ 0` and `j` with `v 0 i * v 1 j ≠ v 0 j * v 1 i`
      have hex : ∃ i j : Fin 4, v 0 i * v 1 j ≠ v 0 j * v 1 i := by
        by_contra hall
        push Not at hall
        have hv1ne : v 1 ≠ 0 := psiPstar_ne_zero W x₀ hPstar P₂
        obtain ⟨i, hi⟩ : ∃ i, v 1 i ≠ 0 := by
          by_contra h; push Not at h; exact hv1ne (funext h)
        have hprop : v 0 = (v 0 i / v 1 i) • v 1 := by
          funext j; simp only [Pi.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, eq_div_iff hi]; exact hall j i
        have hrel := Fintype.linearIndependent_iff.mp h01_li ![1, -(v 0 i / v 1 i)] (by
          rw [Fin.sum_univ_two]; dsimp
          rw [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
          exact hprop) 0
        exact one_ne_zero hrel
      obtain ⟨i, j, hij⟩ := hex
      have hi := congrFun hc i
      have hj := congrFun hc j
      simp only [Pi.smul_apply, smul_eq_mul] at hi hj
      apply hij
      apply f.injective
      have : f (v 0 i) * f (v 1 j) = f (v 0 j) * f (v 1 i) := by
        change u₀ i * u₁ j = u₀ j * u₁ i
        rw [hi, hj]; ring
      simpa [map_mul] using this
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hrel : c 0 • u₀ + c 1 • u₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    by_cases hc0 : c 0 = 0
    · have hu1ne : u₁ ≠ 0 := by
        intro h0; apply psiPstar_ne_zero W x₀ hPstar P₂
        funext j; exact f.injective (by simpa [u₁, v] using congrFun h0 j)
      have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at hrel
        exact (smul_eq_zero.mp hrel).resolve_right hu1ne
      fin_cases i <;> assumption
    · exfalso
      apply hnot_prop (-(c 0)⁻¹ * c 1)
      have h1 : c 0 • u₀ = (-c 1) • u₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hrel
      have := congrArg ((c 0)⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ hc0, neg_mul] using this
  -- Pick a nonzero hyperplane `cK : Fin 4 → K` containing `u₀` and `u₁`
  have hhyper : ∃ cK : Fin 4 → K, cK ≠ 0 ∧
      (∑ j : Fin 4, cK j * u₀ j = 0) ∧ (∑ j : Fin 4, cK j * u₁ j = 0) := by
    let φ : (Fin 4 → K) →ₗ[K] (Fin 2 → K) :=
      { toFun := fun w r => ∑ j : Fin 4, w j * ![u₀, u₁] r j
        map_add' := fun x y => by funext r; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a x => by funext r; simp [Finset.mul_sum, mul_assoc] }
    have hker_pos : 0 < Module.finrank K (LinearMap.ker φ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 : Module.finrank K (LinearMap.range φ) ≤ 2 :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      rw [Module.finrank_fin_fun] at h1
      omega
    have hne : LinearMap.ker φ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨cK, hcK_mem, hcK_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨cK, hcK_ne, ?_, ?_⟩
    · exact congrFun (LinearMap.mem_ker.mp hcK_mem) 0
    · exact congrFun (LinearMap.mem_ker.mp hcK_mem) 1
  obtain ⟨cK, hcK_ne, hcK0, hcK1⟩ := hhyper
  -- Pick 5 distinct elements of `K` (possible since `K = AlgebraicClosure F` is infinite!)
  have : Infinite K := IsAlgClosed.instInfinite
  let ts : ℕ → K := Infinite.natEmbedding K
  have hts_inj : Function.Injective ts := (Infinite.natEmbedding K).injective
  -- For each `n < 5`, `u₀ + ts n • u₁` is nonzero and satisfies `Q1Star = Q2Star = 0`,
  -- hence gives a point `P_n ∈ WK(K)` in the hyperplane `cK`
  have hpt : ∀ n : Fin 5, ∃ P : WK.toAffine.Point, ∃ α : K, α ≠ 0 ∧
      u₀ + ts n • u₁ = α • psiPstar WK (f x₀) hPstarK P := by
    intro n
    have hne : u₀ + ts n • u₁ ≠ 0 := by
      intro h0
      have := Fintype.linearIndependent_iff.mp hu01_li ![1, ts n] (by
        simpa [Fin.sum_univ_two] using h0) 0
      exact one_ne_zero this
    exact (psiPstar_quadrics_iff WK (f x₀) hPstarK (u₀ + ts n • u₁) hne).mp
      ⟨by simpa using hQ1K 1 (ts n), by simpa using hQ2K 1 (ts n)⟩
  choose Pts αs hαs hPts using hpt
  have hPts_inj : Function.Injective Pts := by
    intro i j hij
    have h1 := hPts i
    have h2 := hPts j
    rw [hij] at h1
    -- `u₀ + ts i • u₁ = (αs i / αs j) • (u₀ + ts j • u₁)`
    let r := αs i / αs j
    have hcomb : (1 - r) • u₀ + (ts i - r * ts j) • u₁ = 0 := by
      have hsub : (u₀ + ts i • u₁) - r • (u₀ + ts j • u₁) = 0 := by
        rw [h1, h2, smul_smul, div_mul_cancel₀ _ (hαs j), sub_self]
      funext k; have := congrFun hsub k; simp at this ⊢; linear_combination this
    have h0 := Fintype.linearIndependent_iff.mp hu01_li ![1 - r, ts i - r * ts j]
      (by simpa [Fin.sum_univ_two] using hcomb)
    have hr1 : r = 1 := by have h00 := h0 0; dsimp at h00; linear_combination -h00
    have hts : ts i = ts j := by have h01 := h0 1; dsimp at h01; rw [hr1, one_mul] at h01; linear_combination h01
    exact Fin.ext (hts_inj hts)
  have hcard5 : (Finset.univ.image Pts).card = 5 := by
    rw [Finset.card_image_of_injective _ hPts_inj, Finset.card_fin]
  have hle4 : (Finset.univ.image Pts).card ≤ 4 := by
    refine psiPstar_hyperplane_card_le_four WK (f x₀) hPstarK cK hcK_ne _ fun P hP => ?_
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hP
    have hsum : ∑ j : Fin 4, cK j * (u₀ + ts n • u₁) j = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [hcK0, zero_add]
      have : ∑ j : Fin 4, cK j * (ts n * u₁ j) = ts n * ∑ j : Fin 4, cK j * u₁ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hcK1, mul_zero]
    rw [hPts n] at hsum
    have : αs n * ∑ j : Fin 4, cK j * psiPstar WK (f x₀) hPstarK (Pts n) j = 0 := by
      rw [Finset.mul_sum]
      simpa [Pi.smul_apply, smul_eq_mul, mul_left_comm] using hsum
    exact (mul_eq_zero.mp this).resolve_left (hαs n)
  omega

end HyperplaneBound

/-! ### Part (b)(iv): Arc property and Schur-square dimension 8 for any `A ⊆ H` with `|A| ≥ 23` -/

section SubsetArcAndRank

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Degree-parity lemma in `F[X]`: if `B² - α A B - β A² = 0` with `deg α ≤ 1` and `β` monic of
degree `3`, then `A = 0` and `B = 0`. -/
private theorem betaPoly_monic_and_deg (W : WeierstrassCurve F) :
    (betaPoly W).Monic ∧ (betaPoly W).natDegree = 3 := by
  have hlt : (C W.a₂ * X ^ 2 + (C W.a₄ * X + C W.a₆)).natDegree < (X ^ 3 : F[X]).natDegree := by
    rw [natDegree_X_pow]
    have h1 : (C W.a₂ * X ^ 2).natDegree ≤ 2 := (natDegree_mul_le).trans (by simp)
    have h2 : (C W.a₄ * X + C W.a₆).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
    have h3 : (C W.a₂ * X ^ 2 + (C W.a₄ * X + C W.a₆)).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le h1 (by omega))
    omega
  have hdeg_lt : (C W.a₂ * X ^ 2 + (C W.a₄ * X + C W.a₆)).degree < (X ^ 3 : F[X]).degree :=
    degree_lt_degree hlt
  have heq : betaPoly W = X ^ 3 + (C W.a₂ * X ^ 2 + (C W.a₄ * X + C W.a₆)) := by
    dsimp [betaPoly]; ring
  rw [heq]
  exact ⟨(monic_X_pow 3).add_of_left hdeg_lt,
    by rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]⟩

private theorem norm_poly_eq_zero_imp (W : WeierstrassCurve F) (A B : F[X])
    (h : B ^ 2 - alphaPoly W * A * B - betaPoly W * A ^ 2 = 0) : A = 0 ∧ B = 0 := by
  have hA0 : A = 0 := by
    by_contra hA
    obtain ⟨hβ_mon, hβ_deg⟩ := betaPoly_monic_and_deg W
    have hRHS_deg : (betaPoly W * A ^ 2).natDegree = 3 + 2 * A.natDegree := by
      rw [hβ_mon.natDegree_mul' (pow_ne_zero 2 hA), hβ_deg, natDegree_pow]
    have heq : B ^ 2 - alphaPoly W * A * B = betaPoly W * A ^ 2 := sub_eq_zero.mp h
    have hα_deg : (alphaPoly W).natDegree ≤ 1 := by
      dsimp [alphaPoly]
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
    by_cases hB0 : B = 0
    · rw [hB0] at heq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self] at heq
      have hne : betaPoly W * A ^ 2 ≠ 0 := mul_ne_zero hβ_mon.ne_zero (pow_ne_zero 2 hA)
      exact hne heq.symm
    · by_cases hlt : B.natDegree ≤ A.natDegree + 1
      · have h1 : (B ^ 2).natDegree ≤ 2 * A.natDegree + 2 := by rw [natDegree_pow]; omega
        have h2 : (alphaPoly W * A * B).natDegree ≤ 2 * A.natDegree + 2 := by
          have ha := natDegree_mul_le (p := alphaPoly W) (q := A)
          have hb := natDegree_mul_le (p := alphaPoly W * A) (q := B)
          omega
        have hL := (natDegree_sub_le (B ^ 2) (alphaPoly W * A * B)).trans (max_le h1 h2)
        rw [heq, hRHS_deg] at hL
        omega
      · push Not at hlt
        have h2 : (alphaPoly W * A * B).natDegree < (B ^ 2).natDegree := by
          have ha := natDegree_mul_le (p := alphaPoly W) (q := A)
          have hb := natDegree_mul_le (p := alphaPoly W * A) (q := B)
          rw [natDegree_pow]; omega
        have hL : (B ^ 2 - alphaPoly W * A * B).natDegree = 2 * B.natDegree := by
          rw [natDegree_sub_eq_left_of_natDegree_lt h2, natDegree_pow]
        rw [heq, hRHS_deg] at hL
        omega
  refine ⟨hA0, ?_⟩
  rw [hA0] at h
  simpa using h

/-- **Lemma 3(b)(iv), Part 1 (arc property):** If `H ≤ W(F)` has index 2 with `t ∉ H` and
`A ⊆ H`, then `psiPstar(A)` is an `|A|`-arc in `F⁴`. -/
theorem psiPstar_subset_isArc (W : WeierstrassCurve F) [W.IsElliptic] (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0)
    (H : AddSubgroup W.toAffine.Point) (ht : targetPoint W x₀ hPstar ∉ H)
    (A : Finset W.toAffine.Point) (hAH : ∀ P ∈ A, P ∈ H) :
    (A.image (psiPstar W x₀ hPstar)).card = A.card ∧
      IsArc F (A.image (psiPstar W x₀ hPstar)) := by
  have hinj : Function.Injective (psiPstar W x₀ hPstar) := fun P Q h =>
    psiPstar_not_proportional W x₀ hPstar one_ne_zero (by simpa using h)
  refine ⟨Finset.card_image_of_injective A hinj, ?_⟩
  intro U hU hUcard
  -- Pull `U` back to a subset `B ⊆ A` of the same cardinality
  let B : Finset W.toAffine.Point := A.filter (fun P => psiPstar W x₀ hPstar P ∈ U)
  have hBU : B.image (psiPstar W x₀ hPstar) = U := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, B]
    constructor
    · rintro ⟨P, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hv
      obtain ⟨P, hPA, rfl⟩ := Finset.mem_image.mp (hU hv)
      exact ⟨P, ⟨hPA, hv⟩, rfl⟩
  have hBcard : B.card = U.card := by
    rw [← hBU, Finset.card_image_of_injective B hinj]
  -- Helper: any subset of size `≤ 3` is linearly independent by `psiPstar_three_li`
  have hle3 : ∀ (B' : Finset W.toAffine.Point), B'.card ≤ 3 →
      LinearIndependent F (fun x : (B'.image (psiPstar W x₀ hPstar)) => x.1) := by
    intro B' hB'3
    rcases Nat.lt_or_eq_of_le hB'3 with hlt | heq3
    · -- Size 0, 1, or 2
      rw [Fintype.linearIndependent_iff]
      intro c hc x
      have hcard_img : (B'.image (psiPstar W x₀ hPstar)).card = B'.card :=
        Finset.card_image_of_injective B' hinj
      by_cases h1 : B'.card = 1
      · obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp h1
        have hx : x = ⟨psiPstar W x₀ hPstar P, by simp⟩ := Subtype.ext (by simpa using x.2)
        have huniv : (Finset.univ : Finset (({P} : Finset _).image (psiPstar W x₀ hPstar))) =
            {⟨psiPstar W x₀ hPstar P, by simp⟩} := by
          ext ⟨y, hy⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff, true_iff]
          simpa using hy
        rw [huniv, Finset.sum_singleton] at hc
        rw [hx]
        exact (smul_eq_zero.mp hc).resolve_right (psiPstar_ne_zero W x₀ hPstar P)
      · have h2 : B'.card = 2 := by
          have hpos : 0 < (B'.image (psiPstar W x₀ hPstar)).card := Finset.card_pos.mpr ⟨x.1, x.2⟩
          omega
        obtain ⟨P, Q, hPQ, rfl⟩ := Finset.card_eq_two.mp h2
        have hne_v : psiPstar W x₀ hPstar P ≠ psiPstar W x₀ hPstar Q := fun h => hPQ (hinj h)
        let xP : ({P, Q} : Finset _).image (psiPstar W x₀ hPstar) := ⟨psiPstar W x₀ hPstar P, by simp⟩
        let xQ : ({P, Q} : Finset _).image (psiPstar W x₀ hPstar) := ⟨psiPstar W x₀ hPstar Q, by simp⟩
        have hxPQ : xP ≠ xQ := fun h => hne_v (congrArg Subtype.val h)
        have huniv : (Finset.univ : Finset (({P, Q} : Finset _).image (psiPstar W x₀ hPstar))) = {xP, xQ} := by
          ext ⟨y, hy⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff, xP, xQ]
          simpa [Finset.image_insert, Finset.image_singleton] using hy
        rw [huniv, Finset.sum_pair hxPQ] at hc
        have h0 : c xP = 0 ∧ c xQ = 0 := by
          by_cases hcP : c xP = 0
          · rw [hcP, zero_smul, zero_add] at hc
            exact ⟨hcP, (smul_eq_zero.mp hc).resolve_right (psiPstar_ne_zero W x₀ hPstar Q)⟩
          · exfalso
            have hcQ : c xQ ≠ 0 := by
              intro hQ0; rw [hQ0, zero_smul, add_zero] at hc
              exact hcP ((smul_eq_zero.mp hc).resolve_right (psiPstar_ne_zero W x₀ hPstar P))
            have hprop : psiPstar W x₀ hPstar P = (-(c xP)⁻¹ * c xQ) • psiPstar W x₀ hPstar Q := by
              have h1' : c xP • psiPstar W x₀ hPstar P = (-c xQ) • psiPstar W x₀ hPstar Q := by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hc
              have := congrArg ((c xP)⁻¹ • ·) h1'
              simpa [smul_smul, inv_mul_cancel₀ hcP, neg_mul] using this
            exact hPQ (psiPstar_not_proportional W x₀ hPstar
              (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hcP)) hcQ) hprop)
        have : x = xP ∨ x = xQ := by
          have := Finset.mem_univ x; rw [huniv, Finset.mem_insert, Finset.mem_singleton] at this; exact this
        rcases this with rfl | rfl
        · exact h0.1
        · exact h0.2
    · -- Size 3
      obtain ⟨P₁, P₂, P₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp heq3
      have hli3 := psiPstar_three_li W x₀ hPstar P₁ P₂ P₃ h12 h13 h23
      rw [Fintype.linearIndependent_iff]
      intro c hc x
      let e3 : Fin 3 ≃ (({P₁, P₂, P₃} : Finset _).image (psiPstar W x₀ hPstar)) :=
        Equiv.ofBijective
          (fun i => ⟨![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂, psiPstar W x₀ hPstar P₃] i,
            by fin_cases i <;> simp⟩)
          ⟨fun i j hij => by
            fin_cases i <;> fin_cases j <;> simp_all [hinj.eq_iff],
           fun ⟨y, hy⟩ => by
            simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
              Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩⟩
      have hsum : ∑ i : Fin 3, c (e3 i) •
          ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂, psiPstar W x₀ hPstar P₃] i = 0 := by
        rw [← Equiv.sum_comp e3] at hc
        exact hc
      have h0 := Fintype.linearIndependent_iff.mp hli3 _ hsum (e3.symm x)
      simpa using h0
  by_cases hU4 : U.card ≤ 3
  · rw [← hBU]; exact hle3 B (by omega)
  · -- `U.card = 4`
    have hB4 : B.card = 4 := by omega
    -- Extract 4 distinct elements `P₁, P₂, P₃, P₄` of `B`
    obtain ⟨P₁, hP₁B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨P₂, P₃, P₄, h23, h24, h34, hBerase⟩ := Finset.card_eq_three.mp
      (by rw [Finset.card_erase_of_mem hP₁B, hB4] : (B.erase P₁).card = 3)
    have hB_eq : B = {P₁, P₂, P₃, P₄} := by
      rw [← Finset.insert_erase hP₁B, hBerase]
    have h12 : P₁ ≠ P₂ := fun h => (Finset.mem_erase.mp (hBerase ▸ Finset.mem_insert_self P₂ {P₃, P₄})).1 h.symm
    have h13 : P₁ ≠ P₃ := fun h => (Finset.mem_erase.mp (hBerase ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self P₃ {P₄}))).1 h.symm
    have h14 : P₁ ≠ P₄ := fun h => (Finset.mem_erase.mp (hBerase ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self P₄)))).1 h.symm
    have hP1H : P₁ ∈ H := hAH P₁ (Finset.mem_filter.mp (show P₁ ∈ B by rw [hB_eq]; simp)).1
    have hP2H : P₂ ∈ H := hAH P₂ (Finset.mem_filter.mp (show P₂ ∈ B by rw [hB_eq]; simp)).1
    have hP3H : P₃ ∈ H := hAH P₃ (Finset.mem_filter.mp (show P₃ ∈ B by rw [hB_eq]; simp)).1
    have hP4H : P₄ ∈ H := hAH P₄ (Finset.mem_filter.mp (show P₄ ∈ B by rw [hB_eq]; simp)).1
    -- Suppose `U` is linearly dependent
    by_contra hdep
    let e4 : Fin 4 ≃ U :=
      Equiv.ofBijective
        (fun i => ⟨![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂,
          psiPstar W x₀ hPstar P₃, psiPstar W x₀ hPstar P₄] i,
          by rw [← hBU, hB_eq]; fin_cases i <;> simp⟩)
        ⟨fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp_all [hinj.eq_iff],
         fun ⟨y, hy⟩ => by
          rw [← hBU, hB_eq] at hy
          simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
            Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩⟩
    have hdep4 : ¬ LinearIndependent F ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂,
        psiPstar W x₀ hPstar P₃, psiPstar W x₀ hPstar P₄] := by
      intro hli4
      apply hdep
      have heq_f : (fun x : U => x.1) =
          (![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂,
            psiPstar W x₀ hPstar P₃, psiPstar W x₀ hPstar P₄]) ∘ e4.symm := by
        funext x; exact congrArg Subtype.val (e4.apply_symm_apply x).symm
      rw [heq_f]
      exact hli4.comp e4.symm e4.symm.injective
    -- Since `P₁, P₂, P₃` are linearly independent, `ψ(P₄) ∈ span {ψ(P₁), ψ(P₂), ψ(P₃)}`
    have hli3 := psiPstar_three_li W x₀ hPstar P₁ P₂ P₃ h12 h13 h23
    -- Set `P₄' = t - (P₁ + P₂ + P₃) ∉ H`, so `P₄'` is distinct from `P₁, P₂, P₃, P₄`
    let P₄' := targetPoint W x₀ hPstar - (P₁ + P₂ + P₃)
    have hP4'notH : P₄' ∉ H := by
      intro hmem
      apply ht
      have : targetPoint W x₀ hPstar = P₄' + (P₁ + P₂ + P₃) := by dsimp only [P₄']; abel
      rw [this]
      exact H.add_mem hmem (H.add_mem (H.add_mem hP1H hP2H) hP3H)
    have h14' : P₁ ≠ P₄' := fun h => hP4'notH (h ▸ hP1H)
    have h24' : P₂ ≠ P₄' := fun h => hP4'notH (h ▸ hP2H)
    have h34' : P₃ ≠ P₄' := fun h => hP4'notH (h ▸ hP3H)
    have h44' : P₄ ≠ P₄' := fun h => hP4'notH (h ▸ hP4H)
    have hdep4' := psiPstar_dep_of_sum_eq_target W x₀ hPstar P₁ P₂ P₃ P₄' h12 h13 h14' h23 h24' h34'
      (by dsimp [P₄']; abel)
    -- Both `ψ(P₄)` and `ψ(P₄')` lie in `span {ψ(P₁), ψ(P₂), ψ(P₃)}` (a 3D hyperplane!)
    have hmem_span : ∀ v : Fin 4 → F,
        ¬ LinearIndependent F ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂,
          psiPstar W x₀ hPstar P₃, v] →
        v ∈ Submodule.span F (Set.range ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂,
          psiPstar W x₀ hPstar P₃]) := by
      intro v hdv
      rw [Fintype.linearIndependent_iff] at hdv
      push Not at hdv
      obtain ⟨c, hc, i, hci⟩ := hdv
      have hc3 : c 3 ≠ 0 := by
        intro h3
        have h012 : ∑ j : Fin 3, c j.castSucc •
            ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂, psiPstar W x₀ hPstar P₃] j = 0 := by
          simpa [Fin.sum_univ_four, Fin.sum_univ_three, h3] using hc
        have h0 := Fintype.linearIndependent_iff.mp hli3 _ h012
        fin_cases i
        · exact hci (h0 0)
        · exact hci (h0 1)
        · exact hci (h0 2)
        · exact hci h3
      have hv : v = (-(c 3)⁻¹ * c 0) • psiPstar W x₀ hPstar P₁ +
          (-(c 3)⁻¹ * c 1) • psiPstar W x₀ hPstar P₂ +
          (-(c 3)⁻¹ * c 2) • psiPstar W x₀ hPstar P₃ := by
        have hrel : c 3 • v = (-c 0) • psiPstar W x₀ hPstar P₁ +
            (-c 1) • psiPstar W x₀ hPstar P₂ + (-c 2) • psiPstar W x₀ hPstar P₃ := by
          funext j; have := congrFun hc j; simp [Fin.sum_univ_four] at this ⊢; linear_combination this
        have := congrArg ((c 3)⁻¹ • ·) hrel
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hc3, one_smul] at this
        simpa [neg_mul, mul_neg] using this
      rw [hv]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    have h4_in := hmem_span _ hdep4
    have h4'_in := hmem_span _ hdep4'
    -- Pick a nonzero linear form `c : Fin 4 → F` vanishing on `span {ψ(P₁), ψ(P₂), ψ(P₃)}`
    let φ : (Fin 4 → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun w r => ∑ j : Fin 4, w j *
          ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂, psiPstar W x₀ hPstar P₃] r j
        map_add' := fun x y => by funext r; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a x => by funext r; simp [Finset.mul_sum, mul_assoc] }
    have hker_pos : 0 < Module.finrank F (LinearMap.ker φ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 : Module.finrank F (LinearMap.range φ) ≤ 3 :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      rw [Module.finrank_fin_fun] at h1
      omega
    have hne : LinearMap.ker φ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have horth_span : ∀ v ∈ Submodule.span F (Set.range ![psiPstar W x₀ hPstar P₁,
        psiPstar W x₀ hPstar P₂, psiPstar W x₀ hPstar P₃]), ∑ j : Fin 4, c j * v j = 0 := by
      let ψ : (Fin 4 → F) →ₗ[F] F :=
        { toFun := fun v => ∑ j : Fin 4, c j * v j
          map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a x => by simp [Finset.mul_sum, mul_left_comm] }
      have hle : Submodule.span F (Set.range ![psiPstar W x₀ hPstar P₁,
          psiPstar W x₀ hPstar P₂, psiPstar W x₀ hPstar P₃]) ≤ LinearMap.ker ψ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact congrFun (LinearMap.mem_ker.mp hc_mem) i
      exact fun v hv => hle hv
    -- All 5 distinct points `{P₁, P₂, P₃, P₄, P₄'}` lie in this hyperplane, contradicting `≤ 4`!
    let S5 : Finset W.toAffine.Point := {P₁, P₂, P₃, P₄, P₄'}
    have hS5_card : S5.card = 5 := by
      simp [S5, h12, h13, h14, h14', h23, h24, h24', h34, h34', h44']
    have hS5_le : S5.card ≤ 4 := by
      refine psiPstar_hyperplane_card_le_four W x₀ hPstar c hc_ne S5 fun P hP => ?_
      simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl | rfl | rfl
      · exact horth_span _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact horth_span _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact horth_span _ (Submodule.subset_span ⟨2, rfl⟩)
      · exact horth_span _ h4_in
      · exact horth_span _ h4'_in
    omega

/-- **Lemma 3(b)(iv), Part 2 (Schur-square dimension 8):** If `H ≤ W(F)` is an index-two subgroup
with `t ∉ H` and `A ⊆ H` has `|A| ≥ 23`, then `dim_F (quadraticEvaluation (psiPstar ∘ A)).range = 8`. -/
theorem psiPstar_subset_schurRank_eq_eight (W : WeierstrassCurve F) [W.IsElliptic] (x₀ : F)
    (hPstar : W.toAffine.Nonsingular x₀ 0)
    (H : AddSubgroup W.toAffine.Point) (ht : targetPoint W x₀ hPstar ∉ H)
    (A : Finset W.toAffine.Point) (hAH : ∀ P ∈ A, P ∈ H) (hAcard : 23 ≤ A.card) :
    Module.finrank F (quadraticEvaluation (fun P : A => psiPstar W x₀ hPstar P.1)).range = 8 := by
  let v : A → Fin 4 → F := fun P => psiPstar W x₀ hPstar P.1
  have hQ1_ker : Q1Star W x₀ ∈ (quadraticEvaluation v).ker := by
    rw [LinearMap.mem_ker]; funext P; exact evalQuadric_Q1Star_psiPstar W x₀ hPstar P.1
  have hQ2_ker : Q2Star W x₀ ∈ (quadraticEvaluation v).ker := by
    rw [LinearMap.mem_ker]; funext P; exact evalQuadric_Q2Star_psiPstar W x₀ hPstar P.1
  -- Show `(quadraticEvaluation v).ker = Submodule.span F {Q1Star W x₀, Q2Star W x₀}`
  have hker_eq : (quadraticEvaluation v).ker = Submodule.span F {Q1Star W x₀, Q2Star W x₀} := by
    apply le_antisymm
    · intro Q hQ
      -- Reduce `Q` modulo `Q1Star` and `Q2Star` to kill `(0, 1)` and `(0, 2)`
      let Q' : Quadric F 4 := Q - Q ⟨(0, 1), by decide⟩ • Q1Star W x₀ - Q ⟨(0, 2), by decide⟩ • Q2Star W x₀
      have hQ'_ker : Q' ∈ (quadraticEvaluation v).ker :=
        Submodule.sub_mem _ (Submodule.sub_mem _ hQ (Submodule.smul_mem _ _ hQ1_ker))
          (Submodule.smul_mem _ _ hQ2_ker)
      have h01 : Q' ⟨(0, 1), by decide⟩ = 0 := by simp [Q', Q1Star, Q2Star]
      have h02 : Q' ⟨(0, 2), by decide⟩ = 0 := by simp [Q', Q1Star, Q2Star]
      set c00 := Q' ⟨(0, 0), by decide⟩
      set c03 := Q' ⟨(0, 3), by decide⟩
      set c11 := Q' ⟨(1, 1), by decide⟩
      set c12 := Q' ⟨(1, 2), by decide⟩
      set c13 := Q' ⟨(1, 3), by decide⟩
      set c22 := Q' ⟨(2, 2), by decide⟩
      set c23 := Q' ⟨(2, 3), by decide⟩
      set c33 := Q' ⟨(3, 3), by decide⟩
      -- Form `A_Q(X)` and `B_Q(X)` as in Appendix B
      let AQ : F[X] := C c03 * X * (X - C x₀) ^ 2 + C c23 * X * (X - C x₀) +
        C c12 * (X - C x₀) - (C c00 * (X - C x₀) ^ 2 + C c22) * alphaPoly W
      let BQ : F[X] := (C c00 * (X - C x₀) ^ 2 + C c22) * betaPoly W +
        (X - C x₀) ^ 2 * (C c33 * X ^ 2 + C c13 * X + C c11)
      let NQ : F[X] := BQ ^ 2 - alphaPoly W * AQ * BQ - betaPoly W * AQ ^ 2
      -- Degree bounds: `deg AQ ≤ 3`, `deg BQ ≤ 5`, `deg NQ ≤ 10`
      have hαdeg : (alphaPoly W).natDegree ≤ 1 := by
        dsimp [alphaPoly]
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
      have hβdeg : (betaPoly W).natDegree ≤ 3 := by
        dsimp [betaPoly]
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
          ((natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp))))
          ((natDegree_mul_le).trans (by simp)))) (by simp))
      have hAQ_deg : AQ.natDegree ≤ 3 := by
        have h1 : (C c03 * X * (X - C x₀) ^ 2).natDegree ≤ 3 := by
          have ha : (C c03 * X).natDegree ≤ 1 := (natDegree_mul_le).trans (by simp)
          have hp : ((X - C x₀) ^ 2).natDegree ≤ 2 := (natDegree_pow_le).trans (by simp)
          exact (natDegree_mul_le).trans (by omega)
        have h2 : (C c23 * X * (X - C x₀)).natDegree ≤ 2 := by
          have ha : (C c23 * X).natDegree ≤ 1 := (natDegree_mul_le).trans (by simp)
          exact (natDegree_mul_le).trans (by rw [natDegree_X_sub_C]; omega)
        have h3 : (C c12 * (X - C x₀)).natDegree ≤ 1 := (natDegree_mul_le).trans (by simp)
        have h4 : ((C c00 * (X - C x₀) ^ 2 + C c22) * alphaPoly W).natDegree ≤ 3 := by
          have hp : ((X - C x₀) ^ 2).natDegree ≤ 2 := (natDegree_pow_le).trans (by simp)
          have ha : (C c00 * (X - C x₀) ^ 2).natDegree ≤ 2 := (natDegree_mul_le).trans (by rw [natDegree_C]; omega)
          have hb : (C c00 * (X - C x₀) ^ 2 + C c22).natDegree ≤ 2 :=
            (natDegree_add_le _ _).trans (max_le ha (by simp))
          exact (natDegree_mul_le).trans (by omega)
        dsimp [AQ]
        exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
          ((natDegree_add_le _ _).trans (max_le h1 (by omega))) (by omega))) h4)
      have hBQ_deg : BQ.natDegree ≤ 5 := by
        have hp : ((X - C x₀) ^ 2).natDegree ≤ 2 := (natDegree_pow_le).trans (by simp)
        have h1 : ((C c00 * (X - C x₀) ^ 2 + C c22) * betaPoly W).natDegree ≤ 5 := by
          have ha : (C c00 * (X - C x₀) ^ 2).natDegree ≤ 2 := (natDegree_mul_le).trans (by rw [natDegree_C]; omega)
          have hb : (C c00 * (X - C x₀) ^ 2 + C c22).natDegree ≤ 2 :=
            (natDegree_add_le _ _).trans (max_le ha (by simp))
          exact (natDegree_mul_le).trans (by omega)
        have h2 : ((X - C x₀) ^ 2 * (C c33 * X ^ 2 + C c13 * X + C c11)).natDegree ≤ 4 := by
          have hc : (C c33 * X ^ 2 + C c13 * X + C c11).natDegree ≤ 2 :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
              ((natDegree_mul_le).trans (by simp)) ((natDegree_mul_le).trans (by simp)))) (by simp))
          exact (natDegree_mul_le).trans (by omega)
        dsimp [BQ]
        exact (natDegree_add_le _ _).trans (max_le h1 (by omega))
      have hNQ_deg : NQ.natDegree ≤ 10 := by
        have h1 : (BQ ^ 2).natDegree ≤ 10 := (natDegree_pow_le).trans (by omega)
        have h2 : (alphaPoly W * AQ * BQ).natDegree ≤ 9 := by
          have ha := natDegree_mul_le (p := alphaPoly W) (q := AQ)
          have hb := natDegree_mul_le (p := alphaPoly W * AQ) (q := BQ)
          omega
        have h3 : (betaPoly W * AQ ^ 2).natDegree ≤ 9 := by
          have ha := natDegree_pow_le (p := AQ) (n := 2)
          have hb := natDegree_mul_le (p := betaPoly W) (q := AQ ^ 2)
          omega
        dsimp [NQ]
        exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le h1 (by omega))) (by omega))
      -- Every affine point `(x, y) ∈ A` has `x ≠ x₀` and `NQ.eval x = 0`
      let Aaff := A.erase 0
      have hAaff_card : 22 ≤ Aaff.card := by
        have h1 := Finset.pred_card_le_card_erase (s := A) (a := 0)
        dsimp only [Aaff]; omega
      let xCoord : W.toAffine.Point → F := fun P =>
        match P with
        | 0 => 0
        | .some x _ _ => x
      let Xset := Aaff.image xCoord
      have hXset_card : 11 ≤ Xset.card := by
        -- Each fiber over `x ∈ Xset` has size ≤ 2, so `Aaff.card ≤ 2 * Xset.card`
        have hsum := Finset.card_eq_sum_card_fiberwise (f := xCoord) (s := Aaff) (t := Xset)
          (fun P hP => Finset.mem_image_of_mem xCoord hP)
        have hle : Aaff.card ≤ ∑ _x ∈ Xset, 2 := by
          rw [hsum]
          refine Finset.sum_le_sum fun x _ => ?_
          refine card_affine_with_x_eq_le_two W x _ fun P hP => ?_
          have hPaff := (Finset.mem_filter.mp hP).1
          have hPx := (Finset.mem_filter.mp hP).2
          cases P with
          | zero => exact ((Finset.mem_erase.mp hPaff).1 rfl).elim
          | some x' y' h' => dsimp [xCoord] at hPx; subst hPx; exact ⟨y', h', rfl⟩
        rw [Finset.sum_const, smul_eq_mul] at hle
        omega
      have hXset_roots : ∀ x ∈ Xset, NQ.eval x = 0 := by
        intro x hx
        obtain ⟨P, hPaff, rfl⟩ := Finset.mem_image.mp hx
        have hP0 : P ≠ 0 := (Finset.mem_erase.mp hPaff).1
        have hPA : P ∈ A := (Finset.mem_erase.mp hPaff).2
        have hPH : P ∈ H := hAH P hPA
        cases P with
        | zero => exact (hP0 rfl).elim
        | some x y h =>
          -- `x ≠ x₀` because both `t` and `P_* = -t` lie outside `H`
          have hx0 : x ≠ x₀ := by
            intro heq
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 hPstar.1 heq with hy | hy
            · have hPeq : WeierstrassCurve.Affine.Point.some x y h = -targetPoint W x₀ hPstar := by
                rw [targetPoint, neg_neg]; subst heq; subst hy; rfl
              exact ht (by rw [← neg_neg (targetPoint W x₀ hPstar), ← hPeq]; exact H.neg_mem hPH)
            · have hPeq : WeierstrassCurve.Affine.Point.some x y h = targetPoint W x₀ hPstar := by
                rw [targetPoint, WeierstrassCurve.Affine.Point.neg_some]; subst heq; subst hy; rfl
              exact ht (hPeq ▸ hPH)
          have hQ'eval : evalQuadric Q' (psiPstar W x₀ hPstar (.some x y h)) = 0 :=
            congrFun (LinearMap.mem_ker.mp hQ'_ker) ⟨.some x y h, hPA⟩
          rw [psiPstar_some_of_ne W x₀ hPstar h hx0] at hQ'eval
          have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx0
          have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
          dsimp [WeierstrassCurve.toAffine] at heq
          have hAB_eval : AQ.eval x * y + BQ.eval x = 0 := by
            let L4 : List (QuadraticMonomial 4) :=
              [⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
               ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 2), by decide⟩,
               ⟨(2, 3), by decide⟩, ⟨(3, 3), by decide⟩]
            have hnodup4 : L4.Nodup := by decide
            have huniv4 : (Finset.univ : Finset (QuadraticMonomial 4)) = L4.toFinset := by
              ext ⟨⟨a, b⟩, hab⟩
              fin_cases a <;> fin_cases b <;> first | (simp [L4]; done) | exact absurd hab (by decide)
            rw [evalQuadric, huniv4, List.sum_toFinset _ hnodup4] at hQ'eval
            simp only [L4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              h01, h02, zero_mul, zero_add] at hQ'eval
            have hv0 : (![y, 1, y / (x - x₀), x] : Fin 4 → F) 0 = y := rfl
            have hv1 : (![y, 1, y / (x - x₀), x] : Fin 4 → F) 1 = 1 := rfl
            have hv2 : (![y, 1, y / (x - x₀), x] : Fin 4 → F) 2 = y / (x - x₀) := rfl
            have hv3 : (![y, 1, y / (x - x₀), x] : Fin 4 → F) 3 = x := rfl
            simp only [hv0, hv1, hv2, hv3] at hQ'eval
            simp only [AQ, BQ, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
              eval_alphaPoly, eval_betaPoly]
            field_simp at hQ'eval
            linear_combination hQ'eval - (c00 * (x - x₀) ^ 2 + c22) * heq
          simp only [NQ, eval_sub, eval_pow, eval_mul, eval_alphaPoly, eval_betaPoly]
          linear_combination (BQ.eval x - AQ.eval x * y - (W.a₁ * x + W.a₃) * AQ.eval x) * hAB_eval +
            AQ.eval x ^ 2 * heq
      -- Since `NQ` has ≥ 11 roots and degree ≤ 10, `NQ = 0`, hence `AQ = 0` and `BQ = 0`!
      have hNQ0 : NQ = 0 := by
        by_contra hne
        have := card_finset_roots_le hne hNQ_deg Xset hXset_roots
        omega
      obtain ⟨hAQ0, hBQ0⟩ := norm_poly_eq_zero_imp W AQ BQ hNQ0
      -- Extract all 8 coefficients `c00, c03, c22, c23, c12, c33, c13, c11 = 0`
      have hc00 : c00 = 0 := by
        have h5 := congrArg (fun p : F[X] => p.coeff 5) hBQ0
        have hp : ((X - C x₀) ^ 2).natDegree ≤ 2 := (natDegree_pow_le).trans (by simp)
        have htail : (C c22 * betaPoly W + (X - C x₀) ^ 2 * (C c33 * X ^ 2 + C c13 * X + C c11)).natDegree < 5 := by
          have h1 : (C c22 * betaPoly W).natDegree ≤ 3 := (natDegree_mul_le).trans (by rw [natDegree_C]; omega)
          have hc : (C c33 * X ^ 2 + C c13 * X + C c11).natDegree ≤ 2 :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
              ((natDegree_mul_le).trans (by simp)) ((natDegree_mul_le).trans (by simp)))) (by simp))
          have h2 : ((X - C x₀) ^ 2 * (C c33 * X ^ 2 + C c13 * X + C c11)).natDegree ≤ 4 :=
            (natDegree_mul_le).trans (by omega)
          have h3 : (C c22 * betaPoly W + (X - C x₀) ^ 2 * (C c33 * X ^ 2 + C c13 * X + C c11)).natDegree ≤ 4 :=
            (natDegree_add_le _ _).trans (max_le (by omega) h2)
          omega
        have hBQ_split : BQ = C c00 * ((X - C x₀) ^ 2 * betaPoly W) +
            (C c22 * betaPoly W + (X - C x₀) ^ 2 * (C c33 * X ^ 2 + C c13 * X + C c11)) := by
          dsimp [BQ]; ring
        rw [hBQ_split, coeff_add, coeff_eq_zero_of_natDegree_lt htail, add_zero, coeff_C_mul,
          coeff_zero] at h5
        obtain ⟨hβm, hβd⟩ := betaPoly_monic_and_deg W
        have hmon : ((X - C x₀) ^ 2 * betaPoly W).Monic := ((monic_X_sub_C x₀).pow 2).mul hβm
        have hdeg5 : ((X - C x₀) ^ 2 * betaPoly W).natDegree = 5 := by
          rw [Monic.natDegree_mul ((monic_X_sub_C x₀).pow 2) hβm,
            Monic.natDegree_pow (monic_X_sub_C x₀), natDegree_X_sub_C, hβd]
        rw [← hdeg5, ← leadingCoeff, hmon.leadingCoeff, mul_one] at h5
        exact h5
      have hc03 : c03 = 0 := by
        have h3 := congrArg (fun p : F[X] => p.coeff 3) hAQ0
        have hAQ_split : AQ = C c03 * (X * (X - C x₀) ^ 2) +
            (C c23 * X * (X - C x₀) + C c12 * (X - C x₀) - C c22 * alphaPoly W) := by
          dsimp [AQ]; rw [hc00]; simp; ring
        have htail : (C c23 * X * (X - C x₀) + C c12 * (X - C x₀) - C c22 * alphaPoly W).natDegree < 3 := by
          have h1 : (C c23 * X * (X - C x₀)).natDegree ≤ 2 := by
            have ha : (C c23 * X).natDegree ≤ 1 := (natDegree_mul_le).trans (by simp)
            exact (natDegree_mul_le).trans (by rw [natDegree_X_sub_C]; omega)
          have h2 : (C c12 * (X - C x₀)).natDegree ≤ 1 := (natDegree_mul_le).trans (by simp)
          have h3' : (C c22 * alphaPoly W).natDegree ≤ 1 :=
            (natDegree_mul_le).trans (by rw [natDegree_C]; omega)
          have h4 : (C c23 * X * (X - C x₀) + C c12 * (X - C x₀) - C c22 * alphaPoly W).natDegree ≤ 2 :=
            (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 (by omega))) (by omega))
          omega
        rw [hAQ_split, coeff_add, coeff_eq_zero_of_natDegree_lt htail, add_zero, coeff_C_mul,
          coeff_zero] at h3
        have hmon : (X * (X - C x₀) ^ 2).Monic := monic_X.mul ((monic_X_sub_C x₀).pow 2)
        have hdeg3 : (X * (X - C x₀) ^ 2).natDegree = 3 := by
          rw [Monic.natDegree_mul monic_X ((monic_X_sub_C x₀).pow 2), natDegree_X,
            Monic.natDegree_pow (monic_X_sub_C x₀), natDegree_X_sub_C]
        rw [← hdeg3, ← leadingCoeff, hmon.leadingCoeff, mul_one] at h3
        exact h3
      have hc22 : c22 = 0 := by
        have hA_x0 := congrArg (eval x₀) hAQ0
        simp only [AQ, hc00, hc03, map_zero, zero_mul, zero_add, eval_sub, eval_add, eval_mul,
          eval_C, eval_X, sub_self, mul_zero, zero_sub, eval_alphaPoly, eval_zero] at hA_x0
        have hB_div : C c22 * qPoly W x₀ + (X - C x₀) * (C c33 * X ^ 2 + C c13 * X + C c11) = 0 := by
          apply mul_left_cancel₀ (X_sub_C_ne_zero x₀)
          have : (X - C x₀) * (C c22 * qPoly W x₀ + (X - C x₀) * (C c33 * X ^ 2 + C c13 * X + C c11)) = BQ := by
            dsimp [BQ]; rw [hc00, betaPoly_eq_factor W hPstar.1]; simp; ring
          rw [this, hBQ0, mul_zero]
        have hB_x0 := congrArg (eval x₀) hB_div
        simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero,
          eval_zero] at hB_x0
        rcases alpha_or_q_ne_zero W hPstar with hα | hq
        · exact (mul_eq_zero.mp (neg_eq_zero.mp hA_x0)).resolve_right hα
        · exact (mul_eq_zero.mp hB_x0).resolve_right hq
      -- Remaining coefficients from `(X - C x₀)(C c23 * X + C c12) = 0` and `(X - C x₀)^2(C c33 X^2 + C c13 X + C c11) = 0`
      have hA_rem : C c23 * X + C c12 = 0 := by
        apply mul_left_cancel₀ (X_sub_C_ne_zero x₀)
        have : (X - C x₀) * (C c23 * X + C c12) = AQ := by
          dsimp [AQ]; rw [hc00, hc03, hc22]; simp; ring
        rw [this, hAQ0, mul_zero]
      have hB_rem : C c33 * X ^ 2 + C c13 * X + C c11 = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero x₀))
        have : (X - C x₀) ^ 2 * (C c33 * X ^ 2 + C c13 * X + C c11) = BQ := by
          dsimp [BQ]; rw [hc00, hc22]; simp
        rw [this, hBQ0, mul_zero]
      have hc23 : c23 = 0 := by have := congrArg (fun p : F[X] => p.coeff 1) hA_rem; simpa using this
      have hc12 : c12 = 0 := by have := congrArg (fun p : F[X] => p.coeff 0) hA_rem; simpa using this
      have hc33 : c33 = 0 := by have := congrArg (fun p : F[X] => p.coeff 2) hB_rem; simpa using this
      have hc13 : c13 = 0 := by have := congrArg (fun p : F[X] => p.coeff 1) hB_rem; simpa using this
      have hc11 : c11 = 0 := by have := congrArg (fun p : F[X] => p.coeff 0) hB_rem; simpa using this
      have hQ'0 : Q' = 0 := by
        funext ⟨⟨i, j⟩, hij⟩
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp_all [c00, c03, c11, c12, c13, c22, c23, c33]
      have hQ_eq : Q = Q ⟨(0, 1), by decide⟩ • Q1Star W x₀ + Q ⟨(0, 2), by decide⟩ • Q2Star W x₀ := by
        have : Q - Q ⟨(0, 1), by decide⟩ • Q1Star W x₀ - Q ⟨(0, 2), by decide⟩ • Q2Star W x₀ = 0 := hQ'0
        funext m; have := congrFun this m; simp at this ⊢; linear_combination this
      rw [hQ_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact hQ1_ker
      · exact hQ2_ker
  have hker_dim : Module.finrank F (quadraticEvaluation v).ker = 2 := by
    rw [hker_eq]
    have hrng : Set.range ![Q1Star W x₀, Q2Star W x₀] = {Q1Star W x₀, Q2Star W x₀} := by
      ext Q; simp [or_comm]
    rw [← hrng, finrank_span_eq_card (Q1Star_Q2Star_li W x₀), Fintype.card_fin]
  have hnull := quadraticEvaluation_rank_nullity v
  have hcard10 : Fintype.card (QuadraticMonomial 4) = 10 := by decide
  rw [hker_dim, hcard10] at hnull
  dsimp only [v] at hnull
  omega

end SubsetArcAndRank

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
