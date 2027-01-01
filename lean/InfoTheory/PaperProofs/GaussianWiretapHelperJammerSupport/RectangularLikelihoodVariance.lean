import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Variance of the likelihood average over two independent codebooks. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

/-- If scores with no shared codeword have zero covariance, the variance of the
rectangular average has separate terms for identical pairs, shared sender words,
and shared helper words. This accounts for the dependencies between codeword pairs. -/
theorem rectangular_average_variance {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : (I × J) → Ω → ℝ)
    (hL2 : ∀ ij, MemLp (F ij) 2 μ) {D B H : ℝ}
    (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hDiagonal : ∀ ij, Var[F ij; μ] ≤ D)
    (hRow : ∀ i j j', j ≠ j' → cov[F (i, j), F (i, j'); μ] ≤ B)
    (hColumn : ∀ i i' j, i ≠ i' → cov[F (i, j), F (i', j); μ] ≤ H)
    (hDifferent : ∀ i i' j j', i ≠ i' → j ≠ j' → cov[F (i, j), F (i', j'); μ] = 0) :
    let p := (Fintype.card I : ℝ)
    let q := (Fintype.card J : ℝ)
    Var[fun ω => (p * q)⁻¹ * ∑ ij, F ij ω; μ] ≤ D / (p * q) + B / p + H / q := by
  classical
  intro p q
  have hp : 0 < p := Nat.cast_pos.mpr (Fintype.card_pos (α := I))
  have hq : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos (α := J))
  let G (ij ij' : I × J) : ℝ :=
    (if ij' = ij then D else 0) + (if ij'.1 = ij.1 then B else 0) +
      (if ij'.2 = ij.2 then H else 0)
  have hCov (x y : I × J) : cov[F x, F y; μ] ≤ G x y := by
    rcases x with ⟨i, j⟩
    rcases y with ⟨i', j'⟩
    by_cases hi : i' = i
    · subst i'
      by_cases hj : j' = j
      · subst j'
        rw [covariance_self (hL2 _).aemeasurable]
        simp only [G, if_true, Prod.mk.injEq, true_and]
        linarith only [hDiagonal (i, j), hB, hH]
      · have hx : (i, j') ≠ (i, j) := by simpa using hj
        simp only [G, if_neg hx, if_neg hj, if_true, zero_add, add_zero]
        exact hRow i j j' (Ne.symm hj)
    · by_cases hj : j' = j
      · subst j'
        have hx : (i', j) ≠ (i, j) := by simpa using hi
        simp only [G, if_neg hx, if_neg hi, if_true, zero_add]
        exact hColumn i i' j (Ne.symm hi)
      · have hx : (i', j') ≠ (i, j) := fun he => hi (congrArg Prod.fst he)
        simp only [G, ite_eq_right hx, ite_eq_right hi, ite_eq_right hj, zero_add]
        rw [hDifferent i i' j j' (Ne.symm hi) (Ne.symm hj)]
  have hInner (ij : I × J) : ∑ ij', G ij ij' = D + q * B + p * H := by
    unfold G
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hRowSize : ∑ ij' : I × J, (if ij'.1 = ij.1 then B else 0) = q * B := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [q]
    have hColumnSize : ∑ ij' : I × J, (if ij'.2 = ij.2 then H else 0) = p * H := by
      rw [Fintype.sum_prod_type]
      simp [p, nsmul_eq_mul]
    rw [hRowSize, hColumnSize]
    simp
  have hTotal : ∑ ij, ∑ ij', G ij ij' = (p * q) * (D + q * B + p * H) := by
    simp only [hInner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, p, q]
  change Var[(fun ω => (p * q)⁻¹ * (∑ ij, F ij ω)); μ] ≤ _
  rw [variance_const_mul, variance_fun_sum hL2]
  calc
    _ ≤ (p * q)⁻¹ ^ 2 * (∑ ij, ∑ ij', G ij ij') := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun ij _ => Finset.sum_le_sum fun ij' _ => hCov ij ij') (sq_nonneg _)
    _ = _ := by rw [hTotal]; field_simp [hp.ne', hq.ne'] <;> ring

open Lean in
run_cmd do
  let decl := ``rectangular_average_variance
  let extra := (← Lean.collectAxioms decl).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
