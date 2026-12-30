import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.GridSnap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-! Fiber weights under the uniform measure and the error caused by
replacing nearly equidistributed atoms with uniform atoms. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset
open scoped BigOperators

noncomputable def uniformEventWeight {A : Type*} [Fintype A] (E : A → Prop) : ℝ := by
  classical
  exact (∑ a, if E a then (1:ℝ) else 0) / Fintype.card A

noncomputable def atomProbability {A B : Type*} [Fintype A] (f : A → B) (b : B) : ℝ :=
  uniformEventWeight (fun a => f a = b)

private theorem uniformEventWeight_fiberwise {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (E : B → Prop) :
    uniformEventWeight (E ∘ f) = ∑ b : B, by classical exact if E b then atomProbability f b else 0 := by
  classical
  unfold uniformEventWeight atomProbability
  rw [← Fintype.sum_fiberwise f, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : E b
  · have hconstant (a : {a : A // f a = b}) : (E ∘ f) a = E b := congrArg E a.property
    simp_rw [hconstant, if_pos h]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_subtype]
    unfold uniformEventWeight
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  · simp [Function.comp_def, h, show ∀ a : {a : A // f a = b}, f a.val = b from fun a => a.property]

theorem uniformEventWeight_approx {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (E : B → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ b, |atomProbability f b - 1 / Fintype.card B| ≤ ε) :
    |uniformEventWeight (E ∘ f) - uniformEventWeight E| ≤ Fintype.card B * ε := by
  classical
  rw [uniformEventWeight_fiberwise]
  have hb : uniformEventWeight E =
      ∑ b : B, if E b then 1/(Fintype.card B : ℝ) else 0 := by
    unfold uniformEventWeight
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun b _ => by split_ifs <;> simp)
  rw [hb, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _b : B, ε := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : E b
      · simpa [hb] using h b
      · simpa [hb] using hε
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem nonempty_atom_of_approx {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (b : B) {ε : ℝ} (hε : ε < 1 / Fintype.card B)
    (h : |atomProbability f b - 1 / Fintype.card B| ≤ ε) :
    ∃ a, f a = b := by
  classical
  by_contra! hnone
  have he : atomProbability f b = 0 := by
    simp [atomProbability, uniformEventWeight, hnone]
  rw [he, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/Fintype.card B)] at h
  exact hε.not_ge h

open Lean in
run_cmd do
  for name in #[``uniformEventWeight_approx, ``nonempty_atom_of_approx] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
