import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The common-prefix length of two order-two jets. -/
def prefixLengthTwo {K : Type*} [DecidableEq K] (x y : K × K) : ℕ :=
  if x.1 = y.1 then if x.2 = y.2 then 2 else 1 else 0

theorem prefixLengthTwo_eq_two {K : Type*} [DecidableEq K] (x y : K × K) :
    prefixLengthTwo x y = 2 ↔ x = y := by
  constructor
  · intro h
    have h₁ : x.1 = y.1 := by
      by_contra! he
      simp [prefixLengthTwo, he] at h
    have h₂ : x.2 = y.2 := by
      by_contra! he
      simp [prefixLengthTwo, h₁, he] at h
    exact Prod.ext h₁ h₂
  · rintro rfl
    simp [prefixLengthTwo]

/-- Conditional law of the letter with two nonempty tiers. -/
noncomputable def twoTierMass {X : Type*} [DecidableEq X] (S T : Finset X) (t : ℝ) (x : X) : ℝ :=
  (if x ∈ S then (1 - t) / S.card else 0) + (if x ∈ T then t / T.card else 0)

theorem twoTierMass_on {I X : Type*} [Fintype I] [DecidableEq X]
    (S T : Finset X) (t : ℝ) (e : I → X) :
    (∑ i, twoTierMass S T t (e i)) =
      ((univ.filter (fun i => e i ∈ S)).card : ℝ) * ((1 - t) / S.card) +
        ((univ.filter (fun i => e i ∈ T)).card : ℝ) * (t / T.card) := by
  simp only [twoTierMass, sum_add_distrib, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero]

theorem twoTierMass_sum {X : Type*} [Fintype X] [DecidableEq X]
    {S T : Finset X} (hS : S.Nonempty) (hT : T.Nonempty) (t : ℝ) :
    ∑ x, twoTierMass S T t x = 1 := by
  have hs : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  have ht : (T.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT.card_pos).ne'
  change (∑ x, twoTierMass S T t (id x)) = 1
  rw [twoTierMass_on S T t (id : X → X)]
  simp only [id_eq, filter_mem_eq_of_subset (subset_univ S), filter_mem_eq_of_subset (subset_univ T)]
  field_simp [hs, ht]
  <;> ring

/-- The full-jet collision mass of the two-tier letter, used in Lemma 2. -/
theorem twoTierMass_sq {X : Type*} [Fintype X] [DecidableEq X]
    {S T : Finset X} (hST : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty) (t : ℝ) :
    ∑ x, twoTierMass S T t x ^ 2 = (1 - t) ^ 2 / S.card + t ^ 2 / T.card := by
  have hs : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  have ht : (T.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT.card_pos).ne'
  have hpoint (x : X) : twoTierMass S T t x ^ 2 =
      (if x ∈ S then ((1 - t) / S.card)^2 else 0) +
        (if x ∈ T then (t / T.card)^2 else 0) := by
    by_cases hxS : x ∈ S
    · have hxT : x ∉ T := fun hxT => (Finset.disjoint_left.mp hST) hxS hxT
      simp [twoTierMass, hxS, hxT]
    · simp [twoTierMass, hxS, ite_pow]
  simp_rw [hpoint, sum_add_distrib, sum_ite_mem_eq, sum_const, nsmul_eq_mul]
  field_simp [hs, ht]
  <;> ring

/-- Natural-log entropy of the conditional law on the two tiers. -/
theorem twoTierMass_entropy {X : Type*} [Fintype X] [DecidableEq X]
    {S T : Finset X} (hST : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty) (t : ℝ) :
    (∑ x, twoTierMass S T t x * Real.log (1 / twoTierMass S T t x)) =
      (1 - t) * Real.log ((S.card : ℝ) / (1 - t)) + t * Real.log ((T.card : ℝ) / t) := by
  let s := (1 - t) / (S.card : ℝ)
  let u := t / (T.card : ℝ)
  have hpoint (x : X) : twoTierMass S T t x * Real.log (1 / twoTierMass S T t x) =
      (if x ∈ S then s * Real.log (1 / s) else 0) +
        (if x ∈ T then u * Real.log (1 / u) else 0) := by
    by_cases hs : x ∈ S
    · have ht : x ∉ T := fun hx => (disjoint_left.mp hST) hs hx
      simp [twoTierMass, hs, ht, s]
    · by_cases ht : x ∈ T <;> simp [twoTierMass, hs, ht, u]
  have hs : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  have hu : (T.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT.card_pos).ne'
  have hss : (S.card : ℝ) * s = 1 - t := by
    simpa only [mul_comm, s] using div_mul_cancel₀ (1 - t) hs
  have huu : (T.card : ℝ) * u = t := by
    simpa only [mul_comm, u] using div_mul_cancel₀ t hu
  simp_rw [hpoint, sum_add_distrib, sum_ite_mem_eq, sum_const, nsmul_eq_mul, ← mul_assoc, hss, huu]
  simp only [one_div, s, u, inv_div]

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
