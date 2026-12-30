import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- A word in the order-`r` prefix shell agrees up to position `v` and
differs at position `v` if that position is present. -/
def prefixShell {K : Type*} {r : ℕ} (x y : Fin r → K) (v : ℕ) : Prop :=
  (∀ i : Fin r, (i : ℕ) < v → y i = x i) ∧ (∀ i : Fin r, (i : ℕ) = v → y i ≠ x i)

private def tailCoordinateEquiv (r v : ℕ) :
    {i : Fin r // v < (i : ℕ)} ≃ Fin (r - (v + 1)) where
  toFun i := ⟨i.1.val - (v + 1), by
    have hi := i.1.isLt
    have hv := i.2
    omega⟩
  invFun j := ⟨⟨v + 1 + j.val, by have hj := j.isLt; omega⟩, by dsimp; omega⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    dsimp
    have hi := i.2
    omega
  right_inv j := by
    apply Fin.ext
    dsimp
    omega

/-- A proper prefix shell has one free nonmatching digit and an unrestricted
suffix. This is the shell-counting equivalence used for all jet orders. -/
noncomputable def properPrefixShellEquiv {K : Type*} {r v : ℕ}
    (x : Fin r → K) (hv : v < r) :
    {y : Fin r → K // prefixShell x y v} ≃
      {k : K // k ≠ x ⟨v, hv⟩} × ({i : Fin r // v < (i : ℕ)} → K) := by
  classical
  let atV : Fin r := ⟨v, hv⟩
  refine
    { toFun := fun y => (⟨y.1 atV, y.2.2 atV rfl⟩, fun i => y.1 i.1)
      invFun := fun p => ⟨fun i => if (i : ℕ) < v then x i
        else if hi : v < (i : ℕ) then p.2 ⟨i, hi⟩ else p.1.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · constructor
    · intro i hi
      dsimp only
      rw [if_pos hi]
    · intro i hi
      have hie : i = atV := Fin.ext hi
      subst i
      dsimp only
      simpa [atV] using p.1.2
  · intro y
    apply Subtype.ext
    funext i
    by_cases hi : (i : ℕ) < v
    · simp only [hi, if_true]
      exact (y.2.1 i hi).symm
    · by_cases hj : v < (i : ℕ)
      · simp only [hi, if_false, hj, dif_pos]
      · have equality : i = atV := Fin.ext (by dsimp [atV]; omega)
        subst i
        simp [atV]
  · intro p
    apply Prod.ext
    · apply Subtype.ext
      simp [atV]
    · funext i
      have hi : ¬(i.1 : ℕ) < v := by have hj := i.2; omega
      simp [hi, i.2]

/-- A proper shell at depth `r` contains exactly
`(Q-1) Q^(r-v-1)` words when the alphabet has `Q` symbols. -/
theorem properPrefixShell_card {K : Type*} [Fintype K] {r v : ℕ}
    (x : Fin r → K) (hv : v < r) :
    Nat.card {y : Fin r → K // prefixShell x y v} =
      (Fintype.card K - 1) * Fintype.card K ^ (r - (v + 1)) := by
  classical
  rw [Nat.card_congr (properPrefixShellEquiv x hv), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun]
  have htail : Fintype.card {i : Fin r // v < (i : ℕ)} = r - (v + 1) :=
    (Fintype.card_congr (tailCoordinateEquiv r v)).trans (Fintype.card_fin _)
  rw [htail, Fintype.card_subtype_compl]
  simp

/-- Full prefix agreement is exactly equality of the words. -/
theorem fullPrefixShell_iff {K : Type*} {r : ℕ} (x y : Fin r → K) :
    prefixShell x y r ↔ y = x := by
  constructor
  · intro h
    funext i
    exact h.1 i i.isLt
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun i h => (i.isLt.ne h).elim⟩


/-- The reciprocal sizes of the coordinate shells give the exact probability
of a prescribed pair after conditioning on its first word and its profile. -/
theorem generalInverseJetShellProduct {K : Type*} [Fintype K] {n r : ℕ}
    (hQ : 1 < Fintype.card K) (x : Fin n → Fin r → K) (v : Fin n → ℕ)
    (hv : ∀ i, v i ≤ r) :
    let Q : ℝ := Fintype.card K
    let s := ∑ i, v i
    let full := (univ.filter (fun i => v i = r)).card
    (∏ i, (Nat.card {y : Fin r → K // prefixShell (x i) y (v i)} : ℝ)⁻¹) =
      (Q ^ s / Q ^ (r * n)) / (1 - 1 / Q) ^ (n - full) := by
  dsimp only
  let Q : ℝ := Fintype.card K
  let B := 1 - 1 / Q
  let s := ∑ i, v i
  let full := (univ.filter (fun i => v i = r)).card
  have hQ₁ : 1 < Q := Nat.one_lt_cast.mpr hQ
  have hQ₀ := zero_lt_one.trans hQ₁
  have hB : 0 < B := sub_pos.mpr ((div_lt_one hQ₀).mpr hQ₁)
  have hpoint (i : Fin n) : (Nat.card {y : Fin r → K // prefixShell (x i) y (v i)} : ℝ) =
      Q ^ (r - v i) * B ^ (if v i = r then 0 else 1 : ℕ) := by
    by_cases he : v i = r
    · have hc : Nat.card {y : Fin r → K // prefixShell (x i) y r} = 1 := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight (fullPrefixShell_iff (x i))),
          Nat.card_eq_fintype_card, Fintype.card_subtype_eq]
      simp only [he, hc, Nat.cast_one, Nat.sub_self, pow_zero, if_true, mul_one]
    · have hi := lt_of_le_of_ne (hv i) he
      have hs : r - v i = r - (v i + 1) + 1 := by omega
      rw [properPrefixShell_card (x i) hi, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_one, Nat.cast_pow, if_neg he, pow_one, hs, pow_succ]
      change (Q - 1) * Q ^ (r - (v i + 1)) = Q ^ (r - (v i + 1)) * Q * (1 - 1 / Q)
      field_simp [hQ₀.ne']
      <;> ring
  have he : (∑ i, (r - v i : ℕ)) + s = r * n := by
    dsimp only [s]
    rw [← sum_add_distrib]
    trans ∑ _i : Fin n, r
    · exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hv i)
    · simp [Nat.nsmul_eq_mul, mul_comm]
  have hs : (∑ i, (r - v i : ℕ)) = r * n - s := by omega
  have hsr : s ≤ r * n := by omega
  have hfull : (∑ i : Fin n, if v i = r then (0 : ℕ) else 1) = n - full := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => v i = r)
    rw [card_univ, Fintype.card_fin] at h
    have he : (∑ i : Fin n, if v i = r then (0 : ℕ) else 1) =
        (univ.filter (fun i => v i ≠ r)).card := by
      rw [card_filter]
      exact sum_congr rfl fun i _ => by by_cases hi : v i = r <;> simp [hi]
    change full + (univ.filter (fun i => v i ≠ r)).card = n at h
    rw [he]
    omega
  change _ = (Q ^ s / Q ^ (r * n)) / B ^ (n - full)
  simp only [hpoint, prod_inv_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, hs, hfull]
  rw [pow_sub₀ _ hQ₀.ne' hsr]
  field_simp [hQ₀.ne', hB.ne']
  <;> ring


open Lean in
run_cmd do
  for result in #[``properPrefixShell_card, ``fullPrefixShell_iff, ``generalInverseJetShellProduct] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
