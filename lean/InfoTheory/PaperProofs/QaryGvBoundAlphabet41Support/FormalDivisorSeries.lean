import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.DivisorProfiles

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

private abbrev DivisorsAvoiding {Place : Type*}
    (degree : (Place →₀ ℕ) →+ ℕ) (S : Set Place) (j : ℕ) :=
  {D : Place →₀ ℕ // degree D = j ∧ ∀ q ∈ S, D q = 0}

/-- Removing one copy of a new rational place decreases the degree by one
and preserves the previous exclusions. -/
noncomputable def removeOneRationalPlace {Place : Type*}
    (degree : (Place →₀ ℕ) →+ ℕ) (S : Set Place) {p : Place} (hp : p ∉ S)
    (hDegree : degree (Finsupp.single p 1) = 1) (j : ℕ) :
    {D : DivisorsAvoiding degree S (j + 1) // D.1 p ≠ 0} ≃ DivisorsAvoiding degree S j := by
  classical
  let U := Finsupp.single p (1 : ℕ)
  have hDegreeU : degree U = 1 := hDegree
  have hU (D : {D : DivisorsAvoiding degree S (j + 1) // D.1 p ≠ 0}) : U ≤ D.1.1 := by
    intro q
    by_cases he : q = p
    · subst q
      simpa [U] using Nat.succ_le_of_lt (Nat.pos_of_ne_zero D.2)
    · simp [U, Finsupp.single_apply, he]
  have hOutside (q : Place) (hq : q ∈ S) : U q = 0 := by
    have hne : q ≠ p := fun h => hp (h ▸ hq)
    simp [U, Finsupp.single_apply, hne]
  refine
    { toFun := fun D => ⟨D.1.1 - U, ?_⟩
      invFun := fun D => ⟨⟨D.1 + U, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := congrArg degree (tsub_add_cancel_of_le (hU D))
    rw [map_add, hDegreeU, D.1.2.1] at h
    exact ⟨by omega, fun q hq => by
      rw [Finsupp.tsub_apply, hOutside q hq, tsub_zero, D.1.2.2 q hq]⟩
  · exact ⟨by rw [map_add, hDegreeU, D.2.1], fun q hq => by
      rw [Finsupp.add_apply, hOutside q hq, add_zero, D.2.2 q hq]⟩
  · simp [U, Finsupp.add_apply]
  · intro D
    apply Subtype.ext
    apply Subtype.ext
    exact tsub_add_cancel_of_le (hU D)
  · intro D
    apply Subtype.ext
    exact add_tsub_cancel_right _ _

private def zeroAtNewPlaceEquiv {Place : Type*}
    (degree : (Place →₀ ℕ) →+ ℕ) (S : Set Place) (p : Place) (j : ℕ) :
    {D : DivisorsAvoiding degree S j // D.1 p = 0} ≃
      DivisorsAvoiding degree (insert p S) j where
  toFun D := ⟨D.1.1, D.1.2.1, fun q hq => by
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact D.2
    · exact D.1.2.2 q hq⟩
  invFun D := ⟨⟨D.1, D.2.1, fun q hq => D.2.2 q (Set.mem_insert_of_mem _ hq)⟩,
    D.2.2 p (Set.mem_insert _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem addAvoidedPlaceCount_zero {Place : Type*}
    (degree : (Place →₀ ℕ) →+ ℕ) (S : Set Place) (p : Place)
    (hDegree : degree (Finsupp.single p 1) = 1) :
    Nat.card (DivisorsAvoiding degree S 0) =
      Nat.card (DivisorsAvoiding degree (insert p S) 0) := by
  classical
  have hZero (D : DivisorsAvoiding degree S 0) : D.1 p = 0 := by
    by_contra h
    have hle : Finsupp.single p 1 ≤ D.1 := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h)
    have he := congrArg degree (tsub_add_cancel_of_le hle)
    rw [map_add, hDegree, D.2.1] at he
    omega
  let e : DivisorsAvoiding degree S 0 ≃ {D : DivisorsAvoiding degree S 0 // D.1 p = 0} :=
    ⟨fun D => ⟨D, hZero D⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  exact Nat.card_congr (e.trans (zeroAtNewPlaceEquiv degree S p 0))

theorem addAvoidedPlaceCount_succ {Place : Type*}
    (degree : (Place →₀ ℕ) →+ ℕ) (S : Set Place) {p : Place} (hp : p ∉ S)
    (hDegree : degree (Finsupp.single p 1) = 1) (j : ℕ)
    [Finite {D : Place →₀ ℕ // degree D = j + 1}] :
    Nat.card (DivisorsAvoiding degree S (j + 1)) =
      Nat.card (DivisorsAvoiding degree (insert p S) (j + 1)) +
      Nat.card (DivisorsAvoiding degree S j) := by
  classical
  let B := DivisorsAvoiding degree S (j + 1)
  letI : Finite B := Finite.of_injective
    (fun D => (⟨D.1, D.2.1⟩ : {D : Place →₀ ℕ // degree D = j + 1}))
    (fun _ _ h => Subtype.ext (congrArg (fun D : {D : Place →₀ ℕ // degree D = j + 1} => D.1) h))
  rw [Nat.card_congr (Equiv.sumCompl (fun D : B => D.1 p = 0)).symm,
    Nat.card_sum, Nat.card_congr (zeroAtNewPlaceEquiv degree S p (j + 1)),
    Nat.card_congr (removeOneRationalPlace degree S hp hDegree j)]

/-- A degree-one Euler factor is removed when the zero-degree count is
unchanged and the higher-degree counts satisfy the divisor subtraction
recurrence. The result is an identity of formal power series. -/
theorem removeDegreeOneFactor_of_recurrence (all avoiding : ℕ → ℕ)
    (hZero : all 0 = avoiding 0)
    (hSucc : ∀ j, all (j + 1) = avoiding (j + 1) + all j) :
    (PowerSeries.mk (fun j => (all j : ℤ)) : PowerSeries ℤ) * (1 - PowerSeries.X) =
      PowerSeries.mk (fun j => (avoiding j : ℤ)) := by
  rw [mul_sub, mul_one]
  ext j
  cases j with
  | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hZero]
  | succ j =>
      rw [map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have h : (all (j + 1) : ℤ) = (avoiding (j + 1) : ℤ) + (all j : ℤ) := by
        exact_mod_cast hSucc j
      omega

open Lean in
run_cmd do
  for result in #[``addAvoidedPlaceCount_zero, ``addAvoidedPlaceCount_succ,
      ``removeDegreeOneFactor_of_recurrence] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
