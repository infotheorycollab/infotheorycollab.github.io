import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStripe
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStripeProbability

/-! Counting the all-row stripe schedule under independent bond fading. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {B R : Type*}

/-- The two copies of the vertex index horizontal and vertical undirected
bonds by their west and south endpoints, respectively. -/
abbrev FadingStripeBond (B R : Type*) := Bool × FadingStripeVertex B R

private def stripeFallbackBonds (nextBlock : Equiv.Perm B) (nextRow : Equiv.Perm R)
    (v : FadingStripeVertex B R) : Fin 7 → FadingStripeBond B R :=
  let guard := if v.1 = 0 then stripeEast nextBlock v else v
  let primary := if v.1 = 0 then stripeEast nextBlock v else stripeWest nextBlock v
  ![(false, v), (false, stripeWest nextBlock v), (false, stripeEast nextBlock v),
    (true, guard), (false, stripeNorth nextRow primary),
    (true, stripeSouth nextRow guard), (false, stripeSouth nextRow primary)]

private theorem stripeFallbackBonds_injective (nextBlock : Equiv.Perm B) (nextRow : Equiv.Perm R)
    (hrow : ∀ r, nextRow r ≠ r) (hsep : ∀ r, nextRow r ≠ nextRow.symm r)
    (v : FadingStripeVertex B R) (hv : v.1 = 0 ∨ v.1 = 2) :
    Function.Injective (stripeFallbackBonds nextBlock nextRow v) := by
  rcases v with ⟨k, b, y⟩
  have hprev : nextRow.symm y ≠ y := by
    intro he
    exact hrow y (by simpa using (congrArg nextRow he).symm)
  rcases hv with h | h <;> change k = _ at h <;> subst k <;>
    intro i j he <;> fin_cases i <;> fin_cases j <;>
    norm_num [stripeFallbackBonds, stripeWest, stripeEast, stripeNorth, stripeSouth,
      Prod.mk.injEq] at he <;> first | rfl | grind [hrow y, hsep y]

open Classical in
private theorem fadingStripeActive_probability [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (nextBlock : Equiv.Perm B) (nextRow : Equiv.Perm R)
    (hrow : ∀ r, nextRow r ≠ r) (hsep : ∀ r, nextRow r ≠ nextRow.symm r)
    (p : ℝ) (v : FadingStripeVertex B R) :
    fadingExpectation (fadingBondMass p) (fun ω =>
      if fadingStripeActive nextBlock nextRow (fun w => ω (false, w)) (fun w => ω (true, w)) v
        then 1 else 0) =
      if v.1 = 0 ∨ v.1 = 2 then p*(1-p)^2*(1-p^2)^2 else p := by
  by_cases hv : v.1 = 0 ∨ v.1 = 2
  · let e : Fin 7 ↪ FadingStripeBond B R :=
      ⟨stripeFallbackBonds nextBlock nextRow v, stripeFallbackBonds_injective nextBlock nextRow hrow hsep v hv⟩
    have he (ω : FadingStripeBond B R → Bool) :
        fadingStripeActive nextBlock nextRow (fun w => ω (false, w)) (fun w => ω (true, w)) v ↔
          fadingFallbackPattern e ω := by
      rcases v with ⟨k, b, y⟩
      rcases hv with h | h <;> change k = _ at h <;> subst k <;>
        norm_num [fadingStripeActive, fadingFallbackPattern, e, stripeFallbackBonds, stripeEast,
          stripeWest, stripeNorth, stripeSouth]
    simp_rw [he, ite_eq_left hv]
    exact fadingFallbackPattern_probability p e
  · have he (ω : FadingStripeBond B R → Bool) :
        fadingStripeActive nextBlock nextRow (fun w => ω (false, w)) (fun w => ω (true, w)) v ↔
          ω (false, v) = true := by
      simp [fadingStripeActive, (not_or.mp hv).1, (not_or.mp hv).2]
    simp_rw [he, ite_eq_right hv]
    exact fadingBondExpectation_on p (false, v)

open Classical in
/-- The expected number of active all-row stripe links is exactly the
printed stripe-fallback rate times the vertex count. -/
theorem fadingStripe_expected_count [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (nextBlock : Equiv.Perm B) (nextRow : Equiv.Perm R)
    (hrow : ∀ r, nextRow r ≠ r) (hsep : ∀ r, nextRow r ≠ nextRow.symm r) (p : ℝ) :
    fadingExpectation (fadingBondMass p) (fun ω => ((Finset.univ.filter
      (fadingStripeActive nextBlock nextRow (fun w => ω (false, w)) (fun w => ω (true, w)))).card : ℝ)) =
      Fintype.card (FadingStripeVertex B R) * fadingStripeBound p := by
  rw [fadingExpectation_card_filter]
  simp_rw [fadingStripeActive_probability nextBlock nextRow hrow hsep p]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fintype.card_prod, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  norm_num [fadingStripeBound]
  ring

open Classical in
/-- All rows may use the fallback rule simultaneously. The expected
collision-matching density on the periodic four-column grid achieves
the printed stripe bound. -/
theorem fadingStripe_le_matching_expectation [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    [Nonempty B] [Nonempty R] (nextBlock : Equiv.Perm B) (nextRow : Equiv.Perm R)
    (hrow : ∀ r, nextRow r ≠ r) (hsep : ∀ r, nextRow r ≠ nextRow.symm r)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingStripeBound p ≤
      (fadingExpectation (fadingBondMass p) (fun ω =>
        (collisionMatchingNumber (fadingStripeGraph nextBlock nextRow hrow
          (fun w => ω (false, w)) (fun w => ω (true, w))) : ℝ))) /
        Fintype.card (FadingStripeVertex B R) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun (ω : FadingStripeBond B R → Bool) _ =>
    mul_le_mul_of_nonneg_left
      (show ((Finset.univ.filter (fadingStripeActive nextBlock nextRow
        (fun w => ω (false, w)) (fun w => ω (true, w)))).card : ℝ) ≤
          (collisionMatchingNumber (fadingStripeGraph nextBlock nextRow hrow
            (fun w => ω (false, w)) (fun w => ω (true, w))) : ℝ) from
          Nat.cast_le.mpr (fadingStripe_card_le_matching nextBlock nextRow
            (fun w => ω (false, w)) (fun w => ω (true, w)) hrow))
      (fadingBondMass_nonneg hp₀ hp₁ ω)
  change fadingExpectation (fadingBondMass p) _ ≤ fadingExpectation (fadingBondMass p) _ at h
  rw [fadingStripe_expected_count nextBlock nextRow hrow hsep p] at h
  have hn : 0 < (Fintype.card (FadingStripeVertex B R) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := FadingStripeVertex B R)
  exact (le_div_iff₀ hn).2 (by simpa only [mul_comm] using h)

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingStripe_expected_count, ``fadingStripe_le_matching_expectation] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
