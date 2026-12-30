import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusLeafRates
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusSquares

/-! Averaging the simultaneous pendant-leaf and square schedule. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

open Classical in
theorem fadingTorusSquare_event_count (hm : 5 ≤ m) (p : ℝ) :
    fadingExpectation (fadingBondMass p) (fun ω => ((Finset.univ.filter
      (fun v : FadingTorusVertex m => fadingTorusSquareOccurs v ω)).card : ℝ)) =
      (Fintype.card (FadingTorusVertex m) : ℝ)*(p^4*(1-p)^8) := by
  rw [fadingExpectation_card_filter]
  have h (v : FadingTorusVertex m) : fadingExpectation (fadingBondMass p)
      (fun ω => if fadingTorusSquareOccurs v ω then 1 else 0) = p^4*(1-p)^8 :=
    fadingTorusC4_probability hm p v
  simp_rw [h]
  simp [nsmul_eq_mul]

open Classical in
/-- The pendant-leaf plus square lower bound holds for every torus side
at least five, with no divisibility condition. -/
theorem fadingTorusLeafSquare_expected_lower (hm : 5 ≤ m) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingLeafSquareBound p ≤ fadingExpectation (fadingBondMass p) (fun ω =>
      (collisionMatchingNumber (fadingTorusGraph (by omega : 2 ≤ m) ω) : ℝ)) /
      (Fintype.card (FadingTorusVertex m) : ℝ) := by
  let e := Fintype.equivFin (FadingTorusVertex m)
  letI : LinearOrder (FadingTorusVertex m) := LinearOrder.lift' e e.injective
  letI : DecidableEq (FadingTorusVertex m) := instDecidableEqProd
  let G := fadingTorusGraph (m := m) (by omega : 2 ≤ m)
  let eligible := fun ω => (Finset.univ.filter (fadingLeafReceiver (G ω))).card
  let centers := fun ω => (Finset.univ.filter (fun v => (adjacentLeaves (G ω) v).Nonempty)).card
  let isolated := fun ω => (fadingIsolatedEdges (G ω)).card
  let squares := fun (ω : FadingTorusBond m → Bool) =>
    (Finset.univ.filter fun v : FadingTorusVertex m => fadingTorusSquareOccurs v ω).card
  let mass : (FadingTorusBond m → Bool) → ℝ := fadingBondMass p
  let n : ℝ := Fintype.card (FadingTorusVertex m)
  have hpoint (ω : FadingTorusBond m → Bool) : (centers ω : ℝ) - isolated ω + 2*squares ω ≤
      (collisionMatchingNumber (G ω) : ℝ) := by
    have hcount : (eligible ω : ℝ) + isolated ω = centers ω := by exact_mod_cast fadingLeafPolicy_card (G ω)
    have hSchedule : (eligible ω : ℝ) + 2*squares ω ≤ (collisionMatchingNumber (G ω) : ℝ) := by
      exact_mod_cast fadingTorusLeafSquare_pointwise hm ω
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (hpoint ω) (fadingBondMass_nonneg hp₀ hp₁ ω)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  have hsquare : (∑ ω, mass ω * (2*(squares ω : ℝ))) =
      2*fadingExpectation mass (fun ω => (squares ω : ℝ)) := by
    rw [fadingExpectation, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change fadingExpectation mass (fun ω => (centers ω : ℝ)) - fadingExpectation mass (fun ω => (isolated ω : ℝ)) +
      (∑ ω, mass ω*(2*(squares ω : ℝ))) ≤
        fadingExpectation mass (fun ω => (collisionMatchingNumber (G ω) : ℝ)) at h
  rw [hsquare] at h
  have hcenters : fadingExpectation mass (fun ω => (centers ω : ℝ)) = n*(1-(1-fadingLeafProbability p)^4) :=
    fadingTorus_leafCenter_count hm p
  have hisolated : fadingExpectation mass (fun ω => (isolated ω : ℝ)) = n*(2*p*(1-p)^6) :=
    fadingTorus_isolatedEdge_count hm p
  have hsquares : fadingExpectation mass (fun ω => (squares ω : ℝ)) = n*(p^4*(1-p)^8) :=
    fadingTorusSquare_event_count hm p
  rw [hcenters, hisolated, hsquares] at h
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos (α := FadingTorusVertex m)
  change fadingLeafSquareBound p ≤ fadingExpectation mass (fun ω => (collisionMatchingNumber (G ω) : ℝ)) / n
  apply (le_div_iff₀ hn).2
  unfold fadingLeafSquareBound
  nlinarith only [h]

open Lean Elab Command in
run_cmd do
  for n in [``fadingTorusSquare_event_count, ``fadingTorusLeafSquare_expected_lower] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
