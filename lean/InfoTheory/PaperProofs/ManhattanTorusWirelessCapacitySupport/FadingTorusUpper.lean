import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusP5Components
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusRectangles
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStrictGap

/-! The exact collision-aware upper bound on the percolated torus. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

variable {m : ℕ} [NeZero m]

def fadingTorusMatchingDensity (hm : 2 ≤ m) (p : ℝ) : ℝ :=
  fadingExpectation (fadingBondMass p) (fun ω => (collisionMatchingNumber (fadingTorusGraph hm ω) : ℝ)) /
    (Fintype.card (FadingTorusVertex m) : ℝ)

open Classical in
/-- Isolated vertices, excess leaves, rooted paths, and the two anchored
rectangles give the exact published upper polynomial. -/
theorem fadingTorus_upper (hm : 6 ≤ m) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingTorusMatchingDensity (by omega : 2 ≤ m) p ≤ fadingUpperBound p := by
  let G := fadingTorusGraph (by omega : 2 ≤ m)
  let mass : (FadingTorusBond m → Bool) → ℝ := fadingBondMass p
  let P5 := fun ω => ((Finset.univ.filter (fun a : FadingTorusVertex m × FadingPathLegs =>
    fadingTorusP5Occurs a.1 a.2 ω)).card : ℝ)
  let C6 := fun ω => ((Finset.univ.filter (fun a : FadingTorusVertex m × Bool =>
    fadingTorusRectangleOccurs a.1 a.2 ω)).card : ℝ)
  let n : ℝ := Fintype.card (FadingTorusVertex m)
  have hP5 : fadingExpectation mass P5 ≤
      fadingExpectation mass (fun ω => ((shapeComponents (G ω) (pathGraph 5)).card : ℝ)) := by
    apply Finset.sum_le_sum
    intro ω _
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fadingTorusP5_events_le_components hm ω))
      (fadingBondMass_nonneg hp₀ hp₁ ω)
  have hC6 : fadingExpectation mass C6 ≤
      fadingExpectation mass (fun ω => ((shapeComponents (G ω) (cycleGraph 6)).card : ℝ)) := by
    apply Finset.sum_le_sum
    intro ω _
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fadingTorusRectangle_events_le_components hm ω))
      (fadingBondMass_nonneg hp₀ hp₁ ω)
  have hP5_count : fadingExpectation mass P5 = n*(34*p^4*(1-p)^12 + 16*p^4*(1-p)^11) := by
    convert fadingTorusP5_event_count (m := m) hm p using 1
    apply congrArg (fadingExpectation mass)
    funext ω
    apply congrArg (fun s : Finset (FadingTorusVertex m × FadingPathLegs) => (s.card : ℝ))
    exact Finset.filter_congr fun _ _ => Iff.rfl
  have hC6_count : fadingExpectation mass C6 = n*(2*p^6*(1-p)^11) := by
    convert fadingTorusRectangle_event_count (m := m) hm p using 1
    apply congrArg (fadingExpectation mass)
    funext ω
    apply congrArg (fun s : Finset (FadingTorusVertex m × Bool) => (s.card : ℝ))
    exact Finset.filter_congr fun _ _ => Iff.rfl
  rw [hP5_count] at hP5
  rw [hC6_count] at hC6
  obtain ⟨hisol, hleaf⟩ := fadingTorus_degree_moments (m := m) (by omega : 5 ≤ m) p
  have hdefect := fadingExpectation_collision_defect G mass (fadingBondMass_nonneg hp₀ hp₁)
    (fadingBondMass_sum (E := FadingTorusBond m) p)
  dsimp only [G, mass] at hdefect
  rw [hisol, hleaf] at hdefect
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos (α := FadingTorusVertex m)
  change fadingExpectation mass (fun ω => (collisionMatchingNumber (G ω) : ℝ)) / n ≤ fadingUpperBound p
  apply (div_le_iff₀ hn).2
  dsimp [n, G, mass, fadingUpperBound] at hP5 hC6 ⊢
  nlinarith only [hdefect, hP5, hC6]

theorem fadingTorus_density_strict_matching (hm : 6 ≤ m) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    fadingTorusMatchingDensity (by omega : 2 ≤ m) p <
      fadingExpectation (fadingBondMass p) (fun ω =>
        (ordinaryMatchingNumber (fadingTorusGraph (by omega : 2 ≤ m) ω) : ℝ)) /
          (Fintype.card (FadingTorusVertex m) : ℝ) := by
  unfold fadingTorusMatchingDensity
  have hn : 0 < (Fintype.card (FadingTorusVertex m) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := FadingTorusVertex m)
  exact div_lt_div_of_pos_right (fadingTorus_strict_matching_gap (m := m) hm hp₀ hp₁) hn

open Lean Elab Command in
run_cmd do
  for n in [``fadingTorus_upper, ``fadingTorus_density_strict_matching] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
