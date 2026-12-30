import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateOperationalRadius

/-! The constant-distance decoder for all nonzero multiplier sequences. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- At an individual tower level, the relative radius uses the actual normalized
pole degree. Thus the remainder in the limiting formula is the pole error. -/
theorem constDelta_gmd_recovers_at_pole_fraction
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n K g : ℕ}
    (hm : 0 < m) (hn : 0 < n) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (C : AbstractAGCode F n K g)
    {distance : ℝ} (hd : 0 ≤ distance)
    (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 → distance * (m : ℝ) ≤ hammingWt (innerEncode G a))
    (α : Fin n → F) (hα : ∀ j, α j ≠ 0) :
    scaledGmdRecoversThrough iso G C α (distance * (m : ℝ))
      ((1 - ((K + g - 1 : ℕ) : ℝ) / (n : ℝ)) * distance / 2) := by
  intro outerDecode hDecode radius hRadius received sent hClose
  have hZero : n - hammingWt α ≤ 0 := by
    have hNonzero : hammingWt α = n := by simp [hammingWt, hα]
    rw [hNonzero, Nat.sub_self]
  have hCutoff := constDelta_gmd_integer_cutoff hm hn C.hmu_lt.le hd (le_refl _) hRadius
  exact scaledGmdDecode_of_real_inner_bound iso G C α hInner hZero
    (by simpa only [Nat.sub_zero, mul_comm (m : ℝ) distance] using hCutoff)
    received sent hClose outerDecode (hDecode sent)

/-- At sufficiently large levels, the same GMD procedure reaches the stated
constant-distance limiting radius with any positive slack in the pole rate. -/
theorem constDelta_tower_gmd_recovers {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hm : 0 < m) (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (tower : AbstractAGTower F) {u distance slack : ℝ} (hu : 0 < u) (hd : 0 ≤ distance)
    (hSlack : 0 < slack)
    (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 → distance * (m : ℝ) ≤ hammingWt (innerEncode G a)) :
    ∀ᶠ i in atTop,
      let n := tower.n i
      let K := ⌊u * (n : ℝ)⌋₊
      let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
      ∀ (C : AbstractAGCode F n K (tower.g i)) (α : Fin n → F), (∀ j, α j ≠ 0) →
        scaledGmdRecoversThrough iso G C α (distance * (m : ℝ)) ((1 - u - γ - slack) * distance / 2) := by
  let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
  let upper := u + γ + slack
  have hPole := (tendsto_order.1 (agTower_poleDegree_tendsto tower hu)).2 upper (lt_add_of_pos_right _ hSlack)
  filter_upwards [hPole, tower.n_tendsto.eventually_gt_atTop 0] with i hPole hn
  intro n K γ' C α hα outerDecode hDecode radius hRadius received sent hClose
  have hn' : 0 < n := by exact_mod_cast hn
  have hZero : n - hammingWt α ≤ 0 := by
    have hNonzero : hammingWt α = n := by simp [hammingWt, hα]
    rw [hNonzero, Nat.sub_self]
  have hR : (radius : ℝ) / ((n : ℝ) * (m : ℝ)) < (1 - upper) * distance / 2 := by
    convert hRadius using 1
    dsimp only [upper]
    change (1 - (u + γ + slack)) * distance / 2 = (1 - u - γ - slack) * distance / 2
    ring
  have hCutoff := constDelta_gmd_integer_cutoff hm hn' C.hmu_lt.le hd hPole.le hR
  exact scaledGmdDecode_of_real_inner_bound iso G C α hInner hZero
    (by simpa only [Nat.sub_zero, mul_comm (m : ℝ) distance] using hCutoff) received sent hClose outerDecode (hDecode sent)

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``constDelta_gmd_recovers_at_pole_fraction, ``constDelta_tower_gmd_recovers] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
