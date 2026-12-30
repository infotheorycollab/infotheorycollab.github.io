import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateDecodingRadius
import Lean.Util.CollectAxioms

/-! The normalized half-distance guarantee at constant relative distance. -/

open Filter

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The finite outer half-distance radius approaches the expression in
Theorem 3(a) and (b) for every nonzero-multiplier sequence. -/
theorem constDelta_halfDistance_eventually_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}
    (hm : 0 < m) (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (tower : AbstractAGTower F) {u δin η : ℝ} (hu : 0 < u) (hδin : 0 ≤ δin) (hη : 0 < η)
    (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 → δin * (m : ℝ) ≤ (hammingWt (innerEncode G a) : ℝ)) :
    ∀ᶠ i in atTop,
      let n := tower.n i
      let K := ⌊u * (n : ℝ)⌋₊
      let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
      ∀ (C : AbstractAGCode F n K (tower.g i)) (α : Fin n → F) (hα : ∀ j, α j ≠ 0),
        ∀ f : Fin n → F, f ∈ C.code → f ≠ 0 →
          (1 - u - γ - η) * δin / 2 ≤
            (concatWt (fun a => innerEncode G (iso a)) α f : ℝ) / (2 * ((n : ℝ) * (m : ℝ))) := by
  let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
  have hSize := (tendsto_order.1 (agTower_poleDegree_tendsto tower hu)).2 (u + γ + η)
    (lt_add_of_pos_right _ hη)
  filter_upwards [hSize, tower.n_tendsto.eventually_gt_atTop 0] with i hi hn0
  intro n K γ C α hα f hf hf0
  let μ := K + tower.g i - 1
  have hNonzero : hammingWt α = n := by simp [hammingWt, hα]
  have hZeros : n - hammingWt α ≤ 0 := by simp [hNonzero]
  have hFinite := scaledEncoder_weight_of_real_inner_bound iso G C hInner α hZeros f hf hf0
  rw [Nat.sub_zero] at hFinite
  have hnR : (0 : ℝ) < n := hn0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNorm : δin * (m : ℝ) * ((n - μ : ℕ) : ℝ) / (2 * ((n : ℝ) * (m : ℝ))) =
      (1 - (μ : ℝ) / (n : ℝ)) * δin / 2 := by
    rw [Nat.cast_sub C.hmu_lt.le]
    field_simp [hnR.ne', hmR.ne']
    <;> ring
  have hUpper : (μ : ℝ) / (n : ℝ) ≤ u + γ + η := hi.le
  calc
    _ ≤ (1 - (μ : ℝ) / (n : ℝ)) * δin / 2 := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδin) (by norm_num)
      linarith only [hUpper]
    _ = _ := hNorm.symm
    _ ≤ _ := div_le_div_of_nonneg_right hFinite (by positivity)

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``constDelta_halfDistance_eventually_ge
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for constDelta_halfDistance_eventually_ge: {axioms}"
