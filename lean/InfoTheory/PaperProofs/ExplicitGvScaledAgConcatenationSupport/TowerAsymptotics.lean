import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.Defs
import Lean.Util.CollectAxioms

/-!
# Asymptotic outer-code parameters

This module uses the one-point-code interface to construct the outer code with the
rounded dimension and derive the normalized zero-set cutoff.
-/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The normalized dimension of the rounded rate-`u` outer code tends to `u`. -/
theorem agTower_floorDimension_tendsto (tower : AbstractAGTower F) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun i => (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / tower.n i) atTop (𝓝 u) :=
  (tendsto_nat_floor_mul_div_atTop hu).comp tower.n_tendsto

/-- At every sufficiently large level the dimension `⌊u n⌋₊` is admissible.
The two strict inequalities guarantee the lower Riemann–Roch degree cutoff and the
upper evaluation-length cutoff, respectively. -/
theorem agTower_eventually_onePointCode (tower : AbstractAGTower F) {u : ℝ}
    (hu : 0 < u)
    (hbelow : (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < u)
    (habove : u + (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < 1) :
    ∀ᶠ i in atTop, Nonempty (AbstractAGCode F (tower.n i) ⌊u * (tower.n i : ℝ)⌋₊ (tower.g i)) := by
  let K (i : ℕ) := ⌊u * (tower.n i : ℝ)⌋₊
  let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
  have hK : Tendsto (fun i => (K i : ℝ) / tower.n i) atTop (𝓝 u) :=
    agTower_floorDimension_tendsto tower hu.le
  have hgap : Tendsto (fun i => (K i : ℝ) / tower.n i - (tower.g i : ℝ) / tower.n i)
      atTop (𝓝 (u - γ)) := hK.sub tower.g_ratio
  have hsum : Tendsto (fun i => (K i : ℝ) / tower.n i + (tower.g i : ℝ) / tower.n i)
      atTop (𝓝 (u + γ)) := hK.add tower.g_ratio
  have hgapPos := (tendsto_order.1 hgap).1 0 (sub_pos.mpr hbelow)
  have hsumLt := (tendsto_order.1 hsum).2 1 habove
  filter_upwards [tower.n_tendsto.eventually_gt_atTop 0, hgapPos, hsumLt] with i hn hkg hkn
  have hdimGt : tower.g i < K i := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp (sub_pos.mp hkg)
  have hsumLtN : K i + tower.g i < tower.n i := by
    rw [← add_div, div_lt_one hn] at hkn
    exact_mod_cast hkn
  let μ := K i + tower.g i - 1
  have hlow : 2 * tower.g i - 1 ≤ μ := by dsimp [μ]; omega
  have hhigh : μ < tower.n i := by dsimp [μ]; omega
  have hdim : μ - tower.g i + 1 = K i := by dsimp [μ]; omega
  change Nonempty (AbstractAGCode F (tower.n i) (K i) (tower.g i))
  rw [← hdim]
  exact ⟨tower.onePointCode i μ hlow hhigh⟩

/-- The normalized cutoff in the zero-set moment estimate retains the limiting genus term. -/
theorem agTower_zeroSetCutoff_tendsto (tower : AbstractAGTower F) {u : ℝ} (hu : 0 ≤ u)
    (hgap : (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < u) :
    Tendsto
      (fun i => ((⌊u * (tower.n i : ℝ)⌋₊ - tower.g i + 1 : ℕ) : ℝ) / tower.n i)
      atTop (𝓝 (u - (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹)) := by
  let K (i : ℕ) := ⌊u * (tower.n i : ℝ)⌋₊
  have hdiff := (agTower_floorDimension_tendsto tower hu).sub tower.g_ratio
  have hrecip : Tendsto (fun i => 1 / (tower.n i : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tower.n_tendsto
  have hgoal := hdiff.add hrecip
  rw [add_zero] at hgoal
  refine hgoal.congr' ?_
  filter_upwards [tower.n_tendsto.eventually_gt_atTop 0, (tendsto_order.1 hdiff).1 0
    (sub_pos.mpr hgap)] with i hn hi
  have hgi : tower.g i ≤ K i := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hn).mp (sub_pos.mp hi)).le
  change (K i : ℝ) / tower.n i - (tower.g i : ℝ) / tower.n i + 1 / (tower.n i : ℝ) =
    (((K i - tower.g i + 1 : ℕ) : ℝ) / (tower.n i : ℝ))
  rw [Nat.cast_add, Nat.cast_sub hgi, Nat.cast_one, add_div, sub_div]

/-- The normalized pole degree includes the positive limiting genus ratio. -/
theorem agTower_poleDegree_tendsto (tower : AbstractAGTower F) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun i => ((⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1 : ℕ) : ℝ) / tower.n i)
      atTop (𝓝 (u + (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹)) := by
  let K (i : ℕ) := ⌊u * (tower.n i : ℝ)⌋₊
  have hK := agTower_floorDimension_tendsto tower hu.le
  have hrecip : Tendsto (fun i => 1 / (tower.n i : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tower.n_tendsto
  have hgoal := (hK.add tower.g_ratio).sub hrecip
  rw [sub_zero] at hgoal
  refine hgoal.congr' ?_
  filter_upwards [tower.n_tendsto.eventually_gt_atTop 0, (tendsto_order.1 hK).1 0 hu] with i hn hi
  have hKi : (0 : ℝ) < K i := (div_pos_iff_of_pos_right hn).mp hi
  have hdeg : 1 ≤ K i + tower.g i := by
    have hKn : 0 < K i := by exact_mod_cast hKi
    omega
  change (K i : ℝ) / tower.n i + (tower.g i : ℝ) / tower.n i - 1 / (tower.n i : ℝ) =
    ((K i + tower.g i - 1 : ℕ) : ℝ) / tower.n i
  rw [Nat.cast_sub hdeg, Nat.cast_add, Nat.cast_one, sub_div, add_div]

/-- The multiplier divisor of degree `t + 2g - 1` yields dimension `t + g`.
Its Riemann–Roch dual-distance lower bound is therefore `t + 1`. -/
def agTower_multiplierCode (tower : AbstractAGTower F) (i t : ℕ) (ht : 0 < t)
    (hdeg : t + 2 * tower.g i - 1 < tower.n i) :
    AbstractAGCode F (tower.n i) (t + tower.g i) (tower.g i) := by
  let μ := t + 2 * tower.g i - 1
  have hlow : 2 * tower.g i - 1 ≤ μ := by dsimp [μ]; omega
  have heq : μ - tower.g i + 1 = t + tower.g i := by dsimp [μ]; omega
  rw [← heq]
  exact tower.onePointCode i μ hlow hdeg

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``agTower_floorDimension_tendsto, ``agTower_eventually_onePointCode,
      ``agTower_zeroSetCutoff_tendsto, ``agTower_poleDegree_tendsto,
      ``agTower_multiplierCode] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
