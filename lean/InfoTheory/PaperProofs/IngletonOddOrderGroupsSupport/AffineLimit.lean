import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Lean.Util.CollectAxioms

/-! The two-parameter limit of the affine Ingleton ratio in Theorem 2(c). -/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open Filter
open scoped Topology

/-- The ratio of the natural-number orders equals the product of the two density factors. -/
theorem affine_ratio_density (a b : ℕ) (hab : 1 ≤ a + b) :
    (((2 ^ a - 1) * (2 ^ b - 1) : ℕ) : ℝ) / ((2 ^ (a + b - 1) : ℕ) : ℝ) =
      2 * (1 - ((2 : ℝ)⁻¹) ^ a) * (1 - ((2 : ℝ)⁻¹) ^ b) := by
  have hDen : (2 : ℝ) ^ (a + b - 1) = (2 : ℝ) ^ a * 2 ^ b / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    rw [← pow_succ, Nat.sub_add_cancel hab, pow_add]
  simp only [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]
  rw [hDen, inv_pow, inv_pow]
  field_simp

/-- The sharpness family's ratio tends to two as both exponent parameters grow.
The unrestricted two-parameter limit also applies to the coprime pairs in Theorem 2(c). -/
theorem affine_ratio_tendsto_two :
    Tendsto (fun ab : ℕ × ℕ =>
      (((2 ^ ab.1 - 1) * (2 ^ ab.2 - 1) : ℕ) : ℝ) / ((2 ^ (ab.1 + ab.2 - 1) : ℕ) : ℝ))
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 2) := by
  have hDecay : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hDensity : Tendsto (fun n : ℕ => 1 - ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 1) := by
    simpa only [sub_zero] using hDecay.const_sub 1
  have hFst : Tendsto Prod.fst ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) atTop := tendsto_fst
  have hSnd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) atTop := tendsto_snd
  have hProd : Tendsto (fun ab : ℕ × ℕ =>
      2 * (1 - ((2 : ℝ)⁻¹) ^ ab.1) * (1 - ((2 : ℝ)⁻¹) ^ ab.2))
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 2) := by
    simpa only [Function.comp_apply, mul_one] using
      ((hDensity.comp hFst).const_mul 2).mul (hDensity.comp hSnd)
  apply hProd.congr'
  filter_upwards [hFst.eventually (eventually_ge_atTop (1 : ℕ))] with ab ha
  exact (affine_ratio_density ab.1 ab.2 (by omega)).symm

end InfoTheory.PaperProofs.IngletonOddOrderGroups

open Lean InfoTheory.PaperProofs.IngletonOddOrderGroups in
run_cmd do
  for decl in [``affine_ratio_density, ``affine_ratio_tendsto_two] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
