import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ErasurePosterior
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The subcritical partition-function estimate in the first part of
the spectrum theorem, using the two cited erasure-channel inputs. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology BigOperators
open CssStabilizerGvBarriers

noncomputable def normalizedLogPartition {n : ℕ} (C : BitSubspace n) (z : ℝ) : ℝ :=
  Real.log (binWeightEnum C z) / Real.log 2 / n

theorem erasureEntropy_le_bitMap {n : ℕ} (hn : 0 < n)
    (C : BitSubspace n) {p : ℝ} (hp : p ∈ Icc 0 1) :
    conditionalErasureEntropy C p ≤ n * bitMapErasure C p := by
  have he : (n : ℝ) * bitMapErasure C p = p * ∑ i : Fin n, extrinsicExit C i p := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold bitMapErasure
    field_simp [hn']
  rw [he]
  exact conditionalErasureEntropy_le_marginal_sum C hp

theorem normalized_partition_le_bitMap (hQ2 : Q2ErasureBound)
    {n : ℕ} (hn : 0 < n) (C : BitSubspace n) {p : ℝ} (hp : p ∈ Icc 0 1) :
    normalizedLogPartition C ((2:ℝ)^p-1) ≤ bitMapErasure C p := by
  apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
  rw [mul_comm]
  exact (hQ2 n C p hp).trans (erasureEntropy_le_bitMap hn C hp)

/-- Normalized log partition function below the critical tilt. -/
theorem subcritical_partition_tendsto (hQ2 : Q2ErasureBound)
    {N : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)}
    (hN : Tendsto N atTop atTop) {p : ℝ} (hp : p ∈ Ioo 0 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hDecay : ∀ᶠ m in atTop, bitMapErasure (C m) p ≤ (N m : ℝ) ^ (-δ)) :
    Tendsto (fun m => normalizedLogPartition (C m) ((2:ℝ)^p-1)) atTop (𝓝 0) := by
  have hz : 0 ≤ (2:ℝ)^p-1 := by
    apply sub_nonneg.mpr
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.1.le
  refine squeeze_zero' (g := fun m => (N m : ℝ) ^ (-δ)) ?_ ?_ ?_
  · exact Eventually.of_forall fun m =>
      div_nonneg (div_nonneg (Real.log_nonneg (binWeightEnum_ge_one (C m) hz))
        (Real.log_nonneg (by norm_num))) (Nat.cast_nonneg _)
  · filter_upwards [hN.eventually_ge_atTop 1,hDecay] with m hm hd
    exact (normalized_partition_le_bitMap hQ2 hm (C m)
      (Ioo_subset_Icc_self hp)).trans hd
  · exact (tendsto_rpow_neg_atTop hδ).comp (tendsto_natCast_atTop_atTop.comp hN)

open Lean in
run_cmd do
  for name in #[``erasureEntropy_le_bitMap, ``normalized_partition_le_bitMap,
      ``subcritical_partition_tendsto] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
