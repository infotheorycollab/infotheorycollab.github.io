import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PartitionLimit

/-! The absolute MacWilliams estimate for positive tilts through the
reciprocal contact threshold, including for codes without the all-one word. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology BigOperators
open CssStabilizerGvBarriers

private theorem codePermutation_symm {n : ℕ} {C : BitSubspace n}
    {σ : Equiv.Perm (Fin n)} (hσ : CodePermutation C σ) : CodePermutation C σ.symm := by
  intro c
  simpa using (hσ (fun i => c (σ i))).symm

private theorem dual_relabeled_mem {n : ℕ} {C : BitSubspace n}
    {σ : Equiv.Perm (Fin n)} (hσ : CodePermutation C σ)
    {v : BitVector n} (hv : v ∈ bitDual C) : (fun i => v (σ.symm i)) ∈ bitDual C := by
  rw [mem_bitDual_iff] at hv ⊢
  intro u hu
  have hu' : (fun i => u (σ i)) ∈ C := (codePermutation_symm hσ u).1 hu
  unfold dotProduct
  calc
    (∑ i, u i * v (σ.symm i)) = ∑ j, u (σ j) * v j := by
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.sum_comp σ (fun i => u i * v (σ.symm i))).symm
    _ = 0 := hv _ hu'

theorem doubly_transitive_dual {n : ℕ} {C : BitSubspace n}
    (hC : DoublyTransitive C) : DoublyTransitive (bitDual C) := by
  intro i j i' j' hij hij'
  obtain ⟨σ,hσ,hi,hj⟩ := hC i j i' j' hij hij'
  refine ⟨σ,?_,hi,hj⟩
  intro c
  refine ⟨dual_relabeled_mem hσ, fun hc => ?_⟩
  simpa only [Equiv.symm_symm_apply, Equiv.symm_apply_apply] using
    (dual_relabeled_mem (codePermutation_symm hσ) hc)

theorem partition_abs_le {n : ℕ} (C : BitSubspace n) (z : ℝ) :
    binWeightEnum C z ≤ binWeightEnum C |z| := by
  unfold binWeightEnum
  apply Finset.sum_le_sum
  intro c _
  simpa only [abs_pow] using le_abs_self (z ^ bitWeight c.val)

theorem normalized_abs_macwilliams_le {n : ℕ} (hn : 0 < n) (C : BitSubspace n)
    {z : ℝ} (hz : 0 < z) :
    normalizedLogPartition C z ≤
      codeRate C - 1 + binaryLog (1+z) + normalizedLogPartition (bitDual C) |cssT z| := by
  have hZ : 0 < binWeightEnum C z := zero_lt_one.trans_le (binWeightEnum_ge_one C hz.le)
  have hdual : 0 < binWeightEnum (bitDual C) |cssT z| :=
    zero_lt_one.trans_le (binWeightEnum_ge_one _ (abs_nonneg _))
  have hd := macwilliams_bin (bitDual C) hz
  rw [bitDual_bitDual] at hd
  have hz' : 0 < 1+z := by positivity
  have hcoeff : 0 < ((2:ℝ)^Module.finrank (ZMod 2) (bitDual C))⁻¹ * (1+z)^n := by positivity
  have hm := (hd.le.trans (mul_le_mul_of_nonneg_left (partition_abs_le (bitDual C) (cssT z)) hcoeff.le))
  have hlog : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hl := (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.log_le_log hZ hm) hlog)
    (Nat.cast_nonneg n))
  unfold normalizedLogPartition binaryLog codeRate
  convert hl using 1
  rw [Real.log_mul hcoeff.ne' hdual.ne',
    Real.log_mul (by positivity) (pow_pos hz' _).ne', Real.log_inv, Real.log_pow, Real.log_pow,
    bitDual_dim]
  have hf : Module.finrank (ZMod 2) C ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using (Submodule.finrank_le C)
  rw [Nat.cast_sub hf]
  field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne', (show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne')]
  <;> ring

theorem abs_dual_tilt_in_range {R z : ℝ} (hR : R ∈ Ioo 0 1)
    (hz : z ∈ Ioc 1 ((criticalTilt R)⁻¹)) : |cssT z| ∈ Ioc 0 (criticalTilt (1-R)) := by
  have hc := criticalTilt_range hR
  have hz' : 0 < z := zero_lt_one.trans hz.1
  have hcss : |cssT z| = (z-1)/(1+z) := by
    rw [cssT, abs_div, abs_of_pos (by positivity : 0 < 1+z), abs_of_neg (sub_neg.2 hz.1)]
    ring
  have hform : 1 + |cssT z| = 2/(1+z⁻¹) := by
    rw [hcss]
    have hpos : 0 < 1+z⁻¹ := by positivity
    field_simp [hz'.ne', (by positivity : (0:ℝ) < 1+z).ne', hpos.ne']
    <;> ring
  have hinv : criticalTilt R ≤ z⁻¹ := by
    rw [← inv_inv (criticalTilt R)]
    exact (inv_le_inv₀ (inv_pos.2 hc.1) hz').2 hz.2
  have hpos : 0 < 1 + criticalTilt R := by linarith [hc.1]
  have hle := (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<2) (by positivity) hpos).2
    (show 1+criticalTilt R ≤ 1+z⁻¹ by linarith)
  have he : (2:ℝ) / (1 + criticalTilt R) = 1 + criticalTilt (1-R) := by
    unfold criticalTilt
    rw [show 1 + ((2:ℝ)^(1-R)-1) = (2:ℝ)^(1-R) by ring,
      show 1-(1-R) = R by ring, show 1 + ((2:ℝ)^R-1) = (2:ℝ)^R by ring]
    calc
      _ = (2:ℝ)^(1-(1-R)) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub (by norm_num : (0:ℝ)<2) 1 (1-R)).symm
      _ = _ := by rw [show 1-(1-R) = R by ring]
  rw [← hform,he] at hle
  exact ⟨by rw [hcss]; exact div_pos (sub_pos.2 hz.1) (by positivity), by linarith⟩

theorem doubly_transitive_partition_bounds
    (hQ2 : Q2ErasureBound)
    (hPublished : PublishedErasureDecay)
    {N : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)} {R : ℝ}
    (hR : R ∈ Ioo 0 1) (hN : Tendsto N atTop atTop)
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R))
    (hDT : ∀ m, DoublyTransitive (C m)) :
    (∀ z ∈ Ioc (0:ℝ) 1, Tendsto (fun m => normalizedLogPartition (C m) z) atTop
      (𝓝 (limitingFreeEnergy R z))) ∧
    (∀ z ∈ Ioc (0:ℝ) ((criticalTilt R)⁻¹), ∀ ε > 0,
      ∀ᶠ m in atTop, normalizedLogPartition (C m) z < limitingFreeEnergy R z + ε) := by
  have hR' : 1-R ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hR.2], by linarith [hR.1]⟩
  have hRate' : Tendsto (fun m => codeRate (bitDual (C m))) atTop (𝓝 (1-R)) := by
    apply (tendsto_const_nhds.sub hRate).congr'
    filter_upwards [hN.eventually_ge_atTop 1] with m hm
    exact (codeRate_dual hm (C m)).symm
  have hsub (z : ℝ) (hz : z ∈ Ioo 0 (criticalTilt R)) :=
    subcritical_tilt_from_erasure hQ2 hR hN
      (hPublished N C R hR hN hRate hDT) hz
  have hsub' (z : ℝ) (hz : z ∈ Ioo 0 (criticalTilt (1-R))) :=
    subcritical_tilt_from_erasure hQ2 hR' hN
      (hPublished N (fun m => bitDual (C m)) (1-R) hR' hN hRate'
        (fun m => doubly_transitive_dual (hDT m))) hz
  refine ⟨fun z hz => partition_limit_of_subcritical hR hN hRate hsub hsub' hz, ?_⟩
  intro z hz ε hε
  by_cases hz1 : z ≤ 1
  · exact (partition_limit_of_subcritical hR hN hRate hsub hsub' ⟨hz.1,hz1⟩).eventually
      (eventually_lt_nhds (lt_add_of_pos_right _ hε))
  have hu := abs_dual_tilt_in_range hR ⟨lt_of_not_ge hz1,hz.2⟩
  have hu₁ : |cssT z| ∈ Ioc (0:ℝ) 1 := ⟨hu.1, hu.2.trans (criticalTilt_range hR').2.le⟩
  have hdual := partition_limit_of_subcritical hR' hN hRate' hsub' (by
    simpa only [bitDual_bitDual, show 1-(1-R) = R by ring] using hsub) hu₁
  have hulog := binaryLog_mono (x := 1 + |cssT z|) (by positivity)
    (show 1 + |cssT z| ≤ 1 + criticalTilt (1-R) by linarith [hu.2])
  rw [binaryLog_one_add_criticalTilt] at hulog
  rw [limitingFreeEnergy, max_eq_left (by linarith [hulog])] at hdual
  have hs := (((hRate.sub_const 1).add_const (binaryLog (1+z))).add hdual)
  simp only [add_zero] at hs
  have hlt : R-1+binaryLog (1+z) < limitingFreeEnergy R z + ε :=
    (le_max_right (0:ℝ) _).trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [hN.eventually_ge_atTop 1, hs.eventually (eventually_lt_nhds hlt)] with m hm ht
  exact (normalized_abs_macwilliams_le hm (C m) hz.1).trans_lt ht

open Lean in
run_cmd do
  for name in #[``doubly_transitive_dual, ``partition_abs_le,
      ``normalized_abs_macwilliams_le, ``abs_dual_tilt_in_range, ``doubly_transitive_partition_bounds] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
