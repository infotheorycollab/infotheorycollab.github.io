import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PartitionRate
import Mathlib.Order.LiminfLimsup

/-! Sublinear-to-linear radii for the doubly transitive list bound. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Asymptotics Topology
open CssStabilizerGvBarriers

noncomputable def maximalListCount {n : ℕ} (C : BitSubspace n) (w : ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y => listCount C y w)

theorem maximalListCount_pos {n : ℕ} (C : BitSubspace n) (w : ℕ) :
    0 < maximalListCount C w := by
  apply (listCount_zero_pos C w).trans_le
  unfold maximalListCount
  exact Finset.le_sup' (fun y => listCount C y w) (Finset.mem_univ (0 : BitVector n))

noncomputable def sublinearListExponent {n : ℕ} (C : BitSubspace n) (w : ℕ) : ℝ :=
  binaryLog (maximalListCount C w) / w

noncomputable def lowerSpectrumSlope (R : ℝ) : ℝ := -binaryLog (criticalTilt R)

theorem sublinear_list_le_partition {n w : ℕ} (hn : 0 < n) (hw : 0 < w)
    (C : BitSubspace n) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    sublinearListExponent C w ≤ -binaryLog z + (n : ℝ) / w * normalizedLogPartition C z := by
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun y => listCount C y w)
  change maximalListCount C w = listCount C y w at hy
  have hl := (listCount_partition_bound C y w hz hz1).trans
    (translatedPartition_le_zero C y hz hz1)
  rw [← hy] at hl
  have hcnt : 0 < (maximalListCount C w : ℝ) := by exact_mod_cast maximalListCount_pos C w
  have h := Real.log_le_log (mul_pos hcnt (pow_pos hz _)) hl
  rw [Real.log_mul hcnt.ne' (pow_pos hz _).ne', Real.log_pow] at h
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold sublinearListExponent binaryLog normalizedLogPartition
  apply (div_le_iff₀ hw').2
  apply (div_le_iff₀ hlog).2
  have he : ((-(Real.log z / Real.log 2)
      + (n : ℝ) / w * (Real.log (binWeightEnum C z) / Real.log 2 / n)) * w) * Real.log 2
      = Real.log (binWeightEnum C z) - w * Real.log z := by
    field_simp [hw'.ne', hn'.ne', hlog.ne'] <;> ring
  rw [he]
  linarith

theorem relative_radius_power_tendsto {N w : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hw : ∀ m, 0 < w m)
    (hsmall : (fun m => binaryLog ((N m : ℝ) / w m)) =o[atTop]
      (fun m => binaryLog (N m))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (N m : ℝ) / w m * (N m : ℝ)^(-δ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_
    ((tendsto_rpow_neg_atTop (half_pos hδ)).comp (tendsto_natCast_atTop_atTop.comp hN))
  have hq := hsmall.tendsto_div_nhds_zero
  filter_upwards [hN.eventually_ge_atTop 2,
    hq.eventually (eventually_lt_nhds (half_pos hδ))] with m hN2 hratio
  have hN' : (1:ℝ) < N m := by exact_mod_cast (show 1 < N m by omega)
  have hpos : 0 < (N m : ℝ) := zero_lt_one.trans hN'
  have hw' : 0 < (w m : ℝ) := by exact_mod_cast hw m
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlogN := Real.log_pos hN'
  have hden : 0 < binaryLog (N m) := div_pos hlogN hlog
  have h := (div_lt_iff₀ hden).1 hratio
  unfold binaryLog at h
  have hlogle : Real.log ((N m : ℝ) / w m) ≤ Real.log ((N m : ℝ)^(δ/2)) := by
    rw [Real.log_rpow hpos]
    rw [← mul_div_assoc] at h
    exact ((div_lt_div_iff_of_pos_right hlog).1 h).le
  have hpow : (N m : ℝ) / w m ≤ (N m : ℝ)^(δ/2) :=
    (Real.log_le_log_iff (div_pos hpos hw') (Real.rpow_pos_of_pos hpos _)).1 hlogle
  calc
    _ ≤ (N m : ℝ)^(δ/2) * (N m : ℝ)^(-δ) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hpos.le _)
    _ = (N m : ℝ)^(-(δ/2)) := by
      rw [← Real.rpow_add hpos]
      congr 1
      ring

theorem doubly_transitive_sublinear_lists (hQ2 : Q2ErasureBound)
    (hPublished : PublishedErasureDecay)
    {N w : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)} {R : ℝ}
    (hR : R ∈ Ioo 0 1) (hN : Tendsto N atTop atTop)
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R))
    (hDT : ∀ m, DoublyTransitive (C m))
    (hw : ∀ m, 0 < w m) (hwN : ∀ m, w m ≤ N m)
    (hsmall : (fun m => binaryLog ((N m : ℝ) / w m)) =o[atTop]
      (fun m => binaryLog (N m))) :
    limsup (fun m => sublinearListExponent (C m) (w m)) atTop ≤ lowerSpectrumSlope R := by
  have he : ∀ B > lowerSpectrumSlope R, ∀ᶠ m in atTop, sublinearListExponent (C m) (w m) ≤ B := by
    intro B hB
    let t := (B + lowerSpectrumSlope R)/2
    let z := (2:ℝ)^(-t)
    have hc := criticalTilt_range hR
    have hz₀ : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
    have ht : lowerSpectrumSlope R < t := by dsimp [t]; linarith
    have hz : z < criticalTilt R := by
      rw [← two_rpow_binaryLog hc.1]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (show -t < binaryLog (criticalTilt R) by unfold lowerSpectrumSlope at ht; linarith)
    let p := binaryLog (1+z)
    have hp : p ∈ Ioo (0:ℝ) (1-R) := by
      constructor
      · exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
      · rw [← binaryLog_one_add_criticalTilt R]
        exact div_lt_div_of_pos_right
          (Real.log_lt_log (by linarith) (show 1+z < 1+criticalTilt R by linarith))
          (Real.log_pos (by norm_num))
    have hzp : (2:ℝ)^p - 1 = z := by
      rw [two_rpow_binaryLog (by linarith [hz₀])]
      ring
    obtain ⟨δ,hδ,hdec⟩ := hPublished N C R hR hN hRate hDT p hp
    have he' := relative_radius_power_tendsto hN hw hsmall hδ
    have hBt : 0 < B - t := by dsimp [t]; linarith
    filter_upwards [hdec, he'.eventually (eventually_le_nhds hBt)] with m hm hm'
    have hn := (hw m).trans_le (hwN m)
    have hpart := (normalized_partition_le_bitMap hQ2 hn (C m)
      (show p ∈ Icc (0:ℝ) 1 from ⟨hp.1.le, by linarith [hp.2,hR.1]⟩)).trans hm
    rw [hzp] at hpart
    have hlist := sublinear_list_le_partition hn (hw m) (C m) hz₀ (hz.trans hc.2).le
    have hmult := mul_le_mul_of_nonneg_left hpart (by positivity : (0:ℝ) ≤ (N m : ℝ) / w m)
    rw [show -binaryLog z = t by dsimp [z]; rw [binaryLog_rpow_two, neg_neg]] at hlist
    linarith
  have hb := isCoboundedUnder_le_of_le (f := fun m => sublinearListExponent (C m) (w m))
    (x := (0:ℝ)) atTop fun m =>
      div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by norm_num)))
        (Nat.cast_nonneg _)
  rw [← forall_gt_iff_le]
  intro B hB
  obtain ⟨b,hb₀,hb₁⟩ := exists_between hB
  exact (limsup_le_of_le hb (he b hb₀)).trans_lt hb₁

open Lean in
run_cmd do
  for name in #[``maximalListCount_pos, ``sublinear_list_le_partition,
      ``relative_radius_power_tendsto, ``doubly_transitive_sublinear_lists] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
