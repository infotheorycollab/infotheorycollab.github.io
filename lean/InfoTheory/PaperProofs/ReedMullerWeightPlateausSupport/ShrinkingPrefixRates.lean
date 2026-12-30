import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.LatticeNearHalf
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.NormalCutoff
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ShrinkingPrefix

/-! The shifted binomial cutoff for subcubes of shrinking relative radius. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

theorem shrinking_prefix_length_tendsto {a : ℝ} (ha : 0 < a)
    {d w : ℕ → ℕ} (hw : ∀ m, 0 < w m)
    (hsmall : Tendsto (fun m => (w m:ℝ)/(2:ℝ)^(d m)) atTop (𝓝 0)) :
    Tendsto (fun m => shrinkingPrefixLength a (d m) (w m)) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  have hTend : Tendsto (fun i => (2:ℝ)^t*((w i:ℝ)/(2:ℝ)^(d i))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul ((2:ℝ)^t)
  have hT := hTend.eventually (eventually_le_nhds ha)
  filter_upwards [hT] with m hm
  have hw₀ : 0 < (w m:ℝ) := by exact_mod_cast hw m
  have hm₀ : 0 < (2:ℝ)^(d m) := by positivity
  have hPow : (2:ℝ)^t ≤ a*(2:ℝ)^(d m)/w m := by
    apply (le_div_iff₀ hw₀).2
    rw [← mul_div_assoc] at hm
    exact (div_le_iff₀ hm₀).1 hm
  have hlog := binaryLog_mono (by positivity : 0 < (2:ℝ)^t) hPow
  rw [← Real.rpow_natCast,binaryLog_rpow_two] at hlog
  have ht₀ : 0 ≤ binaryLog (a*(2:ℝ)^(d m)/w m) := (Nat.cast_nonneg t).trans hlog
  exact (Nat.le_floor_iff ht₀).2 hlog

theorem codimension_fraction_tendsto_zero {d u : ℕ → ℕ} {c : ℝ}
    (hDim : Tendsto d atTop atTop) (hu : Tendsto (fun m => (u m:ℝ)/Real.sqrt (d m)) atTop (𝓝 c)) :
    Tendsto (fun m => (u m:ℝ)/d m) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt (d m)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hDim)
  have hInv : Tendsto (fun m : ℕ => 1/Real.sqrt (d m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have h := hu.mul hInv
  simp only [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  rw [div_mul_div_comm, mul_one, ← pow_two,Real.sq_sqrt (Nat.cast_nonneg (d m))]

/-- A codimension asymptotic to `c sqrt m` subtracts `c` from the
standardized cutoff. The inner dimensions themselves still diverge. -/
theorem reedMuller_shifted_cutoff {d u r : ℕ → ℕ} {c q : ℝ}
    (hDim : Tendsto d atTop atTop) (hu : Tendsto (fun m => (u m:ℝ)/Real.sqrt (d m)) atTop (𝓝 c))
    (hr : ∀ᶠ m in atTop, r m ≤ d m)
    (hcut : Tendsto (fun m => standardizedBinomialCutoff (d m) (r m)) atTop (𝓝 q))
    (huR : ∀ᶠ m in atTop, u m ≤ r m) :
    Tendsto (fun m => d m-u m) atTop atTop ∧
    (∀ᶠ m in atTop, r m-u m ≤ d m-u m) ∧
    Tendsto (fun m => standardizedBinomialCutoff (d m-u m) (r m-u m)) atTop (𝓝 (q-c)) := by
  have hu₀ := codimension_fraction_tendsto_zero hDim hu
  have hSmall : ∀ᶠ m in atTop, 2*u m ≤ d m := by
    filter_upwards [hDim.eventually_ge_atTop 1,hu₀.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))]
      with m hm hn
    have hm₀ : 0 < (d m:ℝ) := by exact_mod_cast hm
    have h := (div_lt_iff₀ hm₀).1 hn
    exact_mod_cast (show 2*(u m:ℝ) ≤ d m by linarith)
  have hn : Tendsto (fun m => d m-u m) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [hDim.eventually_ge_atTop (2*B),hSmall] with m hm hu
    omega
  refine ⟨hn, hr.mono (fun m h => Nat.sub_le_sub_right h _),?_⟩
  have hRatio : Tendsto (fun m => Real.sqrt (1-(u m:ℝ)/d m)) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1:ℝ))).sub hu₀))
    rw [sub_zero, Real.sqrt_one] at h
    exact h
  have h := (hcut.sub hu).div hRatio one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hDim.eventually_ge_atTop 1,hn.eventually_ge_atTop 1,hSmall,huR] with m hm hn₀ hSmall huR₀
  have hm₀ : 0 < (d m:ℝ) := by exact_mod_cast hm
  have hnR : 0 < ((d m-u m:ℕ):ℝ) := by exact_mod_cast hn₀
  have hU : u m ≤ d m := by omega
  have hR : Real.sqrt ((d m-u m:ℕ):ℝ)/Real.sqrt (d m) = Real.sqrt (1-(u m:ℝ)/d m) := by
    rw [← Real.sqrt_div hnR.le,Nat.cast_sub hU,sub_div,div_self hm₀.ne']
  dsimp only [Pi.div_apply]
  rw [← hR]
  unfold standardizedBinomialCutoff
  rw [Nat.cast_sub huR₀,Nat.cast_sub hU]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hm₀),ne_of_gt (Real.sqrt_pos.2 hnR)] <;> ring

/-- The inner Reed–Muller rate has the normal cutoff shifted by the
codimension measured in units of the square root of dimension. -/
theorem reedMuller_shrinking_prefix_rate {Φ : ℝ → ℝ} (hΦ : StrictMono Φ)
    {d u r : ℕ → ℕ} {c q : ℝ} (hDim : Tendsto d atTop atTop) (hcdf : ContinuousAt Φ (q-c))
    (hCLT : ∀ a, Tendsto (fun m => standardizedBinomialCdf m a) atTop (𝓝 (Φ a)))
    (hr : ∀ᶠ m in atTop, r m ≤ d m)
    (hRate : Tendsto (fun m => binomialRate (d m) (r m)) atTop (𝓝 (Φ q)))
    (hu : Tendsto (fun m => (u m:ℝ)/Real.sqrt (d m)) atTop (𝓝 c))
    (hR : Φ q ∈ Ioo 0 1) :
    (∀ᶠ m in atTop, u m ≤ r m) ∧
    Tendsto (fun m => d m-u m) atTop atTop ∧
    Tendsto (fun m => binomialRate (d m-u m) (r m-u m)) atTop (𝓝 (Φ (q-c))) := by
  have hU := codimension_fraction_tendsto_zero hDim hu
  have hOrder := reedMuller_degree_ratio_tendsto hDim hr hR hRate
  have hUR : ∀ᶠ m in atTop, u m ≤ r m := by
    filter_upwards [hDim.eventually_ge_atTop 1,
      hU.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)),
      hOrder.eventually (eventually_gt_nhds (by norm_num : (1/4:ℝ)<1/2))] with m hm h₁ h₂
    have hp : 0 < (d m:ℝ) := by exact_mod_cast hm
    exact_mod_cast ((div_lt_div_iff_of_pos_right hp).1 (h₁.trans h₂)).le
  have ⟨hn,hRn,hq⟩ := reedMuller_shifted_cutoff hDim hu hr
    (standardized_cutoff_from_rate hΦ hCLT hDim hr hRate) hUR
  exact ⟨hUR,hn,moving_binomial_rate hcdf hCLT hn hRn hq⟩

open Lean in
run_cmd do
  for name in #[``shrinking_prefix_length_tendsto, ``codimension_fraction_tendsto_zero,
      ``reedMuller_shifted_cutoff, ``reedMuller_shrinking_prefix_rate] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
