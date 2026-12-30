import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorCountBoundary
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorCountClosing
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorCountParameters
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorEnergyAssembly
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorLocalGaussian
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorLocalWindow
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorPeakScale
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialBound
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialChoice

/-! The arbitrary compact fractional interval in Theorem 2. -/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

set_option maxHeartbeats 1200000 in
theorem theorem2_exp_flatness_fractional (hρ : DigammaInfDivInput) {lam₀ a b : ℝ}
    (hlam : 0 ≤ lam₀) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ p α d₀ c B₀ C : ℝ, b < p ∧ p < 1 ∧ 0 < α ∧ 0 < d₀ ∧ d₀ < a ∧ d₀ ≤ 1 / 25 ∧
      0 < c ∧ 1 ≤ B₀ ∧ 0 < C ∧
      ∀ {A : ℝ}, 1 ≤ A → B₀ ≤ A + lam₀ → ∀ opt : ShamaiOptimizer lam₀ A,
        let B := A + lam₀
        let k := Nat.floor (α * B ^ (1 / 3 : ℝ))
        let S := {x : ℝ | Real.sqrt (d₀ * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
        let μ₁ := rhoBulk hρ lam₀ B
        let μ₂ := opt.rescaledInput
        let G (x : ℝ) := evenGaussConvMeasure 1 μ₁ x - evenGaussConvMeasure 1 μ₂ x
        (∀ θ ∈ Icc a b,
          let χ := gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k
          let ν (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
          let F (x : ℝ) := evenGaussConvMeasure 1 (ν μ₁) x - evenGaussConvMeasure 1 (ν μ₂) x
          let s := 2 * Real.sqrt (θ * B)
          Integrable (fun x => F x ^ 2) ∧
          IntegrableOn (fun x => (Real.sqrt (χ (x ^ 2 / 4)) * G x) ^ 2) S ∧
          Real.sqrt (∫ x, F x ^ 2) ≤ C * B ^ (5 / 2 : ℝ) ∧
          Real.sqrt (∫ x in S, (Real.sqrt (χ (x ^ 2 / 4)) * G x) ^ 2) ≤ C * B ^ (5 / 2 : ℝ) ∧
          (∫ x in Icc (s - B ^ (1 / 4 : ℝ)) (s + B ^ (1 / 4 : ℝ)), G x ^ 2) ≤
            C * B ^ 5 * Real.exp (-(2 * (k : ℝ) * fractionalGammaHeight p θ θ))) ∧
        (∑ y ∈ (Finset.range (Nat.floor (b * B) + 1)).filter (fun y : ℕ => a * B ≤ (y : ℝ)),
          (opt.rescaledQ y - digammaWeight y) ^ 2) ≤
          C * B ^ (9 / 2 : ℝ) * Real.exp (-(c * B ^ (1 / 3 : ℝ))) := by
  let p := (b + 1) / 2
  let r := (p + 1) / 2
  have hbp : b < p := by dsimp [p]; linarith only [hb]
  have hp₁ : p < 1 := by dsimp [p]; linarith only [hb]
  have hpr : p < r := by dsimp [r]; linarith only [hp₁]
  have hr : r < 1 := by dsimp [r]; linarith only [hp₁]
  have hp : 0 < p := ((ha.trans_le hab).trans hbp)
  obtain ⟨l, hl, hla, hcut⟩ := fractionalGammaHeight_left_cutoff ha hp
  let d₀ := min l (1 / 25 : ℝ)
  have hd₀ : 0 < d₀ := lt_min hl (by norm_num)
  have hdl : d₀ ≤ l := min_le_left _ _
  have hd₀a : d₀ < a := hdl.trans_lt hla
  have hd₀I : d₀ ≤ 1 / 25 := min_le_right _ _
  have hheight (θ : ℝ) (hθ : a ≤ θ) (x : ℝ) (hx : 0 < x) (hxd : x ≤ d₀) :
      fractionalGammaHeight p θ x ≤ -1 := hcut θ hθ x hx (hxd.trans hdl)
  let d := d₀ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdd : d ≤ d₀ := by dsimp [d]; linarith only [hd₀]
  have hda : d ≤ a := hdd.trans hd₀a.le
  have hd₀₁ : d₀ ≤ 1 := hd₀a.le.trans (hab.trans hb.le)
  obtain ⟨B_E, K, κ, hBE, hK, hκ, henergy⟩ := fractional_poisson_energy_from_window
    hρ hlam hd hdd hd₀ hd₀₁ (hda.trans_lt (hab.trans_lt (hbp.trans hpr))) hpr hr
  obtain ⟨D_out, Δ, hDo, hΔ, hout⟩ := qOut_fractional_bulk_le_exp
    (lam₀ := lam₀) hρ ha (ha.trans_le hab).le hb
  let ε := fractionalGammaHeight p a b
  have hε : 0 < ε := (fractionalGammaHeight_right_segment_lower ha le_rfl hab hbp).1
  let M : ℝ := 260
  let CΩ := 640 + 8 * Real.log M + 8 * (p / a)
  let D := (12 / 5 : ℝ) ^ 2
  let L₀ := 4 + 5 * D / (8 * a)
  let q : ℝ := 1 / 1000
  let α := min 1 (q * Real.sqrt d₀ / (L₀ * Real.sqrt CΩ))
  have hM : 1 ≤ M := by norm_num [M]
  have hMC : 0 < CΩ := by
    dsimp only [CΩ]
    have h := Real.log_nonneg hM
    positivity
  have hL₀ : 0 < L₀ := by dsimp [L₀, D]; positivity
  have hα : 0 < α := lt_min zero_lt_one (by dsimp [q]; positivity)
  have hα₁ : α ≤ 1 := min_le_left _ _
  let c := ε * α / 2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨T₁, hT₁, hpPeak⟩ := fractional_poisson_peak_scale
    (lam₀ := lam₀) (B₀ := B_E) ha hp hα hε hΔ
  obtain ⟨T₂, hT₂, hcount⟩ := fractional_count_fourier_parameters
    ha hd hd₀ hp hα hM hκ
  obtain ⟨T₃, hT₃, hspatial⟩ := fractionalSpatialTaylor_scale ha hp hd₀ hMC hα
    (min_le_right _ _)
  let T := max T₁ (max T₂ T₃)
  have hT : 1 ≤ T := hT₁.trans (le_max_left _ _)
  let B₀ := T ^ 3
  let C_G := 2 * Real.sqrt K + Real.sqrt (1 + 10 * M ^ 2)
  let C_Y := 2 * (K / ((1 / 2 : ℝ) * Real.sqrt a)) + 4 * D_out ^ 2
  let C := max C_G (max (C_G ^ 2 * Real.exp 1) C_Y)
  have hCG : 0 < C_G := by dsimp only [C_G]; positivity
  have hC : 0 < C := hCG.trans_le (le_max_left _ _)
  refine ⟨p, α, d₀, c, B₀, C, hbp, hp₁, hα, hd₀, hd₀a, hd₀I, hc, one_le_pow₀ hT, hC, ?_⟩
  intro A hA hBopt opt B k S μ₁ μ₂ G
  have hB₁ : 1 ≤ B := (one_le_pow₀ hT).trans hBopt
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  let t := B ^ (1 / 3 : ℝ)
  have htB : t ^ 3 = B := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]
    norm_num
  have ht : T ≤ t := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by dsimp [t]; positivity)
    (by rw [htB]; exact hBopt)
  have ht₁ : 1 ≤ t := hT.trans ht
  obtain ⟨hBE_B, hlam_B, h25, horder, horder₂, hdecay, hdamp, hnear₀, hnear₁, hnear_K⟩ :=
    hpPeak t ((le_max_left _ _).trans ht)
  rw [htB] at hBE_B hlam_B h25 hdecay hdamp hnear₀ hnear₁ hnear_K
  have hlamB : lam₀ ≤ B := by dsimp [B]; linarith only [hA]
  have : IsFiniteMeasure μ₁ := rhoBulk_isFiniteMeasure hρ hlam hlamB
  have : IsFiniteMeasure μ₂ := rescaledInput_isFiniteMeasure opt
  obtain ⟨hμ₁, hμ₂, hmass⟩ := fractional_channel_measures hρ hlam (zero_lt_one.trans_le hA) hB₁ opt
  let Ωsq := gammaFrequencyCutoffSq M (p / a) B k
  let Ω := Real.sqrt Ωsq
  let χ (θ : ℝ) := gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k
  let ν (θ : ℝ) (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ θ u)))
  let F (θ x : ℝ) := evenGaussConvMeasure 1 (ν θ μ₁) x - evenGaussConvMeasure 1 (ν θ μ₂) x
  let η (θ : ℝ) := fractionalMatchedOutputWeight d p θ B k
  let Wm (θ : ℝ) (y : ℕ) := Real.sqrt (η θ y * centralBinomWeight y) *
    ((∫ u, poissonPmf u y ∂μ₁) - ∫ u, poissonPmf u y ∂μ₂)
  let Dm (θ : ℝ) (pos : Bool) (x : ℝ) := fractionalSpatialFactor pos (χ θ) μ₁ μ₂ x - F θ x
  have θdata (θ : ℝ) (hθab : θ ∈ Icc a b) :
      Summable (fun y => Wm θ y ^ 2) ∧ (∑' y, Wm θ y ^ 2) ≤ K * B ^ 5 ∧
      (∫ x, F θ x ^ 2) ≤ K * B ^ 5 ∧
      (∀ pos : Bool, AEStronglyMeasurable (Dm θ pos) (volume.restrict S) ∧
        IntegrableOn (fun x => Dm θ pos x ^ 2) S ∧
        Real.sqrt (∫ x in S, Dm θ pos x ^ 2) ≤ (1 / 20 : ℝ) * Real.sqrt (∫ x, F θ x ^ 2) +
          ((1 / 100 : ℝ) + M * B * Real.sqrt (volume.real S))) := by
    have hθ := ha.trans_le hθab.1
    have hθp := hθab.2.trans_lt hbp
    obtain ⟨_, hk, _, hγ₀, hγ₁, hΩ400, hΩC, hsmall, hκB, hband, hbandfreq, htail⟩ :=
      hcount t (((le_max_left _ _).trans (le_max_right _ _)).trans ht) θ hθab.1 hθp.le
    have hγ : fractionalGammaScale θ B k ≤ 1 := by
      rw [htB] at hγ₁
      exact hγ₁.trans (by norm_num)
    rw [htB] at hΩ400 hΩC hsmall hκB hband hbandfreq htail
    have hΩsq : 0 ≤ Ωsq := (by norm_num : (0 : ℝ) ≤ 400).trans hΩ400
    have hΩ₂ : Ω ^ 2 = Ωsq := Real.sq_sqrt hΩsq
    have hΩ₀ : 0 < Ω := Real.sqrt_pos.mpr (by linarith only [hΩ400])
    have hΩlim : Ω ^ 2 ≤ CΩ * t := by
      have hh := mul_le_mul_of_nonneg_left hα₁ (show 0 ≤ 8 * (p / a) by positivity)
      have hh' := mul_le_mul_of_nonneg_right hh (zero_le_one.trans ht₁)
      rw [hΩ₂]
      dsimp only [CΩ]
      nlinarith only [hΩC, hh']
    obtain ⟨hκ₀, hδ₀, hδ₁, hδ₂, hN₁, hN₂, hnear, hfar₁, hfar₂, hcoeff, hq⟩ :=
      hspatial (((le_max_right _ _).trans (le_max_right _ _)).trans ht) hθab.1 hΩlim
    rw [htB] at hfar₁ hfar₂ hcoeff
    obtain ⟨hνMass, hbdry⟩ := fractional_count_boundary_and_mass μ₁ μ₂ hB₁ hd₀ hd₀₁
      (show d ≤ d₀ / 2 by rfl) ha hθab.1 hθp.le k hsmall
      (fun x hx hxd => (hheight θ hθab.1 x hx hxd).trans (by norm_num)) hμ₁ hμ₂ hmass
    obtain ⟨htailF, htailH⟩ := htail _ (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hνMass
    have hΩ400' : 400 ≤ Ω ^ 2 := by rw [hΩ₂]; exact hΩ400
    have hsp (pos : Bool) := fractional_spatial_factor_l2 pos μ₁ μ₂ hB hθ hθp.le hd₀ hκ₀
      hδ₀ hδ₁ hδ₂ hΩ₀ hΩ400' (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      (by norm_num : (1 / 1000 : ℝ) < 1) hq hμ₁ hμ₂ hmass hN₁ hN₂ hnear hfar₁ hfar₂ hcoeff
      (by rw [hΩ₂]; exact htailH)
    have hdampθ : Real.exp (p / θ) * (2 * (k : ℝ) / (p * B)) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hp.le ha hθab.1))
        (by positivity)).trans hdamp
    obtain ⟨hW, hWb, hFb⟩ := henergy hA hBE_B hθ hθp opt hk hΩsq hγ hκB hsmall
      (fun x hx hxd => (hheight θ hθab.1 x hx hxd).trans (by norm_num)) hdampθ hband
      (fun s hs => ⟨(hbandfreq s hs).2.2.1, (hbandfreq s hs).2.2.2, htailF s hs⟩) hbdry hsp
    exact ⟨hW, hWb, hFb, hsp⟩
  constructor
  · intro θ hθab χθ νθ Fθ s
    have hθ := ha.trans_le hθab.1
    have hθp := hθab.2.trans_lt hbp
    obtain ⟨_, _, hFb, hsp⟩ := θdata θ hθab
    have hν {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ u ∂μ, u ∈ Icc 0 B) :
        IsFiniteMeasure (ν θ μ) :=
      withDensity_isFiniteMeasure_of_le (Real.exp_nonneg ((k : ℝ) * (p / θ)))
        (h.mono fun _ hu => fractionalGammaInput_sqrt_le_exp_scale hθ hθp.le hB hu.1 k)
    have : IsFiniteMeasure (ν θ μ₁) := hν hμ₁
    have : IsFiniteMeasure (ν θ μ₂) := hν hμ₂
    have hFint : Integrable (fun x => F θ x ^ 2) := by
      simpa only [F, evenHermiteConvMeasure_zero] using
        (evenHermiteConvDiff_l2_eq_plancherel 0 (ν θ μ₁) (ν θ μ₂)).1
    have hGint : Integrable (fun x => G x ^ 2) := by
      simpa only [G, evenHermiteConvMeasure_zero] using (evenHermiteConvDiff_l2_eq_plancherel 0 μ₁ μ₂).1
    obtain ⟨hFm, hF₁, hF₂, hF₃⟩ := fractional_gaussian_norm_closing (d := d₀) hB₁
      (show 0 ≤ M by norm_num [M]) hK.le hFint hFb
      (((continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)).aestronglyMeasurable)
      (hsp false).1 (hsp false).2.1 (hsp false).2.2
    have hEq (x : ℝ) : F θ x + Dm θ false x = Real.sqrt (χ θ (x ^ 2 / 4)) * G x := by
      simp only [Dm, fractionalSpatialFactor, Bool.false_eq_true, ↓reduceIte, G]
      ring
    simp_rw [hEq] at hFm hF₂ hF₃
    obtain ⟨hh, hwidth, hkh, hJ⟩ := fractional_local_peak_window hB ha hθab.1
      (hθab.2.trans hb.le) hd₀.le hd₀a.le hnear₀ hnear₁ hnear_K
    have hS : MeasurableSet S := (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
    have hlocal := fractional_local_gaussian_of_weighted hp hθ hB hh k hkh hS G
      hwidth.le hJ hGint.integrableOn hFm hF₃
    have hCGC : C_G ≤ C := le_max_left _ _
    refine ⟨hFint, hFm, hF₁.trans (mul_le_mul_of_nonneg_right hCGC (by positivity)),
      hF₂.trans (mul_le_mul_of_nonneg_right hCGC (by positivity)), ?_⟩
    refine hlocal.trans ?_
    rw [show C_G ^ 2 * B ^ 5 * Real.exp 1 = (C_G ^ 2 * Real.exp 1) * B ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)) (Real.exp_nonneg _)
  · obtain ⟨hW, hWb, _, _⟩ := θdata a ⟨le_rfl, hab⟩
    obtain ⟨_, _, _, _, hγ₁, _, _, _, _, hband, _, _⟩ :=
      hcount t (((le_max_left _ _).trans (le_max_right _ _)).trans ht) a le_rfl (hab.trans hbp.le)
    rw [htB] at hγ₁ hband
    let I := (Finset.range (Nat.floor (b * B) + 1)).filter (fun y : ℕ => a * B ≤ (y : ℝ))
    have hI (y : ℕ) (hy : y ∈ I) : a * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ b * B := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hy
      exact ⟨h₂, (Nat.le_floor_iff (mul_nonneg (ha.le.trans hab) hB.le)).mp
        (Nat.le_of_lt_succ (Finset.mem_range.mp h₁))⟩
    have hbdec (y : ℕ) (hy : y ∈ I) := hout hB hlamB hlam_B (hI y hy).1 (hI y hy).2
    have hcounts (y : ℕ) (hy : y ∈ I) := hband y
      ((mul_le_mul_of_nonneg_right hda hB.le).trans (hI y hy).1)
      ((hI y hy).2.trans (mul_le_mul_of_nonneg_right (by linarith only [hb]) hB.le))
    dsimp only [Wm, μ₂] at hW hWb
    simp_rw [← rescaledQ_eq_integral hlam opt] at hW hWb
    have hcBound := fractional_poisson_count_closing hρ opt hB₁ ha hab hb hbp hda hα hε hK.le
      (le_rfl : ε ≤ fractionalGammaHeight p a b) h25 horder horder₂
      (hγ₁.trans (by norm_num)) (fun y hy => ⟨(hcounts y hy).1,
        (hcounts y hy).2.2.2.trans (by
          linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])⟩)
      hbdec hdecay hW hWb
    exact hcBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)) (Real.exp_nonneg _))

run_cmd do
  let result := ``theorem2_exp_flatness_fractional
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
