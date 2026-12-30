import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryStationaryPath
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryStationaryWeightSlope
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryProfileEstimates
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthThresholdEnvelope

/-! # The simple crossing of the optimized Poisson binary contrast -/

open Filter Set
open scoped Topology ContDiff

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The optimized central binary contrast along a stationary weight and
testing-position path. -/
noncomputable def centeredBinaryContrastProfile (b : ℝ) (β : ℝ → ℝ × ℝ) (a : ℝ) : ℝ :=
  poissonBinaryRowContrast (b ^ 2) (2 * b * a + a ^ 2)
    ((b + a / 2 + (β a).2 / 2) ^ 2) (β a).1

set_option maxHeartbeats 1400000 in
/-- For sufficiently large dark current the actual optimized binary contrast
has a unique, strictly transverse zero near the Gaussian crossing. -/
theorem centered_poisson_binary_critical_contrast_unique_crossing {aStar Δ : ℝ}
    (haStar : 0 < aStar) (hroot : symBinaryGaussContrast aStar = 0)
    (hDer : 0 < deriv symBinaryGaussContrast aStar) (hΔ : 0 < Δ) :
    ∃ δ B K D T R : ℝ, 0 < δ ∧ δ ≤ Δ ∧ 0 < aStar - δ ∧ 0 < B ∧ 0 ≤ K ∧ 0 ≤ D ∧ 0 ≤ T ∧ 0 ≤ R ∧
      ∀ {b : ℝ}, B ≤ b → ∃ (ab : ℝ) (β : ℝ → ℝ × ℝ),
        let I := Icc (aStar - δ) (aStar + δ)
        let g := centeredBinaryContrastProfile b β
        ab ∈ Ioo (aStar - δ) (aStar + δ) ∧ g ab = 0 ∧
        StrictMonoOn g I ∧ (∀ x ∈ I, ContDiffAt ℝ 2 β x) ∧
        DifferentiableAt ℝ g ab ∧ 0 < deriv g ab ∧
        |deriv g ab - symBinaryGaussContrastWidthSlope ab (β ab).2| ≤ R / b ∧
        (∀ x ∈ I, |g x - symBinaryGaussContrast x| ≤ K / b ^ 2) ∧
        (∀ x ∈ I,
          centeredBinaryStationarity b (x, β x) = (0, 0) ∧
          (β x).1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧
          (β x).2 ∈ Ioo (-x) x ∧
          |(β x).1 - 1 / 2| ≤ D / b ∧ |(β x).2| ≤ T / b) := by
  obtain ⟨δs, Bs, D, c, hδs, hδsa, hBs, hD, hc, hPath⟩ :=
    centered_poisson_binary_stationary_contDiffAt_path haStar hroot
  obtain ⟨δg, m, hδg, hδga, hm, hGaussSlope⟩ :=
    symBinaryGaussContrastWidthSlope_positive_near haStar hDer
  let a₀ := aStar - δs
  let A := aStar + δs
  have ha₀ : 0 < a₀ := by unfold a₀; linarith only [haStar, hδsa]
  have haA : a₀ ≤ A := by unfold a₀ A; linarith only [hδs]
  have hA : 0 ≤ A := ha₀.le.trans haA
  obtain ⟨M, hM, hweight⟩ := centered_poisson_binary_stationary_weight_slope_bound ha₀ haA hD
  obtain ⟨R, hR, hSlope⟩ := centered_poisson_binary_critical_profile_slope_comparison
    ha₀ haA hD hc hM
  obtain ⟨L, hL, hcenter⟩ := centered_poisson_binary_gap_derivative_rate ha₀ haA hD
  obtain ⟨K₁, hK₁, hPert⟩ := stationary_poisson_binary_contrast_perturbation ha₀ haA hD hc
  obtain ⟨K₂, hK₂, hSym⟩ := poisson_binary_contrast_O_inv_sq hA
  let K := K₁ + K₂
  have hK : 0 ≤ K := add_nonneg hK₁ hK₂
  let δ := min (min (δs / 2) δg) Δ
  have hδ : 0 < δ := lt_min (lt_min (div_pos hδs (by norm_num)) hδg) hΔ
  have hδΔ : δ ≤ Δ := min_le_right _ _
  have hδs' : δ ≤ δs / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδg' : δ ≤ δg := (min_le_left _ _).trans (min_le_right _ _)
  have hδa : 0 < aStar - δ := by linarith only [haStar, hδs', hδsa]
  obtain ⟨Bv, hBv, hCross⟩ := existsUnique_local_contrast_crossing haStar hδ hδa hK hroot
  let B := max (max Bs (2 * A + 2)) (max (max Bv (L / (c * δg))) (R / m + 1))
  have hB : 0 < B := hBs.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨δ, B, K, D, L / c, R, hδ, hδΔ, hδa, hB, hK, hD, div_nonneg hL hc.le, hR, fun {b} hb => ?_⟩
  have hb' := hB.trans_le hb
  have hbs : Bs ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hbA : 2 * A + 2 ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hbV : Bv ≤ b := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb
  have hbL : L / (c * δg) ≤ b :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb
  have hbR : R / m + 1 ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hRsmall : R / b < m := (div_lt_iff₀ hb').mpr (by
    have h := (div_lt_iff₀ hm).mp (show R / m < b by linarith only [hbR])
    linarith only [h])
  obtain ⟨β, hβ, hβdiff⟩ := hPath hbs
  let I := Icc (aStar - δ) (aStar + δ)
  let g := centeredBinaryContrastProfile b β
  let p := fun x => (β x).1
  let t := fun x => (β x).2
  have hI (x : ℝ) (hx : x ∈ I) : x ∈ Ioo (aStar - δs) (aStar + δs) :=
    ⟨by linarith only [hx.1, hδs', hδs], by linarith only [hx.2, hδs', hδs]⟩
  have hI' (x : ℝ) (hx : x ∈ I) : x ∈ Icc a₀ A := Ioo_subset_Icc_self (hI x hx)
  have htmem (x : ℝ) (hx : x ∈ I) : t x ∈ Ioo (-x) x := by
    have h := (hβ x (hI' x hx)).2.1
    exact ⟨by linarith only [h.1, hx.1, hδsa, hδs', haStar],
      by linarith only [h.2, hx.1, hδsa, hδs', haStar]⟩
  have hTRate (x : ℝ) (hx : x ∈ I) : c * |t x| ≤ L / b := by
    obtain ⟨hp, ht, hpnear, hZ, _, hf⟩ := hβ x (hI' x hx)
    have hStat : deriv (centeredBinaryTestingDiv b x (p x)) (t x) = 0 := congrArg Prod.snd hZ
    have hs := central_critical_location_bound hc hδs.le (Ioo_subset_Icc_self ht)
      hStat (fun z hz => (hf z hz).2)
    exact hs.trans (hcenter (hI' x hx) hbA (Ioo_subset_Icc_self hp) hpnear)
  have hTg (x : ℝ) (hx : x ∈ I) : t x ∈ Icc (-δg) δg := by
    have hsmall : L / b ≤ c * δg := (div_le_iff₀ hb').mpr (by
      have h := (div_le_iff₀ (mul_pos hc hδg)).mp hbL
      linarith only [h])
    have h := (hTRate x hx).trans hsmall
    exact abs_le.mp ((mul_le_mul_iff_right₀ hc).mp (by simpa only [mul_comm] using h))
  have hDeriv (x : ℝ) (hx : x ∈ I) : DifferentiableAt ℝ g x ∧ 0 < deriv g x ∧
      |deriv g x - symBinaryGaussContrastWidthSlope x (t x)| ≤ R / b := by
    obtain ⟨hp, ht, hpnear, hZ, _, hf⟩ := hβ x (hI' x hx)
    have hβx := hβdiff x (hI x hx)
    have hdp : HasDerivAt p (deriv p x) x :=
      (hβx.fst.differentiableAt (by norm_num)).hasDerivAt
    have hdt : HasDerivAt t (deriv t x) x :=
      (hβx.snd.differentiableAt (by norm_num)).hasDerivAt
    have he : ∀ᶠ z in 𝓝 x, centeredPoissonBinaryEndpointDifference b z (p z) = 0 := by
      have h := hI x hx
      have hnear : ∀ᶠ z in 𝓝 x, z ∈ Icc a₀ A := Icc_mem_nhds h.1 h.2
      filter_upwards [hnear] with z hz
      exact congrArg Prod.fst (hβ z hz).2.2.2.1
    have hpD := hweight (hI' x hx) hbA (Ioo_subset_Icc_self hp) hpnear hdp he
    have hStat : deriv (centeredBinaryTestingDiv b x (p x)) (t x) = 0 := congrArg Prod.snd hZ
    have htt := htmem x hx
    have h := hSlope (hI' x hx) hbA (Ioo_subset_Icc_self hp) hpnear hdp hpD hdt
      hδs.le (Ioo_subset_Icc_self ht) htt.1 htt.2 hStat (fun z hz => (hf z hz).2)
    have hG := hGaussSlope x ⟨by linarith only [hx.1, hδg'], by linarith only [hx.2, hδg']⟩
      (t x) (hTg x hx)
    refine ⟨h.1, ?_, h.2⟩
    have herror := (abs_le.mp h.2).1
    change -(R / b) ≤ deriv g x - symBinaryGaussContrastWidthSlope x (t x) at herror
    linarith only [herror, hG, hRsmall]
  have hRate (x : ℝ) (hx : x ∈ I) : |g x - symBinaryGaussContrast x| ≤ K / b ^ 2 := by
    obtain ⟨hp, ht, hpnear, hZ, _, hf⟩ := hβ x (hI' x hx)
    have hStat : deriv (centeredBinaryTestingDiv b x (p x)) (t x) = 0 := congrArg Prod.snd hZ
    have h₁ := hPert (hI' x hx) hbA (Ioo_subset_Icc_self hp) hpnear hδs.le
      (Ioo_subset_Icc_self ht) hStat (fun z hz => (hf z hz).1) (fun z hz => (hf z hz).2)
    have h₂ := hSym (a := x) (b := b) (ha₀.le.trans (hI' x hx).1) (hI' x hx).2 hbA
    have h := abs_sub_le (g x) (symBinaryPoissonContrast b x) (symBinaryGaussContrast x)
    exact (h.trans (add_le_add h₁ h₂)).trans_eq (by unfold K; ring)
  have hCont : ContinuousOn g I := fun x hx => (hDeriv x hx).1.continuousAt.continuousWithinAt
  have hMono : StrictMonoOn g I := strictMonoOn_of_deriv_pos (convex_Icc _ _) hCont
    (fun x hx => (hDeriv x (interior_subset hx)).2.1)
  obtain ⟨ab, ⟨hab, hz⟩, _⟩ := hCross hbV hCont hMono hRate
  have habI : ab ∈ I := Ioo_subset_Icc_self hab
  refine ⟨ab, β, hab, hz, hMono, fun x hx => hβdiff x (hI x hx),
    (hDeriv ab habI).1, (hDeriv ab habI).2.1, (hDeriv ab habI).2.2, hRate, ?_⟩
  intro x hx
  have hh := hβ x (hI' x hx)
  have h := (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hTRate x hx)
  exact ⟨hh.2.2.2.1, hh.1, htmem x hx, hh.2.2.1, h.trans_eq (by ring)⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_critical_contrast_unique_crossing
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
