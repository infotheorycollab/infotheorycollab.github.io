import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryTransition
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryTransitionLimits
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryEndpoints
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryCount
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryUniqueness
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTransitionCapacity
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTransitionCoefficients

/-! The binary-to-ternary part of the bounded-width manuscript theorem. -/

open Filter Set
open scoped Topology ContDiff

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

set_option maxHeartbeats 1400000 in
theorem theorem5_poisson_binary_to_ternary
    (hOpt : ∀ {a b : ℝ}, 0 < a → 0 < b →
      Nonempty (ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2))) :
    ∃ aStar ε Cw CA γ₀ slope₀ : ℝ, 0 < aStar ∧ gaussBinaryThresholdMean aStar = 1 / 2 ∧
      0 < ε ∧ 0 ≤ Cw ∧ 0 ≤ CA ∧ 0 < γ₀ ∧ 0 < slope₀ ∧
      ∃ (a_b curvature slope : ℝ → ℝ),
        Tendsto curvature atTop (𝓝 γ₀) ∧ Tendsto slope atTop (𝓝 slope₀) ∧
        ∀ᶠ b in atTop,
          let a := a_b b
          let cap (u : ℝ) := dtpcCapNats (b ^ 2) (2 * b * u + u ^ 2) (2 * b * u + u ^ 2)
          0 < a ∧
          (∀ u > 0, ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * u + u ^ 2), opt.k = 2 ↔ u ≤ a) ∧
          (∀ a', 0 < a' →
            (∀ u > 0, ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * u + u ^ 2), opt.k = 2 ↔ u ≤ a') →
            a' = a) ∧
          (∀ u, a < u → u < a + ε →
            ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * u + u ^ 2), opt.k = 3) ∧
          |a - aStar| ≤ Cw / b ^ 2 ∧
          |(2 * a * b + a ^ 2) - (2 * aStar * b + aStar ^ 2)| ≤ CA / b ∧
          0 < curvature b ∧
          ∃ (p : ℝ → ℝ) (z : ℝ → ℝ × ℝ × ℝ),
            let binary (u : ℝ) := binaryMI (b ^ 2) (2 * b * u + u ^ 2) (p u)
            0 < slope b ∧ ContDiffAt ℝ 1 cap a ∧
            (∀ᶠ u in 𝓝 a, p u ∈ Ioo 0 1 ∧ ∀ {lo V weight : ℝ},
              b ^ 2 ≤ lo → 0 < V → lo + V ≤ b ^ 2 + (2 * b * u + u ^ 2) →
              0 ≤ weight → weight ≤ 1 → binaryMI lo V weight ≤ binary u) ∧
            HasDerivWithinAt (deriv cap) (deriv (deriv binary) a) (Iio a) a ∧
            HasDerivWithinAt (deriv cap) (deriv (deriv binary) a + curvature b) (Ioi a) a ∧
            Tendsto (fun u => (cap u - binary u) / (u - a) ^ 2) (𝓝[>] a) (𝓝 (curvature b / 2)) ∧
            (z a).2.1 = 0 ∧ HasDerivAt (fun u => (z u).2.1) (slope b) a ∧
            Tendsto (fun u => (z u).2.1 / (u - a)) (𝓝[>] a) (𝓝 (slope b)) ∧
            (∀ᶠ u in 𝓝[>] a, -u < (z u).2.2 ∧ (z u).2.2 < u ∧
              ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * u + u ^ 2), opt.k = 3 ∧
                ∃ i, opt.pts i = (b + (u + (z u).2.2) / 2) ^ 2 - b ^ 2 ∧ opt.w.pmf i = (z u).2.1) := by
  classical
  obtain ⟨aStar, δ, B, Cw, CA, D, T, R, haStar, hmean, hδ, hB, hCw, hCA, _, _, _, hphase⟩ :=
    centered_poisson_binary_phase_threshold hOpt
  choose aChoice βChoice hChoice using @hphase
  let a_b (b : ℝ) := if hb : B ≤ b then aChoice (b := b) hb else aStar
  let β (b : ℝ) := if hb : B ≤ b then βChoice (b := b) hb else fun _ => ((1 / 2 : ℝ), 0)
  have hdata (b : ℝ) (hb : B ≤ b) := hChoice (b := b) hb
  have habEq (b : ℝ) (hb : B ≤ b) : aChoice (b := b) hb = a_b b := by simp [a_b, hb]
  have hβEq (b : ℝ) (hb : B ≤ b) : βChoice (b := b) hb = β b := by simp [β, hb]
  let p (b : ℝ) := (β b (a_b b)).1
  let t (b : ℝ) := (β b (a_b b)).2
  let g (b : ℝ) := deriv (centeredBinaryContrastProfile b (β b)) (a_b b)
  have hnear : ∀ᶠ b : ℝ in atTop, B ≤ b := eventually_ge_atTop B
  have hAroot : symBinaryGaussContrast aStar = 0 := by
    rw [symBinaryGaussContrast_eq_thresholdMean, hmean, sub_self, mul_zero]
  have hg₀ : 0 < deriv symBinaryGaussContrast aStar := by
    obtain ⟨A, _, _, huniq, hpos⟩ := symBinaryGaussContrast_unique_transverse
    rwa [huniq aStar haStar hAroot]
  have hlimits : Tendsto a_b atTop (𝓝 aStar) ∧ Tendsto p atTop (𝓝 (1 / 2)) ∧
      Tendsto t atTop (𝓝 0) ∧ Tendsto g atTop (𝓝 (deriv symBinaryGaussContrast aStar)) := by
    apply centered_poisson_binary_threshold_data_tendsto haStar
    · filter_upwards [hnear] with b hb
      have hh := hdata b hb
      rw [habEq b hb, hβEq b hb] at hh
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRate, _⟩ := hh
      exact hRate
    · filter_upwards [hnear] with b hb
      have hh := hdata b hb
      rw [habEq b hb, hβEq b hb] at hh
      obtain ⟨_, _, _, _, _, hP, _⟩ := hh
      exact hP
    · filter_upwards [hnear] with b hb
      have hh := hdata b hb
      rw [habEq b hb, hβEq b hb] at hh
      obtain ⟨_, _, _, _, _, _, hT, _⟩ := hh
      exact hT
    · filter_upwards [hnear] with b hb
      have hh := hdata b hb
      rw [habEq b hb, hβEq b hb] at hh
      obtain ⟨_, _, _, _, _, _, _, hG, _⟩ := hh
      exact hG
  have hvalid : ∀ᶠ b in atTop, 0 < b ∧ 0 < a_b b ∧ -a_b b < t b ∧ t b < a_b b ∧
      1 / 4 ≤ p b ∧ p b ≤ 3 / 4 := by
    filter_upwards [hnear] with b hb
    have hh := hdata b hb
    rw [habEq b hb, hβEq b hb] at hh
    obtain ⟨hA, hI, _, _, _, _, _, _, _, _, _, _, hβ, _⟩ := hh
    have hAt := (hβ _ (Ioo_subset_Icc_self hI)).2.2
    exact ⟨hB.trans_le hb, hA, hAt.2.1, hAt.2.2, hAt.1.1.le, hAt.1.2.le⟩
  have hbinary : ∀ᶠ b in atTop, ∀ u : ℝ, 0 < u →
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * u * b + u ^ 2), opt.k = 2 ↔ u ≤ a_b b := by
    filter_upwards [hnear] with b hb
    have hh := hdata b hb
    rw [habEq b hb, hβEq b hb] at hh
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hbin, _⟩ := hh
    intro u hu
    rw [show 2 * u * b = 2 * b * u by ring]
    exact hbin u hu
  obtain ⟨ε, hε, hthree⟩ := poisson_support_exact_three_on_fixed_right_interval
    haStar hAroot hlimits.1 hbinary
  let S (b : ℝ) := poissonTransitionSchur b (a_b b) (p b) (t b)
  let curvature (b : ℝ) := g b ^ 2 / S b
  let slope (b : ℝ) := g b / S b
  obtain ⟨hslope₀, _, hγ₀, hslope, _, hcurvature⟩ := poissonTransitionCoefficients_tendsto haStar hg₀
    hvalid hlimits.1 hlimits.2.1 hlimits.2.2.1 hlimits.2.2.2
  refine ⟨aStar, ε, Cw, CA, _, _, haStar, hmean, hε, hCw, hCA, hγ₀, hslope₀,
    a_b, curvature, slope, hcurvature, hslope, ?_⟩
  filter_upwards [hnear, hthree] with b hb hThree
  intro a cap
  have hb₀ := hB.trans_le hb
  have hh := hdata b hb
  rw [habEq b hb, hβEq b hb] at hh
  obtain ⟨hA, hI, hz, hd, hg, _, _, _, hl, hr, hn, hgap, hβ, hbin, huniq, hcap, hRate, hRateA⟩ := hh
  have hthree₀ (u : ℝ) (hu : a < u) (hu' : u < a + ε) :
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * u + u ^ 2), opt.k = 3 := by
    rw [show 2 * b * u = 2 * u * b by ring]
    exact hThree u hu hu'
  obtain ⟨hS, hcap₁, hleft, hright, hgain, z, hzDeriv, hzAt, hweight, hopt⟩ :=
    poisson_capacity_jump_at_binary_threshold hb₀ hA hI hβ hcap hz hd hg hl hr hn hgap
  have hmax : ∀ᶠ u in 𝓝 a,
      IsMaxOn (binaryMI (b ^ 2) (2 * b * u + u ^ 2)) (Icc 0 1) (β b u).1 := by
    filter_upwards [Icc_mem_nhds hI.1 hI.2, Ioi_mem_nhds hA] with u hu hPos
    obtain ⟨_, hstat, hP, _⟩ := hβ u hu
    have hstat' := congrArg Prod.fst hstat
    change centeredPoissonBinaryEndpointDifference b u (β b u).1 = 0 at hstat'
    exact (centered_poisson_binary_stationary_isMaxOn hPos hb₀
      ⟨by linarith only [hP.1], by linarith only [hP.2]⟩ hstat').1
  have hbest : ∀ᶠ u in 𝓝 a, (β b u).1 ∈ Ioo 0 1 ∧ ∀ {lo V weight : ℝ},
      b ^ 2 ≤ lo → 0 < V → lo + V ≤ b ^ 2 + (2 * b * u + u ^ 2) →
      0 ≤ weight → weight ≤ 1 →
      binaryMI lo V weight ≤ binaryMI (b ^ 2) (2 * b * u + u ^ 2) (β b u).1 := by
    filter_upwards [hmax, Ioi_mem_nhds hA, Icc_mem_nhds hI.1 hI.2] with u hm hu hU
    have hP := (hβ u hU).2.2.1
    refine ⟨⟨by linarith only [hP.1], by linarith only [hP.2]⟩, ?_⟩
    intro lo V weight hlo hV hhi hw hw₁
    have hA' : 0 < 2 * b * u + u ^ 2 :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) hb₀) (show 0 < u from hu)) (sq_nonneg u)
    exact (poisson_binaryMI_le_endpoints (sq_pos_of_pos hb₀) hA' hV hlo hhi hw hw₁).trans
      (isMaxOn_iff.mp hm weight ⟨hw, hw₁⟩)
  have hκ : 0 < curvature b := div_pos (sq_pos_of_pos hg) hS
  have hz₀ : (z a).2.1 = 0 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hzAt
  refine ⟨hA, hbin, huniq, hthree₀, hRate, hRateA, hκ,
    (fun u => (β b u).1), z, div_pos hg hS, hcap₁, hbest, hleft, hright, ?_, hz₀, hzDeriv, hweight,
    poissonTernaryBranch_weight_all_optimizers hb₀ z hopt⟩
  have hcoef : g b ^ 2 / (2 * S b) = curvature b / 2 := by
    dsimp only [curvature]
    rw [div_div, mul_comm (S b)]
  change Tendsto (fun u => (cap u - binaryMI (b ^ 2) (2 * b * u + u ^ 2) (β b u).1) /
      (u - a) ^ 2) (𝓝[>] a) (𝓝 (g b ^ 2 / (2 * S b))) at hgain
  simpa only [hcoef] using hgain

run_cmd do
  let result := ``theorem5_poisson_binary_to_ternary
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
