import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCurvatureComparison
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianCurvatureMargin
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWeightUniform
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthStationaryThresholdRate

/-!
# The central critical branch of the binary Poisson divergence

The Gaussian curvature margin and the uniform Poisson comparison locate a
unique strictly concave central critical point for all sufficiently large
dark currents near the Gaussian crossing.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Local existence and uniqueness of the central critical point of the optimized
binary Poisson divergence, with a uniform negative curvature margin. -/
theorem centered_poisson_binary_critical_branch_at_gauss_root {aStar : ℝ}
    (haStar : 0 < aStar) (hroot : symBinaryGaussContrast aStar = 0) :
    ∃ δ c B D : ℝ, 0 < δ ∧ δ ≤ aStar / 4 ∧ 0 < c ∧ 0 < B ∧ 0 ≤ D ∧
      ∀ {a b : ℝ}, a ∈ Icc (aStar - δ) (aStar + δ) → B ≤ b →
        ∃ p ∈ Icc (1 / 4 : ℝ) (3 / 4),
          centeredPoissonBinaryEndpointDifference b a p = 0 ∧ |p - 1 / 2| ≤ D / b ∧
          IsMaxOn (binaryMI (b ^ 2) (2 * b * a + a ^ 2)) (Icc (0 : ℝ) 1) p ∧
          let r := b + a / 2
          let P := 2 * b * a + a ^ 2
          let f := fun t => poissonKL ((r + t / 2) ^ 2) (twoPointQ (b ^ 2) P p)
          (∀ t ∈ Icc (-δ) δ, HasDerivAt f (deriv f t) t ∧
            HasDerivAt (deriv f) (deriv (deriv f) t) t ∧ deriv (deriv f) t ≤ -c) ∧
          ∃! t ∈ Ioo (-δ) δ, deriv f t = 0 := by
  obtain ⟨δ, γ, hδ, hδa, hγ, hGauss⟩ := symBinaryGaussDiv_uniform_curvature_at_threshold haStar hroot
  let A := aStar + δ
  let a₀ := aStar - δ
  have ha₀ : 0 < a₀ := by unfold a₀; linarith
  have haA : a₀ ≤ A := by unfold a₀ A; linarith
  have hA : 0 ≤ A := ha₀.le.trans haA
  obtain ⟨Bw, D, hBw, hD, hweight⟩ := centered_poisson_binary_stationary_weight_rate ha₀ haA
  obtain ⟨K, hK, hcurv⟩ := centered_poisson_binary_curvature_comparison hA hD
  obtain ⟨L, hL, hcenter⟩ := centered_poisson_binary_gap_derivative_rate ha₀ haA hD
  let c := γ / 2
  have hc : 0 < c := by unfold c; positivity
  let B := max (max Bw (2 * A + 2)) (max (K / c) (L / (c * δ) + 1))
  have hB : 0 < B := hBw.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨δ, c, B, D, hδ, hδa, hc, hB, hD, fun {a b} ha hb => ?_⟩
  have hBw' : Bw ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hbLarge : 2 * A + 2 ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hb₀ : 0 < b := hB.trans_le hb
  have ha' : 0 < a := ha₀.trans_le ha.1
  obtain ⟨p, hp, hpstat, hpnear, hopt⟩ := hweight hBw' ha
  refine ⟨p, hp, hpstat, hpnear, hopt, ?_⟩
  intro r P f
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : p < 1 := by linarith [hp.2]
  have hstep : K / b ≤ c := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
    exact (div_le_iff₀ hb₀).2 (by linarith [(div_le_iff₀ hc).1 h])
  have hD (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t ∧
        deriv (deriv f) t ≤ -c := by
    have hta : |t| ≤ a := (abs_le.mpr ht).trans (by linarith [ha.1])
    have hrt : 0 < r + t / 2 := by unfold r; linarith [(abs_le.mp hta).1]
    obtain ⟨h₁, h₂⟩ := centered_poisson_binary_root_derivatives ha' hb₀ hp₀ hp₁ hrt
    have hh := (abs_le.mp (hcurv ha' ha.2 hbLarge hp hpnear hta)).2
    have hg := hGauss a ha t ht
    refine ⟨h₁.deriv ▸ h₁, h₂.deriv ▸ h₂, ?_⟩
    unfold c at *
    linarith
  refine ⟨hD, existsUnique_center_critical_of_neg_curvature hδ hc ?_ (fun t ht => (hD t ht).2)⟩
  have harg : L / (c * δ) + 1 ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hpos : 0 < c * δ := mul_pos hc hδ
  have hLt : L / b < c * δ := (div_lt_iff₀ hb₀).2 (by
    have h' := (div_lt_iff₀ hpos).1 (show L / (c * δ) < b by linarith)
    linarith)
  exact (hcenter ha hbLarge hp hpnear).trans_lt hLt

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_critical_branch_at_gauss_root
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
