import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineAWGN
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLinePoissonTheorem

/-!
# Half-line edge limits and the common peak-layer count
-/

open scoped Classical Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

variable (poisson : ∀ {lam₀ A : ℝ}, 0 ≤ lam₀ → 0 < A → Nonempty (ShamaiOptimizer lam₀ A))

include poisson in
/-- The anchor property used by the Gaussian endpoint proof follows from the
existence and uniqueness assertion in Part 1. -/
theorem theorem4_awgn_edge_convergence_full {μ : Measure ℝ} (hμ : HalfLineGaussianKKT μ)
    (P : ℝ → ProbabilityMeasure ℝ)
    (hPsupp : ∀ T, 0 < T → (P T : Measure ℝ) (Icc (-(T / 2)) (T / 2))ᶜ = 0)
    (hPkkt : ∀ T, 0 < T → ∀ t ∈ Icc (-(T / 2)) (T / 2), awgnKKTGap (P T) t ≤ 0) :
    (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun T => ∫ x, f x ∂awgnPeakMeasure (T / 2) (P T)) atTop
        (𝓝 (∫ x, f x ∂μ))) ∧
    Tendsto (fun T => Real.exp (awgnCap (P T)) *
        (awgnInwardPrior (T / 2) (P T) : Measure ℝ).real ({0} : Set ℝ)) atTop
      (𝓝 (μ.real {0})) := by
  obtain ⟨ν, _, huniq, _, _, _, hanchor, _⟩ :=
    theorem4_halfline_gaussian_kkt (fun A hA => poisson (A := A) le_rfl hA)
  have hμanchor : (1 / 2 : ℝ) < halfLineGaussianGap μ (-1) := by
    rw [huniq μ hμ]
    exact hanchor
  exact theorem4_awgn_edge_convergence poisson hμ hμanchor P hPsupp hPkkt

include poisson in
/-- A single absolute constant bounds the counts in both channels, with the
printed Poisson radius restriction and all nonnegative Gaussian radii. -/
theorem theorem4_common_peak_layer_count :
    ∃ C S₀ T₀ : ℝ, 0 < C ∧ 0 < S₀ ∧ 0 < T₀ ∧
      (∀ {lam₀ A R : ℝ}, 0 ≤ lam₀ → 0 < A → 0 ≤ R →
        R ≤ Real.sqrt (A + lam₀) / 16 →
        S₀ ≤ 2 * (Real.sqrt (A + lam₀) - Real.sqrt lam₀) →
        ∀ opt : ShamaiOptimizer lam₀ A,
          let B := A + lam₀
          (((Finset.univ.image (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀))).filter
            (fun t => t ∈ Icc (0 : ℝ) R)).card : ℝ) ≤ C * (1 + R ^ 2)) ∧
      (∀ {T R : ℝ}, T₀ ≤ T → 0 ≤ R →
        ∀ P : ProbabilityMeasure ℝ,
          (P : Measure ℝ) (Icc (-(T / 2)) (T / 2))ᶜ = 0 →
          (∀ t ∈ Icc (-(T / 2)) (T / 2), awgnKKTGap P t ≤ 0) →
          let atoms := {x | x ∈ Icc 0 R ∧ 0 < (awgnInwardPrior (T / 2) P : Measure ℝ) {x}}
          atoms.Finite ∧ (atoms.ncard : ℝ) ≤ C * (1 + R ^ 2)) := by
  obtain ⟨Cp, S₀, hCp, hS₀, hp⟩ := theorem4_poisson_peak_layer_count
  obtain ⟨Cg, T₀, hCg, hT₀, hg⟩ := theorem4_awgn_peak_layer_count poisson
  refine ⟨max Cp Cg, S₀, T₀, hCp.trans_le (le_max_left _ _), hS₀, hT₀, ?_, ?_⟩
  · intro lam₀ A R hlam hA hR hRmax hS opt
    exact (hp hlam hA hR hRmax hS opt).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro T R hT hR P hPsupp hPkkt
    have hTpos : 0 < T / 2 := by linarith
    have hwidth : T₀ ≤ 2 * (T / 2) := by linarith
    obtain ⟨hfinite, hcard⟩ := hg hTpos hwidth hR P hPsupp hPkkt
    exact ⟨hfinite, hcard.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

run_cmd do
  for result in #[``theorem4_halfline_gaussian_kkt, ``theorem4_poisson_edge_convergence,
      ``theorem4_awgn_edge_convergence_full, ``theorem4_common_peak_layer_count] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
