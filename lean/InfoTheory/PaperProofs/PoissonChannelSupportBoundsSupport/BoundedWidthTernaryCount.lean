import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianPrior
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianBinaryContacts

/-!
# Exactly three Poisson atoms above the first transition

The finite-width support transfer controls the total count uniformly
near the Gaussian threshold. The sharp binary criterion then fixes the
count on the right of the Poisson crossing.
-/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The three-atom cap at the exact positive Gaussian binary threshold. -/
theorem poisson_support_uniform_le_three_at_gaussian_threshold {A : ℝ}
    (hA : 0 < A) (hAroot : symBinaryGaussContrast A = 0) :
    ∃ B > 0, ∃ ε > 0, ∀ b a : ℝ, B ≤ b → 0 < a → |a - A| < ε →
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2), opt.k ≤ 3 := by
  obtain ⟨hleft, hmid, hstrict, hdₗ, hdᵣ, _, hdd⟩ :=
    symBinaryGaussDiv_threshold_contacts hA hAroot
  have hcontacts (t : ℝ) (ht : t ∈ Icc (-A) A) :
      symBinaryGaussDiv A t ≤ symBinaryGaussDiv A A ∧
        (symBinaryGaussDiv A t = symBinaryGaussDiv A A ↔ t = -A ∨ t = 0 ∨ t = A) := by
    by_cases hl : t = -A
    · subst t
      simp [hleft]
    by_cases hm : t = 0
    · subst t
      simp [hmid]
    by_cases hr : t = A
    · subst t
      simp
    have hs := hstrict t ⟨lt_of_le_of_ne ht.1 (fun e => hl e.symm), lt_of_le_of_ne ht.2 hr⟩ hm
    exact ⟨hs.le, by simp [hs.ne, hl, hm, hr]⟩
  exact poisson_support_uniform_le_three_near_gaussian_threshold hA
    (fun t ht => (hcontacts t ht).1) (fun t ht => (hcontacts t ht).2) hdₗ.ne hdd.ne hdᵣ.ne'

/-- The fixed right interval of Theorem 5(2), once the Poisson binary
threshold and its convergence to the Gaussian threshold are available. -/
theorem poisson_support_exact_three_on_fixed_right_interval {A : ℝ}
    (hA : 0 < A) (hAroot : symBinaryGaussContrast A = 0)
    {a_b : ℝ → ℝ} (hlimit : Tendsto a_b atTop (𝓝 A))
    (hbinary : ∀ᶠ b in atTop, ∀ a : ℝ, 0 < a →
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2), opt.k = 2 ↔ a ≤ a_b b) :
    ∃ ε > 0, ∀ᶠ b in atTop, ∀ a : ℝ, a_b b < a → a < a_b b + ε →
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2), opt.k = 3 :=
  poisson_support_exact_three_above_binary_threshold hA hlimit
    (poisson_support_uniform_le_three_at_gaussian_threshold hA hAroot) hbinary

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_support_uniform_le_three_at_gaussian_threshold,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_support_exact_three_on_fixed_right_interval] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
