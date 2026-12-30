import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinarySupport
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthCenteredBinaryCriterion

/-! # Exact centered binary criterion for the optimizer support -/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- At the stationary binary weight, the centered testing curve decides the
literal support cardinality of a peak-only Poisson optimizer. -/
theorem centered_shamaiOptimizer_binary_iff_curve {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hstat : centeredPoissonBinaryEndpointDifference b a p = 0)
    (opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2)) :
    let P := 2 * b * a + a ^ 2
    let Q := twoPointQ (b ^ 2) P p
    let f := fun s => poissonKL ((b + a / 2 + s / 2) ^ 2) Q
    opt.k = 2 ↔ ∀ t ∈ Icc (-a) a, f t ≤ f (-a) := by
  intro P Q f
  have hP : 0 < P := by unfold P; positivity
  have hsum : b ^ 2 + P = (b + a) ^ 2 := by unfold P; ring
  have hl : f (-a) = poissonKL (b ^ 2) Q := by unfold f; rw [show b + a / 2 + -a / 2 = b by ring]
  have ht : poissonKL (b ^ 2 + P) Q = poissonKL (b ^ 2) Q := by
    unfold centeredPoissonBinaryEndpointDifference at hstat
    rw [hsum]
    exact sub_eq_zero.mp hstat
  rw [shamaiOptimizer_binary_iff_capacity_eq (sq_pos_of_pos hb) hP hp₀ hp₁ ht opt,
    peak_only_binary_optimal_iff_kkt (sq_pos_of_pos hb) hP hp₀ hp₁ ht]
  have hcurve (t : ℝ) : f t = poissonKL (centeredToIntensity b a t + b ^ 2) Q := by
    unfold f centeredToIntensity
    rw [sub_add_cancel, show b + (a + t) / 2 = b + a / 2 + t / 2 by ring]
  constructor
  · intro h t hmem
    have hx := centeredToIntensity_mem hb.le ha hmem.1 hmem.2
    rw [hcurve, hl]
    exact h _ ⟨hx.1, by unfold P; linarith only [hx.2]⟩
  · intro h x hx
    let t := intensityToCentered b a x
    have hmem : t ∈ Icc (-a) a := intensityToCentered_mem hb.le ha hx.1
      (by unfold P at hx; linarith only [hx.2])
    have h' := h t hmem
    rw [hcurve, hl, centeredToIntensity_intensityToCentered hb.le hx.1] at h'
    exact h'

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_shamaiOptimizer_binary_iff_curve
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
