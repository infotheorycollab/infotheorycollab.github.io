import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryKKT
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWeightPerturbation
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthFull

/-!
# The exact binary KKT criterion in centered coordinates

Once the divergence can attain an interior maximum only at the designated
central critical point, the sign of its stationary contrast decides binary optimality.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The center comparison decides optimality when all testing divergences are
bounded by the larger of the central critical value and the endpoint value. -/
theorem centered_poisson_binary_optimal_iff_critical_contrast {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1) (ht : t ∈ Icc (-a) a) :
    let P := 2 * b * a + a ^ 2
    let r := b + a / 2
    let Q := twoPointQ (b ^ 2) P p
    let d := fun s => poissonKL ((r + s / 2) ^ 2) Q
    poissonKL ((b + a) ^ 2) Q = poissonKL (b ^ 2) Q →
    (∀ s ∈ Icc (-a) a, d s ≤ max (d t) (d a)) →
    (dtpcCapNats (b ^ 2) P P = binaryMI (b ^ 2) P p ↔
      poissonBinaryRowContrast (b ^ 2) P ((r + t / 2) ^ 2) p ≤ 0) := by
  intro P r Q d hstat hmax
  have hP : 0 < P := by unfold P; positivity
  have hsum : b ^ 2 + P = (b + a) ^ 2 := by unfold P; ring
  have hstat' : poissonKL (b ^ 2 + P) Q = poissonKL (b ^ 2) Q := by rw [hsum]; exact hstat
  have hcrit : poissonBinaryRowContrast (b ^ 2) P ((r + t / 2) ^ 2) p =
      d t - poissonKL (b ^ 2) Q := by
    unfold poissonBinaryRowContrast d Q
    rw [hsum, hstat]
    ring
  have hupper : d a = poissonKL (b ^ 2) Q := by
    unfold d
    rw [show r + a / 2 = b + a by unfold r; ring, hstat]
  have hcurv (s : ℝ) : d s = poissonKL (centeredToIntensity b a s + b ^ 2) Q := by
    unfold d centeredToIntensity r
    rw [sub_add_cancel, show b + a / 2 + s / 2 = b + (a + s) / 2 by ring]
  rw [hcrit, sub_nonpos, peak_only_binary_optimal_iff_kkt (sq_pos_of_pos hb) hP hp₀ hp₁ hstat']
  constructor
  · intro h
    have hc := centeredToIntensity_mem hb.le ha ht.1 ht.2
    have hh := h (centeredToIntensity b a t) ⟨hc.1, by unfold P; linarith [hc.2]⟩
    rw [hcurv]
    exact hh
  · intro h x hx
    let s := intensityToCentered b a x
    have hs : s ∈ Icc (-a) a := intensityToCentered_mem hb.le ha hx.1 (by
      have hP' := hx.2
      unfold P at hP'
      linarith)
    have hd : d s ≤ poissonKL (b ^ 2) Q := (hmax s hs).trans
      (max_le_iff.mpr ⟨h, hupper.le⟩)
    rw [hcurv, centeredToIntensity_intensityToCentered hb.le hx.1] at hd
    exact hd

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_optimal_iff_critical_contrast
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
