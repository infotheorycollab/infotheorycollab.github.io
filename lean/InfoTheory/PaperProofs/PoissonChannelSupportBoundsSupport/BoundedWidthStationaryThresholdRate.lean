import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryContrastShift
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianThreshold

/-!
# Second-order width estimate at a stationary binary crossing

The local Gaussian lower slope and the true stationary Poisson contrast comparison
give the width and physical amplitude rates at any crossing in the contact neighborhood.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- A uniform negative derivative slope and a small center slope locate a unique
critical point in the interior of the central interval. -/
theorem existsUnique_center_critical_of_neg_curvature {f : ℝ → ℝ} {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hcenter : |deriv f 0| < c * δ)
    (h₂ : ∀ x ∈ Icc (-δ) δ, HasDerivAt (deriv f) (deriv (deriv f) x) x ∧ deriv (deriv f) x ≤ -c) :
    ∃! t : ℝ, t ∈ Ioo (-δ) δ ∧ deriv f t = 0 := by
  let p := deriv f
  let H := fun x : ℝ => p x + c * x
  have hH (x : ℝ) (hx : x ∈ Icc (-δ) δ) :
      HasDerivAt H (deriv p x + c) x := by
    have h : HasDerivAt (fun s : ℝ => c * s) c x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul c
    exact (h₂ x hx).1.add h
  have hanti : AntitoneOn H (Icc (-δ) δ) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hH x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hH x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [(hH x (interior_subset hx)).deriv]
        linarith [(h₂ x (interior_subset hx)).2]
  have hleft : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hright : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hpos : 0 < p (-δ) := by
    have hh := hanti hleft hzero (by linarith)
    unfold H at hh
    have h₀ : -c * δ < p 0 := by linarith [neg_abs_le (p 0)]
    linarith
  have hneg : p δ < 0 := by
    have hh := hanti hzero hright hδ.le
    unfold H at hh
    have h₀ : p 0 < c * δ := (le_abs_self _).trans_lt hcenter
    linarith
  have hp : ContinuousOn p (Icc (-δ) δ) := fun x hx =>
    (h₂ x hx).1.continuousAt.continuousWithinAt
  obtain ⟨t, ht, ht₀⟩ := intermediate_value_Icc' (by linarith) hp
    (show (0 : ℝ) ∈ Icc (p δ) (p (-δ)) from ⟨hneg.le, hpos.le⟩)
  have ht' : t ∈ Ioo (-δ) δ := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro he
      rw [← he] at ht₀
      exact hpos.ne' ht₀
    · intro he
      rw [he] at ht₀
      exact hneg.ne ht₀
  have hstrict : StrictAntiOn p (Icc (-δ) δ) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hp fun x hx =>
      ((h₂ x (interior_subset hx)).2).trans_lt (neg_neg_of_pos hc)
  exact ⟨t, ⟨ht', ht₀⟩, fun s hs =>
    hstrict.injOn (Ioo_subset_Icc_self hs.1) ht (hs.2.trans ht₀.symm)⟩

/-- The exact stationary Poisson contrast gives the two-term threshold expansion once
the crossing is located on the uniformly concave central branch. -/
theorem stationary_poisson_threshold_width_rate {D c₂ : ℝ} (hD : 0 ≤ D) (hc₂ : 0 < c₂) :
    ∃ aStar δ Cw CA : ℝ, 0 < aStar ∧ 0 < δ ∧ 0 < aStar - δ ∧
      gaussBinaryThresholdMean aStar = 1 / 2 ∧ 0 ≤ Cw ∧ 0 ≤ CA ∧
      ∀ {a b p t ε : ℝ}, a ∈ Icc (aStar - δ) (aStar + δ) → 2 * (aStar + δ) + 2 ≤ b →
      p ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p - 1 / 2| ≤ D / b → 0 ≤ ε → t ∈ Icc (-ε) ε →
      let r := b + a / 2
      let P := 2 * b * a + a ^ 2
      let f := fun s => poissonKL ((r + s / 2) ^ 2) (twoPointQ (b ^ 2) P p)
      deriv f t = 0 →
      (∀ s ∈ Icc (-ε) ε, HasDerivAt f (deriv f s) s) →
      (∀ s ∈ Icc (-ε) ε, HasDerivAt (deriv f) (deriv (deriv f) s) s ∧ deriv (deriv f) s ≤ -c₂) →
      poissonBinaryRowContrast (b ^ 2) P ((r + t / 2) ^ 2) p = 0 →
      |a - aStar| ≤ Cw / b ^ 2 ∧
      |(2 * a * b + a ^ 2) - (2 * aStar * b + aStar ^ 2)| ≤ CA / b := by
  obtain ⟨aStar, δ, c, hs, hδ, hlow, hc, hroot, hcont, hderiv⟩ :=
    symBinaryGaussContrast_transverse_local
  have hroot' : gaussBinaryThresholdMean aStar = 1 / 2 := by
    rw [symBinaryGaussContrast_eq_thresholdMean, mul_eq_zero] at hroot
    exact sub_eq_zero.mp (hroot.resolve_left (pow_ne_zero 2 hs.ne'))
  have hinterval : aStar - δ ≤ aStar + δ := by linarith
  obtain ⟨K, hK, hpert⟩ := stationary_poisson_binary_contrast_perturbation hlow hinterval hD hc₂
  obtain ⟨C, hC, hrate⟩ := theorem5_part2_complete hs hδ.le hlow.le hc hK hcont hderiv hroot
  let Cw := C / c
  let CA := 2 * Cw + 2 * aStar * Cw + Cw ^ 2
  have hCw : 0 ≤ Cw := div_nonneg hC hc.le
  have hCA : 0 ≤ CA := by unfold CA; positivity
  refine ⟨aStar, δ, Cw, CA, hs, hδ, hlow, hroot', hCw, hCA,
    fun {a b p t ε} ha hb hp hnear hε ht => ?_⟩
  intro r P f hstat h₁ h₂ hzero
  have hO := hpert ha hb hp hnear hε ht hstat h₁ h₂
  let g : ℝ → ℝ := fun _ => poissonBinaryRowContrast (b ^ 2) P ((r + t / 2) ^ 2) p
  exact hrate (g_b := g) hb ha hzero hO

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.existsUnique_center_critical_of_neg_curvature,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.stationary_poisson_threshold_width_rate] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
