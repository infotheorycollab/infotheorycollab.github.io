import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryLocationUniform
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWeightPerturbation

/-!
# Second-order change from a symmetric to a stationary Poisson contrast

Changing the weight costs order (b^{-2}) at the center. A uniformly concave
central branch with center derivative of order (b^{-1}) adds only a second-order
change in value at its critical point.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma centered_row_skew_eq_tanh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    let A := 2 * b * a + a ^ 2
    let r := b + a / 2
    poissonBinaryRowSkew (b ^ 2) A n = Real.tanh (centeredPoissonHalfLogOdds r a n) := by
  intro A r
  let lo := b ^ 2
  let w := centeredPoissonHalfLogOdds r a n
  have hlo : 0 < lo := sq_pos_of_pos hb
  have hA : 0 < A := by unfold A; positivity
  have hLLR : -A + twoPointAlpha lo A * (n : ℝ) = 2 * w := by
    simpa only [zero_sub] using centeredPoissonHalfLogOdds_eq_binaryAlpha ha.le hb n
  have hrep := twoPointQ_eq_mul_exp_psi hlo hA (p := 1 / 2) (by norm_num) (by norm_num) n
  have harg : 0 < 1 - (1 / 2 : ℝ) + (1 / 2) * Real.exp (2 * w) := by positivity
  have hψ : Real.exp (twoPointPsi lo A (1 / 2) n) =
      1 - (1 / 2 : ℝ) + (1 / 2) * Real.exp (2 * w) := by
    unfold twoPointPsi
    rw [hLLR, Real.exp_log harg]
  rw [hψ] at hrep
  unfold twoPointQ at hrep
  have hrow : poissonPmf (lo + A) n = poissonPmf lo n * Real.exp (2 * w) := by linarith
  have he : Real.exp w = Real.exp (2 * w) * Real.exp (-w) := by
    rw [← Real.exp_add, show 2 * w + -w = w by ring]
  change poissonBinaryRowSkew lo A n = Real.tanh w
  unfold poissonBinaryRowSkew
  rw [hrow, Real.tanh_eq, he]
  have hQ : 0 < poissonPmf lo n + poissonPmf lo n * Real.exp (2 * w) :=
    add_pos (poissonPmf_pos hlo n) (mul_pos (poissonPmf_pos hlo n) (Real.exp_pos _))
  have hE : 0 < Real.exp (2 * w) * Real.exp (-w) + Real.exp (-w) := by positivity
  field_simp [hQ.ne', hE.ne', (poissonPmf_pos hlo n).ne']
  ring

private lemma stationary_value_shift_le {f : ℝ → ℝ} {δ c t : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 < c) (ht : t ∈ Icc (-δ) δ) (hstat : deriv f t = 0)
    (h₁ : ∀ x ∈ Icc (-δ) δ, HasDerivAt f (deriv f x) x)
    (h₂ : ∀ x ∈ Icc (-δ) δ, HasDerivAt (deriv f) (deriv (deriv f) x) x ∧ deriv (deriv f) x ≤ -c) :
    c * |t| ≤ |deriv f 0| ∧ |f t - f 0| ≤ |deriv f 0| * |t| := by
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ⟩
  have hsec {x y : ℝ} (hx : x ∈ Icc (-δ) δ) (hy : y ∈ Icc (-δ) δ) (hxy : x < y) :
      deriv f y - deriv f x ≤ -c * (y - x) := by
    have hsub : Icc x y ⊆ Icc (-δ) δ := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, h⟩ := exists_deriv_eq_slope (deriv f) hxy
      (fun _ hw => (h₂ _ (hsub hw)).1.continuousAt.continuousWithinAt)
      (fun _ hw => (h₂ _ (hsub (Ioo_subset_Icc_self hw))).1.differentiableAt.differentiableWithinAt)
    apply (div_le_iff₀ (sub_pos.mpr hxy)).1
    rw [← h]
    exact (h₂ z (hsub (Ioo_subset_Icc_self hz))).2
  have hanti : AntitoneOn (deriv f) (Icc (-δ) δ) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (sub_pos.mpr hlt)
      linarith [hsec hx hy hlt]
  have hmvt {x y : ℝ} (hx : x ∈ Icc (-δ) δ) (hy : y ∈ Icc (-δ) δ) (hxy : x < y) :
      ∃ z ∈ Ioo x y, f y - f x = deriv f z * (y - x) := by
    have hsub : Icc x y ⊆ Icc (-δ) δ := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, hh⟩ := exists_deriv_eq_slope f hxy
      (fun _ hw => (h₁ _ (hsub hw)).continuousAt.continuousWithinAt)
      (fun _ hw => (h₁ _ (hsub (Ioo_subset_Icc_self hw))).differentiableAt.differentiableWithinAt)
    exact ⟨z, hz, (div_eq_iff (sub_ne_zero.mpr hxy.ne')).1 hh.symm⟩
  rcases lt_trichotomy t 0 with ht₀ | rfl | ht₀
  · have hsec' := hsec ht h0 ht₀
    rw [hstat, sub_zero] at hsec'
    obtain ⟨z, hz, heq⟩ := hmvt ht h0 ht₀
    have hz' : z ∈ Icc (-δ) δ := Icc_subset_Icc ht.1 h0.2 (Ioo_subset_Icc_self hz)
    have hz₀ : deriv f z ≤ 0 := hstat ▸ hanti ht hz' hz.1.le
    have hz₁' : deriv f 0 ≤ deriv f z := hanti hz' h0 hz.2.le
    refine ⟨?_, ?_⟩
    · rw [abs_of_neg ht₀]
      linarith [neg_abs_le (deriv f 0)]
    · rw [abs_sub_comm, heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht₀.le), zero_sub, abs_of_neg ht₀]
      exact mul_le_mul_of_nonneg_right (by rw [abs_of_nonpos hz₀]; linarith [neg_abs_le (deriv f 0)])
        (neg_nonneg.mpr ht₀.le)
  · simp
  · have hsec' := hsec h0 ht ht₀
    rw [hstat, zero_sub] at hsec'
    obtain ⟨z, hz, heq⟩ := hmvt h0 ht ht₀
    have hz' : z ∈ Icc (-δ) δ := Icc_subset_Icc h0.1 ht.2 (Ioo_subset_Icc_self hz)
    have hz₀ : 0 ≤ deriv f z := hstat ▸ hanti hz' ht hz.2.le
    have hz₁ : deriv f z ≤ deriv f 0 := hanti h0 hz' hz.1.le
    refine ⟨?_, ?_⟩
    · rw [abs_of_pos ht₀]
      linarith [le_abs_self (deriv f 0)]
    · rw [heq, abs_mul, sub_zero, abs_of_pos ht₀, abs_of_nonneg hz₀]
      exact mul_le_mul_of_nonneg_right (hz₁.trans (le_abs_self _)) ht₀.le

/-- The symmetric contrast differs from the contrast of a centered critical point by
order (b^{-2}) when the binary weight is close to one half and the central divergence
has uniformly negative curvature. -/
theorem stationary_poisson_binary_contrast_perturbation {a₀ A D c : ℝ}
    (ha₀ : 0 < a₀) (haA : a₀ ≤ A) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b p δ t : ℝ}, a ∈ Icc a₀ A → 2 * A + 2 ≤ b →
      p ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p - 1 / 2| ≤ D / b → 0 ≤ δ → t ∈ Icc (-δ) δ →
      let r := b + a / 2
      let P := 2 * b * a + a ^ 2
      let f := fun s => poissonKL ((r + s / 2) ^ 2) (twoPointQ (b ^ 2) P p)
      deriv f t = 0 →
      (∀ s ∈ Icc (-δ) δ, HasDerivAt f (deriv f s) s) →
      (∀ s ∈ Icc (-δ) δ, HasDerivAt (deriv f) (deriv (deriv f) s) s ∧ deriv (deriv f) s ≤ -c) →
      |poissonBinaryRowContrast (b ^ 2) P ((r + t / 2) ^ 2) p - symBinaryPoissonContrast b a| ≤ K / b ^ 2 := by
  obtain ⟨L, hL, hcenter⟩ := centered_poisson_binary_gap_derivative_rate ha₀ haA hD
  obtain ⟨M, hM, hskew⟩ := poisson_centered_endpoint_skew_expectation_le (ha₀.le.trans haA)
  let W := M / a₀
  have hW : 0 ≤ W := div_nonneg hM ha₀.le
  refine ⟨L ^ 2 / c + 2 * D * W + 8 * D ^ 2, by positivity,
    fun {a b p δ t} ha hb hp hD' hδ ht => ?_⟩
  intro r P f hstat h₁ h₂
  have ha' : 0 < a := ha₀.trans_le ha.1
  have hb' : 0 < b := by linarith [ha.2]
  have hbr : b ≤ r := by unfold r; linarith
  have hr : 0 < r := hb'.trans_le hbr
  have hP : 0 < P := by unfold P; positivity
  have hpm : |p - 1 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hderiv : |deriv f 0| ≤ L / b := hcenter ha hb hp hD'
  obtain ⟨htbound, hval⟩ := stationary_value_shift_le hδ hc ht hstat h₁ h₂
  have ht' : |t| ≤ (L / b) / c := (le_div_iff₀ hc).2 (by linarith [htbound.trans hderiv])
  have hstep : |f t - f 0| ≤ (L ^ 2 / c) / b ^ 2 := calc
    _ ≤ |deriv f 0| * |t| := hval
    _ ≤ (L / b) * ((L / b) / c) := mul_le_mul hderiv ht' (abs_nonneg _) (by positivity)
    _ = _ := by ring
  have hskew' : |∑' n, poissonPmf (r ^ 2) n * poissonBinaryRowSkew (b ^ 2) P n| ≤ W / b := by
    have hrA : 2 * A + 2 ≤ r := hb.trans hbr
    have hs := hskew ha'.le ha.2 hrA
    have heq (n : ℕ) : poissonBinaryRowSkew (b ^ 2) P n =
        Real.tanh (centeredPoissonHalfLogOdds r a n) := centered_row_skew_eq_tanh ha' hb' n
    have hfactor : (∑' n, poissonPmf (r ^ 2) n * (a * Real.tanh (centeredPoissonHalfLogOdds r a n))) =
        a * (∑' n, poissonPmf (r ^ 2) n * poissonBinaryRowSkew (b ^ 2) P n) := by
      rw [← tsum_mul_left]
      simp_rw [heq]
      congr 1
      funext n
      ring
    rw [hfactor, abs_mul, abs_of_pos ha'] at hs
    have h : |∑' n, poissonPmf (r ^ 2) n * poissonBinaryRowSkew (b ^ 2) P n| ≤ (M / r) / a :=
      (le_div_iff₀ ha').2 (by linarith)
    have h' := h.trans (div_le_div_of_nonneg_left (div_nonneg hM hr.le) ha₀ ha.1)
    rw [show (M / r) / a₀ = W / r by unfold W; ring] at h'
    exact h'.trans (div_le_div_of_nonneg_left hW hb' hbr)
  have hweight : |poissonBinaryRowContrast (b ^ 2) P (r ^ 2) p -
      poissonBinaryRowContrast (b ^ 2) P (r ^ 2) (1 / 2)| ≤ (2 * D * W + 8 * D ^ 2) / b ^ 2 := calc
    _ ≤ 2 * |p - 1 / 2| * |∑' n, poissonPmf (r ^ 2) n * poissonBinaryRowSkew (b ^ 2) P n| +
        8 * (p - 1 / 2) ^ 2 := poisson_binary_row_contrast_weight_perturbation (sq_pos_of_pos hb') hP
      (sq_pos_of_pos hr) hpm
    _ ≤ 2 * (D / b) * (W / b) + 8 * (D / b) ^ 2 := by rw [← sq_abs (p - 1 / 2)]; gcongr
    _ = _ := by ring
  have hsym : poissonBinaryRowContrast (b ^ 2) P (r ^ 2) (1 / 2) = symBinaryPoissonContrast b a := by
    have hrUpper : r + a / 2 = b + a := by unfold r; ring
    have hrLower : r + -a / 2 = b := by unfold r; ring
    have hsum : b ^ 2 + P = (b + a) ^ 2 := by unfold P; ring
    have hQ : symBinaryPoissonQ r a = twoPointQ (b ^ 2) P (1 / 2) := by
      funext y
      unfold symBinaryPoissonQ twoPointQ
      rw [hrUpper, show r - a / 2 = b by unfold r; ring, hsum]
      ring
    change _ = symBinaryPoissonDiv r a 0 -
      (1 / 2 : ℝ) * (symBinaryPoissonDiv r a a + symBinaryPoissonDiv r a (-a))
    unfold symBinaryPoissonDiv poissonBinaryRowContrast
    rw [hQ, hsum, hrUpper, hrLower, zero_div, add_zero]
    ring
  have hchange : poissonBinaryRowContrast (b ^ 2) P ((r + t / 2) ^ 2) p -
      symBinaryPoissonContrast b a =
      (f t - f 0) + (poissonBinaryRowContrast (b ^ 2) P (r ^ 2) p -
        poissonBinaryRowContrast (b ^ 2) P (r ^ 2) (1 / 2)) := by
    rw [← hsym]
    unfold poissonBinaryRowContrast f
    rw [zero_div, add_zero]
    ring
  rw [hchange, show (L ^ 2 / c + 2 * D * W + 8 * D ^ 2) / b ^ 2 =
    (L ^ 2 / c) / b ^ 2 + (2 * D * W + 8 * D ^ 2) / b ^ 2 by ring]
  exact (abs_add_le _ _).trans (add_le_add hstep hweight)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.stationary_poisson_binary_contrast_perturbation
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
