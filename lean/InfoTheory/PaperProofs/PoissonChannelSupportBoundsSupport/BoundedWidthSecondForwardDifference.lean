import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthExpansion

/-!
# Second forward difference of the binary log mixture

An exact log-cosh decomposition reduces the difference to a second-order
Taylor expression with a uniform cubic remainder.
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma binary_log_eq_log_cosh {p x : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let w := (x + Real.log (p / (1 - p))) / 2
    Real.log (1 - p + p * Real.exp x) =
      Real.log (2 * (1 - p)) + w + Real.log (Real.cosh w) := by
  intro w
  have hq : 0 < 1 - p := by linarith
  have he : Real.exp (2 * w) = Real.exp x * (p / (1 - p)) := by
    rw [show 2 * w = x + Real.log (p / (1 - p)) by unfold w; ring,
      Real.exp_add, Real.exp_log (div_pos hp hq)]
  have h₁ : Real.exp w * Real.exp w = Real.exp (2 * w) := by
    rw [← Real.exp_add, show w + w = 2 * w by ring]
  have h₂ : Real.exp w * Real.exp (-w) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : (2 * (1 - p)) * Real.exp w * Real.cosh w = 1 - p + p * Real.exp x := by
    rw [Real.cosh_eq]
    have hw : (2 * (1 - p)) * Real.exp w * ((Real.exp w + Real.exp (-w)) / 2) =
        (1 - p) * (Real.exp w * Real.exp w + Real.exp w * Real.exp (-w)) := by ring
    rw [hw, h₁, h₂, he]
    field_simp [hq.ne']
    ring
  rw [← hprod, Real.log_mul (by positivity) (Real.cosh_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

private lemma iteratedDeriv_two_log_cosh (x : ℝ) :
    iteratedDeriv 2 (fun y => Real.log (Real.cosh y)) x = (Real.cosh x)⁻¹ ^ 2 := by
  have h₁ : deriv (fun y => Real.log (Real.cosh y)) = Real.tanh := by
    funext y
    exact (((Real.hasDerivAt_cosh y).log (Real.cosh_pos _).ne').congr_deriv
      (Real.tanh_eq_sinh_div_cosh y).symm).deriv
  have h₂ : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv ?_
    rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ (n := 1), iteratedDeriv_one, h₁]
  exact h₂.deriv

/-- The second forward difference of the binary log mixture has the Gaussian
sech-squared coefficient with a uniform cubic remainder. -/
theorem binary_log_mixture_second_forward_difference {p x α : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let F := fun z : ℝ => Real.log (1 - p + p * Real.exp z)
    let w := (x + Real.log (p / (1 - p))) / 2
    |F (x + α + α) - 2 * F (x + α) + F x - (α / 2) ^ 2 * (Real.cosh w)⁻¹ ^ 2| ≤
      32768 * |α / 2| ^ 3 := by
  intro F w
  let L := fun y : ℝ => Real.log (Real.cosh y)
  let h := α / 2
  have hrep (z : ℝ) : F z = Real.log (2 * (1 - p)) +
      (z + Real.log (p / (1 - p))) / 2 + L ((z + Real.log (p / (1 - p))) / 2) :=
    binary_log_eq_log_cosh hp hp'
  have hreduce : F (x + α + α) - 2 * F (x + α) + F x =
      L (w + 2 * h) - 2 * L (w + h) + L w := by
    rw [hrep (x + α + α), hrep (x + α), hrep x,
      show (x + α + α + Real.log (p / (1 - p))) / 2 = w + 2 * h by unfold w h; ring,
      show (x + α + Real.log (p / (1 - p))) / 2 = w + h by unfold w h; ring,
      show (x + Real.log (p / (1 - p))) / 2 = w from rfl]
    ring
  obtain ⟨hL, hbd⟩ := log_cosh_contDiff_bounds 1
  have hc : ContDiff ℝ 3 L := by
    simpa only [one_mul, L] using hL.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 6)
  have h₃ (z : ℝ) : |iteratedDeriv 3 L z| ≤ 16384 := by
    have hz := hbd 3 (by norm_num) (by norm_num) z
    norm_num at hz
    simpa only [L, one_mul] using hz
  let R := fun u : ℝ => L (w + u) - L w - u * deriv L w -
    u ^ 2 / 2 * iteratedDeriv 2 L w
  have hR (u : ℝ) : |R u| ≤ 16384 * |u| ^ 3 / 6 :=
    taylor_3_bound (by norm_num) hc h₃ w u
  have hRe : L (w + 2 * h) - 2 * L (w + h) + L w - h ^ 2 * (Real.cosh w)⁻¹ ^ 2 =
      R (2 * h) - 2 * R h := by
    unfold R
    rw [iteratedDeriv_two_log_cosh]
    ring
  change |F (x + α + α) - 2 * F (x + α) + F x - h ^ 2 * (Real.cosh w)⁻¹ ^ 2| ≤
    32768 * |h| ^ 3
  rw [hreduce, hRe]
  refine (abs_sub _ _).trans ?_
  have hR₁ := hR h
  have hR₂ := hR (2 * h)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hR₂ ⊢
  nlinarith [pow_nonneg (abs_nonneg h) 3]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binary_log_mixture_second_forward_difference
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
