import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointOptimality

/-!
# Location derivative for the binary Poisson KKT divergence

The derivative in the centered square-root coordinate involves one Poisson expectation
of a forward difference of the binary log mixture.
-/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Derivative of the test divergence in its Poisson intensity. -/
theorem hasDerivAt_poissonKL_twoPointQ {lo A p u : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hp₀ : 0 < p) (hp₁ : p < 1) (hu : 0 < u) :
    HasDerivAt (fun v => poissonKL v (twoPointQ lo A p))
      (Real.log (u / lo) - ∑' y : ℕ, poissonPmf u y *
        (twoPointPsi lo A p (y + 1) - twoPointPsi lo A p y)) u := by
  obtain ⟨C, hC, hψ⟩ := twoPointPsi_linear_bound hlo hA hp₀ hp₁
  have hexp := hasDerivAt_poissonExpectation hu hC hψ
  have hratio : HasDerivAt (fun v : ℝ => v / lo) (1 / lo) u :=
    (hasDerivAt_id u).div_const lo
  have hlog : HasDerivAt (fun v : ℝ => Real.log (v / lo)) (1 / u) u := by
    refine (hratio.log (div_ne_zero hu.ne' hlo.ne')).congr_deriv ?_
    field_simp
  have haff := (((hasDerivAt_id u).mul hlog).sub (hasDerivAt_id u)).add_const lo
  have hterm : HasDerivAt (fun v : ℝ => v * Real.log (v / lo) - v + lo)
      (Real.log (u / lo)) u := by
    refine haff.congr_deriv ?_
    change 1 * Real.log (u / lo) + u * (1 / u) - 1 = _
    rw [one_mul, mul_one_div, div_self hu.ne', add_sub_cancel_right]
  have heq : (fun v => poissonKL v (twoPointQ lo A p)) =ᶠ[𝓝 u]
      fun v => v * Real.log (v / lo) - v + lo -
        ∑' y : ℕ, poissonPmf v y * twoPointPsi lo A p y := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact poissonKL_twoPointQ_eq hlo hA hp₀ hp₁ hv
  exact (hterm.sub hexp).congr_of_eventuallyEq heq

/-- The second intensity derivative uses the second forward difference of
the binary log mixture. -/
theorem hasDerivAt_deriv_poissonKL_twoPointQ {lo A p u : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hp₀ : 0 < p) (hp₁ : p < 1) (hu : 0 < u) :
    HasDerivAt (deriv (fun v => poissonKL v (twoPointQ lo A p)))
      (1 / u - ∑' y : ℕ, poissonPmf u y *
        ((twoPointPsi lo A p (y + 1 + 1) - twoPointPsi lo A p (y + 1)) -
          (twoPointPsi lo A p (y + 1) - twoPointPsi lo A p y))) u := by
  obtain ⟨C, hC, hψ⟩ := twoPointPsi_linear_bound hlo hA hp₀ hp₁
  let Δ := fun y : ℕ => twoPointPsi lo A p (y + 1) - twoPointPsi lo A p y
  have hΔ (y : ℕ) : |Δ y| ≤ 3 * C * (1 + (y : ℝ)) := by
    unfold Δ
    apply (abs_sub _ _).trans
    have h₁ := hψ (y + 1)
    have h₀ := hψ y
    push_cast at h₁
    nlinarith [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) y)]
  have hexp := hasDerivAt_poissonExpectation hu (show 0 ≤ 3 * C by positivity) hΔ
  have hlog : HasDerivAt (fun v : ℝ => Real.log (v / lo)) (1 / u) u := by
    have h := ((hasDerivAt_id u).div_const lo).log (div_ne_zero hu.ne' hlo.ne')
    refine h.congr_deriv ?_
    field_simp [hu.ne', hlo.ne']
    rfl
  have heq : deriv (fun v => poissonKL v (twoPointQ lo A p)) =ᶠ[𝓝 u]
      fun v => Real.log (v / lo) - ∑' y : ℕ, poissonPmf v y * Δ y := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact (hasDerivAt_poissonKL_twoPointQ hlo hA hp₀ hp₁ hv).deriv
  exact (hlog.sub hexp).congr_of_eventuallyEq heq

set_option maxHeartbeats 600000 in
/-- The derivative at the center of the binary Poisson divergence curve. -/
theorem hasDerivAt_centered_poisson_binary_gap_zero {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1) :
    let A := 2 * b * a + a ^ 2
    let r := b + a / 2
    HasDerivAt (fun t => poissonKL ((r + t / 2) ^ 2) (twoPointQ (b ^ 2) A p))
      (r * (Real.log (r ^ 2 / b ^ 2) - ∑' y : ℕ, poissonPmf (r ^ 2) y *
        (twoPointPsi (b ^ 2) A p (y + 1) - twoPointPsi (b ^ 2) A p y))) 0 := by
  intro A r
  have hA : 0 < A := by unfold A; positivity
  have hr : 0 < r := by unfold r; positivity
  have hd := hasDerivAt_poissonKL_twoPointQ (sq_pos_of_pos hb) hA hp₀ hp₁ (sq_pos_of_pos hr)
  have hinner : HasDerivAt (fun t : ℝ => (r + t / 2) ^ 2) r 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const 2).const_add r).pow 2
    refine h.congr_deriv ?_
    change 2 * (r + (0 : ℝ) / 2) ^ ((2 : ℕ) - 1) * (1 / 2) = r
    simp only [show (2 : ℕ) - 1 = 1 by decide, zero_div, add_zero, pow_one]
    ring
  have hcenter : (r + (0 : ℝ) / 2) ^ 2 = r ^ 2 := by ring
  have hd' : HasDerivAt (fun v => poissonKL v (twoPointQ (b ^ 2) A p))
      (Real.log (r ^ 2 / b ^ 2) - ∑' y : ℕ, poissonPmf (r ^ 2) y *
        (twoPointPsi (b ^ 2) A p (y + 1) - twoPointPsi (b ^ 2) A p y))
      ((r + (0 : ℝ) / 2) ^ 2) := by simpa only [hcenter] using hd
  exact (hd'.comp 0 hinner).congr_deriv (mul_comm _ _)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.hasDerivAt_poissonKL_twoPointQ,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.hasDerivAt_deriv_poissonKL_twoPointQ,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.hasDerivAt_centered_poisson_binary_gap_zero] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
