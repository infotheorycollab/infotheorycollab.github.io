import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryLocation

/-!
# Binary KKT derivatives in the centered root coordinate

The square-root chain rule expresses the location derivatives as bounded
forward differences of the scalar binary log mixture.
-/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

set_option maxHeartbeats 800000 in
/-- The intensity derivatives of the frozen binary output law in the centered root coordinate. -/
theorem centered_poisson_binary_root_derivatives {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : 0 < b + a / 2 + t / 2) :
    let r := b + a / 2
    let A := 2 * b * a + a ^ 2
    let u := (r + t / 2) ^ 2
    let ψ := twoPointPsi (b ^ 2) A p
    let Δ := fun n : ℕ => ψ (n + 1) - ψ n
    let d := fun s => poissonKL ((r + s / 2) ^ 2) (twoPointQ (b ^ 2) A p)
    let μ := Real.log (u / b ^ 2) - ∑' n : ℕ, poissonPmf u n * Δ n
    HasDerivAt d ((r + t / 2) * μ) t ∧
      HasDerivAt (deriv d)
        (1 + μ / 2 - u * (∑' n : ℕ, poissonPmf u n * (Δ (n + 1) - Δ n))) t := by
  intro r A u ψ Δ d μ
  let D := fun v => poissonKL v (twoPointQ (b ^ 2) A p)
  let U := fun s : ℝ => (r + s / 2) ^ 2
  have hA : 0 < A := by unfold A; positivity
  have hb₂ := sq_pos_of_pos hb
  have ht' : 0 < r + t / 2 := ht
  have hu : 0 < u := sq_pos_of_pos ht'
  have hU (s : ℝ) : HasDerivAt U (r + s / 2) s := by
    have h := (((hasDerivAt_id s).div_const 2).const_add r).pow 2
    refine h.congr_deriv ?_
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, id_eq, Nat.cast_ofNat]
    ring
  have h' : HasDerivAt D μ u := hasDerivAt_poissonKL_twoPointQ hb₂ hA hp₀ hp₁ hu
  have hfirst : HasDerivAt d ((r + t / 2) * μ) t := by
    exact (h'.comp t (hU t)).congr_deriv (mul_comm _ _)
  refine ⟨hfirst, ?_⟩
  have hsecond := hasDerivAt_deriv_poissonKL_twoPointQ hb₂ hA hp₀ hp₁ hu
  have hD : HasDerivAt (deriv D)
      (1 / u - ∑' n : ℕ, poissonPmf u n * (Δ (n + 1) - Δ n)) u := hsecond
  have hprod := (((hasDerivAt_id t).div_const 2).const_add r).mul (hD.comp t (hU t))
  have heq : deriv d =ᶠ[𝓝 t] fun s => (r + s / 2) * deriv D (U s) := by
    have hcont : Continuous (fun s : ℝ => r + s / 2) := by fun_prop
    have hmem : ∀ᶠ s in 𝓝 t, 0 < r + s / 2 :=
      hcont.continuousAt (Ioi_mem_nhds ht')
    filter_upwards [hmem] with s hs
    have hdiff : DifferentiableAt ℝ D (U s) :=
      (hasDerivAt_poissonKL_twoPointQ hb₂ hA hp₀ hp₁ (sq_pos_of_pos hs)).differentiableAt
    have hh := (hdiff.hasDerivAt.comp s (hU s)).deriv
    change deriv d s = deriv D (U s) * (r + s / 2) at hh
    rw [hh, mul_comm]
  have hderivEq : deriv D (U t) = μ := h'.deriv
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  change (1 / 2) * deriv D (U t) +
      (r + t / 2) * ((1 / u - ∑' n : ℕ, poissonPmf u n * (Δ (n + 1) - Δ n)) *
        (r + t / 2)) =
    1 + μ / 2 - u * (∑' n : ℕ, poissonPmf u n * (Δ (n + 1) - Δ n))
  rw [hderivEq]
  let I := ∑' n : ℕ, poissonPmf u n * (Δ (n + 1) - Δ n)
  change (1 / 2) * μ + (r + t / 2) * ((1 / u - I) * (r + t / 2)) =
    1 + μ / 2 - u * I
  rw [show (1 / 2) * μ + (r + t / 2) * ((1 / u - I) * (r + t / 2)) =
    μ / 2 + (r + t / 2) ^ 2 * (1 / u - I) by ring]
  change μ / 2 + u * (1 / u - I) = 1 + μ / 2 - u * I
  rw [mul_sub, mul_one_div, div_self hu.ne']
  ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_root_derivatives
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
