import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.Lin

/-! # Convex-quadratic orthogonal covariance -/

open MeasureTheory Filter
open scoped Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

/-- **Convex-quadratic orthogonal covariance.** If a convex function `ψ` on a convex set carrying `ν`
is orthogonal to `1` and to `x`, then its integral against `x²` is nonnegative. -/
theorem ortho_cov {ν : Measure ℝ} {S : Set ℝ} {ψ : ℝ → ℝ}
    (hν : ∀ᵐ x ∂ν, x ∈ S) (hψ : ConvexOn ℝ S ψ) (i0 : Integrable ψ ν)
    (i1 : Integrable (fun x => x * ψ x) ν) (i2 : Integrable (fun x => x ^ 2 * ψ x) ν)
    (h0 : ∫ x, ψ x ∂ν = 0) (h1 : ∫ x, x * ψ x ∂ν = 0) : 0 ≤ ∫ x, x ^ 2 * ψ x ∂ν := by
  -- degenerate cases: `ψ` or `(x - r) ψ` has constant sign
  have deg0 : ∀ e : ℝ, e ≠ 0 → (∀ x ∈ S, 0 ≤ e * ψ x) → 0 ≤ ∫ x, x ^ 2 * ψ x ∂ν := by
    intro e he hs
    have hz : ∫ x, e * ψ x ∂ν = 0 := by rw [integral_const_mul, h0, mul_zero]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (hν.mono hs) (i0.const_mul e)).1 hz
    have : ∫ x, x ^ 2 * ψ x ∂ν = 0 := by
      refine integral_eq_zero_of_ae (hae.mono fun x hx => ?_)
      have : ψ x = 0 := (mul_eq_zero.1 hx).resolve_left he
      simp [this]
    exact this.ge
  have deg1 : ∀ e r : ℝ, e ≠ 0 → (∀ x ∈ S, 0 ≤ e * ((x - r) * ψ x)) → 0 ≤ ∫ x, x ^ 2 * ψ x ∂ν := by
    intro e r he hs
    have ir : Integrable (fun x => (x - r) * ψ x) ν := by
      refine (i1.sub (i0.const_mul r)).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]; ring
    have hz : ∫ x, e * ((x - r) * ψ x) ∂ν = 0 := by
      have hl := (lin2 (F := fun x => (x - r) * ψ x) (a := 1) (b := -r) i1 i0 fun x => by ring).2
      rw [integral_const_mul, hl, h0, h1]
      ring
    have hae := (integral_eq_zero_iff_of_nonneg_ae (hν.mono hs) (ir.const_mul e)).1 hz
    have : ∫ x, x ^ 2 * ψ x ∂ν = ∫ x, r ^ 2 * ψ x ∂ν := by
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      have h2 : (x - r) * ψ x = 0 := (mul_eq_zero.1 hx).resolve_left he
      show x ^ 2 * ψ x = r ^ 2 * ψ x
      linear_combination (x + r) * h2
    rw [this, integral_const_mul, h0, mul_zero]
  set N := {x | x ∈ S ∧ ψ x < 0} with hN
  have hNc : Convex ℝ N := hψ.convex_lt 0
  rcases N.eq_empty_or_nonempty with hE | hne
  · refine deg0 1 one_ne_zero fun x hx => ?_
    rw [one_mul]
    by_contra hcon
    have : x ∈ N := ⟨hx, not_le.1 hcon⟩
    rw [hE] at this; exact this
  -- a point of `S` outside `N` lies on one side of `N`
  have side : ∀ x ∈ S, 0 ≤ ψ x → (∀ y ∈ N, x ≤ y) ∨ (∀ y ∈ N, y ≤ x) := by
    intro x hx h
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨y, hy, hyx⟩, z, hz, hxz⟩ := hcon
    have : x ∈ N := hNc.ordConnected.out hy hz ⟨hyx.le, hxz.le⟩
    exact absurd this.2 (not_lt.2 h)
  by_cases hl : ∃ x ∈ S, 0 ≤ ψ x ∧ ∀ y ∈ N, x ≤ y <;>
  by_cases hr : ∃ x ∈ S, 0 ≤ ψ x ∧ ∀ y ∈ N, y ≤ x
  · obtain ⟨xl, -, -, hxl⟩ := hl
    obtain ⟨xr, -, -, hxr⟩ := hr
    have bb : BddBelow N := ⟨xl, hxl⟩
    have ba : BddAbove N := ⟨xr, hxr⟩
    set r1 := sInf N
    set r2 := sSup N
    have h12 : r1 ≤ r2 := csInf_le_csSup hne bb ba
    have hs : ∀ x ∈ S, 0 ≤ (x - r1) * (x - r2) * ψ x := by
      intro x hx
      rcases lt_or_ge (ψ x) 0 with h | h
      · have h3 : r1 ≤ x := csInf_le bb ⟨hx, h⟩
        have h4 : x ≤ r2 := le_csSup ba ⟨hx, h⟩
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) h.le
      · rcases side x hx h with h3 | h3
        · have h4 : x ≤ r1 := le_csInf hne h3
          exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) h
        · have h4 : r2 ≤ x := csSup_le hne h3
          exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) h
    have hi := integral_nonneg_of_ae (hν.mono hs)
    have hl := (lin3 (F := fun x => (x - r1) * (x - r2) * ψ x) (a := 1) (b := -(r1 + r2)) (c := r1 * r2)
      i2 i1 i0 fun x => by ring).2
    rw [hl, h0, h1] at hi
    linarith
  · -- all nonnegative points lie to the left
    obtain ⟨xl, -, -, hxl⟩ := hl
    have bb : BddBelow N := ⟨xl, hxl⟩
    refine deg1 (-1) (sInf N) (by norm_num) fun x hx => ?_
    rcases lt_or_ge (ψ x) 0 with h | h
    · have h3 : sInf N ≤ x := csInf_le bb ⟨hx, h⟩
      nlinarith
    · rcases side x hx h with h3 | h3
      · have h4 : x ≤ sInf N := le_csInf hne h3
        nlinarith
      · exact absurd ⟨x, hx, h, h3⟩ hr
  · obtain ⟨xr, -, -, hxr⟩ := hr
    have ba : BddAbove N := ⟨xr, hxr⟩
    refine deg1 1 (sSup N) one_ne_zero fun x hx => ?_
    rcases lt_or_ge (ψ x) 0 with h | h
    · have h3 : x ≤ sSup N := le_csSup ba ⟨hx, h⟩
      nlinarith
    · rcases side x hx h with h3 | h3
      · exact absurd ⟨x, hx, h, h3⟩ hl
      · have h4 : sSup N ≤ x := csSup_le hne h3
        nlinarith
  · refine deg0 (-1) (by norm_num) fun x hx => ?_
    rcases lt_or_ge (ψ x) 0 with h | h
    · linarith
    · rcases side x hx h with h3 | h3
      · exact absurd ⟨x, hx, h, h3⟩ hl
      · exact absurd ⟨x, hx, h, h3⟩ hr

end InfoTheory.PaperProofs.CausalRdGaussMarkov
