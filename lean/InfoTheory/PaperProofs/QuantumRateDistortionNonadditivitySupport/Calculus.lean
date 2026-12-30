import Mathlib

/-!
# Two monotonicity facts for the binary entropy (Theorem 2, Part 2)

* `phi_tangent`: `x ↦ h(x²)` lies below its tangent at `x` on `[2/5, 3/4]`
  (the paper's concavity of `φ(x) = h(x²)`), proved by the mean value theorem and the
  antitonicity of `ψ(x) = x ln((1 - x²)/x²)`.
* `Phi_antitone`: `s ↦ (h(sy) - h(s))/s` is antitone for fixed `y ≥ 1` (the paper's integral
  comparison `∫₁^{q/s} h'(sx) dx ≤ ∫₁^{q/s} h'(s₀x) dx`).

Entropies here are in nats (`Real.binEntropy`).
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Real Set

/-- `ψ(x) = x (ln(1 - x²) - 2 ln x)`, half the derivative of `x ↦ h(x²)`. -/
def psiD (x : ℝ) : ℝ := x * (Real.log (1 - x ^ 2) - 2 * Real.log x)

theorem psiD_hasDerivAt {x : ℝ} (hx0 : 0 < x) (hx1 : x ^ 2 < 1) :
    HasDerivAt psiD ((Real.log (1 - x ^ 2) - 2 * Real.log x) +
      x * (-(2 * x) / (1 - x ^ 2) - 2 * x⁻¹)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub 1
    simpa using this
  have h2 := h1.log (by linarith)
  have h3 := (hasDerivAt_log hx0.ne').const_mul 2
  have := (hasDerivAt_id x).mul (h2.sub h3)
  convert this using 1
  · funext y; simp [psiD]
  · simp only [id, Pi.sub_apply, one_mul]

theorem exp_two_gt : (21 / 4 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

theorem psiD_antitone : AntitoneOn psiD (Icc (2 / 5) (3 / 4)) := by
  have hd : ∀ x ∈ Icc (2 / 5 : ℝ) (3 / 4), HasDerivAt psiD ((Real.log (1 - x ^ 2) -
      2 * Real.log x) + x * (-(2 * x) / (1 - x ^ 2) - 2 * x⁻¹)) x := fun x hx =>
    psiD_hasDerivAt (by linarith [hx.1]) (by nlinarith [hx.1, hx.2])
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
    have hx0 : 0 < x := by linarith [hx.1]
    have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.2]
    have hL : Real.log (1 - x ^ 2) - 2 * Real.log x < 2 := by
      have e : Real.log (1 - x ^ 2) - 2 * Real.log x = Real.log ((1 - x ^ 2) / x ^ 2) := by
        rw [Real.log_div hx2.ne' (by positivity), Real.log_pow]; push_cast; ring
      rw [e, Real.log_lt_iff_lt_exp (div_pos hx2 (by positivity))]
      refine lt_of_le_of_lt ?_ exp_two_gt
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hx.1]
    have e2 : x * (-(2 * x) / (1 - x ^ 2) - 2 * x⁻¹) = -(2 * x ^ 2) / (1 - x ^ 2) - 2 := by
      field_simp
    rw [e2]
    have : 0 ≤ (2 * x ^ 2) / (1 - x ^ 2) := by positivity
    rw [neg_div]
    linarith

theorem binEntropy_sq_hasDerivAt {x : ℝ} (hx0 : 0 < x) (hx1 : x ^ 2 < 1) :
    HasDerivAt (fun x => binEntropy (x ^ 2)) (2 * psiD x) x := by
  have h := (hasDerivAt_binEntropy (p := x ^ 2) (by positivity) hx1.ne).comp x
    (hasDerivAt_pow 2 x)
  convert h using 1
  · rfl
  · unfold psiD; rw [Real.log_pow]; push_cast; ring

/-- **Tangent bound for `φ(x) = h(x²)`** on `[2/5, 3/4]` (nats). -/
theorem phi_tangent {x y : ℝ} (hx : 2 / 5 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3 / 4) :
    binEntropy (y ^ 2) - binEntropy (x ^ 2) ≤ 2 * psiD x * (y - x) := by
  rcases hxy.eq_or_lt with h | h
  · rw [h]; simp
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun x => binEntropy (x ^ 2))
    (fun x => 2 * psiD x) h
    ((binEntropy_continuous.comp (continuous_pow 2)).continuousOn)
    (fun z hz => binEntropy_sq_hasDerivAt (by linarith [hz.1]) (by nlinarith [hz.1, hz.2]))
  have hmono : psiD ξ ≤ psiD x :=
    psiD_antitone ⟨hx, by linarith⟩ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ hξ.1.le
  have hpos : 0 < y - x := by linarith
  rw [eq_div_iff hpos.ne'] at hξe
  nlinarith

/-- `Φ_y(s) = (h(sy) - h(s))/s`. -/
def PhiD (y s : ℝ) : ℝ := (binEntropy (s * y) - binEntropy s) / s

theorem PhiD_hasDerivAt {y s : ℝ} (hs : 0 < s) (hsy : s * y < 1) (hy : 1 ≤ y) :
    ∃ d, HasDerivAt (PhiD y) d s ∧ d ≤ 0 := by
  have hs1 : s < 1 := by nlinarith
  have hsy0 : 0 < s * y := by nlinarith
  have hA : HasDerivAt (fun s => binEntropy (s * y)) ((Real.log (1 - s * y) -
      Real.log (s * y)) * y) s := by
    have := (hasDerivAt_binEntropy hsy0.ne' hsy.ne).comp s ((hasDerivAt_id s).mul_const y)
    convert this using 1
    · funext z; simp
    · ring
  have hB := hasDerivAt_binEntropy hs.ne' hs1.ne
  have hq := (hA.sub hB).div (hasDerivAt_id s) hs.ne'
  have hfun : PhiD y = ((fun s => binEntropy (s * y)) - binEntropy) / id := by
    funext z; simp [PhiD]
  rw [hfun]
  refine ⟨_, hq, ?_⟩
  simp only [id, Pi.sub_apply]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  -- numerator equals `ln(1 - sy) - ln(1 - s)`
  have e : ((Real.log (1 - s * y) - Real.log (s * y)) * y - (Real.log (1 - s) - Real.log s)) * s -
      (binEntropy (s * y) - binEntropy s) * 1 = Real.log (1 - s * y) - Real.log (1 - s) := by
    simp only [binEntropy, Real.log_inv]; ring
  rw [e]
  have : Real.log (1 - s * y) ≤ Real.log (1 - s) :=
    Real.log_le_log (by linarith) (by nlinarith)
  linarith

/-- **Antitonicity of `Φ_y`.** -/
theorem PhiD_antitone {y s₀ s : ℝ} (hy : 1 ≤ y) (hs₀ : 0 < s₀) (hss : s₀ ≤ s) (hsy : s * y < 1) :
    PhiD y s ≤ PhiD y s₀ := by
  rcases hss.eq_or_lt with h | h
  · rw [h]
  have hcont : ContinuousOn (PhiD y) (Icc s₀ s) := by
    intro z hz
    have hz0 : z ≠ 0 := by linarith [hz.1]
    unfold PhiD
    exact (((binEntropy_continuous.comp (continuous_id.mul continuous_const)).sub
      binEntropy_continuous).continuousAt.div continuousAt_id hz0).continuousWithinAt
  have hder : ∀ z ∈ Ioo s₀ s, ∃ d, HasDerivAt (PhiD y) d z ∧ d ≤ 0 := fun z hz =>
    PhiD_hasDerivAt (by linarith [hz.1]) (by nlinarith [hz.2]) hy
  choose! d hd hdn using hder
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (PhiD y) d h hcont fun z hz => hd z hz
  have := hdn ξ hξ
  rw [hξe] at this
  have hpos : 0 < s - s₀ := by linarith
  have := (div_nonpos_iff.mp this)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
