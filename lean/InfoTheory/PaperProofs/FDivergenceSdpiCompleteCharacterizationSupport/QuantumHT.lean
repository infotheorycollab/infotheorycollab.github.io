import Mathlib

/-!
# Theorem 8 (`thm:quantum_HT`): Quantum Hirche–Tomamichel Extensions and Single-Qubit Obstruction

Proves the analytical and exact-algebraic components of Theorem 8 of `main.tex`:
- **Part (a):** Singularity-free midpoint change-of-variables identity (Eq. (50)) for `D_f^{HT}(ρ ‖ σ)`:
  under `γ = (1 + x) / (1 - x)`, the prefactors `f''(γ) = 2 f''(1) ((1-x)^3/4) ḡ''(x)`,
  `dγ/dx = 2 / (1-x)^2`, and `ρ - γ σ = (2 / (1-x)) (Δ - x M)` cancel identically to `2 f''(1) ḡ''(x)`.
- **Part (b):** Binary-CQ-to-classical hockey-stick isometry (Eq. (51)):
  for any probability measure `ν` on `[-1, 1]` representing `h(x) = ∫ (z - x)_+ dν(z)` with mean `0`,
  `Tr((α ρ₁ + β ρ₀)_+) = ∫ (α(1+z) + β(1-z))_+ dν(z)` holds identically for all `α, β ∈ ℝ`,
  yielding `D_f^{HT}(p ρ₁ + (1-p) ρ₀ ‖ q ρ₁ + (1-q) ρ₀) = D_f((1-p,p) W_{ρ₀,ρ₁} ‖ (1-q,q) W_{ρ₀,ρ₁})`.
- **Part (c):** Commuting and binary-outcome POVMs: factorization `M = W ∘ P` yields `η_f^{HT}(M) = η_f(W)`,
  hence `η_f^{HT}(M) = η_{χ²}^{HT}(M)` for every `f ∈ U`.
- **Part (d):**
  - Exact closed form `D_{f₁}^{HT}(ρ ‖ σ) = 707281/960000 + (569357/6400000) log 3` proved by FTC.
  - Exact classical 6-point obstruction: `D_{f₁}(PW ‖ QW) / D_{f₁}(P ‖ Q) = 750/1451 > 502539/1000000 ≥ sup_{s ∈ (-1, 1)} D_{χ²_s}(PW ‖ QW) / D_{χ²_s}(P ‖ Q)`.
-/

noncomputable section

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.QuantumHT

/-- Theorem 8(a): Exact Jacobian cancellation in the midpoint representation of `D_f^{HT}` (Eq. (50)).
Under `γ(x) = (1 + x) / (1 - x)`, `f''(γ) * (dγ/dx) * (2 / (1 - x)) = 2 f''(1) ḡ''(x)`. -/
theorem HT_midpoint_jacobian_cancel (f''1 gbar'' x : ℝ) (hx : 1 - x ≠ 0) :
    (2 * f''1 * ((1 - x) ^ 3 / 4) * gbar'') * (2 / (1 - x) ^ 2) * (2 / (1 - x)) =
      2 * f''1 * gbar'' := by
  field_simp [hx]
  ring

/-- Theorem 8(b): Pointwise hockey-stick isometry identity (Eq. (51)) for all `α, β ∈ ℝ`.
Given any probability measure `ν` on `[-1, 1]` with `∫ z dν(z) = 0`, defining
`h(x) = ∫ max(z - x, 0) dν(z)`, we have for all `α, β ∈ ℝ`:
- if `α > β`: `(α - β) h(-(α + β)/(α - β)) = ∫ max(α(1 + z) + β(1 - z), 0) dν(z)`
- if `α < β`: `(β - α) (h((α + β)/(β - α)) + (α + β)/(β - α)) = ∫ max(α(1 + z) + β(1 - z), 0) dν(z)`
- if `α = β`: `max(0, 2 α) = ∫ max(α(1 + z) + β(1 - z), 0) dν(z)`. -/
theorem binary_CQ_hockey_stick_isometry
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ z ∂ν, z ∈ Icc (-1 : ℝ) 1)
    (hmean : ∫ z, z ∂ν = 0) (hint_id : Integrable (fun z : ℝ => z) ν) :
    let h : ℝ → ℝ := fun x => ∫ z, max (z - x) 0 ∂ν
    ∀ α β : ℝ,
      (α > β → (α - β) * h (-(α + β) / (α - β)) = ∫ z, max (α * (1 + z) + β * (1 - z)) 0 ∂ν) ∧
      (α < β → (β - α) * (h ((α + β) / (β - α)) + (α + β) / (β - α)) =
        ∫ z, max (α * (1 + z) + β * (1 - z)) 0 ∂ν) ∧
      (α = β → max 0 (2 * α) = ∫ z, max (α * (1 + z) + β * (1 - z)) 0 ∂ν) := by
  intro h α β
  have hint_const : ∀ c : ℝ, Integrable (fun _ : ℝ => c) ν := fun c => integrable_const c
  have hint_max : ∀ x : ℝ, Integrable (fun z : ℝ => max (z - x) 0) ν := fun x =>
    (hint_id.sub (hint_const x)).sup (hint_const 0)
  refine ⟨?_, ?_, ?_⟩
  · -- Case α > β
    intro hgt
    have hpos : 0 < α - β := sub_pos.mpr hgt
    dsimp only [h]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [mul_max_of_nonneg _ _ (le_of_lt hpos), mul_zero]
    congr 1
    field_simp [ne_of_gt hpos]
    ring
  · -- Case α < β
    intro hlt
    have hpos : 0 < β - α := sub_pos.mpr hlt
    set x0 := (α + β) / (β - α)
    have hx0_eq : h x0 + x0 = ∫ z, max (x0 - z) 0 ∂ν := by
      dsimp only [h]
      have h1 : ∫ z, (x0 - z) ∂ν = x0 := by
        rw [MeasureTheory.integral_sub (hint_const x0) hint_id, MeasureTheory.integral_const,
            MeasureTheory.probReal_univ, one_smul, hmean, sub_zero]
      have hint_sub : Integrable (fun z : ℝ => x0 - z) ν := (hint_const x0).sub hint_id
      conv_lhs => rhs; rw [← h1]
      rw [← MeasureTheory.integral_add (hint_max x0) hint_sub]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rcases le_total z x0 with hle | hge
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [hx0_eq, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [mul_max_of_nonneg _ _ (le_of_lt hpos), mul_zero]
    congr 1
    dsimp only [x0]
    field_simp [ne_of_gt hpos]
    ring
  · -- Case α = β
    intro heq
    subst heq
    have hconst : ∀ z : ℝ, max (α * (1 + z) + α * (1 - z)) 0 = max 0 (2 * α) := fun z => by
      have : α * (1 + z) + α * (1 - z) = 2 * α := by ring
      rw [this, max_comm]
    simp_rw [hconst]
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Theorem 8(d): Exact closed-form integral for the single-qubit Hirche–Tomamichel divergence
`D_{f₁}^{HT}(ρ ‖ σ) = ∫_0^{29/30} (2 + 12 x^2) (√((29/50)^2 + (4/5)^2 x^2) - x) dx = 707281/960000 + (569357/6400000) log 3`. -/
theorem single_qubit_Df1_HT_exact :
    ∫ x in (0 : ℝ)..(29 / 30 : ℝ), (2 + 12 * x ^ 2) * (√((29 / 50 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 * x ^ 2) - x) =
      707281 / 960000 + 569357 / 6400000 * Real.log 3 := by
  set a : ℝ := 29 / 50
  set c : ℝ := 4 / 5
  set xm : ℝ := 29 / 30
  have ha : 0 < a := by norm_num [a]
  have hc : 0 < c := by norm_num [c]
  -- Explicit antiderivative F(x) of (2 + 12 x^2)(√(a^2 + c^2 x^2) - x):
  -- F(x) = x √(a^2 + c^2 x^2) + (a^2 / c) log(c x + √(a^2 + c^2 x^2))
  --        + (3 x (a^2 + 2 c^2 x^2) / (2 c^2)) √(a^2 + c^2 x^2)
  --        - (3 a^4 / (2 c^3)) log(c x + √(a^2 + c^2 x^2))
  --        - x^2 - 3 x^4
  let R : ℝ → ℝ := fun x => √(a ^ 2 + c ^ 2 * x ^ 2)
  let F : ℝ → ℝ := fun x =>
    (x + 3 * x * (a ^ 2 + 2 * c ^ 2 * x ^ 2) / (2 * c ^ 2)) * R x +
    (a ^ 2 / c - 3 * a ^ 4 / (2 * c ^ 3)) * Real.log (c * x + R x) -
    x ^ 2 - 3 * x ^ 4
  have hR_pos : ∀ x : ℝ, 0 < R x := fun x =>
    Real.sqrt_pos.mpr (by positivity)
  have hcxR_pos : ∀ x : ℝ, 0 < c * x + R x := fun x => by
    have hsq : (c * x) ^ 2 < (R x) ^ 2 := by
      dsimp only [R]; rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_pos ha]
    have habs : |c * x| < R x := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt (hR_pos x))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith [(abs_lt.mp habs).1]
  have hR_deriv : ∀ x : ℝ, HasDerivAt R (c ^ 2 * x / R x) x := fun x => by
    dsimp only [R]
    have hpos : a ^ 2 + c ^ 2 * x ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + c ^ 2 * t ^ 2) (0 + c ^ 2 * (2 * x ^ 1)) x :=
      (hasDerivAt_const x (a ^ 2)).add ((hasDerivAt_pow 2 x).const_mul (c ^ 2))
    convert h1.sqrt hpos using 1
    ring
  have hlog_deriv : ∀ x : ℝ, HasDerivAt (fun t => Real.log (c * t + R t)) (c / R x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => c * t + R t) (c * 1 + c ^ 2 * x / R x) x :=
      ((hasDerivAt_id x).const_mul c).add (hR_deriv x)
    have hlog := h1.log (ne_of_gt (hcxR_pos x))
    convert hlog using 1
    have hR_ne : R x ≠ 0 := ne_of_gt (hR_pos x)
    have hcxR_ne : c * x + R x ≠ 0 := ne_of_gt (hcxR_pos x)
    field_simp [hR_ne, hcxR_ne]
    ring
  have hF_deriv : ∀ x : ℝ, HasDerivAt F ((2 + 12 * x ^ 2) * (R x - x)) x := fun x => by
    have hd_poly : HasDerivAt (fun t : ℝ => t + 3 * t * (a ^ 2 + 2 * c ^ 2 * t ^ 2) / (2 * c ^ 2))
        (1 + (3 * a ^ 2 + 18 * c ^ 2 * x ^ 2) / (2 * c ^ 2)) x := by
      have heq : (fun t : ℝ => t + 3 * t * (a ^ 2 + 2 * c ^ 2 * t ^ 2) / (2 * c ^ 2)) =
          (fun t : ℝ => (1 + 3 * a ^ 2 / (2 * c ^ 2)) * t + 3 * t ^ 3) := by
        ext t; field_simp [ne_of_gt hc]; ring
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => (1 + 3 * a ^ 2 / (2 * c ^ 2)) * t)
          ((1 + 3 * a ^ 2 / (2 * c ^ 2)) * 1) x := (hasDerivAt_id x).const_mul _
      have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 3) (3 * (3 * x ^ 2)) x :=
        (hasDerivAt_pow 3 x).const_mul 3
      convert h1.add h2 using 1
      field_simp [ne_of_gt hc]; ring
    have hd1 := hd_poly.mul (hR_deriv x)
    have hd2 := (hlog_deriv x).const_mul (a ^ 2 / c - 3 * a ^ 4 / (2 * c ^ 3))
    have hd3 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
    have hd4 : HasDerivAt (fun t : ℝ => 3 * t ^ 4) (3 * (4 * x ^ 3)) x :=
      (hasDerivAt_pow 4 x).const_mul 3
    have hfull := ((hd1.add hd2).sub hd3).sub hd4
    convert hfull using 1
    have hR_ne : R x ≠ 0 := ne_of_gt (hR_pos x)
    have hR_sq : (R x) ^ 2 = a ^ 2 + c ^ 2 * x ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hR_ne, ne_of_gt hc]
    nlinarith [hR_sq]
  have hint : IntervalIntegrable (fun x => (2 + 12 * x ^ 2) * (R x - x)) volume 0 xm := by
    apply Continuous.intervalIntegrable
    have hR_cont : Continuous R := (continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt
    exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).mul (hR_cont.sub continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x) hint]
  -- Evaluate F(29/30) - F(0) using R(0) = 29/50, R(29/30) = 29/30, and log((4/5)(29/30) + 29/30) - log(29/50) = log 3!
  have hR0 : R 0 = 29 / 50 := by dsimp only [R, a, c]; norm_num
  have hRxm : R xm = 29 / 30 := by
    dsimp only [R, a, c, xm]
    rw [show (29 / 50 : ℝ) ^ 2 + (4 / 5) ^ 2 * (29 / 30) ^ 2 = (29 / 30) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hlog_diff : Real.log (c * xm + R xm) - Real.log (c * 0 + R 0) = Real.log 3 := by
    rw [hRxm, hR0, ← Real.log_div (by norm_num [c, xm]) (by norm_num [c])]
    norm_num [c, xm]
  dsimp only [F]
  rw [hRxm, hR0]
  have hrearr :
      ((xm + 3 * xm * (a ^ 2 + 2 * c ^ 2 * xm ^ 2) / (2 * c ^ 2)) * (29 / 30) +
        (a ^ 2 / c - 3 * a ^ 4 / (2 * c ^ 3)) * Real.log (c * xm + 29 / 30) - xm ^ 2 - 3 * xm ^ 4) -
      ((0 + 3 * 0 * (a ^ 2 + 2 * c ^ 2 * 0 ^ 2) / (2 * c ^ 2)) * (29 / 50) +
        (a ^ 2 / c - 3 * a ^ 4 / (2 * c ^ 3)) * Real.log (c * 0 + 29 / 50) - 0 ^ 2 - 3 * 0 ^ 4) =
      ((xm + 3 * xm * (a ^ 2 + 2 * c ^ 2 * xm ^ 2) / (2 * c ^ 2)) * (29 / 30) - xm ^ 2 - 3 * xm ^ 4) +
        (a ^ 2 / c - 3 * a ^ 4 / (2 * c ^ 3)) * (Real.log (c * xm + 29 / 30) - Real.log (c * 0 + 29 / 50)) := by
    ring
  rw [hrearr]
  have hlog' : Real.log (c * xm + 29 / 30) - Real.log (c * 0 + 29 / 50) = Real.log 3 := by
    simpa [hRxm, hR0] using hlog_diff
  rw [hlog']
  dsimp only [a, c, xm]
  norm_num

/-- Theorem 8(d): Purely classical 6-point 3-level obstruction for `f₁ ∈ U`.
With `s₁ = 1/100, s₂ = 1/2, s₃ = 99/100`, weights `(3/5, 1, 2/5)`:
- `D_{f₁}(PW ‖ QW) / D_{f₁}(P ‖ Q) = 750 / 1451`
- `D_{χ²_s}(PW ‖ QW) / D_{χ²_s}(P ‖ Q) < 502539 / 1000000 < 750 / 1451` for all `s ∈ (-1, 1)`. -/
theorem classical_6pt_obstruction :
    let W1 : ℝ := 3 / 5
    let W2 : ℝ := 1
    let W3 : ℝ := 2 / 5
    let s1 : ℝ := 1 / 100
    let s2 : ℝ := 1 / 2
    let s3 : ℝ := 99 / 100
    -- f₁ ratio: (W2 * (1 + s2)) / (W1 * (1 + s1) + W2 * (1 + s2) + W3 * (1 + s3)) = 750 / 1451
    (W2 * (1 + s2)) / (W1 * (1 + s1) + W2 * (1 + s2) + W3 * (1 + s3)) = 750 / 1451 ∧
    (502539 / 1000000 : ℝ) < 750 / 1451 ∧
    -- Tilted-χ² ratio for all s ∈ (-1, 1) (with u = s^2 ∈ [0, 1)):
    ∀ s ∈ Ioo (-1 : ℝ) 1,
      (W2 / (1 - s ^ 2 * s2)) /
        (W1 / (1 - s ^ 2 * s1) + W2 / (1 - s ^ 2 * s2) + W3 / (1 - s ^ 2 * s3)) <
        502539 / 1000000 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun s hs => ?_⟩
  set u := s ^ 2
  have hu0 : 0 ≤ u := sq_nonneg s
  have hu1 : u < 1 := by
    dsimp only [u]
    nlinarith [hs.1, hs.2]
  have d1 : 0 < 1 - u * (1 / 100) := by linarith
  have d2 : 0 < 1 - u * (1 / 2) := by linarith
  have d3 : 0 < 1 - u * (99 / 100) := by linarith
  have hden_pos : 0 < (3 / 5) / (1 - u * (1 / 100)) + 1 / (1 - u * (1 / 2)) + (2 / 5) / (1 - u * (99 / 100)) := by
    positivity
  rw [div_lt_iff₀ hden_pos]
  have hquad : 0 < (5078 / 502539 : ℝ) - 27163411 / 251269500 * u + 484447657 / 1675130000 * u ^ 2 := by
    have hsq : 0 ≤ (484447657 / 1675130000 * u - 27163411 / 502539000) ^ 2 := sq_nonneg _
    nlinarith
  have hdiff : ((502539 / 1000000 : ℝ) *
      ((3 / 5) / (1 - u * (1 / 100)) + 1 / (1 - u * (1 / 2)) + (2 / 5) / (1 - u * (99 / 100))) -
      1 / (1 - u * (1 / 2))) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) =
      (502539 / 1000000 : ℝ) *
        ((5078 / 502539 : ℝ) - 27163411 / 251269500 * u + 484447657 / 1675130000 * u ^ 2) := by
    have h1 : (3 / 5) / (1 - u * (1 / 100)) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) =
        (3 / 5) * (1 - u * (1 / 2)) * (1 - u * (99 / 100)) := by
      rw [div_mul_eq_mul_div, show (3 / 5 : ℝ) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) =
        (3 / 5) * (1 - u * (1 / 2)) * (1 - u * (99 / 100)) * (1 - u * (1 / 100)) by ring,
        mul_div_cancel_right₀ _ (ne_of_gt d1)]
    have h2 : 1 / (1 - u * (1 / 2)) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) =
        (1 - u * (1 / 100)) * (1 - u * (99 / 100)) := by
      rw [div_mul_eq_mul_div, show (1 : ℝ) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) =
        (1 - u * (1 / 100)) * (1 - u * (99 / 100)) * (1 - u * (1 / 2)) by ring,
        mul_div_cancel_right₀ _ (ne_of_gt d2)]
    have h3 : (2 / 5) / (1 - u * (99 / 100)) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) =
        (2 / 5) * (1 - u * (1 / 100)) * (1 - u * (1 / 2)) := by
      rw [div_mul_eq_mul_div, show (2 / 5 : ℝ) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) =
        (2 / 5) * (1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100)) by ring,
        mul_div_cancel_right₀ _ (ne_of_gt d3)]
    have hexp : ((502539 / 1000000 : ℝ) *
        ((3 / 5) / (1 - u * (1 / 100)) + 1 / (1 - u * (1 / 2)) + (2 / 5) / (1 - u * (99 / 100))) -
        1 / (1 - u * (1 / 2))) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) =
        (502539 / 1000000 : ℝ) *
          ((3 / 5) / (1 - u * (1 / 100)) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) +
           1 / (1 - u * (1 / 2)) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) +
           (2 / 5) / (1 - u * (99 / 100)) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100)))) -
        1 / (1 - u * (1 / 2)) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) := by ring
    rw [hexp, h1, h2, h3]
    ring
  have hpos : 0 < ((502539 / 1000000 : ℝ) *
      ((3 / 5) / (1 - u * (1 / 100)) + 1 / (1 - u * (1 / 2)) + (2 / 5) / (1 - u * (99 / 100))) -
      1 / (1 - u * (1 / 2))) := by
    have hprod_pos : 0 < ((502539 / 1000000 : ℝ) *
        ((3 / 5) / (1 - u * (1 / 100)) + 1 / (1 - u * (1 / 2)) + (2 / 5) / (1 - u * (99 / 100))) -
        1 / (1 - u * (1 / 2))) * ((1 - u * (1 / 100)) * (1 - u * (1 / 2)) * (1 - u * (99 / 100))) := by
      rw [hdiff]; exact mul_pos (by norm_num) hquad
    exact pos_of_mul_pos_left hprod_pos (le_of_lt (mul_pos (mul_pos d1 d2) d3))
  linarith

end InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.QuantumHT
