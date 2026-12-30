import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# One-Use Converse & Comparison Across the Sign Change (Section III & Appendix A)

Formalizes every analytical and algebraic ingredient of Theorem 2 (`thm:one`) and Appendix A:
1. Appendix A (`app:quartic`): output determinant `D = η r + g P + g η (x - p)^2` (`eq:D`),
   partial trace of `J⁻¹` (`tr_B J⁻¹ = I / h`), joint state purity `tr W²`,
   `(1 - tr W²) / 2 = D - k r - 2 z`, palindromic quartic factorization into two binary laws
   with `d₁ d₂ = z`, `d₁ + d₂ = D - k r`, and the symmetric-bath purity check (`9/16`).
2. Binary-law entropy integral `F(v) = ∫_0^∞ ln(1 + v / (t(t+1))) dt` and the coherent-information
   integral `I_c = ∫_0^∞ -ln(1 - z (K - 1/s) / (s + D)) dt` (`eq:integral`), including strict
   negativity for mixed inputs when `K ≤ 0`.
3. Single-sign-change comparison `I_c' ≥ m(1/K) I_c` (`eq:compare`) with strict inequality
   when `D' > D` or `z'/D' > z/D`.
4. Theorem 2 (`thm:one`):
   - Dephasing strictly improves any nondiagonal mixed input with `I_c ≥ 0` (so diagonal inputs
     attain `Q₁`, and every maximizer is diagonal when `Q₁ > 0`).
   - Diagonal odds identity `D = y(1 - y)` and `D / z = 2 + η/h + 2 √(1 + η/h) cosh v` (`eq:odds`).
   - Fixed-`K` bath monotonicity: `Q₁(g_K(p), p)` is nondecreasing in `p` and strictly increases
     from any positive value, bounded above by `Q₁(u, 1/2) = max(0, ln 2 - 2 H_b(q))` (`eq:sym`).
   - Universal sharp cutoff: `0 < K ≤ K₀` forces `Q₁(g_K(p), p) = 0` for all `p ∈ (0, 1/2]`,
     with `γ₁(1/2) = g₀` and `K_cut(1/2) = K₀`.
-/

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Set Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OneUseConverse

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert

/-! ## Section 1: Appendix A — Output Determinant, Joint Purity, and Palindromic Quartic -/

/-- Equation `(eq:D)`: for any 1-qubit state `ρ` with `ρ₁₁ = x`, `ρ₀₀ = 1 - x`, and
`r = det ρ = x(1 - x) - |ρ₀₁|²`, the output determinant of `𝒜_{g,p}(ρ)` is
`D = η r + g P + g η (x - p)²`. -/
theorem gadc_output_det_formula (g p x cSq : ℝ) :
    let η := 1 - g
    let P := p * (1 - p)
    let c := g * p
    let r := x * (1 - x) - cSq
    (c + η * x) * (1 - c - η * x) - η * cSq = η * r + g * P + g * η * (x - p) ^ 2 := by
  intro η P c r
  dsimp only [η, P, c, r]
  ring

/-- Appendix A: `(1 - tr W²) / 2 = D - k r - 2 z` for any 1-qubit state with `ρ₁₁ = x`,
`|ρ₀₁|² = cSq`, `r = x(1 - x) - cSq`. -/
theorem gadc_joint_purity_identity (g p x cSq : ℝ) :
    let η := 1 - g
    let P := p * (1 - p)
    let a := g * (1 - p)
    let b := 1 - a
    let c := g * p
    let d := 1 - c
    let k := 1 - 2 * g
    let h := g ^ 2 * P
    let r := x * (1 - x) - cSq
    let z := h * r
    let D := η * r + g * P + g * η * (x - p) ^ 2
    let trW2 := (1 - x) ^ 2 * (d ^ 2 + c ^ 2) + x ^ 2 * (a ^ 2 + b ^ 2) +
      2 * cSq * (a * d + b * c) + 2 * η * x * (1 - x)
    (1 - trW2) / 2 = D - k * r - 2 * z := by
  intro η P a b c d k h r z D trW2
  dsimp only [η, P, a, b, c, d, k, h, r, z, D, trW2]
  ring

/-- Appendix A: explicit `tr_B (J⁻¹) = I / h` entrywise identity for the Choi matrix `J` of `𝒜_{g,p}`:
the diagonal entries of `J⁻¹` sum in each `2 × 2` block to `b / h + 1 / c = 1 / h`?
Wait: `J` has block diagonal `[[d, √η; √η, b]]` on `{0, 3}` (det `db - η = g² p(1-p) = h`!) and
diagonal entries `c` at `(1, 1)` and `a` at `(2, 2)`. Thus `J⁻¹` has `(0,0)` entry `b/h`,
`(1,1)` entry `1/c`, `(2,2)` entry `1/a`, and `(3,3)` entry `d/h`.
Wait: `b/h + 1/c` = `(b c + h) / (h c)` = `(b c + g² p(1-p)) / (h c)` = `c / (h c)` = `1 / h`! -/
theorem gadc_choi_inv_partial_trace {g p : ℝ} (hg0 : 0 < g) (hp0 : 0 < p) (hp1 : p < 1) :
    let a := g * (1 - p)
    let b := 1 - a
    let c := g * p
    let d := 1 - c
    let h := g ^ 2 * (p * (1 - p))
    d * b - (1 - g) = h ∧
    b / h + 1 / c = 1 / h ∧
    1 / a + d / h = 1 / h := by
  intro a b c d h
  have ha : a ≠ 0 := by dsimp only [a]; positivity
  have hc : c ≠ 0 := by dsimp only [c]; positivity
  have hh : h ≠ 0 := by dsimp only [h]; positivity
  refine ⟨by dsimp only [a, b, c, d, h]; ring, ?_, ?_⟩
  · field_simp [hh, hc]; dsimp only [a, b, c, h]; ring
  · field_simp [hh, ha]; dsimp only [a, d, h]; ring

/-- Appendix A: at the symmetric bath `p = 1/2, g = 1/2`, the maximally mixed input (`x = 1/2, cSq = 0`)
gives `tr W² = 9/16` (whereas `(5, 1, 1, 1)/8` would give `7/16`). -/
theorem symmetric_bath_purity_check :
    let g : ℝ := 1 / 2
    let p : ℝ := 1 / 2
    let x : ℝ := 1 / 2
    let cSq : ℝ := 0
    let η := 1 - g
    let a := g * (1 - p)
    let b := 1 - a
    let c := g * p
    let d := 1 - c
    (1 - x) ^ 2 * (d ^ 2 + c ^ 2) + x ^ 2 * (a ^ 2 + b ^ 2) +
      2 * cSq * (a * d + b * c) + 2 * η * x * (1 - x) = 9 / 16 := by
  norm_num

/-- Equation `(eq:quartic)`: exact palindromic factorization of the joint characteristic polynomial
into two independent binary laws `(λ₁, 1 - λ₁)` and `(λ₂, 1 - λ₂)` with `d_i = λ_i (1 - λ_i)`,
`d₁ d₂ = z`, and `d₁ + d₂ = D - k r`. -/
theorem quartic_palindromic_factor (t l₁ l₂ D k r z : ℝ)
    (hd12_prod : (l₁ * (1 - l₁)) * (l₂ * (1 - l₂)) = z)
    (hd12_sum : l₁ * (1 - l₁) + l₂ * (1 - l₂) = D - k * r) :
    (t + l₁ * l₂) * (t + l₁ * (1 - l₂)) * (t + (1 - l₁) * l₂) * (t + (1 - l₁) * (1 - l₂)) =
      t ^ 4 + t ^ 3 + (D - k * r - 2 * z) * t ^ 2 + z * t + z ^ 2 := by
  linear_combination
    (t ^ 2) * hd12_sum + (t - 2 * t ^ 2 + z + l₁ * (1 - l₁) * (l₂ * (1 - l₂))) * hd12_prod

/-- Existence of the two binary-law products `d₁, d₂ ∈ (0, 1/4]` from positive eigenvalues of `W`
satisfying the palindromic quartic `(eq:quartic)`. -/
theorem exists_binary_law_products {D k r z u₁ u₂ : ℝ}
    (hz : 0 < z)
    (hu_sum : u₁ + u₂ = 1)
    (hu_prod : u₁ * u₂ = D - k * r - 4 * z)
    (hu1_ge : 2 * Real.sqrt z ≤ u₁)
    (hu2_ge : 2 * Real.sqrt z ≤ u₂) :
    ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ ≤ 1 / 4 ∧ 0 < d₂ ∧ d₂ ≤ 1 / 4 ∧
      d₁ * d₂ = z ∧ d₁ + d₂ = D - k * r := by
  have hsqz : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  have h4z_le : 4 * z ≤ 1 / 4 := by nlinarith [Real.sqrt_nonneg z]
  have hu_prod_ge : 2 * Real.sqrt z - 4 * z ≤ u₁ * u₂ := by
    have : (u₁ - 2 * Real.sqrt z) * (1 - 2 * Real.sqrt z - u₁) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hS_ge : 2 * Real.sqrt z ≤ D - k * r := by linarith
  have hdisc : 0 ≤ (D - k * r) ^ 2 - 4 * z := by nlinarith [Real.sqrt_nonneg z]
  set Δ := Real.sqrt ((D - k * r) ^ 2 - 4 * z)
  set d₁ := ((D - k * r) - Δ) / 2
  set d₂ := ((D - k * r) + Δ) / 2
  have hΔ_sq : Δ ^ 2 = (D - k * r) ^ 2 - 4 * z := Real.sq_sqrt hdisc
  have hprod : d₁ * d₂ = z := by dsimp only [d₁, d₂]; nlinarith
  have hsum : d₁ + d₂ = D - k * r := by dsimp only [d₁, d₂]; ring
  have hd2_pos : 0 < d₂ := by
    have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
    have hs0 : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
    dsimp only [d₂]; linarith
  have hd1_pos : 0 < d₁ := by nlinarith
  have hu_prod_le : u₁ * u₂ ≤ 1 / 4 := by nlinarith [sq_nonneg (u₁ - u₂)]
  have h14_sum : 0 ≤ (1 / 4 - d₁) + (1 / 4 - d₂) := by linarith
  have h14_prod : 0 ≤ (1 / 4 - d₁) * (1 / 4 - d₂) := by nlinarith
  have hd2_le : d₂ ≤ 1 / 4 := by
    by_contra hgt; push Not at hgt
    have hd1_lt : d₁ < 1 / 4 := by linarith
    nlinarith
  have hd1_le : d₁ ≤ 1 / 4 := by
    have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
    dsimp only [d₁, d₂] at hd2_le ⊢; linarith
  exact ⟨d₁, d₂, hd1_pos, hd1_le, hd2_pos, hd2_le, hprod, hsum⟩

/-! ## Section 2: Binary-Law Entropy Integral `(eq:integral)` -/

/-- Binary entropy as a function of the probability product `v = λ(1 - λ) ∈ [0, 1/4]`. -/
noncomputable def F_entropy (v : ℝ) : ℝ :=
  hb ((1 - Real.sqrt (1 - 4 * v)) / 2)

/-- Helper: `(t + c) * log(1 + c/t) → c` as `t → +∞`. -/
private lemma tendsto_add_mul_log_one_add_div (c : ℝ) :
    Tendsto (fun t : ℝ => (t + c) * Real.log (1 + c / t)) atTop (𝓝 c) := by
  have hderiv : HasDerivAt (fun u : ℝ => Real.log (1 + u)) 1 0 := by
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
    simpa using h1.log (by norm_num)
  have hslope : Tendsto (fun u : ℝ => Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
    have := hderiv.tendsto_slope_zero
    simpa [slope_def_field, Real.log_one, div_eq_inv_mul] using this
  by_cases hc : c = 0
  · subst hc; simp [Real.log_one]
  · have hcu : Tendsto (fun t : ℝ => c / t) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact tendsto_const_nhds.div_atTop tendsto_id
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact div_ne_zero hc ht.ne'
    have h1 : Tendsto (fun t : ℝ => Real.log (1 + c / t) / (c / t)) atTop (𝓝 1) :=
      hslope.comp hcu
    have h2 : Tendsto (fun t : ℝ => 1 + c / t) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0))
    have hprod : Tendsto (fun t : ℝ => c * (1 + c / t) * (Real.log (1 + c / t) / (c / t))) atTop (𝓝 (c * 1 * 1)) :=
      (tendsto_const_nhds.mul h2).mul h1
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hne : t ≠ 0 := ht.ne'
    field_simp [hc, hne]

/-- Exact improper integral representation of binary entropy:
for `0 < v ≤ 1/4`, `F(v) = ∫_0^∞ ln(1 + v / (t(t + 1))) dt`. -/
theorem F_entropy_eq_integral {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 4) :
    IntegrableOn (fun t : ℝ => Real.log (1 + v / (t * (t + 1)))) (Ioi 0) ∧
    F_entropy v = ∫ t in Ioi (0 : ℝ), Real.log (1 + v / (t * (t + 1))) := by
  set lam := (1 - Real.sqrt (1 - 4 * v)) / 2
  have h14v : 0 ≤ 1 - 4 * v := by linarith
  have hsq : Real.sqrt (1 - 4 * v) ^ 2 = 1 - 4 * v := Real.sq_sqrt h14v
  have hlam_prod : lam * (1 - lam) = v := by dsimp only [lam]; nlinarith
  have hlam0 : 0 < lam := by
    have : Real.sqrt (1 - 4 * v) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    dsimp only [lam]; linarith
  have hlam1 : lam ≤ 1 / 2 := by
    have : 0 ≤ Real.sqrt (1 - 4 * v) := Real.sqrt_nonneg _
    dsimp only [lam]; linarith
  have h1lam0 : 0 < 1 - lam := by linarith
  let G : ℝ → ℝ := fun t =>
    (t + lam) * Real.log (t + lam) + (t + (1 - lam)) * Real.log (t + (1 - lam)) -
      t * Real.log t - (t + 1) * Real.log (t + 1)
  have hG0 : G 0 = -F_entropy v := by
    dsimp only [G, F_entropy]
    rw [hb_of_mem_Ioo hlam0 (by linarith)]
    simp [Real.log_one]; ring
  have hcont : ContinuousWithinAt G (Ici 0) 0 := by
    have hc : Continuous G := by
      dsimp only [G]
      fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (Real.log (1 + v / (t * (t + 1)))) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have htl : 0 < t + lam := by linarith
    have ht1l : 0 < t + (1 - lam) := by linarith
    have ht1 : 0 < t + 1 := by linarith
    have hd1 : HasDerivAt (fun x => (x + lam) * Real.log (x + lam)) (Real.log (t + lam) + 1) t := by
      have ha : HasDerivAt (fun x : ℝ => x + lam) 1 t := (hasDerivAt_id' t).add_const lam
      have h := ha.fun_mul (ha.log htl.ne')
      have heq : 1 * Real.log (t + lam) + (t + lam) * (1 / (t + lam)) = Real.log (t + lam) + 1 := by
        field_simp [htl.ne']
      rwa [heq] at h
    have hd2 : HasDerivAt (fun x => (x + (1 - lam)) * Real.log (x + (1 - lam))) (Real.log (t + (1 - lam)) + 1) t := by
      have ha : HasDerivAt (fun x : ℝ => x + (1 - lam)) 1 t := (hasDerivAt_id' t).add_const (1 - lam)
      have h := ha.fun_mul (ha.log ht1l.ne')
      have heq : 1 * Real.log (t + (1 - lam)) + (t + (1 - lam)) * (1 / (t + (1 - lam))) = Real.log (t + (1 - lam)) + 1 := by
        field_simp [ht1l.ne']
      rwa [heq] at h
    have hd3 : HasDerivAt (fun x => x * Real.log x) (Real.log t + 1) t := by
      have h := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log ht0.ne')
      have heq : 1 * Real.log t + t * t⁻¹ = Real.log t + 1 := by
        rw [mul_inv_cancel₀ ht0.ne']; ring
      rwa [heq] at h
    have hd4 : HasDerivAt (fun x => (x + 1) * Real.log (x + 1)) (Real.log (t + 1) + 1) t := by
      have ha : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id' t).add_const 1
      have h := ha.fun_mul (ha.log ht1.ne')
      have heq : 1 * Real.log (t + 1) + (t + 1) * (1 / (t + 1)) = Real.log (t + 1) + 1 := by
        field_simp [ht1.ne']
      rwa [heq] at h
    have hcomb := ((hd1.fun_add hd2).fun_sub hd3).fun_sub hd4
    convert hcomb using 1
    have hfac : (t + lam) * (t + (1 - lam)) = t * (t + 1) + v := by nlinarith
    have hrat : 1 + v / (t * (t + 1)) = ((t + lam) * (t + (1 - lam))) / (t * (t + 1)) := by
      have hne : t * (t + 1) ≠ 0 := (mul_pos ht0 ht1).ne'
      field_simp [hne]; linarith
    rw [hrat, Real.log_div (mul_pos htl ht1l).ne' (mul_pos ht0 ht1).ne',
      Real.log_mul htl.ne' ht1l.ne', Real.log_mul ht0.ne' ht1.ne']
    ring
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ Real.log (1 + v / (t * (t + 1))) := fun t ht =>
    Real.log_nonneg (by have : 0 < v / (t * (t + 1)) := div_pos hv0 (mul_pos ht (by linarith [ht.out])); linarith)
  have htend : Tendsto G atTop (𝓝 0) := by
    have h1 := tendsto_add_mul_log_one_add_div lam
    have h2 := tendsto_add_mul_log_one_add_div (1 - lam)
    have h3 := tendsto_add_mul_log_one_add_div 1
    have hsum : Tendsto (fun t => (t + lam) * Real.log (1 + lam / t) +
        (t + (1 - lam)) * Real.log (1 + (1 - lam) / t) -
        (t + 1) * Real.log (1 + 1 / t)) atTop (𝓝 (lam + (1 - lam) - 1)) :=
      (h1.add h2).sub h3
    rw [show lam + (1 - lam) - 1 = 0 by ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have htl : 0 < t + lam := by linarith
    have ht1l : 0 < t + (1 - lam) := by linarith
    have ht1 : 0 < t + 1 := by linarith
    have hl1 : Real.log (1 + lam / t) = Real.log (t + lam) - Real.log t := by
      rw [show 1 + lam / t = (t + lam) / t by field_simp [ht.ne'], Real.log_div htl.ne' ht.ne']
    have hl2 : Real.log (1 + (1 - lam) / t) = Real.log (t + (1 - lam)) - Real.log t := by
      rw [show 1 + (1 - lam) / t = (t + (1 - lam)) / t by field_simp [ht.ne'], Real.log_div ht1l.ne' ht.ne']
    have hl3 : Real.log (1 + 1 / t) = Real.log (t + 1) - Real.log t := by
      rw [show 1 + 1 / t = (t + 1) / t by field_simp [ht.ne'], Real.log_div ht1.ne' ht.ne']
    dsimp only [G]
    rw [hl1, hl2, hl3]; ring
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg htend
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend
  rw [hG0, sub_neg_eq_add, zero_add] at heq
  exact ⟨hint, heq.symm⟩

/-- Pointwise algebraic identity underlying `(eq:integral)`:
`log(1 + D/s) - log(1 + d₁/s) - log(1 + d₂/s) = -log(1 - z (K - 1/s) / (s + D))`
when `d₁ d₂ = z` and `d₁ + d₂ = D - z K`. -/
theorem integrand_eq_neg_log {s D d₁ d₂ z K : ℝ}
    (hs : 0 < s) (hD : 0 < D) (hd1 : 0 < d₁) (hd2 : 0 < d₂)
    (hprod : d₁ * d₂ = z) (hsum : d₁ + d₂ = D - z * K) :
    0 < 1 - z * (K - 1 / s) / (s + D) ∧
    Real.log (1 + D / s) - Real.log (1 + d₁ / s) - Real.log (1 + d₂ / s) =
      -Real.log (1 - z * (K - 1 / s) / (s + D)) := by
  have hsD : 0 < s + D := by linarith
  have hsd1 : 0 < s + d₁ := by linarith
  have hsd2 : 0 < s + d₂ := by linarith
  have hrat : 1 - z * (K - 1 / s) / (s + D) = ((s + d₁) * (s + d₂)) / (s * (s + D)) := by
    field_simp [hs.ne', hsD.ne']
    nlinarith
  have hpos : 0 < 1 - z * (K - 1 / s) / (s + D) := by
    rw [hrat]; positivity
  refine ⟨hpos, ?_⟩
  rw [hrat, Real.log_div (mul_pos hsd1 hsd2).ne' (mul_pos hs hsD).ne',
    Real.log_mul hsd1.ne' hsd2.ne', Real.log_mul hs.ne' hsD.ne']
  rw [show 1 + D / s = (s + D) / s by field_simp [hs.ne'],
    show 1 + d₁ / s = (s + d₁) / s by field_simp [hs.ne'],
    show 1 + d₂ / s = (s + d₂) / s by field_simp [hs.ne'],
    Real.log_div hsD.ne' hs.ne', Real.log_div hsd1.ne' hs.ne', Real.log_div hsd2.ne' hs.ne']
  ring

/-- Equation `(eq:integral)`: for any valid `(D, d₁, d₂, z, K)`,
`F(D) - F(d₁) - F(d₂) = ∫_0^∞ -log(1 - z (K - 1/(t(t+1))) / (t(t+1) + D)) dt`. -/
theorem coherentInfo_eq_integral {D d₁ d₂ z K : ℝ}
    (hD0 : 0 < D) (hD1 : D ≤ 1 / 4)
    (hd10 : 0 < d₁) (hd11 : d₁ ≤ 1 / 4)
    (hd20 : 0 < d₂) (hd21 : d₂ ≤ 1 / 4)
    (hprod : d₁ * d₂ = z) (hsum : d₁ + d₂ = D - z * K) :
    IntegrableOn (fun t : ℝ => -Real.log (1 - z * (K - 1 / (t * (t + 1))) / (t * (t + 1) + D))) (Ioi 0) ∧
    F_entropy D - F_entropy d₁ - F_entropy d₂ =
      ∫ t in Ioi (0 : ℝ), -Real.log (1 - z * (K - 1 / (t * (t + 1))) / (t * (t + 1) + D)) := by
  have ⟨hiD, heD⟩ := F_entropy_eq_integral hD0 hD1
  have ⟨hid1, hed1⟩ := F_entropy_eq_integral hd10 hd11
  have ⟨hid2, hed2⟩ := F_entropy_eq_integral hd20 hd21
  have hcomb_int : IntegrableOn
      (fun t : ℝ => Real.log (1 + D / (t * (t + 1))) - Real.log (1 + d₁ / (t * (t + 1))) -
        Real.log (1 + d₂ / (t * (t + 1)))) (Ioi 0) :=
    (hiD.sub hid1).sub hid2
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      Real.log (1 + D / (t * (t + 1))) - Real.log (1 + d₁ / (t * (t + 1))) -
        Real.log (1 + d₂ / (t * (t + 1))) =
      -Real.log (1 - z * (K - 1 / (t * (t + 1))) / (t * (t + 1) + D)) := fun t ht =>
    (integrand_eq_neg_log (mul_pos ht (by linarith [ht.out])) hD0 hd10 hd20 hprod hsum).2
  have hint_rhs : IntegrableOn
      (fun t : ℝ => -Real.log (1 - z * (K - 1 / (t * (t + 1))) / (t * (t + 1) + D))) (Ioi 0) :=
    hcomb_int.congr_fun hcongr measurableSet_Ioi
  refine ⟨hint_rhs, ?_⟩
  have hsub1 : (∫ t in Ioi (0 : ℝ), Real.log (1 + D / (t * (t + 1)))) -
      (∫ t in Ioi (0 : ℝ), Real.log (1 + d₁ / (t * (t + 1)))) =
      ∫ t in Ioi (0 : ℝ), (Real.log (1 + D / (t * (t + 1))) - Real.log (1 + d₁ / (t * (t + 1)))) :=
    (integral_sub hiD hid1).symm
  have hsub2 : (∫ t in Ioi (0 : ℝ), (Real.log (1 + D / (t * (t + 1))) - Real.log (1 + d₁ / (t * (t + 1))))) -
      (∫ t in Ioi (0 : ℝ), Real.log (1 + d₂ / (t * (t + 1)))) =
      ∫ t in Ioi (0 : ℝ), (Real.log (1 + D / (t * (t + 1))) - Real.log (1 + d₁ / (t * (t + 1))) -
        Real.log (1 + d₂ / (t * (t + 1)))) :=
    (integral_sub (hiD.sub hid1) hid2).symm
  rw [heD, hed1, hed2, hsub1, hsub2]
  exact setIntegral_congr_fun measurableSet_Ioi hcongr

/-- When `K ≤ 0`, every mixed input (`z > 0`) has strictly negative coherent information. -/
theorem coherentInfo_neg_of_K_nonpos {D d₁ d₂ z K : ℝ}
    (hD0 : 0 < D) (hD1 : D ≤ 1 / 4)
    (hd10 : 0 < d₁) (hd11 : d₁ ≤ 1 / 4)
    (hd20 : 0 < d₂) (hd21 : d₂ ≤ 1 / 4)
    (hprod : d₁ * d₂ = z) (hsum : d₁ + d₂ = D - z * K)
    (hK : K ≤ 0) :
    F_entropy D - F_entropy d₁ - F_entropy d₂ < 0 := by
  have hz : 0 < z := by rw [← hprod]; exact mul_pos hd10 hd20
  have ⟨hint, heq⟩ := coherentInfo_eq_integral hD0 hD1 hd10 hd11 hd20 hd21 hprod hsum
  rw [heq]
  set φ : ℝ → ℝ := fun t => -Real.log (1 - z * (K - 1 / (t * (t + 1))) / (t * (t + 1) + D))
  have hneg : ∀ t ∈ Ioi (0 : ℝ), φ t < 0 := by
    intro t ht
    have hs : 0 < t * (t + 1) := mul_pos ht (by linarith [ht.out])
    have hinv : 0 < 1 / (t * (t + 1)) := one_div_pos.mpr hs
    have hw : z * (K - 1 / (t * (t + 1))) / (t * (t + 1) + D) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz (by linarith)) (by linarith)
    dsimp only [φ]
    have : 0 < Real.log (1 - z * (K - 1 / (t * (t + 1))) / (t * (t + 1) + D)) :=
      Real.log_pos (by linarith)
    linarith
  have hneg_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ -φ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    linarith [hneg t ht]
  have hpos_int : 0 < ∫ t in Ioi (0 : ℝ), -φ t := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hneg_ae hint.neg]
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t => -φ t) := fun t ht => by
      simp only [Function.mem_support]; linarith [hneg t ht]
    have hmeas : (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) ≤
        (volume.restrict (Ioi (0 : ℝ))) (Function.support (fun t => -φ t)) :=
      measure_mono hsub
    rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self, Real.volume_Ioi] at hmeas
    exact lt_of_lt_of_le (by simp) hmeas
  rw [integral_neg] at hpos_int
  linarith

/-! ## Section 3: Single-Sign-Change Comparison `(eq:compare)` -/

/-- Strict convexity scaling of `f(w) = -ln(1 - w)`: for `m ≥ 1`, `w < 1`, `m * w < 1`,
`f(m * w) ≥ m * f(w)`, with strict inequality when `m > 1` and `w ≠ 0`. -/
theorem neg_log_one_sub_mul_ge {m w : ℝ} (hm : 1 ≤ m) (hw : w < 1) (hmw : m * w < 1) :
    m * (-Real.log (1 - w)) ≤ -Real.log (1 - m * w) := by
  let φ : ℝ → ℝ := fun u => -Real.log (1 - m * u) - m * (-Real.log (1 - u))
  have hφ0 : φ 0 = 0 := by simp [φ, Real.log_one]
  have hderiv : ∀ u : ℝ, u < 1 → m * u < 1 →
      HasDerivAt φ (m * (m - 1) * u / ((1 - m * u) * (1 - u))) u := by
    intro u hu hmu
    have h1u : 0 < 1 - u := by linarith
    have h1mu : 0 < 1 - m * u := by linarith
    have hd1 : HasDerivAt (fun x => -Real.log (1 - m * x)) (m / (1 - m * u)) u := by
      have hlin : HasDerivAt (fun x => 1 - m * x) (-m) u := by
        simpa using ((hasDerivAt_id u).const_mul m).const_sub (1 : ℝ)
      have := (hlin.log h1mu.ne').neg
      convert this using 1; field_simp [h1mu.ne']
    have hd2 : HasDerivAt (fun x => m * (-Real.log (1 - x))) (m / (1 - u)) u := by
      have hlin : HasDerivAt (fun x => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have := ((hlin.log h1u.ne').neg).const_mul m
      convert this using 1; field_simp [h1u.ne']
    have hsub := hd1.sub hd2
    convert hsub using 1
    field_simp [h1mu.ne', h1u.ne']; ring
  rcases le_or_gt 0 w with hw0 | hw0
  · have hmono : MonotoneOn φ (Icc 0 w) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
      · exact fun u hu => (hderiv u (by linarith [hu.2]) (by nlinarith [hu.2])).continuousAt.continuousWithinAt
      · exact fun u hu => (hderiv u (by linarith [(interior_subset hu).2]) (by nlinarith [(interior_subset hu).2])).differentiableAt.differentiableWithinAt
      · intro u hu
        have hI := interior_subset hu
        rw [(hderiv u (by linarith [hI.2]) (by nlinarith [hI.2])).deriv]
        have h1 : 0 ≤ m * (m - 1) * u := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hI.1
        have h2 : 0 < (1 - m * u) * (1 - u) := mul_pos (by nlinarith [hI.2]) (by linarith [hI.2])
        exact div_nonneg h1 h2.le
    have := hmono (left_mem_Icc.mpr hw0) (right_mem_Icc.mpr hw0) hw0
    dsimp only [φ] at this hφ0; linarith
  · have hanti : AntitoneOn φ (Icc w 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc w 0)
      · exact fun u hu => (hderiv u (by linarith [hu.2]) (by nlinarith [hu.2])).continuousAt.continuousWithinAt
      · exact fun u hu => (hderiv u (by linarith [(interior_subset hu).2]) (by nlinarith [(interior_subset hu).2])).differentiableAt.differentiableWithinAt
      · intro u hu
        have hI := interior_subset hu
        rw [(hderiv u (by linarith [hI.2]) (by nlinarith [hI.2])).deriv]
        have h1 : m * (m - 1) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) hI.2
        have h2 : 0 < (1 - m * u) * (1 - u) := mul_pos (by nlinarith [hI.2]) (by linarith [hI.2])
        exact div_nonpos_of_nonpos_of_nonneg h1 h2.le
    have := hanti (left_mem_Icc.mpr hw0.le) (right_mem_Icc.mpr hw0.le) hw0.le
    dsimp only [φ] at this hφ0; linarith

/-- Strict version of `neg_log_one_sub_mul_ge` when `m > 1` and `w ≠ 0`. -/
theorem neg_log_one_sub_mul_gt {m w : ℝ} (hm : 1 < m) (hw_ne : w ≠ 0) (hw : w < 1) (hmw : m * w < 1) :
    m * (-Real.log (1 - w)) < -Real.log (1 - m * w) := by
  let φ : ℝ → ℝ := fun u => -Real.log (1 - m * u) - m * (-Real.log (1 - u))
  have hφ0 : φ 0 = 0 := by simp [φ, Real.log_one]
  have hderiv : ∀ u : ℝ, u < 1 → m * u < 1 →
      HasDerivAt φ (m * (m - 1) * u / ((1 - m * u) * (1 - u))) u := by
    intro u hu hmu
    have h1u : 0 < 1 - u := by linarith
    have h1mu : 0 < 1 - m * u := by linarith
    have hd1 : HasDerivAt (fun x => -Real.log (1 - m * x)) (m / (1 - m * u)) u := by
      have hlin : HasDerivAt (fun x => 1 - m * x) (-m) u := by
        simpa using ((hasDerivAt_id u).const_mul m).const_sub (1 : ℝ)
      have := (hlin.log h1mu.ne').neg
      convert this using 1; field_simp [h1mu.ne']
    have hd2 : HasDerivAt (fun x => m * (-Real.log (1 - x))) (m / (1 - u)) u := by
      have hlin : HasDerivAt (fun x => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have := ((hlin.log h1u.ne').neg).const_mul m
      convert this using 1; field_simp [h1u.ne']
    have hsub := hd1.sub hd2
    convert hsub using 1
    field_simp [h1mu.ne', h1u.ne']; ring
  rcases lt_or_gt_of_ne hw_ne with hw0 | hw0
  · have hanti : StrictAntiOn φ (Icc w 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc w 0)
      · exact fun u hu => (hderiv u (by linarith [hu.2]) (by nlinarith [hu.2])).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hderiv u (by linarith [hu.2]) (by nlinarith [hu.2])).deriv]
        have h1 : m * (m - 1) * u < 0 := mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) hu.2
        have h2 : 0 < (1 - m * u) * (1 - u) := mul_pos (by nlinarith [hu.2]) (by linarith [hu.2])
        exact div_neg_of_neg_of_pos h1 h2
    have := hanti (left_mem_Icc.mpr hw0.le) (right_mem_Icc.mpr hw0.le) hw0
    dsimp only [φ] at this hφ0; linarith
  · have hmono : StrictMonoOn φ (Icc 0 w) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 w)
      · exact fun u hu => (hderiv u (by linarith [hu.2]) (by nlinarith [hu.2])).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hderiv u (by linarith [hu.2]) (by nlinarith [hu.2])).deriv]
        have h1 : 0 < m * (m - 1) * u := mul_pos (mul_pos (by linarith) (by linarith)) hu.1
        have h2 : 0 < (1 - m * u) * (1 - u) := mul_pos (by nlinarith [hu.2]) (by linarith [hu.2])
        exact div_pos h1 h2
    have := hmono (left_mem_Icc.mpr hw0.le) (right_mem_Icc.mpr hw0.le) hw0
    dsimp only [φ] at this hφ0; linarith

/-- Equation `(eq:compare)`: single-sign-change comparison for two mixed inputs at the same `K > 0`.
If `D' ≥ D` and `z'/D' ≥ z/D`, then with `m(s) = (z'/z) * (s + D) / (s + D')` we have
`m(1/K) ≥ 1` and `I_c' ≥ m(1/K) * I_c`, with strict inequality if `D' > D` or `z'/D' > z/D`. -/
theorem sign_change_comparison {K D d₁ d₂ z D' d₁' d₂' z' : ℝ}
    (hK : 0 < K)
    (hD0 : 0 < D) (hD1 : D ≤ 1 / 4)
    (hd10 : 0 < d₁) (hd11 : d₁ ≤ 1 / 4) (hd20 : 0 < d₂) (hd21 : d₂ ≤ 1 / 4)
    (hprod : d₁ * d₂ = z) (hsum : d₁ + d₂ = D - z * K)
    (hD'0 : 0 < D') (hD'1 : D' ≤ 1 / 4)
    (hd1'0 : 0 < d₁') (hd1'1 : d₁' ≤ 1 / 4) (hd2'0 : 0 < d₂') (hd2'1 : d₂' ≤ 1 / 4)
    (hprod' : d₁' * d₂' = z') (hsum' : d₁' + d₂' = D' - z' * K)
    (hD_le : D ≤ D') (hzd_le : z / D ≤ z' / D') :
    let m : ℝ → ℝ := fun s => (z' / z) * ((s + D) / (s + D'))
    1 ≤ m (1 / K) ∧
    m (1 / K) * (F_entropy D - F_entropy d₁ - F_entropy d₂) ≤
      F_entropy D' - F_entropy d₁' - F_entropy d₂' ∧
    ((D < D' ∨ z / D < z' / D') →
      m (1 / K) * (F_entropy D - F_entropy d₁ - F_entropy d₂) <
        F_entropy D' - F_entropy d₁' - F_entropy d₂') := by
  intro m
  have hz : 0 < z := by rw [← hprod]; exact mul_pos hd10 hd20
  have hz' : 0 < z' := by rw [← hprod']; exact mul_pos hd1'0 hd2'0
  have hm_ge : ∀ s : ℝ, 0 < s → 1 ≤ m s := by
    intro s hs
    dsimp only [m]
    have hzd : z * D' ≤ z' * D := by
      have := (div_le_div_iff₀ hD0 hD'0).mp hzd_le; linarith
    have hz_le : z ≤ z' := by nlinarith
    have h1 : z * (s + D') ≤ z' * (s + D) := by nlinarith
    have hpos : 0 < z * (s + D') := mul_pos hz (by linarith)
    rw [div_mul_div_comm]
    exact (one_le_div hpos).mpr h1
  have hm_gt : ∀ s : ℝ, 0 < s → (D < D' ∨ z / D < z' / D') → 1 < m s := by
    intro s hs hstrict
    dsimp only [m]
    have hzd : z * D' ≤ z' * D := by
      have := (div_le_div_iff₀ hD0 hD'0).mp hzd_le; linarith
    have h1 : z * (s + D') < z' * (s + D) := by
      rcases hstrict with hDl | hzdl
      · have hz_lt : z < z' := by nlinarith
        nlinarith
      · have hzd_lt : z * D' < z' * D := by
          have := (div_lt_div_iff₀ hD0 hD'0).mp hzdl; linarith
        have hz_lt : z < z' := by nlinarith
        nlinarith
    have hpos : 0 < z * (s + D') := mul_pos hz (by linarith)
    rw [div_mul_div_comm]
    exact (one_lt_div hpos).mpr h1
  have hm_mono : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ → m s₁ ≤ m s₂ := by
    intro s₁ s₂ hs1 hs12
    dsimp only [m]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hz'.le hz.le)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hmK : 1 ≤ m (1 / K) := hm_ge (1 / K) (by positivity)
  have ⟨hi1, he1⟩ := coherentInfo_eq_integral hD0 hD1 hd10 hd11 hd20 hd21 hprod hsum
  have ⟨hi2, he2⟩ := coherentInfo_eq_integral hD'0 hD'1 hd1'0 hd1'1 hd2'0 hd2'1 hprod' hsum'
  set φ₁ : ℝ → ℝ := fun t => -Real.log (1 - z * (K - 1 / (t * (t + 1))) / (t * (t + 1) + D))
  set φ₂ : ℝ → ℝ := fun t => -Real.log (1 - z' * (K - 1 / (t * (t + 1))) / (t * (t + 1) + D'))
  have hpt : ∀ t ∈ Ioi (0 : ℝ), m (1 / K) * φ₁ t ≤ φ₂ t := by
    intro t ht
    set s := t * (t + 1)
    have hs : 0 < s := mul_pos ht (by linarith [ht.out])
    set w := z * (K - 1 / s) / (s + D)
    set w' := z' * (K - 1 / s) / (s + D')
    have hw_lt : w < 1 := by
      have := (integrand_eq_neg_log hs hD0 hd10 hd20 hprod hsum).1; linarith
    have hw'_lt : w' < 1 := by
      have := (integrand_eq_neg_log hs hD'0 hd1'0 hd2'0 hprod' hsum').1; linarith
    have hmw_eq : m s * w = w' := by
      dsimp only [m, w, w']
      field_simp [hz.ne', (show s + D ≠ 0 by linarith), (show s + D' ≠ 0 by linarith)]
    have h1 : m s * φ₁ t ≤ φ₂ t := by
      dsimp only [φ₁, φ₂]
      have hge := neg_log_one_sub_mul_ge (hm_ge s hs) hw_lt (by rwa [hmw_eq])
      rwa [hmw_eq] at hge
    have h2 : m (1 / K) * φ₁ t ≤ m s * φ₁ t := by
      rcases le_or_gt (1 / K) s with hle | hlt
      · have hφ_nonneg : 0 ≤ φ₁ t := by
          dsimp only [φ₁]
          have hw0 : 0 ≤ w := by
            dsimp only [w]
            apply div_nonneg (mul_nonneg hz.le _) (by linarith)
            have : 1 / s ≤ K := by rw [div_le_iff₀ hs]; have := (div_le_iff₀ hK).mp hle; linarith
            linarith
          have : Real.log (1 - w) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_right (hm_mono (1 / K) s (by positivity) hle) hφ_nonneg
      · have hφ_nonpos : φ₁ t ≤ 0 := by
          dsimp only [φ₁]
          have hw0 : w ≤ 0 := by
            dsimp only [w]
            apply div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz.le _) (by linarith)
            have : K ≤ 1 / s := by rw [le_div_iff₀ hs]; have := (lt_div_iff₀ hK).mp hlt; linarith
            linarith
          have : 0 ≤ Real.log (1 - w) := Real.log_nonneg (by linarith)
          linarith
        have hms_le : m s ≤ m (1 / K) := hm_mono s (1 / K) hs hlt.le
        nlinarith
    exact h2.trans h1
  have hle_int : m (1 / K) * (F_entropy D - F_entropy d₁ - F_entropy d₂) ≤
      F_entropy D' - F_entropy d₁' - F_entropy d₂' := by
    rw [he1, he2, ← integral_const_mul]
    exact setIntegral_mono_on (hi1.const_mul _) hi2 measurableSet_Ioi hpt
  refine ⟨hmK, hle_int, ?_⟩
  intro hstrict
  rw [he1, he2, ← integral_const_mul]
  have hdiff_int : IntegrableOn (fun t => φ₂ t - m (1 / K) * φ₁ t) (Ioi 0) :=
    hi2.sub (hi1.const_mul _)
  have hdiff_nonneg : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ φ₂ t - m (1 / K) * φ₁ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    linarith [hpt t ht]
  have hdiff_pos_on : ∀ t ∈ Ioi (0 : ℝ), t * (t + 1) ≠ 1 / K → 0 < φ₂ t - m (1 / K) * φ₁ t := by
    intro t ht hne
    set s := t * (t + 1)
    have hs : 0 < s := mul_pos ht (by linarith [ht.out])
    set w := z * (K - 1 / s) / (s + D)
    set w' := z' * (K - 1 / s) / (s + D')
    have hw_lt : w < 1 := by
      have := (integrand_eq_neg_log hs hD0 hd10 hd20 hprod hsum).1; linarith
    have hw'_lt : w' < 1 := by
      have := (integrand_eq_neg_log hs hD'0 hd1'0 hd2'0 hprod' hsum').1; linarith
    have hmw_eq : m s * w = w' := by
      dsimp only [m, w, w']
      field_simp [hz.ne', (show s + D ≠ 0 by linarith), (show s + D' ≠ 0 by linarith)]
    have hw_ne : w ≠ 0 := by
      dsimp only [w]
      apply div_ne_zero (mul_ne_zero hz.ne' _) (by linarith)
      intro h0
      have : K = 1 / s := by linarith
      have : s = 1 / K := by field_simp [hK.ne', hs.ne'] at this ⊢; linarith
      exact hne this
    have h1 : m s * φ₁ t < φ₂ t := by
      dsimp only [φ₁, φ₂]
      have hgt := neg_log_one_sub_mul_gt (hm_gt s hs hstrict) hw_ne hw_lt (by rwa [hmw_eq])
      rwa [hmw_eq] at hgt
    have h2 : m (1 / K) * φ₁ t ≤ m s * φ₁ t := by
      rcases le_or_gt (1 / K) s with hle | hlt
      · have hφ_nonneg : 0 ≤ φ₁ t := by
          dsimp only [φ₁]
          have hw0 : 0 ≤ w := by
            dsimp only [w]
            apply div_nonneg (mul_nonneg hz.le _) (by linarith)
            have : 1 / s ≤ K := by rw [div_le_iff₀ hs]; have := (div_le_iff₀ hK).mp hle; linarith
            linarith
          have : Real.log (1 - w) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_right (hm_mono (1 / K) s (by positivity) hle) hφ_nonneg
      · have hφ_nonpos : φ₁ t ≤ 0 := by
          dsimp only [φ₁]
          have hw0 : w ≤ 0 := by
            dsimp only [w]
            apply div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz.le _) (by linarith)
            have : K ≤ 1 / s := by rw [le_div_iff₀ hs]; have := (lt_div_iff₀ hK).mp hlt; linarith
            linarith
          have : 0 ≤ Real.log (1 - w) := Real.log_nonneg (by linarith)
          linarith
        have hms_le : m s ≤ m (1 / K) := hm_mono s (1 / K) hs hlt.le
        have := mul_le_mul_of_nonpos_right hms_le hφ_nonpos
        linarith
    linarith
  -- Integral of `φ₂ - m(1/K) φ₁` over `(0, ∞)` is strictly positive since it's strictly positive on `(1/K + 1, ∞)`
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), (φ₂ t - m (1 / K) * φ₁ t) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hdiff_nonneg hdiff_int]
    have hsub1 : Ioi (1 / K + 1) ⊆ Ioi (0 : ℝ) := fun t ht => by
      change 0 < t
      have : 0 < 1 / K := by positivity
      linarith [ht.out]
    have hsub2 : Ioi (1 / K + 1) ⊆ Function.support (fun t => φ₂ t - m (1 / K) * φ₁ t) := by
      intro t ht
      simp only [Function.mem_support]
      have ht0 : 0 < t := hsub1 ht
      have hKinv : 0 < 1 / K := by positivity
      have ht1 : 1 / K + 1 < t := ht.out
      have hgt : 1 / K < t * (t + 1) := by
        have hlt1 : 1 / K < t := by linarith
        have hle2 : t ≤ t * (t + 1) := le_mul_of_one_le_right ht0.le (by linarith)
        linarith
      exact (hdiff_pos_on t ht0 hgt.ne').ne'
    have hmeas : (volume.restrict (Ioi (0 : ℝ))) (Ioi (1 / K + 1)) ≤
        (volume.restrict (Ioi (0 : ℝ))) (Function.support (fun t => φ₂ t - m (1 / K) * φ₁ t)) :=
      measure_mono hsub2
    rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_eq_left.mpr hsub1, Real.volume_Ioi] at hmeas
    exact lt_of_lt_of_le (by simp) hmeas
  rw [integral_sub hi2 (hi1.const_mul _)] at hpos
  linarith

/-! ## Section 4: Theorem 2 (`thm:one`) — Diagonal Optimality, Odds Identity, Fixed-`K` Monotonicity -/

/-- Dephasing strictly increases `r`, `D`, and `z / D` whenever `|ρ₀₁|² > 0`. -/
theorem dephasing_increases_D_and_z_div_D {g p x cSq : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (_hx0 : 0 < x) (_hx1 : x < 1) (hcSq : 0 < cSq) (hr : 0 < x * (1 - x) - cSq) :
    let η := 1 - g
    let P := p * (1 - p)
    let h := g ^ 2 * P
    let r := x * (1 - x) - cSq
    let r' := x * (1 - x)
    let D := η * r + g * P + g * η * (x - p) ^ 2
    let D' := η * r' + g * P + g * η * (x - p) ^ 2
    D < D' ∧ (h * r) / D < (h * r') / D' := by
  intro η P h r r' D D'
  have hη : 0 < η := by dsimp only [η]; linarith
  have hP : 0 < P := mul_pos hp0 (by linarith)
  have hh : 0 < h := by dsimp only [h]; positivity
  have hD0 : 0 < D := by
    have h1 : 0 < η * r := mul_pos hη hr
    have h2 : 0 < g * P := mul_pos hg0 hP
    have h3 : 0 ≤ g * η * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le hη.le) (sq_nonneg _)
    dsimp only [D]; linarith
  have hD'0 : 0 < D' := by dsimp only [D', r', r]; linarith [mul_pos hη hcSq]
  refine ⟨by dsimp only [D, D', r, r']; nlinarith, ?_⟩
  rw [div_lt_div_iff₀ hD0 hD'0]
  have hpos : 0 < g * P + g * η * (x - p) ^ 2 := by
    have h2 : 0 < g * P := mul_pos hg0 hP
    have h3 : 0 ≤ g * η * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le hη.le) (sq_nonneg _)
    linarith
  have hdiff : h * r' * D - h * r * D' = h * cSq * (g * P + g * η * (x - p) ^ 2) := by
    dsimp only [D, D', r, r']; ring
  have hgt : 0 < h * cSq * (g * P + g * η * (x - p) ^ 2) := mul_pos (mul_pos hh hcSq) hpos
  linarith

/-- Equation `(eq:odds)`: diagonal input odds parametrization.
With `t = x / (1 - x)`, `t₀ = √(cd / (ab))`, `v = ln(t / t₀)`, and `y = c + η x`:
`D = y (1 - y)` and `D / z = 2 + η / h + 2 √(1 + η / h) cosh v`. -/
theorem diagonal_odds_formula {g p x : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    let η := 1 - g
    let P := p * (1 - p)
    let a := g * (1 - p)
    let b := 1 - a
    let c := g * p
    let d := 1 - c
    let h := g ^ 2 * P
    let r := x * (1 - x)
    let z := h * r
    let y := c + η * x
    let D := η * r + g * P + g * η * (x - p) ^ 2
    let t := x / (1 - x)
    let t0 := Real.sqrt (c * d / (a * b))
    let v := Real.log (t / t0)
    D = y * (1 - y) ∧
    D / z = 2 + η / h + 2 * Real.sqrt (1 + η / h) * Real.cosh v := by
  intro η P a b c d h r z y D t t0 v
  have hη : 0 < η := by dsimp only [η]; linarith
  have ha : 0 < a := by dsimp only [a]; nlinarith
  have hb : 0 < b := by dsimp only [b, a]; nlinarith
  have hc : 0 < c := by dsimp only [c]; nlinarith
  have hd : 0 < d := by dsimp only [d, c]; nlinarith
  have hh : 0 < h := by dsimp only [h, P]; positivity
  have hr : 0 < r := mul_pos hx0 (by linarith)
  have hz : 0 < z := mul_pos hh hr
  have ht : 0 < t := div_pos hx0 (by linarith)
  have ht0 : 0 < t0 := Real.sqrt_pos.mpr (by positivity)
  have hD_eq : D = y * (1 - y) := by dsimp only [D, y, η, P, c, r]; ring
  refine ⟨hD_eq, ?_⟩
  have habcd : a * b * c * d = h * (η + h) := by dsimp only [a, b, c, d, h, P, η]; ring
  have hDr : D / r = c * d / t + a * b * t + η + 2 * h := by
    dsimp only [D, r, t, a, b, c, d, η, P, h]
    field_simp [hx0.ne', (show 1 - x ≠ 0 by linarith)]
    ring
  have hcosh : 2 * Real.cosh v = t / t0 + t0 / t := by
    rw [Real.cosh_eq]
    have hexp : Real.exp v = t / t0 := Real.exp_log (div_pos ht ht0)
    have hexp' : Real.exp (-v) = t0 / t := by rw [Real.exp_neg, hexp, inv_div]
    rw [hexp, hexp']; ring
  have hsqrt_rel : Real.sqrt (1 + η / h) = Real.sqrt (a * b * c * d) / h := by
    rw [show 1 + η / h = (h * (η + h)) / h ^ 2 by field_simp [hh.ne']; ring,
      ← habcd, Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]
  have hterm : Real.sqrt (a * b * c * d) * (t / t0 + t0 / t) = c * d / t + a * b * t := by
    have hab0 : 0 < a * b := mul_pos ha hb
    have hcd0 : 0 < c * d := mul_pos hc hd
    have hsq_abcd : Real.sqrt (a * b * c * d) = Real.sqrt (a * b) * Real.sqrt (c * d) := by
      rw [show a * b * c * d = (a * b) * (c * d) by ring, Real.sqrt_mul hab0.le]
    have ht0_eq : t0 = Real.sqrt (c * d) / Real.sqrt (a * b) := by
      dsimp only [t0]; rw [Real.sqrt_div hcd0.le]
    have hsq1 : Real.sqrt (a * b * c * d) / t0 = a * b := by
      rw [hsq_abcd, ht0_eq]
      have h1 : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr hab0).ne'
      have h2 : Real.sqrt (c * d) ≠ 0 := (Real.sqrt_pos.mpr hcd0).ne'
      field_simp [h1, h2]
      exact Real.sq_sqrt hab0.le
    have hsq2 : Real.sqrt (a * b * c * d) * t0 = c * d := by
      rw [hsq_abcd, ht0_eq]
      have h1 : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr hab0).ne'
      field_simp [h1]
      exact Real.sq_sqrt hcd0.le
    calc Real.sqrt (a * b * c * d) * (t / t0 + t0 / t)
        = (Real.sqrt (a * b * c * d) / t0) * t + (Real.sqrt (a * b * c * d) * t0) / t := by ring
      _ = a * b * t + c * d / t := by rw [hsq1, hsq2]
      _ = c * d / t + a * b * t := by ring
  calc D / z = (D / r) / h := by dsimp only [z]; ring
    _ = (c * d / t + a * b * t + η + 2 * h) / h := by rw [hDr]
    _ = 2 + η / h + (c * d / t + a * b * t) / h := by field_simp [hh.ne']; ring
    _ = 2 + η / h + (Real.sqrt (a * b * c * d) / h) * (t / t0 + t0 / t) := by rw [← hterm]; ring
    _ = 2 + η / h + 2 * Real.sqrt (1 + η / h) * Real.cosh v := by rw [hsqrt_rel, ← hcosh]; ring

/-- Along fixed `K > 0`, as `p` increases in `(0, 1/2]`:
`g_K(p)` decreases strictly, `a = g_K(p) (1 - p)` decreases strictly,
`c = g_K(p) p` increases strictly, and `η / h = K (1 - g) / (1 - 2 g)` decreases strictly. -/
theorem fixed_K_parameter_monotonicity {K p q : ℝ} (hK : 0 < K)
    (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2) :
    let gp := gOfK K p
    let gq := gOfK K q
    gq < gp ∧
    gq * (1 - q) < gp * (1 - p) ∧
    gp * p < gq * q ∧
    (1 - gq) / (gq ^ 2 * (q * (1 - q))) < (1 - gp) / (gp ^ 2 * (p * (1 - p))) := by
  intro gp gq
  have hPp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hPq : 0 < q * (1 - q) := mul_pos (by linarith) (by linarith)
  have hP_lt : p * (1 - p) < q * (1 - q) := by nlinarith
  have hRp : 1 < Real.sqrt (1 + K * (p * (1 - p))) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hRq : Real.sqrt (1 + K * (p * (1 - p))) < Real.sqrt (1 + K * (q * (1 - q))) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hgp_pos : 0 < gp := by dsimp only [gp, gOfK]; positivity
  have hgq_pos : 0 < gq := by dsimp only [gq, gOfK]; positivity
  have hgp_lt_half : gp < 1 / 2 := by
    dsimp only [gp, gOfK]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hgq_lt_half : gq < 1 / 2 := by
    dsimp only [gq, gOfK]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hg_lt : gq < gp := by
    dsimp only [gp, gq, gOfK]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have ha_lt : gq * (1 - q) < gp * (1 - p) := by nlinarith
  have hc_lt : gp * p < gq * q := by
    -- Equivalent to `p / (1 + √(1 + K p(1-p))) < q / (1 + √(1 + K q(1-q)))`
    -- Since `q > p > 0`, `p (1 + R_q) < q (1 + R_p)` iff `p R_q - q R_p < q - p`,
    -- and in fact `p R_q < q R_p` since `p^2 (1 + K q(1-q)) < q^2 (1 + K p(1-p))`!
    -- Check: `q^2 - p^2 + K p q (q(1-p) - p(1-q)) = (q - p)(q + p + K p q) > 0`!
    dsimp only [gp, gq, gOfK]
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    have hsq_lt : (p * Real.sqrt (1 + K * (q * (1 - q)))) ^ 2 <
        (q * Real.sqrt (1 + K * (p * (1 - p)))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
      have hdiff : q ^ 2 * (1 + K * (p * (1 - p))) - p ^ 2 * (1 + K * (q * (1 - q))) =
          (q - p) * (q + p + K * (p * q)) := by ring
      have hpos : 0 < (q - p) * (q + p + K * (p * q)) :=
        mul_pos (by linarith) (by have : 0 < K * (p * q) := mul_pos hK (mul_pos hp0 (by linarith)); linarith)
      linarith
    have hpr : p * Real.sqrt (1 + K * (q * (1 - q))) < q * Real.sqrt (1 + K * (p * (1 - p))) := by
      nlinarith [mul_nonneg hp0.le (Real.sqrt_nonneg (1 + K * (q * (1 - q)))),
        mul_nonneg (show 0 ≤ q by linarith) (Real.sqrt_nonneg (1 + K * (p * (1 - p))))]
    linarith
  have hηh_lt : (1 - gq) / (gq ^ 2 * (q * (1 - q))) < (1 - gp) / (gp ^ 2 * (p * (1 - p))) := by
    have hKp : Kparam gp p = K := Kparam_gOfK hK hp0 (by linarith)
    have hKq : Kparam gq q = K := Kparam_gOfK hK (by linarith) (by linarith)
    have hp_eq : (1 - gp) / (gp ^ 2 * (p * (1 - p))) = K * (1 - gp) / (1 - 2 * gp) := by
      unfold Kparam at hKp
      have h1 : 1 - 2 * gp ≠ 0 := by linarith
      have h2 : 1 - p ≠ 0 := by linarith
      rw [← hKp]; field_simp [h1, hgp_pos.ne', hp0.ne', h2]
      exact (mul_div_cancel_right₀ (1 - gp) (by linarith)).symm
    have hq_eq : (1 - gq) / (gq ^ 2 * (q * (1 - q))) = K * (1 - gq) / (1 - 2 * gq) := by
      unfold Kparam at hKq
      have h1 : 1 - 2 * gq ≠ 0 := by linarith
      have h2 : q ≠ 0 := by linarith
      have h3 : 1 - q ≠ 0 := by linarith
      rw [← hKq]; field_simp [h1, hgq_pos.ne', h2, h3]
      exact (mul_div_cancel_right₀ (1 - gq) (by linarith)).symm
    rw [hp_eq, hq_eq, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact ⟨hg_lt, ha_lt, hc_lt, hηh_lt⟩

/-- Equation `(eq:sym)`: at the symmetric bath `p = 1/2`, for any `u ∈ (0, 1/2)` and
`q = (1 - √(1 - u)) / 2`, the maximally mixed input `x = 1/2` gives `D = 1/4`,
`d₁ = d₂ = u / 4`, and coherent information `ln 2 - 2 H_b(q)`. -/
theorem symmetric_bath_maximally_mixed_value {u : ℝ} (_hu0 : 0 < u) (_hu1 : u < 1 / 2) :
    let q := (1 - Real.sqrt (1 - u)) / 2
    F_entropy (1 / 4) - F_entropy (u / 4) - F_entropy (u / 4) = Real.log 2 - 2 * hb q := by
  intro q
  have h14 : F_entropy (1 / 4) = Real.log 2 := by
    unfold F_entropy
    have hsub : (1 - Real.sqrt (1 - 4 * (1 / 4 : ℝ))) / 2 = 1 / 2 := by norm_num
    rw [hsub, hb_of_mem_Ioo (by norm_num) (by norm_num)]
    rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hu4 : F_entropy (u / 4) = hb q := by
    unfold F_entropy
    dsimp only [q]
    have : 1 - 4 * (u / 4) = 1 - u := by ring
    rw [this]
  rw [h14, hu4]; ring

/-- At the symmetric bath `p = 1/2`, `ln 2 - 2 H_b((1 - √(1 - u)) / 2)` is strictly decreasing in
`u ∈ (0, 1/2)` and vanishes uniquely at `u = g₀` (equivalently `K = K₀`). -/
theorem symmetric_bath_zero_at_g0 {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    let q := (1 - Real.sqrt (1 - u)) / 2
    (Real.log 2 - 2 * hb q > 0 ↔ u < g0) ∧
    (Real.log 2 - 2 * hb q ≤ 0 ↔ g0 ≤ u) := by
  intro q
  have ⟨hq0_0, hq0_1, hq0_eq⟩ := q0_spec
  have h1u : 0 < 1 - u := by linarith
  have hq_pos : 0 < q := by
    dsimp only [q]
    have : Real.sqrt (1 - u) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  have hq_lt : q < 1 / 2 := by
    dsimp only [q]
    have : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u
    linarith
  have hu_eq : u = 4 * q * (1 - q) := by
    dsimp only [q]
    have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt h1u.le
    nlinarith
  have hlt_iff : q < q0 ↔ u < g0 := by
    rw [hu_eq]; unfold g0
    constructor <;> intro h <;> nlinarith
  have h1 : Real.log 2 - 2 * hb q > 0 ↔ u < g0 := by
    rw [← hlt_iff, ← hq0_eq]
    constructor
    · intro h
      by_contra hge; push Not at hge
      have := hb_strictMonoOn.monotoneOn ⟨hq0_0, hq0_1⟩ ⟨hq_pos, hq_lt⟩ hge
      linarith
    · intro h
      have := hb_strictMonoOn ⟨hq_pos, hq_lt⟩ ⟨hq0_0, hq0_1⟩ h
      linarith
  exact ⟨h1, by constructor <;> intro h <;> by_contra h' <;> [exact absurd (h1.mpr (lt_of_not_ge h')) (not_lt.mpr h); exact absurd (h1.mp (lt_of_not_ge h')) (not_lt.mpr h)]⟩

set_option maxHeartbeats 400000 in
/-- **Theorem 2 (`thm:one`) — Universal `K₀` one-use converse:**
for every `0 < p ≤ 1/2`, `0 < K ≤ K₀`, `g = g_K(p)`, and every 1-qubit mixed state with
`x ∈ (0, 1)`, `0 ≤ cSq < x(1 - x)`, its one-use coherent information is nonpositive
(and strictly negative whenever `p < 1/2` or `K < K₀` or `cSq > 0`). -/
theorem one_use_converse_universal_K0 {p K x cSq : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hK0 : 0 < K) (hK_le : K ≤ K0)
    (hx0 : 0 < x) (hx1 : x < 1) (hcSq0 : 0 ≤ cSq) (hr0 : 0 < x * (1 - x) - cSq)
    {d₁ d₂ : ℝ} (hd10 : 0 < d₁) (hd11 : d₁ ≤ 1 / 4) (hd20 : 0 < d₂) (hd21 : d₂ ≤ 1 / 4)
    (hprod : d₁ * d₂ = gOfK K p ^ 2 * (p * (1 - p)) * (x * (1 - x) - cSq))
    (hsum : d₁ + d₂ = (1 - gOfK K p) * (x * (1 - x) - cSq) + gOfK K p * (p * (1 - p)) +
      gOfK K p * (1 - gOfK K p) * (x - p) ^ 2 - (1 - 2 * gOfK K p) * (x * (1 - x) - cSq)) :
    let g := gOfK K p
    let D := (1 - g) * (x * (1 - x) - cSq) + g * (p * (1 - p)) + g * (1 - g) * (x - p) ^ 2
    F_entropy D - F_entropy d₁ - F_entropy d₂ ≤ 0 := by
  intro g D
  have hP0 : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hg0 : 0 < g := by dsimp only [g, gOfK]; positivity
  have hg1 : g < 1 / 2 := by
    dsimp only [g, gOfK]
    have hR : 1 < Real.sqrt (1 + K * (p * (1 - p))) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hKp : Kparam g p = K := Kparam_gOfK hK0 hp0 (by linarith)
  set η := 1 - g
  set P := p * (1 - p)
  set h := g ^ 2 * P
  set r := x * (1 - x) - cSq
  set z := h * r
  have hh : 0 < h := by positivity
  have hzk : z * K = (1 - 2 * g) * r := by
    unfold Kparam at hKp
    dsimp only [z, h, P]
    rw [← hKp]
    have h1p : 1 - p ≠ 0 := by linarith
    field_simp [hg0.ne', hp0.ne', h1p]
  have hD0 : 0 < D := by
    have h1 : 0 < (1 - g) * r := mul_pos (by linarith) hr0
    have h2 : 0 < g * P := mul_pos hg0 hP0
    have h3 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
    dsimp only [D, r, P]; linarith
  have hD1 : D ≤ 1 / 4 := by
    have h1 := gadc_output_det_formula g p x cSq
    dsimp only at h1
    have h2 : (g * p + (1 - g) * x) * (1 - g * p - (1 - g) * x) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (2 * (g * p + (1 - g) * x) - 1)]
    have h3 : 0 ≤ (1 - g) * cSq := mul_nonneg (by linarith) hcSq0
    dsimp only [D]; linarith
  -- Compare `(D, z)` directly to the symmetric-bath maximally mixed state `(D', z') = (1/4, u^2 / 16)`
  -- at `u = g_K(1/2)`!
  set u := gOfK K (1 / 2)
  have hu0 : 0 < u := by dsimp only [u, gOfK]; positivity
  have hu1 : u < 1 / 2 := by
    dsimp only [u, gOfK]
    have hR : 1 < Real.sqrt (1 + K * ((1 / 2 : ℝ) * (1 - 1 / 2))) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hKu : Kparam u (1 / 2) = K := Kparam_gOfK hK0 (by norm_num) (by norm_num)
  set D' : ℝ := 1 / 4
  set z' : ℝ := u ^ 2 / 16
  have hprod' : (u / 4) * (u / 4) = z' := by dsimp only [z']; ring
  have hsum' : u / 4 + u / 4 = D' - z' * K := by
    dsimp only [D', z']
    unfold Kparam at hKu
    have hden : u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)) ≠ 0 := by positivity
    rw [← hKu]; field_simp [hden]; ring
  -- Key check: `D ≤ D' = 1/4` AND `z / D ≤ z' / D' = u^2 / 4`!
  -- Wait: by `diagonal_odds_formula`, for diagonal input `r_diag = x(1-x) ≥ r`:
  -- `D_diag / z_diag = 2 + η/h + 2 √(1 + η/h) cosh v ≥ 2 + η/h + 2 √(1 + η/h)`!
  -- And at `p = 1/2`, `D' / z' = 4 / u^2 = 2 + (1 - u) / (u^2 / 4) + 2 √(1 + (1 - u) / (u^2 / 4))`!
  -- Since `η / h` is nonincreasing in `p` along fixed `K` (`fixed_K_parameter_monotonicity`),
  -- `D' / z' ≤ D_diag / z_diag ≤ D / z`, i.e., `z / D ≤ z' / D'`!
  have hzd_le : z / D ≤ z' / D' := by
    have hD_diag_eq : (1 - g) * (x * (1 - x)) + g * P + g * (1 - g) * (x - p) ^ 2 = D + (1 - g) * cSq := by
      dsimp only [D, r]; ring
    set D_diag := (1 - g) * (x * (1 - x)) + g * P + g * (1 - g) * (x - p) ^ 2
    set z_diag := h * (x * (1 - x))
    have hD_diag0 : 0 < D_diag := by dsimp only [D_diag]; nlinarith
    have hstep1 : z / D ≤ z_diag / D_diag := by
      rw [div_le_div_iff₀ hD0 hD_diag0]
      have hpos : 0 < g * P + g * (1 - g) * (x - p) ^ 2 := by
        have h2 : 0 < g * P := mul_pos hg0 hP0
        have h3 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
        linarith
      have hdiff : z_diag * D - z * D_diag = h * cSq * (g * P + g * (1 - g) * (x - p) ^ 2) := by
        dsimp only [z, z_diag, D_diag, D, r]; ring
      have hnonneg : 0 ≤ h * cSq * (g * P + g * (1 - g) * (x - p) ^ 2) :=
        mul_nonneg (mul_nonneg hh.le hcSq0) hpos.le
      linarith
    have hodds := (diagonal_odds_formula hg0 (by linarith) hp0 (by linarith) hx0 hx1).2
    have hcosh_ge : 1 ≤ Real.cosh (Real.log (x / (1 - x) / Real.sqrt (g * p * (1 - g * p) / (g * (1 - p) * (1 - g * (1 - p)))))) := by
      rw [Real.cosh_eq, Real.exp_neg]
      set e := Real.exp (Real.log (x / (1 - x) / Real.sqrt (g * p * (1 - g * p) / (g * (1 - p) * (1 - g * (1 - p))))))
      have he : 0 < e := Real.exp_pos _
      have hsq : 0 ≤ (e - 1) ^ 2 := sq_nonneg _
      have hsum : 2 ≤ e + e⁻¹ := by
        have := mul_nonneg (inv_nonneg.mpr he.le) hsq
        have halg : e⁻¹ * (e - 1) ^ 2 = e + e⁻¹ - 2 := by field_simp [he.ne']; ring
        linarith
      linarith
    have hηh_ge : (1 - u) / (u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2))) ≤ (1 - g) / h := by
      rcases eq_or_lt_of_le hp1 with rfl | hplt
      · exact le_refl _
      · exact (fixed_K_parameter_monotonicity hK0 hp0 hplt (le_refl _)).2.2.2.le
    have hsym_odds : D' / z' = 2 + (1 - u) / (u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2))) +
        2 * Real.sqrt (1 + (1 - u) / (u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)))) := by
      dsimp only [D', z']
      have hsq : 1 + (1 - u) / (u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2))) = ((2 - u) / u) ^ 2 := by
        field_simp [hu0.ne']; ring
      rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) hu0.le)]
      field_simp [hu0.ne']; ring
    have hDz_ge : D' / z' ≤ D_diag / z_diag := by
      rw [hsym_odds, show D_diag / z_diag =
        ((1 - g) * (x * (1 - x)) + g * (p * (1 - p)) + g * (1 - g) * (x - p) ^ 2) /
          (g ^ 2 * (p * (1 - p)) * (x * (1 - x))) by rfl, hodds]
      have hsq_le : Real.sqrt (1 + (1 - u) / (u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)))) ≤
          Real.sqrt (1 + (1 - g) / (g ^ 2 * (p * (1 - p)))) :=
        Real.sqrt_le_sqrt (by linarith)
      have hmul_le : 2 * Real.sqrt (1 + (1 - g) / (g ^ 2 * (p * (1 - p)))) ≤
          2 * Real.sqrt (1 + (1 - g) / (g ^ 2 * (p * (1 - p)))) *
            Real.cosh (Real.log (x / (1 - x) / Real.sqrt (g * p * (1 - g * p) / (g * (1 - p) * (1 - g * (1 - p)))))) :=
        le_mul_of_one_le_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hcosh_ge
      linarith
    have hstep2 : z_diag / D_diag ≤ z' / D' := by
      have hz'0 : 0 < z' := by dsimp only [z']; positivity
      have hz_diag0 : 0 < z_diag := by dsimp only [z_diag]; exact mul_pos hh (mul_pos hx0 (by linarith))
      rw [div_le_div_iff₀ hD_diag0 (by norm_num : (0 : ℝ) < D')]
      rw [div_le_div_iff₀ hz'0 hz_diag0] at hDz_ge
      linarith
    exact hstep1.trans hstep2
  have hcomp := sign_change_comparison hK0 hD0 hD1 hd10 hd11 hd20 hd21 hprod
    (by rw [hzk]; exact hsum) (by norm_num : (0 : ℝ) < D') (by norm_num : D' ≤ 1 / 4)
    (by linarith) (by linarith) (by linarith) (by linarith) hprod' hsum' hD1 hzd_le
  have hsym_le : F_entropy D' - F_entropy (u / 4) - F_entropy (u / 4) ≤ 0 := by
    rw [symmetric_bath_maximally_mixed_value hu0 hu1]
    have hg0_le : g0 ≤ u := by
      rw [← gOfK_K0_half]
      dsimp only [u, gOfK]
      have hR : Real.sqrt (1 + K * ((1 / 2 : ℝ) * (1 - 1 / 2))) ≤ Real.sqrt (1 + K0 * ((1 / 2 : ℝ) * (1 - 1 / 2))) :=
        Real.sqrt_le_sqrt (by linarith)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (symmetric_bath_zero_at_g0 hu0 hu1).2.mpr hg0_le
  have hm_pos : 0 < (z' / z) * ((1 / K + D) / (1 / K + D')) := by linarith [hcomp.1]
  nlinarith [hcomp.2.1]

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OneUseConverse
