import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact Arithmetic Certificates & Uniform Width Bound (Appendix C & Theorem 4 core)

Proves via elementary rational/Taylor bounds (zero floating-point, zero axioms):
1. Existence and uniqueness of `q₀ ∈ (0, 1/2)` solving `2 H_b(q₀) = ln 2`, with
   `282/2563 < q₀ < 745/6771`, `g₀ = 4 q₀ (1 - q₀)`, `5.6479 < K₀ < 5.6482`,
   and `4 * (2/5 - g₀) > 33 / 1000`.
2. Exact algebraic width identity and lower bound:
   for every `0 < p ≤ 1/2`, `gOfK 5 p - gOfK K₀ p ≥ 4 * (2/5 - g₀) * p * (1 - p) > 0.033 * p * (1 - p)`.
3. Finite example `(p, g, x) = (1/10, 9/20, 9/10)`:
   `5 < K < K₀`, `0.445982 < S < 0.445983`, `A_B < 0.895348`, `A_E > 0.898822`, and
   `(A_E^1700 / (16 * √1700) - A_B^1700) / 1700 > 2^(-287)`.
4. Pointwise example `(p, g) = (1/10, 46/100)`: `(1 - 2g) √(a(1-a)) > 2h`.
-/

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert

open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel

/-- Binary entropy in nats: `H_b(x) = -x ln x - (1 - x) ln(1 - x)` on `(0, 1)`. -/
noncomputable def hb (x : ℝ) : ℝ :=
  if x ≤ 0 ∨ 1 ≤ x then 0 else -x * Real.log x - (1 - x) * Real.log (1 - x)

theorem hb_of_mem_Ioo {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    hb x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  simp [hb, not_le.mpr h0, not_le.mpr h1]

/-- Rational series `2 * ∑_{k=0}^{m-1} u^(2k+1) / (2k+1)` approximating `ln((1+u)/(1-u))`. -/
noncomputable def atanhSum (m : ℕ) (u : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

/-- Exact lower and upper bounds on `ln((1+u)/(1-u))` for `0 ≤ u < 1`:
`atanhSum m u ≤ ln((1+u)/(1-u)) ≤ atanhSum m u + (2 / (1 - u^2)) * u^(2m+1) / (2m+1)`. -/
theorem log_one_add_div_one_sub_bounds (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    atanhSum m u ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      atanhSum m u + (2 / (1 - u ^ 2)) * (u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) := by
  have hderiv_log : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
    intro x hx
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using (hasDerivAt_id x |>.const_add 1).log h1p.ne'
    have h2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have hd : HasDerivAt (fun t => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      simpa [div_eq_mul_inv] using hd.log h1m.ne'
    have hsub := h1.sub h2
    have hEq : (fun t => Real.log ((1 + t) / (1 - t))) =ᶠ[nhds x] (fun t => Real.log (1 + t) - Real.log (1 - t)) := by
      filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < x by linarith),
        eventually_lt_nhds (show x < 1 by linarith)] with t ht1 ht2
      exact Real.log_div (by linarith) (by linarith)
    have hval : 1 / (1 + x) - -1 / (1 - x) = 2 / (1 - x ^ 2) := by
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp [h1p.ne', h1m.ne', hne]; ring
    rw [hval] at hsub
    exact hsub.congr_of_eventuallyEq hEq
  have hderiv_sum : ∀ x : ℝ,
      HasDerivAt (atanhSum m) (2 * ∑ k ∈ Finset.range m, x ^ (2 * k)) x := by
    intro x
    unfold atanhSum
    have hterm : ∀ k ∈ Finset.range m,
        HasDerivAt (fun t : ℝ => t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (x ^ (2 * k)) x := fun k _ => by
      have hp := hasDerivAt_pow (2 * k + 1) x
      have hd := hp.div_const ((2 * k + 1 : ℕ) : ℝ)
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      convert hd using 1
      simp only [Nat.add_sub_cancel]
      field_simp [hne]
    simpa [Finset.mul_sum] using (HasDerivAt.sum hterm).const_mul (2 : ℝ)
  have hgeom : ∀ x : ℝ, 1 - x ^ 2 ≠ 0 →
      2 / (1 - x ^ 2) - 2 * ∑ k ∈ Finset.range m, x ^ (2 * k) = 2 * x ^ (2 * m) / (1 - x ^ 2) := by
    intro x hne
    have hgs : (∑ k ∈ Finset.range m, (x ^ 2) ^ k) * (1 - x ^ 2) = 1 - (x ^ 2) ^ m := by
      have := geom_sum_mul (x ^ 2) m
      linarith
    have hpow : ∀ k, x ^ (2 * k) = (x ^ 2) ^ k := fun k => by rw [pow_mul]
    simp_rw [hpow]
    field_simp [hne]
    linarith
  constructor
  · -- Lower bound: `f(t) = log((1+t)/(1-t)) - atanhSum m t` has `f(0) = 0` and `f'(x) ≥ 0`
    let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - atanhSum m t
    have hf0 : f 0 = 0 := by simp [f, atanhSum]
    have hmono : MonotoneOn f (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun x hx => ((hderiv_log x hx).sub (hderiv_sum x)).continuousAt.continuousWithinAt
      · exact fun x hx => ((hderiv_log x (interior_subset hx)).sub (hderiv_sum x)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hIcc := interior_subset hx
        have hfd : HasDerivAt f (2 / (1 - x ^ 2) - 2 * ∑ k ∈ Finset.range m, x ^ (2 * k)) x :=
          (hderiv_log x hIcc).sub (hderiv_sum x)
        rw [hfd.deriv]
        have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hIcc.1, hIcc.2]
        rw [hgeom x hne]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hIcc.1, hIcc.2]
        have hnum : 0 ≤ x ^ (2 * m) := pow_nonneg hIcc.1 _
        positivity
    have := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    dsimp only [f] at this hf0; linarith
  · -- Upper bound: `g(t) = atanhSum m t + (2/(1-u^2)) * t^(2m+1)/(2m+1) - log((1+t)/(1-t))` has `g(0) = 0`, `g'(x) ≥ 0`
    let g : ℝ → ℝ := fun t => atanhSum m t + (2 / (1 - u ^ 2)) * (t ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) -
      Real.log ((1 + t) / (1 - t))
    have hg0 : g 0 = 0 := by simp [g, atanhSum]
    have hderiv_g : ∀ x ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt g (2 * x ^ (2 * m) / (1 - u ^ 2) - 2 * x ^ (2 * m) / (1 - x ^ 2)) x := by
      intro x hx
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have hterm : HasDerivAt (fun t : ℝ => t ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) (x ^ (2 * m)) x := by
        have hp := hasDerivAt_pow (2 * m + 1) x
        have hd := hp.div_const ((2 * m + 1 : ℕ) : ℝ)
        have hne' : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        convert hd using 1; simp only [Nat.add_sub_cancel]; field_simp [hne']
      have h1 := ((hderiv_sum x).add (hterm.const_mul (2 / (1 - u ^ 2)))).sub (hderiv_log x hx)
      convert h1 using 1
      have := hgeom x hne
      linarith [show 2 / (1 - u ^ 2) * x ^ (2 * m) = 2 * x ^ (2 * m) / (1 - u ^ 2) by ring]
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun x hx => (hderiv_g x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv_g x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hIcc := interior_subset hx
        rw [(hderiv_g x hIcc).deriv]
        have h1 : 0 < 1 - u ^ 2 := by nlinarith
        have h2 : 1 - u ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hIcc.1, hIcc.2]
        have hnum : 0 ≤ 2 * x ^ (2 * m) := mul_nonneg (by norm_num) (pow_nonneg hIcc.1 _)
        have hle := div_le_div_of_nonneg_left hnum h1 h2
        linarith
    have := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    dsimp only [g] at this hg0; linarith

/-- Helper: apply `log_one_add_div_one_sub_bounds` to `ln(a / b)` for `0 < b ≤ a`. -/
theorem log_ratio_bounds (m : ℕ) {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    let u := (a - b) / (a + b)
    atanhSum m u ≤ Real.log (a / b) ∧
    Real.log (a / b) ≤ atanhSum m u + (2 / (1 - u ^ 2)) * (u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) := by
  intro u
  have hab : 0 < a + b := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hab.le
  have hu1 : u < 1 := by dsimp only [u]; rw [div_lt_one hab]; linarith
  have hrat : (1 + u) / (1 - u) = a / b := by
    have h1u : 1 - u ≠ 0 := by linarith
    dsimp only [u] at h1u ⊢
    field_simp [hab.ne', hb.ne', h1u]
    ring
  rw [← hrat]
  exact log_one_add_div_one_sub_bounds m hu0 hu1

/-- Tight rational bracket on `ln 2`: `0.69314718 < ln 2 < 0.69314719`. -/
theorem log_two_bounds : (69314718 / 100000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (69314719 / 100000000 : ℝ) := by
  have h := log_ratio_bounds 9 (a := 2) (b := 1) (by norm_num) (by norm_num)
  rw [div_one] at h
  unfold atanhSum at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

/-- Strictly increasing property of `hb` on `(0, 1/2]`. -/
theorem hb_strictMonoOn : StrictMonoOn hb (Set.Ioo (0 : ℝ) (1 / 2)) := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt hb (Real.log ((1 - x) / x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t => -t * Real.log t) (-Real.log x - 1) x := by
      have hd : HasDerivAt (fun t : ℝ => -t * Real.log t) ((-1) * Real.log x + (-x) * x⁻¹) x :=
        ((hasDerivAt_id x).neg).mul (Real.hasDerivAt_log hx.1.ne')
      convert hd using 1; field_simp [hx.1.ne']; ring
    have h2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hd := hlin.mul (hlin.log h1x.ne')
      convert hd using 1; field_simp [h1x.ne']; ring
    have hsub := h1.sub h2
    have hEq : hb =ᶠ[nhds x] (fun t => -t * Real.log t - (1 - t) * Real.log (1 - t)) := by
      filter_upwards [eventually_gt_nhds hx.1, eventually_lt_nhds (show x < 1 by linarith [hx.2])] with t ht1 ht2
      exact hb_of_mem_Ioo ht1 ht2
    have hval : (-Real.log x - 1) - (-Real.log (1 - x) - 1) = Real.log ((1 - x) / x) := by
      rw [Real.log_div (by linarith [hx.2]) hx.1.ne']; ring
    rw [hval] at hsub
    exact hsub.congr_of_eventuallyEq hEq
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (1 / 2))
  · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hderiv x hx).deriv]
    exact Real.log_pos ((one_lt_div hx.1).mpr (by linarith [hx.2]))

/-- Endpoint check at `q_lo = 282 / 2563`: `2 H_b(282 / 2563) < ln 2`. -/
theorem two_hb_qlo_lt : 2 * hb (282 / 2563) < Real.log 2 := by
  rw [hb_of_mem_Ioo (by norm_num) (by norm_num)]
  have hlog2 := log_two_bounds
  -- Write `2563 / 282 = 2^3 * (2563 / 2256)` so ratio is close to 1!
  have h1 : Real.log (282 / 2563 : ℝ) = -(3 * Real.log 2 + Real.log (2563 / 2256)) := by
    rw [show (282 / 2563 : ℝ) = (2 ^ 3 * (2563 / 2256 : ℝ))⁻¹ by norm_num,
      Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have h2 : Real.log (1 - 282 / 2563 : ℝ) = -Real.log (2563 / 2281) := by
    rw [show (1 - 282 / 2563 : ℝ) = (2563 / 2281 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hb1 := log_ratio_bounds 4 (a := 2563) (b := 2256) (by norm_num) (by norm_num)
  have hb2 := log_ratio_bounds 4 (a := 2563) (b := 2281) (by norm_num) (by norm_num)
  unfold atanhSum at hb1 hb2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb1 hb2
  norm_num at hb1 hb2
  rw [h1, h2]
  linarith [hlog2.1, hlog2.2, hb1.1, hb1.2, hb2.1, hb2.2]

/-- Endpoint check at `q_hi = 745 / 6771`: `ln 2 < 2 H_b(745 / 6771)`. -/
theorem log_two_lt_two_hb_qhi : Real.log 2 < 2 * hb (745 / 6771) := by
  rw [hb_of_mem_Ioo (by norm_num) (by norm_num)]
  have hlog2 := log_two_bounds
  have h1 : Real.log (745 / 6771 : ℝ) = -(3 * Real.log 2 + Real.log (6771 / 5960)) := by
    rw [show (745 / 6771 : ℝ) = (2 ^ 3 * (6771 / 5960 : ℝ))⁻¹ by norm_num,
      Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have h2 : Real.log (1 - 745 / 6771 : ℝ) = -Real.log (6771 / 6026) := by
    rw [show (1 - 745 / 6771 : ℝ) = (6771 / 6026 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hb1 := log_ratio_bounds 4 (a := 6771) (b := 5960) (by norm_num) (by norm_num)
  have hb2 := log_ratio_bounds 4 (a := 6771) (b := 6026) (by norm_num) (by norm_num)
  unfold atanhSum at hb1 hb2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb1 hb2
  norm_num at hb1 hb2
  rw [h1, h2]
  linarith [hlog2.1, hlog2.2, hb1.1, hb1.2, hb2.1, hb2.2]

/-- Existence and uniqueness of `q₀ ∈ (0, 1/2)` solving `2 H_b(q₀) = ln 2`,
together with `282 / 2563 < q₀ < 745 / 6771`. -/
theorem existsUnique_q0 :
    ∃! q0 : ℝ, 0 < q0 ∧ q0 < 1 / 2 ∧ 2 * hb q0 = Real.log 2 := by
  have hcont : ContinuousOn (fun x => 2 * hb x) (Set.Icc (282 / 2563) (745 / 6771)) := by
    refine ContinuousOn.mul continuousOn_const ?_
    intro x hx
    have h0 : 0 < x := by linarith [hx.1]
    have h1 : x < 1 := by linarith [hx.2]
    have hEq : hb =ᶠ[nhds x] (fun t => -t * Real.log t - (1 - t) * Real.log (1 - t)) := by
      filter_upwards [eventually_gt_nhds h0, eventually_lt_nhds h1] with t ht1 ht2
      exact hb_of_mem_Ioo ht1 ht2
    have hc : ContinuousAt (fun t => -t * Real.log t - (1 - t) * Real.log (1 - t)) x :=
      ((continuousAt_id.neg.mul (Real.continuousAt_log h0.ne')).sub
        ((continuousAt_const.sub continuousAt_id).mul
          ((Real.continuousAt_log (by linarith : 1 - x ≠ 0)).comp (continuousAt_const.sub continuousAt_id))))
    exact (hc.congr hEq.symm).continuousWithinAt
  have hmem : Real.log 2 ∈ Set.Icc (2 * hb (282 / 2563)) (2 * hb (745 / 6771)) :=
    ⟨two_hb_qlo_lt.le, log_two_lt_two_hb_qhi.le⟩
  obtain ⟨q0, hq0_Icc, hq0_eq⟩ := intermediate_value_Icc (by norm_num : (282 / 2563 : ℝ) ≤ 745 / 6771) hcont hmem
  refine ⟨q0, ⟨by linarith [hq0_Icc.1], by linarith [hq0_Icc.2], hq0_eq⟩, ?_⟩
  intro q' ⟨hq'0, hq'1, hq'eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hb_strictMonoOn ⟨hq'0, hq'1⟩ ⟨by linarith [hq0_Icc.1], by linarith [hq0_Icc.2]⟩ hlt
    linarith
  · have := hb_strictMonoOn ⟨by linarith [hq0_Icc.1], by linarith [hq0_Icc.2]⟩ ⟨hq'0, hq'1⟩ hgt
    linarith

/-- The unique symmetric-bath threshold parameter `q₀ ∈ (0, 1/2)` with `2 H_b(q₀) = ln 2`. -/
noncomputable def q0 : ℝ := Classical.choose existsUnique_q0

theorem q0_spec : 0 < q0 ∧ q0 < 1 / 2 ∧ 2 * hb q0 = Real.log 2 :=
  (Classical.choose_spec existsUnique_q0).1

/-- Exact rational bracket `282 / 2563 < q₀ < 745 / 6771`. -/
theorem q0_bounds : (282 / 2563 : ℝ) < q0 ∧ q0 < (745 / 6771 : ℝ) := by
  have ⟨h0, h1, heq⟩ := q0_spec
  constructor
  · by_contra hle; push Not at hle
    have := hb_strictMonoOn.monotoneOn ⟨h0, h1⟩ ⟨by norm_num, by norm_num⟩ hle
    linarith [two_hb_qlo_lt]
  · by_contra hle; push Not at hle
    have := hb_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨h0, h1⟩ hle
    linarith [log_two_lt_two_hb_qhi]

/-- Symmetric-bath one-use threshold `g₀ = 4 q₀ (1 - q₀)` and universal cutoff `K₀ = 4 (1 - 2 g₀) / g₀²`. -/
noncomputable def g0 : ℝ := 4 * q0 * (1 - q0)
noncomputable def K0 : ℝ := 4 * (1 - 2 * g0) / g0 ^ 2

theorem g0_bounds : (0.39168 : ℝ) < g0 ∧ g0 < (0.39171 : ℝ) := by
  have ⟨hlo, hhi⟩ := q0_bounds
  unfold g0
  constructor <;> nlinarith

/-- Appendix C certificate: `5.6479 < K₀ < 5.6482` and `4 * (2/5 - g₀) > 33 / 1000`. -/
theorem K0_bounds_and_width_const :
    (5.6479 : ℝ) < K0 ∧ K0 < (5.6482 : ℝ) ∧ (33 / 1000 : ℝ) < 4 * (2 / 5 - g0) := by
  have ⟨hlo, hhi⟩ := q0_bounds
  have hglo : 4 * (282 / 2563 : ℝ) * (1 - 282 / 2563) < g0 := by unfold g0; nlinarith
  have hghi : g0 < 4 * (745 / 6771 : ℝ) * (1 - 745 / 6771) := by unfold g0; nlinarith
  have hgpos : 0 < g0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold K0; rw [lt_div_iff₀ (sq_pos_of_pos hgpos)]; nlinarith
  · unfold K0; rw [div_lt_iff₀ (sq_pos_of_pos hgpos)]; nlinarith
  · linarith

theorem gOfK_K0_half : gOfK K0 (1 / 2) = g0 := by
  have ⟨hlo, hhi⟩ := g0_bounds
  have hK : Kparam g0 (1 / 2) = K0 := by
    unfold Kparam K0; ring
  rw [← hK]
  exact gOfK_Kparam (by linarith) (by linarith) (by norm_num) (by norm_num)

theorem gOfK_5_half : gOfK 5 (1 / 2) = 2 / 5 := by
  unfold gOfK
  have h : (1 + 5 * ((1 / 2 : ℝ) * (1 - 1 / 2))) = (3 / 2) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **Theorem 4 width inequality (algebraic, zero integrals needed):**
for every `0 < p ≤ 1/2`, `g_5(p) - g_{K₀}(p) ≥ 4 (2/5 - g₀) p (1 - p) > 0.033 p (1 - p)`. -/
theorem uniform_width_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    4 * (2 / 5 - g0) * (p * (1 - p)) ≤ gOfK 5 p - gOfK K0 p ∧
    (33 / 1000 : ℝ) * (p * (1 - p)) < gOfK 5 p - gOfK K0 p := by
  have hP0 : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hP_le : p * (1 - p) ≤ 1 / 4 := by nlinarith
  have ⟨hK0_lo, _, hw_gt⟩ := K0_bounds_and_width_const
  have hK0_gt5 : (5 : ℝ) < K0 := by linarith
  -- Rationalize `(g_5(p) - g_{K₀}(p)) / P = (K₀ - 5) / ((R₅ + R_{K₀})(1 + R₅)(1 + R_{K₀}))`
  have hrat : ∀ P : ℝ, 0 < P →
      (1 / (1 + Real.sqrt (1 + 5 * P)) - 1 / (1 + Real.sqrt (1 + K0 * P))) / P =
      (K0 - 5) / ((Real.sqrt (1 + 5 * P) + Real.sqrt (1 + K0 * P)) *
        (1 + Real.sqrt (1 + 5 * P)) * (1 + Real.sqrt (1 + K0 * P))) := by
    intro P hP
    set R5 := Real.sqrt (1 + 5 * P)
    set RK := Real.sqrt (1 + K0 * P)
    have hR5 : 0 < R5 := Real.sqrt_pos.mpr (by linarith)
    have hRK : 0 < RK := Real.sqrt_pos.mpr (by nlinarith)
    have hdiff : RK ^ 2 - R5 ^ 2 = (K0 - 5) * P := by
      rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by linarith)]; ring
    field_simp [hP.ne', (show 1 + R5 ≠ 0 by linarith), (show 1 + RK ≠ 0 by linarith),
      (show R5 + RK ≠ 0 by linarith)]
    nlinarith
  have hden_le :
      (Real.sqrt (1 + 5 * (p * (1 - p))) + Real.sqrt (1 + K0 * (p * (1 - p)))) *
        (1 + Real.sqrt (1 + 5 * (p * (1 - p)))) * (1 + Real.sqrt (1 + K0 * (p * (1 - p)))) ≤
      (Real.sqrt (1 + 5 * (1 / 4)) + Real.sqrt (1 + K0 * (1 / 4))) *
        (1 + Real.sqrt (1 + 5 * (1 / 4))) * (1 + Real.sqrt (1 + K0 * (1 / 4))) := by
    have h5 : Real.sqrt (1 + 5 * (p * (1 - p))) ≤ Real.sqrt (1 + 5 * (1 / 4)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hK : Real.sqrt (1 + K0 * (p * (1 - p))) ≤ Real.sqrt (1 + K0 * (1 / 4)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have h5p : 0 < Real.sqrt (1 + 5 * (p * (1 - p))) := Real.sqrt_pos.mpr (by linarith)
    have hKp : 0 < Real.sqrt (1 + K0 * (p * (1 - p))) := Real.sqrt_pos.mpr (by nlinarith)
    have h12 : (Real.sqrt (1 + 5 * (p * (1 - p))) + Real.sqrt (1 + K0 * (p * (1 - p)))) *
          (1 + Real.sqrt (1 + 5 * (p * (1 - p)))) ≤
        (Real.sqrt (1 + 5 * (1 / 4)) + Real.sqrt (1 + K0 * (1 / 4))) *
          (1 + Real.sqrt (1 + 5 * (1 / 4))) :=
      mul_le_mul (add_le_add h5 hK) (by linarith) (by linarith) (by linarith)
    exact mul_le_mul h12 (by linarith) (by linarith) (by positivity)
  have hratio_ge :
      (gOfK 5 (1 / 2) - gOfK K0 (1 / 2)) / (1 / 4 : ℝ) ≤ (gOfK 5 p - gOfK K0 p) / (p * (1 - p)) := by
    have h1 := hrat (p * (1 - p)) hP0
    have h2 := hrat (1 / 4) (by norm_num)
    have hhalf_eq : (gOfK 5 (1 / 2) - gOfK K0 (1 / 2)) / (1 / 4 : ℝ) =
        (1 / (1 + Real.sqrt (1 + 5 * (1 / 4))) - 1 / (1 + Real.sqrt (1 + K0 * (1 / 4)))) / (1 / 4) := by
      unfold gOfK; norm_num
    rw [hhalf_eq, h2]
    change _ ≤ (1 / (1 + Real.sqrt (1 + 5 * (p * (1 - p)))) - 1 / (1 + Real.sqrt (1 + K0 * (p * (1 - p))))) / (p * (1 - p))
    rw [h1]
    have hden_pos : 0 < (Real.sqrt (1 + 5 * (p * (1 - p))) + Real.sqrt (1 + K0 * (p * (1 - p)))) *
        (1 + Real.sqrt (1 + 5 * (p * (1 - p)))) * (1 + Real.sqrt (1 + K0 * (p * (1 - p)))) := by
      have h5p : 0 < Real.sqrt (1 + 5 * (p * (1 - p))) := Real.sqrt_pos.mpr (by linarith)
      have hKp : 0 < Real.sqrt (1 + K0 * (p * (1 - p))) := Real.sqrt_pos.mpr (by nlinarith)
      positivity
    exact div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
  rw [gOfK_5_half, gOfK_K0_half] at hratio_ge
  have h1 : 4 * (2 / 5 - g0) ≤ (gOfK 5 p - gOfK K0 p) / (p * (1 - p)) := by linarith
  have h2 : 4 * (2 / 5 - g0) * (p * (1 - p)) ≤ gOfK 5 p - gOfK K0 p := (le_div_iff₀ hP0).mp h1
  exact ⟨h2, by nlinarith⟩

/-- Helper lemma for the 1700-use power inequality, keeping `n` and `k` abstract so large powers are never unfolded. -/
private lemma pow_gap_1700_cert {n : ℕ} (hn : n = 1700) {k : ℤ} (hk : k = -287) {a b s : ℝ}
    (ha : (0.898822 : ℝ) < a) (hb0 : 0 ≤ b) (hb : b < (0.895348 : ℝ))
    (hs0 : 0 < s) (hs : s < 42) :
    (2 : ℝ) ^ k < (a ^ n / (16 * s) - b ^ n) / 1700 := by
  have ha0 : 0 < a := by linarith
  have hn_ne : n ≠ 0 := by omega
  have hnR : (n : ℝ) = 1700 := by exact_mod_cast hn
  have hkR : (k : ℝ) = -287 := by exact_mod_cast hk
  have ha_pow : (0.898822 : ℝ) ^ n < a ^ n := pow_lt_pow_left₀ ha (by norm_num) hn_ne
  have hb_pow : b ^ n < (0.895348 : ℝ) ^ n := pow_lt_pow_left₀ hb hb0 hn_ne
  have hdiv_lt : (0.898822 : ℝ) ^ n / 672 < a ^ n / (16 * s) := by
    have h1 : (0.898822 : ℝ) ^ n / 672 < a ^ n / 672 :=
      div_lt_div_of_pos_right ha_pow (by norm_num)
    have h2 : a ^ n / 672 < a ^ n / (16 * s) :=
      div_lt_div_of_pos_left (pow_pos ha0 n) (mul_pos (by norm_num) hs0) (by linarith)
    exact h1.trans h2
  have hlog_ratio := log_ratio_bounds 4 (a := 449411) (b := 447674) (by norm_num) (by norm_num)
  have hlog_AE := log_ratio_bounds 4 (a := 500000) (b := 449411) (by norm_num) (by norm_num)
  have hlog_1700 := log_ratio_bounds 4 (a := 512) (b := 425) (by norm_num) (by norm_num)
  have hlog2 := log_two_bounds
  unfold atanhSum at hlog_ratio hlog_AE hlog_1700
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlog_ratio hlog_AE hlog_1700
  norm_num at hlog_ratio hlog_AE hlog_1700
  have hlog_700 : Real.log 700 < 1700 * Real.log (449411 / 447674) := by
    have h700 : Real.log 700 = 10 * Real.log 2 - Real.log (256 / 175) := by
      rw [show (700 : ℝ) = 2 ^ 10 / (256 / 175 : ℝ) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hb700 := log_ratio_bounds 4 (a := 256) (b := 175) (by norm_num) (by norm_num)
    unfold atanhSum at hb700
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb700
    norm_num at hb700
    rw [h700]; linarith [hlog2.2, hb700.1, hlog_ratio.1]
  have hpow_AE_pos : 0 < (0.898822 : ℝ) ^ n := pow_pos (by norm_num) n
  have hpow_AB_pos : 0 < (0.895348 : ℝ) ^ n := pow_pos (by norm_num) n
  have hpow_rat_pos : 0 < (0.898822 / 0.895348 : ℝ) ^ n := pow_pos (by norm_num) n
  have hratio_small : (0.895348 : ℝ) ^ n < (0.898822 : ℝ) ^ n / 700 := by
    rw [lt_div_iff₀ (by norm_num), mul_comm, ← lt_div_iff₀ hpow_AB_pos, ← div_pow]
    have hlt : Real.log 700 < Real.log ((0.898822 / 0.895348 : ℝ) ^ n) := by
      rw [Real.log_pow, hnR]
      have heq : (0.898822 / 0.895348 : ℝ) = 449411 / 447674 := by norm_num
      rwa [heq]
    exact (Real.log_lt_log_iff (by norm_num) hpow_rat_pos).mp hlt
  have hzpow_pos : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hmain_log : Real.log (1700 * (2 : ℝ) ^ k) < Real.log ((0.898822 : ℝ) ^ n / 16800) := by
    have hL : Real.log (1700 * (2 : ℝ) ^ k) =
        (11 - 287) * Real.log 2 - Real.log (512 / 425) := by
      rw [Real.log_mul (by norm_num) hzpow_pos.ne', Real.log_zpow, hkR,
        show (1700 : ℝ) = 2 ^ 11 / (512 / 425 : ℝ) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      push_cast; ring
    have hR : Real.log ((0.898822 : ℝ) ^ n / 16800) =
        -1700 * Real.log (500000 / 449411) - (14 * Real.log 2 + Real.log (525 / 512)) := by
      rw [Real.log_div hpow_AE_pos.ne' (by norm_num), Real.log_pow, hnR,
        show (0.898822 : ℝ) = (500000 / 449411 : ℝ)⁻¹ by norm_num, Real.log_inv,
        show (16800 : ℝ) = 2 ^ 14 * (525 / 512 : ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; ring
    have hb168 := log_ratio_bounds 4 (a := 525) (b := 512) (by norm_num) (by norm_num)
    unfold atanhSum at hb168
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb168
    norm_num at hb168
    rw [hL, hR]
    linarith [hlog2.1, hlog2.2, hlog_1700.1, hlog_AE.2, hb168.2]
  have hmain_pos : 1700 * (2 : ℝ) ^ k < (0.898822 : ℝ) ^ n / 16800 :=
    (Real.log_lt_log_iff (mul_pos (by norm_num) hzpow_pos)
      (div_pos hpow_AE_pos (by norm_num))).mp hmain_log
  have hcomb : (0.898822 : ℝ) ^ n / 16800 < (0.898822 : ℝ) ^ n / 672 - (0.895348 : ℝ) ^ n := by
    linarith
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1700)]
  linarith

/-- Appendix C finite example `(p, g, x) = (1/10, 9/20, 9/10)`:
`K ∈ (5, K₀)`, `0.445982 < S < 0.445983`, `A_B < 0.895348`, `A_E > 0.898822`, and
for `n = 1700`, `k = -287`, `(A_E^n / (16 √n) - A_B^n) / n > 2^k`. -/
theorem finite_example_1700_cert {n : ℕ} (hn : n = 1700) {k : ℤ} (hk : k = -287) :
    let p : ℝ := 1 / 10
    let g : ℝ := 9 / 20
    let x : ℝ := 9 / 10
    let η := 1 - g
    let P := p * (1 - p)
    let h := g ^ 2 * P
    let S := Real.sqrt (g * P + g * η * (x - p) ^ 2)
    let AB := 1 - 4 * x * (1 - x) * η / (1 + 2 * S)
    let AE := 1 - 4 * x * (1 - x) * (g + 2 * h / S) / (1 + 2 * S)
    5 < Kparam g p ∧ Kparam g p < K0 ∧
    (0.445982 : ℝ) < S ∧ S < (0.445983 : ℝ) ∧
    AB < (0.895348 : ℝ) ∧ (0.898822 : ℝ) < AE ∧
    (2 : ℝ) ^ k < (AE ^ n / (16 * Real.sqrt (n : ℝ)) - AB ^ n) / (n : ℝ) := by
  intro p g x η P h S AB AE
  have ⟨hK0_lo, _, _⟩ := K0_bounds_and_width_const
  have hK : Kparam g p = 4000 / 729 := by unfold Kparam; dsimp only [p, g]; norm_num
  have hS_sq : S ^ 2 = 1989 / 10000 := by
    dsimp only [S, g, η, P, p, x]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hS_lo : (0.445982 : ℝ) < S := by
    have : (0.445982 : ℝ) ^ 2 < S ^ 2 := by rw [hS_sq]; norm_num
    nlinarith [Real.sqrt_nonneg (g * P + g * η * (x - p) ^ 2)]
  have hS_hi : S < (0.445983 : ℝ) := by
    have : S ^ 2 < (0.445983 : ℝ) ^ 2 := by rw [hS_sq]; norm_num
    nlinarith [Real.sqrt_nonneg (g * P + g * η * (x - p) ^ 2)]
  have hAB : AB < (0.895348 : ℝ) := by
    dsimp only [AB, x, η, g]
    have hden : 0 < 1 + 2 * S := by linarith
    have hgt : (0.104652 : ℝ) < 4 * (9 / 10) * (1 - 9 / 10) * (1 - 9 / 20) / (1 + 2 * S) := by
      rw [lt_div_iff₀ hden]; linarith
    linarith
  have hAE : (0.898822 : ℝ) < AE := by
    dsimp only [AE, x, g, h, P, p]
    have hSpos : 0 < S := by linarith
    have hden : 0 < 1 + 2 * S := by linarith
    have hnum : (9 / 20 : ℝ) + 2 * ((9 / 20) ^ 2 * (1 / 10 * (1 - 1 / 10))) / S <
        (9 / 20 : ℝ) + 2 * ((9 / 20) ^ 2 * (1 / 10 * (1 - 1 / 10))) / 0.445982 := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2 * ((9 / 20) ^ 2 * (1 / 10 * (1 - 1 / 10))))
        (by norm_num) hS_lo
      linarith
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
    rw [div_lt_iff₀ hden]; nlinarith
  have hAB0 : 0 ≤ AB := by
    dsimp only [AB, x, η, g]
    have hden : 0 < 1 + 2 * S := by linarith
    rw [sub_nonneg, div_le_one hden]; linarith
  have hnR : (n : ℝ) = 1700 := by exact_mod_cast hn
  have hsqrt_n : Real.sqrt (n : ℝ) < 42 := by
    rw [hnR, Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by rw [hnR]; norm_num)
  refine ⟨by linarith, by linarith, hS_lo, hS_hi, hAB, hAE, ?_⟩
  rw [hnR]
  have := pow_gap_1700_cert hn hk hAE hAB0 hAB hsqrt_n_pos hsqrt_n
  rwa [hnR] at this

/-- Section VI pointwise example `(p, g) = (1/10, 46/100)`: `(1 - 2g) √(a(1-a)) > 2h`. -/
theorem pointwise_example_046_cert :
    let p : ℝ := 1 / 10
    let g : ℝ := 46 / 100
    let a := g * (1 - p)
    let h := g ^ 2 * (p * (1 - p))
    2 * h < (1 - 2 * g) * Real.sqrt (a * (1 - a)) := by
  intro p g a h
  have hsq : (0.49 : ℝ) < Real.sqrt (a * (1 - a)) := by
    rw [Real.lt_sqrt (by norm_num)]; dsimp only [a, g, p]; norm_num
  dsimp only [h, g, p]; nlinarith

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert
