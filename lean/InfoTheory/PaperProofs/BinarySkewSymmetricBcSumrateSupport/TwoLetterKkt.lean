import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.BlackwellConvexity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two-letter KKT curvature and local certificates on the BSSC

Analytic reductions for Proposition 4, paired with the integer interval checks.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge Filter

/-! ### Proposition 4 (`prop:2letter_local`): Loewner Matrix Lower Bound & Curvature Obstruction -/

/-- **Proposition 4 (`prop:2letter_local`), exact Loewner matrix lower bound (eq. `eq:loewner_lb`):**
For positive weights `α_i, c_k, d_m ≥ 0`, nonnegative vectors `p_k, q_m`, and any box
`B = ∏ [lo_i, hi_i] ⊂ ℝ_{> 0}^n`, the quadratic form `vᵀ H(θ) v` of the DC Hessian dominates
`vᵀ H_lo(B) v` for every `θ ∈ B` and every `v ∈ ℝ^n`. -/
theorem loewner_hessian_lower_bound {n K M : ℕ}
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i)
    (c : Fin K → ℝ) (hc : ∀ k, 0 ≤ c k)
    (d : Fin M → ℝ) (hd : ∀ m, 0 ≤ d m)
    (p : Fin K → Fin n → ℝ) (hp : ∀ k i, 0 ≤ p k i)
    (q : Fin M → Fin n → ℝ) (hq : ∀ m i, 0 ≤ q m i)
    (lo hi θ : Fin n → ℝ)
    (hlo_pos : ∀ i, 0 < lo i)
    (hθ_mem : ∀ i, lo i ≤ θ i ∧ θ i ≤ hi i)
    (hp_pos : ∀ k, 0 < ∑ i, p k i * lo i)
    (hq_pos : ∀ m, 0 < ∑ i, q m i * lo i)
    (v : Fin n → ℝ) :
    (Real.log 2)⁻¹ * (
      (∑ i : Fin n, α i * (v i) ^ 2 / hi i) +
      (∑ k : Fin K, c k * (∑ i, p k i * v i) ^ 2 / (∑ i, p k i * hi i)) -
      (∑ m : Fin M, d m * (∑ i, q m i * v i) ^ 2 / (∑ i, q m i * lo i))) ≤
    (Real.log 2)⁻¹ * (
      (∑ i : Fin n, α i * (v i) ^ 2 / θ i) +
      (∑ k : Fin K, c k * (∑ i, p k i * v i) ^ 2 / (∑ i, p k i * θ i)) -
      (∑ m : Fin M, d m * (∑ i, q m i * v i) ^ 2 / (∑ i, q m i * θ i))) := by
  have hl2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  refine mul_le_mul_of_nonneg_left ?_ hl2
  have h1 : (∑ i : Fin n, α i * (v i) ^ 2 / hi i) ≤ ∑ i : Fin n, α i * (v i) ^ 2 / θ i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hθp : 0 < θ i := lt_of_lt_of_le (hlo_pos i) (hθ_mem i).1
    exact div_le_div_of_nonneg_left (mul_nonneg (hα i) (sq_nonneg _)) hθp (hθ_mem i).2
  have h2 : (∑ k : Fin K, c k * (∑ i, p k i * v i) ^ 2 / (∑ i, p k i * hi i)) ≤
      ∑ k : Fin K, c k * (∑ i, p k i * v i) ^ 2 / (∑ i, p k i * θ i) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hθp : 0 < ∑ i, p k i * θ i :=
      lt_of_lt_of_le (hp_pos k) (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hθ_mem i).1 (hp k i))
    have hle : ∑ i, p k i * θ i ≤ ∑ i, p k i * hi i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hθ_mem i).2 (hp k i)
    exact div_le_div_of_nonneg_left (mul_nonneg (hc k) (sq_nonneg _)) hθp hle
  have h3 : (∑ m : Fin M, d m * (∑ i, q m i * v i) ^ 2 / (∑ i, q m i * θ i)) ≤
      ∑ m : Fin M, d m * (∑ i, q m i * v i) ^ 2 / (∑ i, q m i * lo i) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have hle : ∑ i, q m i * lo i ≤ ∑ i, q m i * θ i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hθ_mem i).1 (hq m i)
    exact div_le_div_of_nonneg_left (mul_nonneg (hd m) (sq_nonneg _)) (hq_pos m) hle
  linarith

/-- **Proposition 4 (`prop:2letter_local`), strong-convexity quadratic certificate:**
If `f(θ) ≥ f(θ*) + ∑ g_i d_i + (μ / 2) ∑ d_i²` with `μ > 0` and `f(θ*) ≥ (∑ g_i²) / (2 μ)`,
then `f(θ) ≥ 0`. -/
theorem strong_convexity_cert_nonneg {n : ℕ} {fval μ : ℝ} (hμ : 0 < μ)
    (g d : Fin n → ℝ)
    (hcert : (∑ i : Fin n, (g i) ^ 2) / (2 * μ) ≤ fval) :
    0 ≤ fval + (∑ i : Fin n, g i * d i) + (μ / 2) * (∑ i : Fin n, (d i) ^ 2) := by
  have hsq : 0 ≤ ∑ i : Fin n, (g i / Real.sqrt (2 * μ) + Real.sqrt (μ / 2) * d i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : ∀ i : Fin n,
      (g i / Real.sqrt (2 * μ) + Real.sqrt (μ / 2) * d i) ^ 2 =
      (g i) ^ 2 / (2 * μ) + g i * d i + (μ / 2) * (d i) ^ 2 := by
    intro i
    have h1 : Real.sqrt (2 * μ) ^ 2 = 2 * μ := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt (μ / 2) ^ 2 = μ / 2 := Real.sq_sqrt (by linarith)
    have h3 : Real.sqrt (μ / 2) / Real.sqrt (2 * μ) = 1 / 2 := by
      rw [← Real.sqrt_div (by linarith : 0 ≤ μ / 2)]
      have : (μ / 2) / (2 * μ) = (1 / 2) ^ 2 := by field_simp [hμ.ne']
      rw [this, Real.sqrt_sq (by norm_num)]
    have hne : Real.sqrt (2 * μ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    calc (g i / Real.sqrt (2 * μ) + Real.sqrt (μ / 2) * d i) ^ 2
        = (g i) ^ 2 / Real.sqrt (2 * μ) ^ 2 +
          2 * g i * (Real.sqrt (μ / 2) / Real.sqrt (2 * μ)) * d i +
          Real.sqrt (μ / 2) ^ 2 * (d i) ^ 2 := by field_simp [hne]; ring
      _ = (g i) ^ 2 / (2 * μ) + g i * d i + (μ / 2) * (d i) ^ 2 := by rw [h1, h2, h3]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsq
  linarith

/-- **Proposition 4(b), non-convexity obstruction:**
If a function `ℓ : ℝ → ℝ` has `ℓ''(x₀) < 0` at an interior point `x₀ ∈ (0, 1)`, then `ℓ` is not
convex on `[0, 1]`. -/
theorem not_convex_of_neg_second_deriv {ell : ℝ → ℝ} {x0 d1 d2 : ℝ}
    (hx0 : 0 < x0) (hx1 : x0 < 1) (hd2_neg : d2 < 0)
    (h1 : ∀ᶠ x in nhds x0, HasDerivAt ell (deriv ell x) x)
    (h2 : HasDerivAt (deriv ell) d2 x0) :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ell := by
  intro hconv
  -- For convex ell, deriv ell is monotone on a neighborhood of x0, so its derivative at x0 is ≥ 0
  have hmono : ∀ᶠ x in nhds x0, x0 < x → deriv ell x0 ≤ deriv ell x := by
    filter_upwards [h1, Ioo_mem_nhds hx0 hx1] with x hx_d hx_mem hgt
    -- Use convexity: (ell x - ell x0) / (x - x0) ≥ deriv ell x0 and ≤ deriv ell x
    have hdiff : 0 < x - x0 := by linarith
    have hleft : deriv ell x0 * (x - x0) ≤ ell x - ell x0 := by
      have hd0 := h1.self_of_nhds
      have htend := hd0.tendsto_slope_zero_right
      have hge : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (ell (x0 + t) - ell x0) / t ≤ (ell x - ell x0) / (x - x0) := by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < x - x0)] with t ht
        have hx0t_mem : x0 + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2, hx_mem.2]⟩
        have hsec := hconv.secant_mono ⟨hx0.le, hx1.le⟩ hx0t_mem ⟨hx_mem.1.le, hx_mem.2.le⟩
          (by linarith [ht.1]) (by linarith) (by linarith [ht.2])
        simpa [add_sub_cancel_left] using hsec
      have hlim := le_of_tendsto htend (by
        filter_upwards [hge] with t ht
        simpa [smul_eq_mul, div_eq_inv_mul] using ht)
      rw [← div_eq_inv_mul, le_div_iff₀ hdiff] at hlim
      linarith
    have hright : ell x - ell x0 ≤ deriv ell x * (x - x0) := by
      have htend := hx_d.tendsto_slope_zero_left
      have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
          (ell x - ell x0) / (x - x0) ≤ (ell (x + t) - ell x) / t := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : x0 - x < (0 : ℝ))] with t ht
        have hxt_mem : x + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hx0], by linarith [ht.2, hx_mem.2]⟩
        have hsec := hconv.secant_mono ⟨hx_mem.1.le, hx_mem.2.le⟩ ⟨hx0.le, hx1.le⟩ hxt_mem
          (by linarith) (by linarith [ht.2]) (by linarith [ht.1])
        have h1' : (ell x0 - ell x) / (x0 - x) = (ell x - ell x0) / (x - x0) := by
          have : x0 - x = -(x - x0) := by ring
          rw [this, div_neg, ← neg_div]; ring_nf
        simpa [h1', add_sub_cancel_left] using hsec
      have hlim := ge_of_tendsto htend (by
        filter_upwards [hle] with t ht
        simpa [smul_eq_mul, div_eq_inv_mul] using ht)
      rw [← div_eq_inv_mul, div_le_iff₀ hdiff] at hlim
      linarith
    nlinarith
  have hd2_nn : 0 ≤ d2 := by
    have htend := h2.tendsto_slope_zero_right
    have hnn : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ t⁻¹ • (deriv ell (x0 + t) - deriv ell x0) := by
      have hmem : ∀ᶠ t in nhds (0 : ℝ), x0 < x0 + t → deriv ell x0 ≤ deriv ell (x0 + t) := by
        have hcont : ContinuousAt (fun t : ℝ => x0 + t) 0 := continuousAt_const.add continuousAt_id
        have := hcont.eventually (by simpa using hmono)
        exact this
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htpos
      have hlt : x0 < x0 + t := by linarith [Set.mem_Ioi.mp htpos]
      have hge := ht hlt
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (Set.mem_Ioi.mp htpos).le) (by linarith)
    exact ge_of_tendsto htend hnn
  linarith

/-! ### Proposition 4(a), Exact Second Directional Derivative for Difference-of-Convex Log-Sum Kernels -/

/-- Exact expansion of `phi_k k θ p` on strictly positive `θ : BoolVec k → ℝ`. -/
lemma phi_k_pos_eq {k : ℕ} {θ : BoolVec k → ℝ} (hθ : ∀ x, 0 < θ x) (p : ProbDist (BoolVec k)) :
    phi_k k θ p =
      (∑ x : BoolVec k, p.pmf x * (θ x * log2 (θ x))) -
      (∑ x : BoolVec k, p.pmf x * θ x) * log2 (∑ x : BoolVec k, p.pmf x * θ x) := by
  have hq_pos : 0 < ∑ x : BoolVec k, p.pmf x * θ x := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : BoolVec k, 0 < p.pmf x₀ := by
      by_contra h; push Not at h
      have h0 : ∑ x : BoolVec k, p.pmf x = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (h x) (p.nonneg x)
      linarith [p.sum_one]
    exact lt_of_lt_of_le (mul_pos hx₀ (hθ x₀))
      (Finset.single_le_sum (fun x _ => mul_nonneg (p.nonneg x) (hθ x).le) (Finset.mem_univ x₀))
  unfold phi_k
  dsimp only
  have hterm : ∀ x : BoolVec k,
      p.pmf x * (if θ x ≤ 0 ∨ ∑ x', p.pmf x' * θ x' ≤ 0 then 0
        else θ x * log2 (θ x / ∑ x', p.pmf x' * θ x')) =
      p.pmf x * (θ x * log2 (θ x)) - (p.pmf x * θ x) * log2 (∑ x', p.pmf x' * θ x') := fun x => by
    rw [if_neg (not_or.mpr ⟨not_le.mpr (hθ x), not_le.mpr hq_pos⟩)]
    unfold log2
    rw [Real.log_div (hθ x).ne' hq_pos.ne']
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]

private lemma weightedPrior_expectation {R X : Type*} [Fintype R] [Fintype X]
    (w : R → ℝ) (p : R → ProbDist X) (q : ProbDist X)
    (hmean : ∀ x, ∑ r, w r * (p r).pmf x = q.pmf x) (g : X → ℝ) :
    (∑ r, w r * ∑ x, (p r).pmf x * g x) = ∑ x, q.pmf x * g x := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hmean]

private lemma tau_prior_pmf {k : ℕ} (p : ProbDist (BoolVec k)) (x : BoolVec k) :
    (p.map (tauBoolVecEquiv k).symm).pmf x = p.pmf (tauBoolVecEquiv k x) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single ((tauBoolVecEquiv k) x)]
  · simp
  · intro y _ hy
    rw [ite_eq_right]
    exact fun h => hy ((tauBoolVecEquiv k).symm.eq_symm_apply.mpr h)
  · simp

private noncomputable def logLinearForm {k : ℕ} (p : ProbDist (BoolVec k)) (θ : BoolVec k → ℝ) : ℝ :=
  let q := ∑ x, p.pmf x * θ x
  q * log2 q

/-- The log-sum decomposition used by the rigorous Hessian bound for the mirror kernel. -/
theorem ChordWitness.ell_k_log_decomposition {k : ℕ} (cw : ChordWitness)
    (θ : BoolVec k → ℝ) (hθ : ∀ x, 0 < θ x) :
    cw.ell_k k θ =
      (1 - cw.lam) * (∑ x, (ProbDist.uniform : ProbDist (BoolVec k)).pmf x * (θ x * log2 (θ x))) +
      (1 - cw.lam) * (∑ s : BoolVec k, cw.wOuter s * logLinearForm (cw.pOuter s) θ) +
      (1 + cw.lam) * (∑ b : BoolVec k, cw.wB b * logLinearForm (cw.pB b) θ) -
      2 * (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * logLinearForm (cw.pInner s a) θ) -
      (1 - cw.lam) * (∑ b : BoolVec k, cw.wB b * logLinearForm ((cw.pB b).map (tauBoolVecEquiv k).symm) θ) := by
  let g (x : BoolVec k) := θ x * log2 (θ x)
  have hrel (p : ProbDist (BoolVec k)) :
      phi_k k θ p = (∑ x, p.pmf x * g x) - logLinearForm p θ :=
    phi_k_pos_eq hθ p
  have hBτ (x : BoolVec k) :
      ∑ b : BoolVec k, cw.wB b * ((cw.pB b).map (tauBoolVecEquiv k).symm).pmf x =
        (ProbDist.uniform : ProbDist (BoolVec k)).pmf x := by
    simp_rw [tau_prior_pmf]
    exact cw.pB_mean (tauBoolVecEquiv k x)
  have hInner (s : BoolVec k) :
      ∑ a : BoolVec k, cw.wInner s a * (∑ x, (cw.pInner s a).pmf x * g x) =
        ∑ x, (cw.pOuter s).pmf x * g x :=
    weightedPrior_expectation (cw.wInner s) (cw.pInner s) (cw.pOuter s) (cw.pInner_mean s) g
  unfold ChordWitness.ell_k
  simp_rw [hrel, mul_sub, Finset.sum_sub_distrib, hInner,
    weightedPrior_expectation cw.wOuter cw.pOuter ProbDist.uniform cw.pOuter_mean g,
    weightedPrior_expectation cw.wB cw.pB ProbDist.uniform cw.pB_mean g,
    weightedPrior_expectation cw.wB (fun b => (cw.pB b).map (tauBoolVecEquiv k).symm)
      ProbDist.uniform hBτ g]
  simp only [mul_sub, Finset.sum_sub_distrib,
    weightedPrior_expectation cw.wOuter cw.pOuter ProbDist.uniform cw.pOuter_mean g, g]
  ring

/-- Exact second derivative of `t ↦ (a + b t) * log2 (a + b t)` at `t = 0` when `a > 0`:
equals `(Real.log 2)⁻¹ * b^2 / a`. -/
lemma linear_mul_log2_hasSecondDerivAt {a b : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => (a + b * t) * log2 (a + b * t))
      (b * log2 a + b / Real.log 2) 0 ∧
    HasDerivAt (fun t : ℝ => b * log2 (a + b * t) + b / Real.log 2)
      ((Real.log 2)⁻¹ * b ^ 2 / a) 0 := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlin : HasDerivAt (fun t : ℝ => a + b * t) b 0 := by
    have := (hasDerivAt_id (0 : ℝ)).const_mul b |>.const_add a
    simpa using this
  have hlog : HasDerivAt (fun t : ℝ => Real.log (a + b * t)) (b / a) 0 := by
    have h : HasDerivAt (Real.log ∘ (fun t : ℝ => a + b * t)) (a⁻¹ * b) 0 :=
      (Real.hasDerivAt_log ha.ne').comp_of_eq 0 hlin (by simp)
    simpa only [Function.comp_def, ← div_eq_inv_mul] using h
  have hlog2 : HasDerivAt (fun t : ℝ => log2 (a + b * t)) (b / a / Real.log 2) 0 := by
    unfold log2; exact hlog.div_const (Real.log 2)
  constructor
  · have hm := hlin.mul hlog2
    convert hm using 1
    simp only [mul_zero, add_zero]
    field_simp [hl2, ha.ne']
  · have hm := (hlog2.const_mul b).add_const (b / Real.log 2)
    convert hm using 1
    field_simp [hl2, ha.ne']

/-- Derivative of the likelihood kernel along an arbitrary affine line through a positive atom. -/
theorem phi_k_directional_derivative {k : ℕ} (θ v : BoolVec k → ℝ) (hθ : ∀ x, 0 < θ x)
    (p : ProbDist (BoolVec k)) :
    HasDerivAt (fun t : ℝ => phi_k k (fun x => θ x + t * v x) p)
      (∑ x, p.pmf x * v x * (log2 (θ x) - log2 (∑ y, p.pmf y * θ y))) 0 := by
  let q := ∑ x, p.pmf x * θ x
  let d := ∑ x, p.pmf x * v x
  have hq : 0 < q := by
    obtain ⟨x, hx⟩ : ∃ x, 0 < p.pmf x := by
      by_contra! h
      have hz : ∑ x, p.pmf x = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (h x) (p.nonneg x)
      linarith [p.sum_one]
    exact (mul_pos hx (hθ x)).trans_le
      (Finset.single_le_sum (fun y _ => mul_nonneg (p.nonneg y) (hθ y).le) (Finset.mem_univ x))
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, 0 < θ x + t * v x := by
    rw [Filter.eventually_all]
    intro x
    have hcont : Continuous (fun t : ℝ => θ x + t * v x) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact hcont.continuousAt.eventually_const_lt (by simpa using hθ x)
  have hlin (t : ℝ) : ∑ x, p.pmf x * (θ x + t * v x) = q + d * t := by
    simp only [q, d, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ x, p.pmf x * ((θ x + t * v x) * log2 (θ x + t * v x)))
      (∑ x, p.pmf x * (v x * log2 (θ x) + v x / Real.log 2)) 0 := by
    refine HasDerivAt.fun_sum fun x _ => ?_
    simpa only [mul_comm _ (v x)] using
      ((linear_mul_log2_hasSecondDerivAt (b := v x) (hθ x)).1.const_mul (p.pmf x))
  have hqder := (linear_mul_log2_hasSecondDerivAt (b := d) hq).1
  have h := (hsum.sub hqder).congr_of_eventuallyEq (f₁ := fun t => phi_k k (fun x => θ x + t * v x) p) (by
    filter_upwards [hnear] with t ht
    rw [phi_k_pos_eq ht, hlin]
    rfl)
  have ha :
      (∑ x, p.pmf x * (v x * log2 (θ x) + v x / Real.log 2)) =
        (∑ x, p.pmf x * v x * log2 (θ x)) + d / Real.log 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← mul_div_assoc, ← Finset.sum_div, d]
  have hd :
      (∑ x, p.pmf x * v x * (log2 (θ x) - log2 q)) =
        (∑ x, p.pmf x * (v x * log2 (θ x) + v x / Real.log 2)) -
          (d * log2 q + d / Real.log 2) := by
    rw [ha]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, d]
    ring
  rw [show (∑ x, p.pmf x * v x * (log2 (θ x) - log2 (∑ y, p.pmf y * θ y))) =
      ∑ x, p.pmf x * v x * (log2 (θ x) - log2 q) from rfl, hd]
  exact h

/-- For a product input, the likelihood-ratio logarithm at a positive product atom adds by coordinate. -/
theorem phi_k_log_ratio_prodAtom {k : ℕ} (θ : Fin k → Bool → ℝ) (hθ : ∀ i b, 0 < θ i b)
    (t : Fin k → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (x : BoolVec k) :
    log2 (prodAtom θ x) - log2 (∑ y, (prodBern t ht0 ht1).pmf y * prodAtom θ y) =
      ∑ i, (log2 (θ i (x i)) - log2 ((1 - t i) * θ i false + t i * θ i true)) := by
  let q (i : Fin k) := (1 - t i) * θ i false + t i * θ i true
  have hq (i : Fin k) : 0 < q i := by
    by_cases h : t i = 0
    · simpa [q, h] using hθ i false
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (ht1 i)) (hθ i false).le)
        (mul_pos (lt_of_le_of_ne (ht0 i) (Ne.symm h)) (hθ i true))
  have hp :
      (∑ y, (prodBern t ht0 ht1).pmf y * prodAtom θ y) = ∏ i, q i := by
    unfold prodBern prodAtom
    dsimp only
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
      (if b then t i else 1 - t i) * θ i b)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [q, Fintype.sum_bool, add_comm]
  rw [hp]
  unfold prodAtom log2
  rw [Real.log_prod (fun i _ => (hθ i (x i)).ne'), Real.log_prod (fun i _ => (hq i).ne')]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, q]

private lemma weighted_product_coordinate_sum {k : ℕ} {S : Type*} [Fintype S]
    (a b : Fin k → S → ℝ) (ha : ∀ i, ∑ s, a i s = 1 / 2) :
    (∑ s : Fin k → S, (∏ i, a i (s i)) * ∑ i, b i (s i)) =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i, ∑ s, a i s * b i s := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let c (j : Fin k) (s : S) := if j = i then a j s * b j s else a j s
  have hs (s : Fin k → S) :
      (∏ j, a j (s j)) * b i (s i) = ∏ j, c j (s j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => a j (s j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => c j (s j)) (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i, c j (s j)) =
        ∏ j ∈ Finset.univ.erase i, a j (s j) :=
      Finset.prod_congr rfl fun j hj => by simp [c, Finset.ne_of_mem_erase hj]
    simp only [c, ↓reduceIte] at hrest ⊢
    rw [hrest]
    ring
  simp_rw [hs]
  rw [← Fintype.prod_sum c]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ s, c j s) (Finset.mem_univ i)]
  have hci : ∑ s, c i s = ∑ s, a i s * b i s := by simp [c]
  have hcj (j : Fin k) (hj : j ∈ Finset.univ.erase i) : ∑ s, c j s = 1 / 2 := by
    simp [c, Finset.ne_of_mem_erase hj, ha]
  rw [hci, Finset.prod_congr rfl hcj, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, one_div, inv_pow,
    mul_comm, Finset.mul_sum]

private noncomputable def phiCoordinateDerivative {k : ℕ}
    (p : ProbDist (BoolVec k)) (θ : BoolVec k → ℝ) (x : BoolVec k) : ℝ :=
  p.pmf x * (log2 (θ x) - log2 (∑ y, p.pmf y * θ y))

private noncomputable def phiOnePartial (a b t : ℝ) (x : Bool) : ℝ :=
  (if x then t else 1 - t) * (log2 (if x then b else a) - log2 ((1 - t) * a + t * b))

/-- Independent one-letter chords with mean one half give the product-atom gradient factor. -/
theorem phi_k_weighted_product_partials {k : ℕ} {S : Type*} [Fintype S]
    (θ : Fin k → Bool → ℝ) (hθ : ∀ i b, 0 < θ i b) (w t : Fin k → S → ℝ)
    (ht0 : ∀ i s, 0 ≤ t i s) (ht1 : ∀ i s, t i s ≤ 1)
    (hweight : ∀ i, ∑ s, w i s = 1) (hmean : ∀ i, ∑ s, w i s * t i s = 1 / 2)
    (x : BoolVec k) :
    (∑ s : Fin k → S, (∏ i, w i (s i)) *
      phiCoordinateDerivative
        (prodBern (fun i => t i (s i)) (fun i => ht0 i (s i)) (fun i => ht1 i (s i)))
        (prodAtom θ) x) =
      ((2 : ℝ) ^ (k - 1))⁻¹ *
        ∑ i, ∑ s, w i s * phiOnePartial (θ i false) (θ i true) (t i s) (x i) := by
  let a (i : Fin k) (s : S) := w i s * (if x i then t i s else 1 - t i s)
  let b (i : Fin k) (s : S) :=
    log2 (θ i (x i)) - log2 ((1 - t i s) * θ i false + t i s * θ i true)
  have ha (i : Fin k) : ∑ s, a i s = 1 / 2 := by
    cases hx : x i
    · simp only [a, hx, Bool.false_eq_true, if_false, mul_sub, mul_one, Finset.sum_sub_distrib,
        hweight, hmean]
      norm_num
    · simpa only [a, hx, if_true] using hmean i
  have hterm (s : Fin k → S) :
      (∏ i, w i (s i)) *
        phiCoordinateDerivative
          (prodBern (fun i => t i (s i)) (fun i => ht0 i (s i)) (fun i => ht1 i (s i)))
          (prodAtom θ) x = (∏ i, a i (s i)) * ∑ i, b i (s i) := by
    rw [phiCoordinateDerivative, phi_k_log_ratio_prodAtom θ hθ]
    simp only [prodBern, a, b, Finset.prod_mul_distrib, mul_assoc]
  simp_rw [hterm, weighted_product_coordinate_sum a b ha]
  unfold a b phiOnePartial
  have h (i : Fin k) : (if x i then θ i true else θ i false) = θ i (x i) := by
    cases x i <;> rfl
  simp_rw [h, mul_assoc]

private noncomputable def ChordWitness.ell_kPartial (cw : ChordWitness) (k : ℕ)
    (θ : BoolVec k → ℝ) (x : BoolVec k) : ℝ :=
  -(1 - cw.lam) * (∑ s : BoolVec k, cw.wOuter s * phiCoordinateDerivative (cw.pOuter s) θ x) +
  2 * (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a *
    phiCoordinateDerivative (cw.pInner s a) θ x) +
  (1 - cw.lam) * (∑ b : BoolVec k, cw.wB b *
    phiCoordinateDerivative ((cw.pB b).map (tauBoolVecEquiv k).symm) θ x) -
  (1 + cw.lam) * (∑ b : BoolVec k, cw.wB b * phiCoordinateDerivative (cw.pB b) θ x)

private noncomputable def ChordWitness.ell1Partial (cw : ChordWitness) (θ0 θ1 : ℝ) (x : Bool) : ℝ :=
  -cw.wL * (1 - cw.lam) * phiOnePartial θ0 θ1 cw.xL x +
  2 * cw.wL * cw.uL1 * phiOnePartial θ0 θ1 cw.rL x +
  cw.wR * (1 + cw.lam) * phiOnePartial θ0 θ1 cw.xR x +
  cw.uB1 * (1 - cw.lam) * phiOnePartial θ0 θ1 (1 - cw.bR) x -
  cw.uB1 * (1 + cw.lam) * phiOnePartial θ0 θ1 cw.bR x

private lemma phiOnePartial_zero (a b : ℝ) (x : Bool) : phiOnePartial a b 0 x = 0 := by
  cases x <;> simp [phiOnePartial]

private lemma phiOnePartial_one (a b : ℝ) (x : Bool) : phiOnePartial a b 1 x = 0 := by
  cases x <;> simp [phiOnePartial]

private lemma bernChord_partials {k : ℕ} (θ : Fin k → Bool → ℝ) (hθ : ∀ i b, 0 < θ i b)
    (x : BoolVec k) (a b s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hw : a + b = 1) (hm : a * s + b * t = 1 / 2) :
    (∑ y : BoolVec k, (∏ i, if y i then b else a) *
      phiCoordinateDerivative
        (prodBern (fun i => if y i then t else s) (fun i => by cases y i <;> simp [hs0, ht0])
          (fun i => by cases y i <;> simp [hs1, ht1])) (prodAtom θ) x) =
      ((2 : ℝ) ^ (k - 1))⁻¹ *
        ∑ i, (a * phiOnePartial (θ i false) (θ i true) s (x i) +
          b * phiOnePartial (θ i false) (θ i true) t (x i)) := by
  have h := phi_k_weighted_product_partials θ hθ
    (fun _ (y : Bool) => if y then b else a) (fun _ (y : Bool) => if y then t else s)
    (fun _ y => by cases y <;> simp [hs0, ht0]) (fun _ y => by cases y <;> simp [hs1, ht1])
    (fun _ => by simpa [Fintype.sum_bool, add_comm] using hw)
    (fun _ => by simpa [Fintype.sum_bool, add_comm] using hm) x
  simpa [Fintype.sum_bool, add_comm] using h

private lemma ChordWitness.ell_kPartial_prodAtom {k : ℕ} (cw : ChordWitness)
    (θ : Fin k → Bool → ℝ) (hθ : ∀ i b, 0 < θ i b) (x : BoolVec k) :
    cw.ell_kPartial k (prodAtom θ) x =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i, cw.ell1Partial (θ i false) (θ i true) (x i) := by
  have hxL0 : 0 ≤ cw.xL := cw.hxL0.le
  have hxL1 : cw.xL ≤ 1 := by linarith [cw.hxL_lt]
  have hxR0 : 0 ≤ cw.xR := by linarith [cw.hrL_gt, cw.hrL_lt]
  have hxR1 : cw.xR ≤ 1 := cw.hxR_lt.le
  have hrL0 : 0 ≤ cw.rL := by linarith [cw.hrL_gt]
  have hrL1 : cw.rL ≤ 1 := (cw.hrL_lt.trans cw.hxR_lt).le
  have hbR0 : 0 ≤ cw.bR := by linarith [cw.hbR_gt]
  have hbR1 : cw.bR ≤ 1 := cw.hbR_lt.le
  have hw : cw.wL + cw.wR = 1 := by unfold ChordWitness.wR; ring
  have huL : cw.uL1 * cw.rL = cw.xL := div_mul_cancel₀ _ (by linarith [cw.hrL_gt])
  have huB : cw.uB1 * cw.bR = 1 / 2 := by
    unfold ChordWitness.uB1
    field_simp [show cw.bR ≠ 0 by linarith [cw.hbR_gt]]
  have hOuter := bernChord_partials θ hθ x cw.wL cw.wR cw.xL cw.xR
    hxL0 hxL1 hxR0 hxR1 hw cw.w_mean
  have hB := bernChord_partials θ hθ x (1 - cw.uB1) cw.uB1 0 cw.bR
    le_rfl zero_le_one hbR0 hbR1 (by ring) (by simpa using huB)
  have hBflip := bernChord_partials θ hθ x (1 - cw.uB1) cw.uB1 1 (1 - cw.bR)
    zero_le_one le_rfl (by linarith) (by linarith) (by ring) (by nlinarith [huB])
  have hpBflip (b : BoolVec k) :
      (cw.pB b).map (tauBoolVecEquiv k).symm =
        prodBern (fun i => if b i then 1 - cw.bR else 1)
          (fun i => by cases b i <;> simp [hbR1])
          (fun i => by cases b i <;> simp [hbR0]) := by
    refine probDist_eq_of_pmf_eq fun y => ?_
    rw [tau_prior_pmf]
    unfold ChordWitness.pB prodBern
    dsimp only
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hy : y i <;> cases hb : b i <;> simp [tauBoolVecEquiv, hy, hb]
  let e : (BoolVec k × BoolVec k) ≃ (Fin k → Bool × Bool) :=
    { toFun := fun sa i => (sa.1 i, sa.2 i)
      invFun := fun y => (fun i => (y i).1, fun i => (y i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let weights (r : Bool × Bool) := (if r.1 then cw.wR else cw.wL) *
    (if r.1 then (if r.2 then 1 else 0) else (if r.2 then cw.uL1 else 1 - cw.uL1))
  let prior (r : Bool × Bool) := if r.1 then cw.xR else if r.2 then cw.rL else 0
  have hInner := phi_k_weighted_product_partials θ hθ
    (fun _ => weights) (fun _ => prior)
    (fun _ ⟨u, v⟩ => by cases u <;> cases v <;> simp [prior, hxR0, hrL0])
    (fun _ ⟨u, v⟩ => by cases u <;> cases v <;> simp [prior, hxR1, hrL1])
    (fun _ => by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, weights, Bool.false_eq_true, if_true, if_false]
      linarith [hw])
    (fun _ => by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, weights, prior, Bool.false_eq_true, if_true, if_false]
      have h := cw.w_mean
      rw [← huL] at h
      nlinarith only [h]) x
  have hInnerL :
      (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a *
        phiCoordinateDerivative (cw.pInner s a) (prodAtom θ) x) =
      ∑ r : Fin k → Bool × Bool, (∏ i, weights (r i)) *
        phiCoordinateDerivative (prodBern (fun i => prior (r i))
          (fun i => by rcases r i with ⟨u, v⟩; cases u <;> cases v <;> simp [prior, hxR0, hrL0])
          (fun i => by rcases r i with ⟨u, v⟩; cases u <;> cases v <;> simp [prior, hxR1, hrL1]))
          (prodAtom θ) x := by
    simp_rw [Finset.mul_sum, ← mul_assoc, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun sa => ?_
    simp only [ChordWitness.wOuter, ChordWitness.wInner, ChordWitness.pInner, weights, prior, e,
      Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  have hInnerR :
      (∑ i : Fin k, ∑ r : Bool × Bool, weights r * phiOnePartial (θ i false) (θ i true) (prior r) (x i)) =
      ∑ i, (cw.wL * cw.uL1 * phiOnePartial (θ i false) (θ i true) cw.rL (x i) +
        cw.wR * phiOnePartial (θ i false) (θ i true) cw.xR (x i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, weights, prior, Bool.false_eq_true, if_true, if_false,
      phiOnePartial_zero]
    ring
  rw [ChordWitness.ell_kPartial, hInnerL, hInner, hInnerR]
  rw [show (∑ s : BoolVec k, cw.wOuter s * phiCoordinateDerivative (cw.pOuter s) (prodAtom θ) x) =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i, (cw.wL * phiOnePartial (θ i false) (θ i true) cw.xL (x i) +
        cw.wR * phiOnePartial (θ i false) (θ i true) cw.xR (x i)) from hOuter]
  simp_rw [hpBflip]
  unfold ChordWitness.wB ChordWitness.pB
  rw [hB, hBflip]
  simp only [phiOnePartial_zero, phiOnePartial_one, mul_zero, zero_add, ChordWitness.ell1Partial]
  simp_rw [mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma phi_k_hasDerivAt_coord {k : ℕ} (p : ProbDist (BoolVec k))
    (θ : BoolVec k → ℝ) (hθ : ∀ y, 0 < θ y) (x : BoolVec k) :
    HasDerivAt (fun t : ℝ => phi_k k (fun y => θ y + t * (if y = x then 1 else 0)) p)
      (phiCoordinateDerivative p θ x) 0 := by
  have h := phi_k_directional_derivative θ (fun y => if y = x then 1 else 0) hθ p
  convert h using 1
  rw [Finset.sum_eq_single x]
  · simp [phiCoordinateDerivative]
  · intro y _ hy
    simp [hy]
  · simp

/-- The coordinate derivative of the actual tensor-product chord kernel. -/
theorem ChordWitness.ell_k_hasDerivAt_coord {k : ℕ} (cw : ChordWitness)
    (θ : BoolVec k → ℝ) (hθ : ∀ y, 0 < θ y) (x : BoolVec k) :
    HasDerivAt (fun t : ℝ => cw.ell_k k (fun y => θ y + t * (if y = x then 1 else 0)))
      (cw.ell_kPartial k θ x) 0 := by
  let path (t : ℝ) (y : BoolVec k) := θ y + t * (if y = x then 1 else 0)
  have h1 : HasDerivAt (fun t : ℝ => ∑ s : BoolVec k, cw.wOuter s * phi_k k (path t) (cw.pOuter s))
      (∑ s : BoolVec k, cw.wOuter s * phiCoordinateDerivative (cw.pOuter s) θ x) 0 :=
    HasDerivAt.fun_sum fun s _ => (phi_k_hasDerivAt_coord (cw.pOuter s) θ hθ x).const_mul _
  have h2 : HasDerivAt
      (fun t : ℝ => ∑ s : BoolVec k, cw.wOuter s *
        ∑ a : BoolVec k, cw.wInner s a * phi_k k (path t) (cw.pInner s a))
      (∑ s : BoolVec k, cw.wOuter s *
        ∑ a : BoolVec k, cw.wInner s a * phiCoordinateDerivative (cw.pInner s a) θ x) 0 := by
    refine HasDerivAt.fun_sum fun s _ => ?_
    exact (HasDerivAt.fun_sum fun a _ => (phi_k_hasDerivAt_coord (cw.pInner s a) θ hθ x).const_mul _).const_mul _
  have h3 : HasDerivAt (fun t : ℝ => ∑ b : BoolVec k, cw.wB b *
      phi_k k (path t) ((cw.pB b).map (tauBoolVecEquiv k).symm))
      (∑ b : BoolVec k, cw.wB b * phiCoordinateDerivative ((cw.pB b).map (tauBoolVecEquiv k).symm) θ x) 0 :=
    HasDerivAt.fun_sum fun b _ => (phi_k_hasDerivAt_coord _ θ hθ x).const_mul _
  have h4 : HasDerivAt (fun t : ℝ => ∑ b : BoolVec k, cw.wB b * phi_k k (path t) (cw.pB b))
      (∑ b : BoolVec k, cw.wB b * phiCoordinateDerivative (cw.pB b) θ x) 0 :=
    HasDerivAt.fun_sum fun b _ => (phi_k_hasDerivAt_coord _ θ hθ x).const_mul _
  exact (((h1.const_mul (-(1 - cw.lam))).add (h2.const_mul 2)).add
    (h3.const_mul (1 - cw.lam))).sub (h4.const_mul (1 + cw.lam))

/-- The gradient of the mirror kernel at a positive product atom sums the one-letter gradients. -/
theorem ChordWitness.ell_k_gradient_at_prodAtom {k : ℕ} (cw : ChordWitness)
    (θ : Fin k → Bool → ℝ) (hθ : ∀ i b, 0 < θ i b) (x : BoolVec k) :
    HasDerivAt
      (fun t : ℝ => cw.ell_k k (fun y => prodAtom θ y + t * (if y = x then 1 else 0)))
      (((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i, cw.ell1Partial (θ i false) (θ i true) (x i)) 0 := by
  rw [← cw.ell_kPartial_prodAtom θ hθ]
  exact cw.ell_k_hasDerivAt_coord _ (fun y => Finset.prod_pos fun i _ => hθ i (y i)) x

/-- A lower bound on the second derivative gives the quantitative KKT gap on a line segment. -/
theorem kkt_gap_of_second_derivative
    (g d D : ℝ → ℝ) (μ : ℝ) (hzero : g 0 = 0) (hstationary : d 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (d t) t)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt d (D t) t)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, μ ≤ D t) : μ / 2 ≤ g 1 := by
  let a : ℝ → ℝ := fun t => d t - μ * t
  have ha (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt a (D t - μ) t := by
    have hlin : HasDerivAt (fun z : ℝ => μ * z) μ t := by
      simpa only [id, mul_one] using (hasDerivAt_id t).const_mul μ
    exact (hd t ht).sub hlin
  have hamono : MonotoneOn a (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro t ht
      exact (ha t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (ha t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(ha t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (hD t (interior_subset ht))
  let b : ℝ → ℝ := fun t => g t - μ / 2 * t ^ 2
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt b (a t) t := by
    have hquad : HasDerivAt (fun z : ℝ => μ / 2 * z ^ 2) (μ * t) t := by
      convert ((hasDerivAt_id t).pow 2).const_mul (μ / 2) using 1
      · rfl
      · dsimp [id]
        ring
    exact (hg t ht).sub hquad
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hbmono : MonotoneOn b (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro t ht
      exact (hb t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hb t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hb t ht').deriv]
      simpa [a, hstationary] using hamono h0 ht' ht'.1
  have h := hbmono h0 h1 zero_le_one
  simp [b, hzero] at h
  linarith

/-- A failure of convexity on the one-letter simplex persists on a two-letter affine section. -/
theorem ChordWitness.not_convex_ell2J_of_ell1J (cw : ChordWitness)
    (h : ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => cw.ell1J t (1 - t))) :
    ¬ ConvexOn ℝ (simplexSet 2) (cw.ell_kJ 2) := by
  let θ (t : ℝ) (i : Fin 2) (b : Bool) : ℝ :=
    if i = 0 then (if b then 1 - t else t) else 1 / 2
  let chart (t : ℝ) : BoolVec 2 → ℝ := prodAtom (θ t)
  have hnonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) (b : Bool) :
      0 ≤ θ t i b := by
    by_cases hi : i = 0 <;> cases b <;> simp [θ, hi, ht.1, sub_nonneg.mpr ht.2]
  have hsum (t : ℝ) (i : Fin 2) : θ t i false + θ t i true = 1 := by
    by_cases hi : i = 0 <;> norm_num [θ, hi]
  have hmem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : chart t ∈ simplexSet 2 := by
    refine ⟨fun x => Finset.prod_nonneg fun i _ => hnonneg ht i (x i), ?_⟩
    unfold chart prodAtom BoolVec
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => by simpa [Fintype.sum_bool, add_comm] using hsum t i
  have hformula {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      cw.ell_kJ 2 (chart t) = (cw.ell1J t (1 - t) + cw.ell1J (1 / 2) (1 / 2)) / 2 := by
    rw [show chart t = prodAtom (θ t) from rfl, cw.ell_kJ_prodAtom (θ t) (hnonneg ht) (hsum t)]
    norm_num [θ, Fin.sum_univ_two]
    ring
  have haff (a b u v : ℝ) (hab : a + b = 1) :
      chart (a * u + b * v) = a • chart u + b • chart v := by
    funext x
    simp only [chart, prodAtom, Fin.prod_univ_two, θ, ↓reduceIte, Fin.isValue,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    cases x 0 <;> simp <;> linarith
  intro hc
  apply h
  refine ⟨convex_Icc _ _, ?_⟩
  intro u hu v hv a b ha hb hab
  have huv : a * u + b * v ∈ Set.Icc (0 : ℝ) 1 := by
    exact (convex_Icc (0 : ℝ) 1) hu hv ha hb hab
  have hel := hc.2 (hmem hu) (hmem hv) ha hb hab
  rw [← haff a b u v hab, hformula huv,
    hformula hu, hformula hv] at hel
  simp only [smul_eq_mul] at hel ⊢
  nlinarith only [hel, congrArg (fun c : ℝ => c * cw.ell1J (1 / 2) (1 / 2)) hab]

/-- Difference-of-convex log-sum functional matching `cw.ell_k 2` on `Δ_4`. -/
noncomputable def dcLogSum {n K M : ℕ}
    (α : Fin n → ℝ) (c : Fin K → ℝ) (d : Fin M → ℝ)
    (p : Fin K → Fin n → ℝ) (q : Fin M → Fin n → ℝ) (θ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, α i * (θ i * log2 (θ i))) +
  (∑ k : Fin K, c k * ((∑ i, p k i * θ i) * log2 (∑ i, p k i * θ i))) -
  (∑ m : Fin M, d m * ((∑ i, q m i * θ i) * log2 (∑ i, q m i * θ i)))

/-- **Proposition 4(a), exact connection between `∇² (dcLogSum)` and `loewner_hessian_lower_bound`:**
For any `θ` in the positive box `[lo, hi]` and any direction `v : Fin n → ℝ`, the second
directional derivative of `t ↦ dcLogSum α c d p q (θ + t v)` at `t = 0` exists, equals the exact
quadratic form in `loewner_hessian_lower_bound`, and is bounded below by the box Loewner form. -/
theorem dcLogSum_second_deriv_ge_loewner {n K M : ℕ}
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i)
    (c : Fin K → ℝ) (hc : ∀ k, 0 ≤ c k)
    (d : Fin M → ℝ) (hd : ∀ m, 0 ≤ d m)
    (p : Fin K → Fin n → ℝ) (hp : ∀ k i, 0 ≤ p k i)
    (q : Fin M → Fin n → ℝ) (hq : ∀ m i, 0 ≤ q m i)
    (lo hi θ : Fin n → ℝ)
    (hlo_pos : ∀ i, 0 < lo i)
    (hθ_mem : ∀ i, lo i ≤ θ i ∧ θ i ≤ hi i)
    (hp_pos : ∀ k, 0 < ∑ i, p k i * lo i)
    (hq_pos : ∀ m, 0 < ∑ i, q m i * lo i)
    (v : Fin n → ℝ) :
    ∃ g1 g2 : ℝ,
      HasDerivAt (fun t : ℝ => dcLogSum α c d p q (fun i => θ i + t * v i)) g1 0 ∧
      HasDerivAt (fun t : ℝ =>
        (∑ i : Fin n, α i * (v i * log2 (θ i + t * v i) + v i / Real.log 2)) +
        (∑ k : Fin K, c k * ((∑ i, p k i * v i) * log2 (∑ i, p k i * (θ i + t * v i)) + (∑ i, p k i * v i) / Real.log 2)) -
        (∑ m : Fin M, d m * ((∑ i, q m i * v i) * log2 (∑ i, q m i * (θ i + t * v i)) + (∑ i, q m i * v i) / Real.log 2))) g2 0 ∧
      (Real.log 2)⁻¹ * (
        (∑ i : Fin n, α i * (v i) ^ 2 / hi i) +
        (∑ k : Fin K, c k * (∑ i, p k i * v i) ^ 2 / (∑ i, p k i * hi i)) -
        (∑ m : Fin M, d m * (∑ i, q m i * v i) ^ 2 / (∑ i, q m i * lo i))) ≤ g2 := by
  have hθ_pos : ∀ i, 0 < θ i := fun i => lt_of_lt_of_le (hlo_pos i) (hθ_mem i).1
  have hpθ_pos : ∀ k, 0 < ∑ i, p k i * θ i := fun k =>
    lt_of_lt_of_le (hp_pos k) (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hθ_mem i).1 (hp k i))
  have hqθ_pos : ∀ m, 0 < ∑ i, q m i * θ i := fun m =>
    lt_of_lt_of_le (hq_pos m) (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hθ_mem i).1 (hq m i))
  refine ⟨(∑ i : Fin n, α i * (v i * log2 (θ i) + v i / Real.log 2)) +
      (∑ k : Fin K, c k * ((∑ i, p k i * v i) * log2 (∑ i, p k i * θ i) +
        (∑ i, p k i * v i) / Real.log 2)) -
      (∑ m : Fin M, d m * ((∑ i, q m i * v i) * log2 (∑ i, q m i * θ i) +
        (∑ i, q m i * v i) / Real.log 2)), (Real.log 2)⁻¹ * (
      (∑ i : Fin n, α i * (v i) ^ 2 / θ i) +
      (∑ k : Fin K, c k * (∑ i, p k i * v i) ^ 2 / (∑ i, p k i * θ i)) -
      (∑ m : Fin M, d m * (∑ i, q m i * v i) ^ 2 / (∑ i, q m i * θ i))), ?_, ?_,
    loewner_hessian_lower_bound α hα c hc d hd p hp q hq lo hi θ hlo_pos hθ_mem hp_pos hq_pos v⟩
  · unfold dcLogSum
    have h1 : HasDerivAt (fun t : ℝ => ∑ i : Fin n, α i * ((θ i + t * v i) * log2 (θ i + t * v i)))
        (∑ i : Fin n, α i * (v i * log2 (θ i) + v i / Real.log 2)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have h := ((linear_mul_log2_hasSecondDerivAt (b := v i) (hθ_pos i)).1).const_mul (α i)
      convert h using 1; funext t; ring_nf
    have h2 : HasDerivAt (fun t : ℝ => ∑ k : Fin K, c k * ((∑ i, p k i * (θ i + t * v i)) * log2 (∑ i, p k i * (θ i + t * v i))))
        (∑ k : Fin K, c k * ((∑ i, p k i * v i) * log2 (∑ i, p k i * θ i) + (∑ i, p k i * v i) / Real.log 2)) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have h := ((linear_mul_log2_hasSecondDerivAt (b := ∑ i, p k i * v i) (hpθ_pos k)).1).const_mul (c k)
      convert h using 1; funext t
      have hlin : (∑ i, p k i * (θ i + t * v i)) = (∑ i, p k i * θ i) + (∑ i, p k i * v i) * t := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]
    have h3 : HasDerivAt (fun t : ℝ => ∑ m : Fin M, d m * ((∑ i, q m i * (θ i + t * v i)) * log2 (∑ i, q m i * (θ i + t * v i))))
        (∑ m : Fin M, d m * ((∑ i, q m i * v i) * log2 (∑ i, q m i * θ i) + (∑ i, q m i * v i) / Real.log 2)) 0 := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      have h := ((linear_mul_log2_hasSecondDerivAt (b := ∑ i, q m i * v i) (hqθ_pos m)).1).const_mul (d m)
      convert h using 1; funext t
      have hlin : (∑ i, q m i * (θ i + t * v i)) = (∑ i, q m i * θ i) + (∑ i, q m i * v i) * t := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]
    exact (h1.add h2).sub h3
  · have h1 : HasDerivAt (fun t : ℝ => ∑ i : Fin n, α i * (v i * log2 (θ i + t * v i) + v i / Real.log 2))
        (∑ i : Fin n, α i * ((Real.log 2)⁻¹ * (v i) ^ 2 / θ i)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have h := ((linear_mul_log2_hasSecondDerivAt (b := v i) (hθ_pos i)).2).const_mul (α i)
      convert h using 1; funext t; ring_nf
    have h2 : HasDerivAt (fun t : ℝ => ∑ k : Fin K, c k * ((∑ i, p k i * v i) * log2 (∑ i, p k i * (θ i + t * v i)) + (∑ i, p k i * v i) / Real.log 2))
        (∑ k : Fin K, c k * ((Real.log 2)⁻¹ * (∑ i, p k i * v i) ^ 2 / (∑ i, p k i * θ i))) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have h := ((linear_mul_log2_hasSecondDerivAt (b := ∑ i, p k i * v i) (hpθ_pos k)).2).const_mul (c k)
      convert h using 1; funext t
      have hlin : (∑ i, p k i * (θ i + t * v i)) = (∑ i, p k i * θ i) + (∑ i, p k i * v i) * t := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]
    have h3 : HasDerivAt (fun t : ℝ => ∑ m : Fin M, d m * ((∑ i, q m i * v i) * log2 (∑ i, q m i * (θ i + t * v i)) + (∑ i, q m i * v i) / Real.log 2))
        (∑ m : Fin M, d m * ((Real.log 2)⁻¹ * (∑ i, q m i * v i) ^ 2 / (∑ i, q m i * θ i))) 0 := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      have h := ((linear_mul_log2_hasSecondDerivAt (b := ∑ i, q m i * v i) (hqθ_pos m)).2).const_mul (d m)
      convert h using 1; funext t
      have hlin : (∑ i, q m i * (θ i + t * v i)) = (∑ i, q m i * θ i) + (∑ i, q m i * v i) * t := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]
    convert (h1.add h2).sub h3 using 1
    rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun k _ => by ring
    · refine Finset.sum_congr rfl fun m _ => by ring

private lemma phi_1_pos_log_formula {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    phi_1 a b t =
      (1 - t) * (a * log2 a) + t * (b * log2 b) -
        (((1 - t) * a + t * b) * log2 ((1 - t) * a + t * b)) := by
  have hq : 0 < (1 - t) * a + t * b := by
    rcases ht0.eq_or_lt with ht | ht
    · simpa [← ht] using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) ha.le) (mul_pos ht hb)
  simp only [phi_1, negPLogP, not_le.mpr ha, not_le.mpr hb, not_le.mpr hq, ite_false]
  ring

private lemma phi_1_tangent_derivative {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (fun s : ℝ => phi_1 (a + s) (b - s) t)
      (phiOnePartial a b t false - phiOnePartial a b t true) 0 := by
  let q := (1 - t) * a + t * b
  let d := 1 - t - t
  have hq : 0 < q := by
    rcases ht0.eq_or_lt with ht | ht
    · simpa [q, ← ht] using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) ha.le) (mul_pos ht hb)
  have hnearA : ∀ᶠ s : ℝ in 𝓝 0, 0 < a + s :=
    (continuous_const.add continuous_id).continuousAt.eventually_const_lt (by simpa using ha)
  have hnearB : ∀ᶠ s : ℝ in 𝓝 0, 0 < b - s :=
    (continuous_const.sub continuous_id).continuousAt.eventually_const_lt (by simpa using hb)
  have hA := ((linear_mul_log2_hasSecondDerivAt (b := 1) ha).1).const_mul (1 - t)
  have hB := ((linear_mul_log2_hasSecondDerivAt (b := -1) hb).1).const_mul t
  have hQ := (linear_mul_log2_hasSecondDerivAt (b := d) hq).1
  have hder := ((hA.add hB).sub hQ).congr_of_eventuallyEq
    (f₁ := fun s => phi_1 (a + s) (b - s) t) (by
      filter_upwards [hnearA, hnearB] with s hsA hsB
      rw [phi_1_pos_log_formula hsA hsB ht0 ht1,
        show (1 - t) * (a + s) + t * (b - s) = q + d * s by dsimp [q, d]; ring]
      simp [sub_eq_add_neg])
  convert hder using 1
  simp only [phiOnePartial, Bool.false_eq_true, ite_false, ite_true, mul_one, neg_mul, one_mul]
  change (1 - t) * (log2 a - log2 q) - t * (log2 b - log2 q) = _
  dsimp only [d]
  ring

private lemma phi_1_euler {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a * phiOnePartial a b t false + b * phiOnePartial a b t true = phi_1 a b t := by
  rw [phi_1_pos_log_formula ha hb ht0 ht1]
  simp only [phiOnePartial, Bool.false_eq_true, ite_false, ite_true]
  ring

private lemma ChordWitness.ell1_euler (cw : ChordWitness) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * cw.ell1Partial a b false + b * cw.ell1Partial a b true = cw.ell1 a b := by
  have hxL0 : 0 ≤ cw.xL := cw.hxL0.le
  have hxL1 : cw.xL ≤ 1 := by linarith [cw.hxL_lt]
  have hxR0 : 0 ≤ cw.xR := by linarith [cw.hrL_gt, cw.hrL_lt]
  have hxR1 : cw.xR ≤ 1 := cw.hxR_lt.le
  have hrL0 : 0 ≤ cw.rL := by linarith [cw.hrL_gt]
  have hrL1 : cw.rL ≤ 1 := (cw.hrL_lt.trans cw.hxR_lt).le
  have hbR0 : 0 ≤ cw.bR := by linarith [cw.hbR_gt]
  have hbR1 : cw.bR ≤ 1 := cw.hbR_lt.le
  have hL := phi_1_euler ha hb hxL0 hxL1
  have hM := phi_1_euler ha hb hrL0 hrL1
  have hR := phi_1_euler ha hb hxR0 hxR1
  have hB := phi_1_euler ha hb hbR0 hbR1
  have hB' := phi_1_euler ha hb (sub_nonneg.mpr hbR1) (by linarith : 1 - cw.bR ≤ 1)
  unfold ChordWitness.ell1Partial ChordWitness.ell1
  linear_combination
    (-cw.wL * (1 - cw.lam)) * hL +
      (2 * cw.wL * cw.uL1) * hM + (cw.wR * (1 + cw.lam)) * hR +
      (cw.uB1 * (1 - cw.lam)) * hB' - (cw.uB1 * (1 + cw.lam)) * hB

/-- One-letter equality and tangent stationarity identify both likelihood-coordinate multipliers. -/
theorem ChordWitness.ell1Partial_of_tangency (cw : ChordWitness) {a b lam0 lam1 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = 1)
    (hvalue : cw.ell1 a b = lam0 * a + lam1 * b)
    (hder : cw.ell1Partial a b false - cw.ell1Partial a b true = lam0 - lam1) :
    cw.ell1Partial a b false = lam0 ∧ cw.ell1Partial a b true = lam1 := by
  have hEuler := cw.ell1_euler ha hb
  have h0 : cw.ell1Partial a b false = lam0 := by
    linear_combination hEuler + hvalue + b * hder - (cw.ell1Partial a b false - lam0) * hsum
  exact ⟨h0, by linarith⟩


/-- Differentiating the one-letter chord along the simplex tangent gives the partial difference. -/
theorem ChordWitness.ell1_hasDerivAt_tangent (cw : ChordWitness) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun s : ℝ => cw.ell1 (a + s) (b - s))
      (cw.ell1Partial a b false - cw.ell1Partial a b true) 0 := by
  have hxL0 : 0 ≤ cw.xL := cw.hxL0.le
  have hxL1 : cw.xL ≤ 1 := by linarith [cw.hxL_lt]
  have hxR0 : 0 ≤ cw.xR := by linarith [cw.hrL_gt, cw.hrL_lt]
  have hxR1 : cw.xR ≤ 1 := cw.hxR_lt.le
  have hrL0 : 0 ≤ cw.rL := by linarith [cw.hrL_gt]
  have hrL1 : cw.rL ≤ 1 := (cw.hrL_lt.trans cw.hxR_lt).le
  have hbR0 : 0 ≤ cw.bR := by linarith [cw.hbR_gt]
  have hbR1 : cw.bR ≤ 1 := cw.hbR_lt.le
  have hL := (phi_1_tangent_derivative ha hb hxL0 hxL1).const_mul (-cw.wL * (1 - cw.lam))
  have hM := (phi_1_tangent_derivative ha hb hrL0 hrL1).const_mul (2 * cw.wL * cw.uL1)
  have hR := (phi_1_tangent_derivative ha hb hxR0 hxR1).const_mul (cw.wR * (1 + cw.lam))
  have hB := (phi_1_tangent_derivative ha hb hbR0 hbR1).const_mul (cw.uB1 * (1 + cw.lam))
  have hB' := (phi_1_tangent_derivative ha hb (sub_nonneg.mpr hbR1)
    (show 1 - cw.bR ≤ 1 by linarith)).const_mul (cw.uB1 * (1 - cw.lam))
  convert ((((hL.add hM).add hR).add hB').sub hB) using 1
  · rfl
  · unfold ChordWitness.ell1Partial
    ring

private noncomputable def ChordWitness.ell1JPartial (cw : ChordWitness) (a b : ℝ) (x : Bool) : ℝ :=
  (cw.ell1Partial a b x + cw.ell1Partial b a (!x)) / 2

/-- The same tangent derivative for the complement-averaged kernel. -/
theorem ChordWitness.ell1J_hasDerivAt_tangent (cw : ChordWitness) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun s : ℝ => cw.ell1J (a + s) (b - s))
      (cw.ell1JPartial a b false - cw.ell1JPartial a b true) 0 := by
  have hA := cw.ell1_hasDerivAt_tangent ha hb
  have hB : HasDerivAt (fun s : ℝ => cw.ell1 (b - s) (a + s))
      (cw.ell1Partial b a true - cw.ell1Partial b a false) 0 := by
    have hn : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h := (cw.ell1_hasDerivAt_tangent hb ha).comp_of_eq 0 hn (by simp)
    convert h using 1
    · funext t
      simp [Function.comp_def, sub_eq_add_neg]
    · ring
  have h := (hA.add hB).div_const 2
  convert h using 1
  · rfl
  · simp only [ChordWitness.ell1JPartial, Bool.not_false, Bool.not_true]
    ring

private lemma ChordWitness.ell1J_euler (cw : ChordWitness) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * cw.ell1JPartial a b false + b * cw.ell1JPartial a b true = cw.ell1J a b := by
  have h₁ := cw.ell1_euler ha hb
  have h₂ := cw.ell1_euler hb ha
  unfold ChordWitness.ell1JPartial ChordWitness.ell1J
  simp only [Bool.not_false, Bool.not_true]
  linear_combination h₁ / 2 + h₂ / 2

/-- Complement averaging preserves the product-atom gradient factorization. -/
theorem ChordWitness.ell_kJ_gradient_at_prodAtom {k : ℕ} (cw : ChordWitness)
    (θ : Fin k → Bool → ℝ) (hθ : ∀ i b, 0 < θ i b) (x : BoolVec k) :
    HasDerivAt
      (fun t : ℝ => cw.ell_kJ k (fun y => prodAtom θ y + t * (if y = x then 1 else 0)))
      (((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i, cw.ell1JPartial (θ i false) (θ i true) (x i)) 0 := by
  let θflip (i : Fin k) (b : Bool) := θ i (!b)
  let τ := tauBoolVecEquiv k
  have hflip (t : ℝ) :
      (fun y => prodAtom θ y + t * (if y = x then 1 else 0)) ∘ τ.symm =
        fun y => prodAtom θflip y + t * (if y = τ x then 1 else 0) := by
    funext y
    have h : τ.symm y = x ↔ y = τ x := τ.symm_apply_eq
    change prodAtom θflip y + t * (if τ.symm y = x then 1 else 0) =
      prodAtom θflip y + t * (if y = τ x then 1 else 0)
    simp only [h]
  have hA := cw.ell_k_gradient_at_prodAtom θ hθ x
  have hB := cw.ell_k_gradient_at_prodAtom θflip (fun i b => hθ i (!b)) (τ x)
  have h := (hA.add hB).div_const 2
  convert h using 1
  · funext t
    unfold ChordWitness.ell_kJ
    rw [hflip]
    rfl
  · simp only [ChordWitness.ell1JPartial, θflip, Bool.not_false, Bool.not_true]
    change ((2 : ℝ) ^ (k - 1))⁻¹ *
      (∑ i, (cw.ell1Partial (θ i false) (θ i true) (x i) +
        cw.ell1Partial (θ i true) (θ i false) (!(x i))) / 2) = _
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    change ((2 : ℝ) ^ (k - 1))⁻¹ *
      (((∑ i, cw.ell1Partial (θ i false) (θ i true) (x i)) +
        ∑ i, cw.ell1Partial (θ i true) (θ i false) (!(x i))) / 2) =
      (((2 : ℝ) ^ (k - 1))⁻¹ * (∑ i, cw.ell1Partial (θ i false) (θ i true) (x i)) +
        ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i, cw.ell1Partial (θ i true) (θ i false) (!(x i))) / 2
    ring


private lemma phi_1_hasDerivAt_simplex (p x : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => phi_1 t (1 - t) p)
      (phiOnePartial x (1 - x) p false - phiOnePartial x (1 - x) p true) x := by
  have hshift : HasDerivAt (fun t : ℝ => t - x) 1 x := by
    simpa only [id] using (hasDerivAt_id x).sub_const x
  have h := (phi_1_tangent_derivative hx0 (sub_pos.mpr hx1) hp0 hp1).comp_of_eq x hshift (sub_self x).symm
  convert h using 1
  · funext t
    simp only [Function.comp_apply]
    congr 1 <;> ring
  · ring

private lemma log2_affine_hasDerivAt {a b x : ℝ} (h : 0 < a + b * x) :
    HasDerivAt (fun t : ℝ => log2 (a + b * t)) (b / ((a + b * x) * Real.log 2)) x := by
  have ha : HasDerivAt (fun t : ℝ => a + b * t) b x := by
    simpa only [id, mul_one] using ((hasDerivAt_id x).const_mul b).const_add a
  have hd := (Real.hasDerivAt_log h.ne').comp x ha
  simpa only [Function.comp_apply, log2, div_div, ← div_eq_inv_mul] using hd.div_const (Real.log 2)

/-- The midpoint curvature used by the scalar interval certificate. -/
theorem phi_1_midpoint_curvature (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasDerivAt (deriv (fun t : ℝ => phi_1 t (1 - t) p))
      (8 * p * (1 - p) / Real.log 2) (1 / 2) := by
  let D (x : ℝ) := (1 - p) * log2 x - p * log2 (1 - x) - (1 - 2 * p) * log2 (p + (1 - 2 * p) * x)
  have hnear0 : ∀ᶠ x : ℝ in 𝓝 (1 / 2), 0 < x :=
    Ioi_mem_nhds (by norm_num)
  have hnear1 : ∀ᶠ x : ℝ in 𝓝 (1 / 2), x < 1 :=
    Iio_mem_nhds (by norm_num)
  have hEq : deriv (fun t : ℝ => phi_1 t (1 - t) p) =ᶠ[𝓝 (1 / 2)] D := by
    filter_upwards [hnear0, hnear1] with x hx0 hx1
    rw [(phi_1_hasDerivAt_simplex p x hp0 hp1 hx0 hx1).deriv]
    dsimp only [D, phiOnePartial]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [show (1 - p) * x + p * (1 - x) = p + (1 - 2 * p) * x by ring]
    ring
  have hA := log2_affine_hasDerivAt (a := 0) (b := 1) (x := 1 / 2) (by norm_num)
  have hB := log2_affine_hasDerivAt (a := 1) (b := -1) (x := 1 / 2) (by norm_num)
  have hC := log2_affine_hasDerivAt (a := p) (b := 1 - 2 * p) (x := 1 / 2)
    (by linarith : 0 < p + (1 - 2 * p) * (1 / 2))
  refine HasDerivAt.congr_of_eventuallyEq (f := D) ?_ hEq
  have hD := ((hA.const_mul (1 - p)).sub (hB.const_mul p)).sub (hC.const_mul (1 - 2 * p))
  convert hD using 1
  · funext x
    simp [D, sub_eq_add_neg]
  · have hl2 := (Real.log_pos one_lt_two).ne'
    rw [show p + (1 - 2 * p) * (1 / 2) = 1 / 2 by ring]
    norm_num
    field_simp [hl2]
    <;> ring

private noncomputable def phiSym (p x : ℝ) : ℝ :=
  (phi_1 x (1 - x) p + phi_1 (1 - x) x p) / 2

private lemma phi_1_swap (a b p : ℝ) : phi_1 b a p = phi_1 a b (1 - p) := by
  unfold phi_1
  rw [show (1 - (1 - p)) * a + (1 - p) * b = (1 - p) * b + p * a by ring]
  ring

private lemma phiSym_eq (p : ℝ) : phiSym p =
    fun x => (phi_1 x (1 - x) p + phi_1 x (1 - x) (1 - p)) / 2 := by
  funext x
  unfold phiSym
  rw [phi_1_swap x (1 - x) p]

private lemma phiSym_differentiableAt (p x : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1) : DifferentiableAt ℝ (phiSym p) x := by
  have hA := (phi_1_hasDerivAt_simplex p x hp0 hp1 hx0 hx1).differentiableAt
  have hB := (phi_1_hasDerivAt_simplex (1 - p) x (sub_nonneg.mpr hp1) (by linarith) hx0 hx1).differentiableAt
  have h := (hA.add hB).div_const 2
  rw [phiSym_eq]
  exact h

private lemma phiSym_midpoint_curvature (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasDerivAt (deriv (phiSym p)) (8 * p * (1 - p) / Real.log 2) (1 / 2) := by
  let F (q : ℝ) (x : ℝ) := phi_1 x (1 - x) q
  have hnear0 : ∀ᶠ x : ℝ in 𝓝 (1 / 2), 0 < x := Ioi_mem_nhds (by norm_num)
  have hnear1 : ∀ᶠ x : ℝ in 𝓝 (1 / 2), x < 1 := Iio_mem_nhds (by norm_num)
  have hEq : deriv (phiSym p) =ᶠ[𝓝 (1 / 2)]
      (fun x => (deriv (F p) x + deriv (F (1 - p)) x) / 2) := by
    filter_upwards [hnear0, hnear1] with x hx0 hx1
    have hA := (phi_1_hasDerivAt_simplex p x hp0 hp1 hx0 hx1).differentiableAt.hasDerivAt
    have hB := (phi_1_hasDerivAt_simplex (1 - p) x (sub_nonneg.mpr hp1) (by linarith) hx0 hx1).differentiableAt.hasDerivAt
    have h : HasDerivAt (phiSym p) ((deriv (F p) x + deriv (F (1 - p)) x) / 2) x := by
      rw [phiSym_eq]
      exact (hA.add hB).div_const 2
    exact h.deriv
  have hA := phi_1_midpoint_curvature p hp0 hp1
  have hB := phi_1_midpoint_curvature (1 - p) (sub_nonneg.mpr hp1) (by linarith)
  have h := ((hA.add hB).div_const 2).congr_of_eventuallyEq hEq
  convert h using 1 <;> ring

private noncomputable def phiMidpointCurvature (p : ℝ) : ℝ :=
  8 * p * (1 - p) / Real.log 2

/-- The exact expression evaluated by Task 4 for the single-auxiliary kernel. -/
noncomputable def ChordWitness.ell1JMidpointCurvature (cw : ChordWitness) : ℝ :=
  -cw.wL * phiMidpointCurvature cw.xL +
  2 * cw.wL * cw.uL1 * phiMidpointCurvature cw.rL +
  cw.wR * phiMidpointCurvature cw.xR

/-- Proposition 4(b), scalar certificate and its two convexity consequences. -/
theorem ChordWitness.ell1J_midpoint_curvature (cw : ChordWitness) (hlam : cw.lam = 0) :
    HasDerivAt (deriv (fun x => cw.ell1J x (1 - x))) cw.ell1JMidpointCurvature (1 / 2) ∧
    (cw.ell1JMidpointCurvature < 0 →
      ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => cw.ell1J x (1 - x))) ∧
    (cw.ell1JMidpointCurvature < 0 → ¬ ConvexOn ℝ (simplexSet 2) (cw.ell_kJ 2)) := by
  have hxL : 0 ≤ cw.xL ∧ cw.xL ≤ 1 := ⟨cw.hxL0.le, by linarith [cw.hxL_lt]⟩
  have hrL : 0 ≤ cw.rL ∧ cw.rL ≤ 1 := ⟨by linarith [cw.hrL_gt], by linarith [cw.hrL_lt, cw.hxR_lt]⟩
  have hxR : 0 ≤ cw.xR ∧ cw.xR ≤ 1 := ⟨by linarith [cw.hrL_gt, cw.hrL_lt], cw.hxR_lt.le⟩
  have hF : (fun x => cw.ell1J x (1 - x)) =
      fun x => -cw.wL * phiSym cw.xL x + 2 * cw.wL * cw.uL1 * phiSym cw.rL x +
        cw.wR * phiSym cw.xR x := by
    funext x
    rw [ChordWitness.ell1J_eq (cw := cw) hlam]
    unfold phiSym
    ring
  have hFirst (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
      HasDerivAt (fun x => cw.ell1J x (1 - x))
        (-cw.wL * deriv (phiSym cw.xL) x + 2 * cw.wL * cw.uL1 * deriv (phiSym cw.rL) x +
          cw.wR * deriv (phiSym cw.xR) x) x := by
    rw [hF]
    have hL := (phiSym_differentiableAt cw.xL x hxL.1 hxL.2 hx0 hx1).hasDerivAt.const_mul (-cw.wL)
    have hM := (phiSym_differentiableAt cw.rL x hrL.1 hrL.2 hx0 hx1).hasDerivAt.const_mul (2 * cw.wL * cw.uL1)
    have hR := (phiSym_differentiableAt cw.xR x hxR.1 hxR.2 hx0 hx1).hasDerivAt.const_mul cw.wR
    exact (hL.add hM).add hR
  have hnear0 : ∀ᶠ x : ℝ in 𝓝 (1 / 2), 0 < x := Ioi_mem_nhds (by norm_num)
  have hnear1 : ∀ᶠ x : ℝ in 𝓝 (1 / 2), x < 1 := Iio_mem_nhds (by norm_num)
  have h1 : ∀ᶠ x : ℝ in 𝓝 (1 / 2),
      HasDerivAt (fun x => cw.ell1J x (1 - x)) (deriv (fun x => cw.ell1J x (1 - x)) x) x := by
    filter_upwards [hnear0, hnear1] with x hx0 hx1
    have h := hFirst x hx0 hx1
    rw [h.deriv]
    exact h
  have hEq : deriv (fun x => cw.ell1J x (1 - x)) =ᶠ[𝓝 (1 / 2)]
      (fun x => -cw.wL * deriv (phiSym cw.xL) x + 2 * cw.wL * cw.uL1 * deriv (phiSym cw.rL) x +
        cw.wR * deriv (phiSym cw.xR) x) := by
    filter_upwards [hnear0, hnear1] with x hx0 hx1
    exact (hFirst x hx0 hx1).deriv
  have hL := (phiSym_midpoint_curvature cw.xL hxL.1 hxL.2).const_mul (-cw.wL)
  have hM := (phiSym_midpoint_curvature cw.rL hrL.1 hrL.2).const_mul (2 * cw.wL * cw.uL1)
  have hR := (phiSym_midpoint_curvature cw.xR hxR.1 hxR.2).const_mul cw.wR
  have h2 : HasDerivAt (deriv (fun x => cw.ell1J x (1 - x))) cw.ell1JMidpointCurvature (1 / 2) :=
    ((hL.add hM).add hR).congr_of_eventuallyEq hEq
  have hSingle (h : cw.ell1JMidpointCurvature < 0) :
      ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => cw.ell1J x (1 - x)) :=
    not_convex_of_neg_second_deriv (d1 := 0) (by norm_num) (by norm_num) h h1 h2
  exact ⟨h2, hSingle, fun h => cw.not_convex_ell2J_of_ell1J (hSingle h)⟩

/-- The rounded `F_J` chord of Task 4. At `λ = 0` the complement-averaged kernel does not depend on `bR`. -/
noncomputable def roundedJChord : ChordWitness where
  xL := 23698582803027811131 / 10^20
  rL := 77702129400137062965 / 10^20
  xR := 88324574401719642761 / 10^20
  bR := 3 / 4
  lam := 0
  hxL0 := by norm_num
  hxL_lt := by norm_num
  hrL_gt := by norm_num
  hrL_lt := by norm_num
  hxR_lt := by norm_num
  hbR_gt := by norm_num
  hbR_lt := by norm_num
  hlam0 := le_rfl
  hlam1 := zero_le_one

/-- Proposition 4(b) for the exact rational data of the printed curvature certificate. -/
theorem roundedJ_midpoint_curvature :
    HasDerivAt (deriv (fun x => roundedJChord.ell1J x (1 - x)))
      roundedJChord.ell1JMidpointCurvature (1 / 2) ∧
    roundedJChord.ell1JMidpointCurvature ∈ Set.Icc (-(29889 / 10^6)) (-(29888 / 10^6)) ∧
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => roundedJChord.ell1J x (1 - x)) ∧
    ¬ ConvexOn ℝ (simplexSet 2) (roundedJChord.ell_kJ 2) := by
  let cw := roundedJChord
  let shape (p : ℝ) := 8 * p * (1 - p)
  let q := -cw.wL * shape cw.xL + 2 * cw.wL * cw.uL1 * shape cw.rL + cw.wR * shape cw.xR
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have heq : roundedJChord.ell1JMidpointCurvature = q / Real.log 2 := by
    unfold ChordWitness.ell1JMidpointCurvature phiMidpointCurvature
    dsimp only [q, shape, cw]
    ring
  have hlo : (-(29889 / 10^6) : ℝ) * 0.6931471803 ≤ q := by
    norm_num [q, shape, cw, roundedJChord, ChordWitness.wL, ChordWitness.wR, ChordWitness.uL1]
  have hhi : q ≤ (-(29888 / 10^6) : ℝ) * 0.6931471808 := by
    norm_num [q, shape, cw, roundedJChord, ChordWitness.wL, ChordWitness.wR, ChordWitness.uL1]
  have hInterval : roundedJChord.ell1JMidpointCurvature ∈ Set.Icc (-(29889 / 10^6)) (-(29888 / 10^6)) := by
    rw [heq]
    exact ⟨(le_div_iff₀ hlog).mpr ((mul_le_mul_of_nonpos_left Real.log_two_gt_d9.le (by norm_num)).trans hlo),
      (div_le_iff₀ hlog).mpr (hhi.trans (mul_le_mul_of_nonpos_left Real.log_two_lt_d9.le (by norm_num)))⟩
  have hneg : roundedJChord.ell1JMidpointCurvature < 0 := hInterval.2.trans_lt (by norm_num)
  have hCurv := roundedJChord.ell1J_midpoint_curvature rfl
  exact ⟨hCurv.1, hInterval, hCurv.2.1 hneg, hCurv.2.2 hneg⟩

/-- Exact tangencies on each one-letter factor give the tensor-product configuration’s multiplier gradient. -/
theorem ChordWitness.ell_k_gradient_matches_multiplier {k : ℕ} (cw : ChordWitness)
    (θ : Fin k → Bool → ℝ) (hθ : ∀ i b, 0 < θ i b) (hSum : ∀ i, θ i false + θ i true = 1)
    (lam0 lam1 : ℝ)
    (hValue : ∀ i, cw.ell1 (θ i false) (θ i true) = lam0 * θ i false + lam1 * θ i true)
    (hTang : ∀ i, HasDerivAt (fun t : ℝ => cw.ell1 (θ i false + t) (θ i true - t)) (lam0 - lam1) 0)
    (x : BoolVec k) :
    HasDerivAt (fun t : ℝ => cw.ell_k k (fun y => prodAtom θ y + t * (if y = x then 1 else 0)))
      (kLetterMultiplier k lam0 lam1 x) 0 := by
  have hp (i : Fin k) := cw.ell1Partial_of_tangency (hθ i false) (hθ i true) (hSum i) (hValue i)
    ((cw.ell1_hasDerivAt_tangent (hθ i false) (hθ i true)).unique (hTang i))
  have h := cw.ell_k_gradient_at_prodAtom θ hθ x
  convert h using 1
  unfold kLetterMultiplier
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : x i
  · exact (hp i).1.symm
  · exact (hp i).2.symm

/-- The symmetric counterpart uses one-letter tangencies of the complement-averaged kernel. -/
theorem ChordWitness.ell_kJ_gradient_matches_multiplier {k : ℕ} (cw : ChordWitness)
    (θ : Fin k → Bool → ℝ) (hθ : ∀ i b, 0 < θ i b) (hSum : ∀ i, θ i false + θ i true = 1)
    (lam0 lam1 : ℝ)
    (hValue : ∀ i, cw.ell1J (θ i false) (θ i true) = lam0 * θ i false + lam1 * θ i true)
    (hTang : ∀ i, HasDerivAt (fun t : ℝ => cw.ell1J (θ i false + t) (θ i true - t)) (lam0 - lam1) 0)
    (x : BoolVec k) :
    HasDerivAt (fun t : ℝ => cw.ell_kJ k (fun y => prodAtom θ y + t * (if y = x then 1 else 0)))
      (kLetterMultiplier k lam0 lam1 x) 0 := by
  have hp (i : Fin k) : cw.ell1JPartial (θ i false) (θ i true) false = lam0 ∧
      cw.ell1JPartial (θ i false) (θ i true) true = lam1 := by
    let a := θ i false
    let b := θ i true
    have he := cw.ell1J_euler (hθ i false) (hθ i true)
    have ht := (cw.ell1J_hasDerivAt_tangent (hθ i false) (hθ i true)).unique (hTang i)
    have h0 : cw.ell1JPartial a b false = lam0 := by
      linear_combination he + hValue i + b * ht - (cw.ell1JPartial a b false - lam0) * hSum i
    exact ⟨h0, by linarith⟩
  have h := cw.ell_kJ_gradient_at_prodAtom θ hθ x
  convert h using 1
  unfold kLetterMultiplier
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : x i
  · exact (hp i).1.symm
  · exact (hp i).2.symm

private lemma logLinearForm_flip {k : ℕ} (p : ProbDist (BoolVec k)) (θ : BoolVec k → ℝ) :
    logLinearForm p (θ ∘ (tauBoolVecEquiv k).symm) =
      logLinearForm (p.map (tauBoolVecEquiv k).symm) θ := by
  let τ := tauBoolVecEquiv k
  have h : (∑ x, p.pmf x * θ (τ.symm x)) = ∑ x, p.pmf (τ x) * θ x :=
    Fintype.sum_equiv τ.symm _ _ (fun x => by simp)
  unfold logLinearForm
  simp_rw [tau_prior_pmf, Function.comp_apply]
  rw [h]

private lemma kkt_flip_prior_twice {k : ℕ} (p : ProbDist (BoolVec k)) :
    (p.map (tauBoolVecEquiv k).symm).map (tauBoolVecEquiv k).symm = p := by
  apply probDist_eq_of_pmf_eq
  intro x
  rw [tau_prior_pmf, tau_prior_pmf]
  exact congrArg p.pmf (funext fun i => Bool.not_not (x i))

/-- In the single-auxiliary log-sum decomposition, only the averaged outer and inner chords remain. -/
theorem ChordWitness.ell_kJ_log_decomposition {k : ℕ} (cw : ChordWitness) (hlam : cw.lam = 0)
    (θ : BoolVec k → ℝ) (hθ : ∀ x, 0 < θ x) :
    cw.ell_kJ k θ =
      (∑ x, (ProbDist.uniform : ProbDist (BoolVec k)).pmf x * (θ x * log2 (θ x))) +
      ((∑ s : BoolVec k, cw.wOuter s * logLinearForm (cw.pOuter s) θ) +
        (∑ s : BoolVec k, cw.wOuter s * logLinearForm ((cw.pOuter s).map (tauBoolVecEquiv k).symm) θ)) / 2 -
      (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * logLinearForm (cw.pInner s a) θ) -
      (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k,
        cw.wInner s a * logLinearForm ((cw.pInner s a).map (tauBoolVecEquiv k).symm) θ) := by
  let τ := tauBoolVecEquiv k
  have hdiag : (∑ x, (ProbDist.uniform : ProbDist (BoolVec k)).pmf x *
      ((θ ∘ τ.symm) x * log2 ((θ ∘ τ.symm) x))) =
      ∑ x, (ProbDist.uniform : ProbDist (BoolVec k)).pmf x * (θ x * log2 (θ x)) := by
    apply Fintype.sum_equiv τ.symm
    intro x
    rfl
  unfold ChordWitness.ell_kJ
  rw [cw.ell_k_log_decomposition θ hθ, cw.ell_k_log_decomposition (θ ∘ τ.symm) (fun x => hθ (τ.symm x)),
    hlam, hdiag]
  dsimp only [τ]
  simp only [logLinearForm_flip, kkt_flip_prior_twice]
  ring

/-- The interior binary-entropy slope used in the stationary system. -/
noncomputable def kktEntropySlope (x : ℝ) : ℝ := log2 (1 - x) - log2 x

/-- Each coordinate of the likelihood atom for a binary conditional auxiliary law. -/
noncomputable def kktBinaryAtom (g0 g1 : ℝ) (a x : Bool) : ℝ :=
  let u := if a then 1 - g0 else g0
  let v := if a then 1 - g1 else g1
  (if x then v else u) / (u + v)

private lemma kktBinaryAtom_pos {g0 g1 : ℝ} (hg0 : 0 < g0) (hg1 : 0 < g1)
    (hg0' : g0 < 1) (hg1' : g1 < 1) (a x : Bool) : 0 < kktBinaryAtom g0 g1 a x := by
  have c0 := sub_pos.mpr hg0'
  have c1 := sub_pos.mpr hg1'
  cases a <;> cases x <;> simp only [kktBinaryAtom, Bool.false_eq_true, ite_false, ite_true] <;> positivity

private lemma kktBinaryAtom_sum {g0 g1 : ℝ} (hg0 : 0 < g0) (hg1 : 0 < g1)
    (hg0' : g0 < 1) (hg1' : g1 < 1) (a : Bool) :
    kktBinaryAtom g0 g1 a false + kktBinaryAtom g0 g1 a true = 1 := by
  cases a <;> simp only [kktBinaryAtom, Bool.false_eq_true, ite_false, ite_true, ← add_div] <;>
    exact div_self (by linarith)

private lemma phiOnePartial_normalized (u v p : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : Bool) :
    phiOnePartial (u / (u + v)) (v / (u + v)) p x =
      (if x then p else 1 - p) * (log2 (if x then v else u) - log2 ((1 - p) * u + p * v)) := by
  have hq : 0 < (1 - p) * u + p * v := by
    rcases hp.1.eq_or_lt with h | h
    · simpa [← h] using hu
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp.2) hu.le) (mul_pos h hv)
  have hh : 0 < u + v := add_pos hu hv
  have hQ : (1 - p) * (u / (u + v)) + p * (v / (u + v)) = ((1 - p) * u + p * v) / (u + v) := by ring
  unfold phiOnePartial
  rw [hQ, log2_div_pos hq hh]
  cases x
  · simp only [Bool.false_eq_true, ite_false, log2_div_pos hu hh]
    ring
  · simp only [ite_true, log2_div_pos hv hh]
    ring

/-- The two chord-prior residual terms `dG0`, `dG1` of the binary GK root system. -/
noncomputable def kktMirrorResidualTerm (g0 g1 p : ℝ) (x : Bool) : ℝ :=
  (if x then p else 1 - p) * (kktEntropySlope ((1 - p) * g0 + p * g1) - kktEntropySlope (if x then g1 else g0))

private lemma phiOnePartial_diff_binary_atoms {g0 g1 p : ℝ} (hg0 : 0 < g0) (hg1 : 0 < g1)
    (hg0' : g0 < 1) (hg1' : g1 < 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : Bool) :
    phiOnePartial (kktBinaryAtom g0 g1 false false) (kktBinaryAtom g0 g1 false true) p x -
      phiOnePartial (kktBinaryAtom g0 g1 true false) (kktBinaryAtom g0 g1 true true) p x =
        kktMirrorResidualTerm g0 g1 p x := by
  simp only [kktBinaryAtom, Bool.false_eq_true, ite_false, ite_true]
  rw [phiOnePartial_normalized g0 g1 p hg0 hg1 hp,
    phiOnePartial_normalized (1 - g0) (1 - g1) p (sub_pos.mpr hg0') (sub_pos.mpr hg1') hp]
  rw [show (1 - p) * (1 - g0) + p * (1 - g1) = 1 - ((1 - p) * g0 + p * g1) by ring]
  unfold kktMirrorResidualTerm kktEntropySlope
  cases x <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- The `g0` and `g1` equations certified by the two GK Krawczyk systems. -/
noncomputable def ChordWitness.kktMirrorRootResidual (cw : ChordWitness) (g0 g1 : ℝ) (x : Bool) : ℝ :=
  -cw.wL * (1 - cw.lam) * kktMirrorResidualTerm g0 g1 cw.xL x +
  2 * cw.wL * cw.uL1 * kktMirrorResidualTerm g0 g1 cw.rL x +
  cw.wR * (1 + cw.lam) * kktMirrorResidualTerm g0 g1 cw.xR x +
  cw.uB1 * (1 - cw.lam) * kktMirrorResidualTerm g0 g1 (1 - cw.bR) x -
  cw.uB1 * (1 + cw.lam) * kktMirrorResidualTerm g0 g1 cw.bR x

private lemma ChordWitness.ell1_partial_diff_eq_root_residual (cw : ChordWitness) {g0 g1 : ℝ}
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hg0' : g0 < 1) (hg1' : g1 < 1) (x : Bool) :
    cw.ell1Partial (kktBinaryAtom g0 g1 false false) (kktBinaryAtom g0 g1 false true) x -
      cw.ell1Partial (kktBinaryAtom g0 g1 true false) (kktBinaryAtom g0 g1 true true) x =
        cw.kktMirrorRootResidual g0 g1 x := by
  have h (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :=
    phiOnePartial_diff_binary_atoms hg0 hg1 hg0' hg1' hp x
  have hL := h cw.xL ⟨cw.hxL0.le, by linarith [cw.hxL_lt]⟩
  have hM := h cw.rL ⟨by linarith [cw.hrL_gt], (cw.hrL_lt.trans cw.hxR_lt).le⟩
  have hR := h cw.xR ⟨by linarith [cw.hrL_lt, cw.hrL_gt], cw.hxR_lt.le⟩
  have hB := h cw.bR ⟨by linarith [cw.hbR_gt], cw.hbR_lt.le⟩
  have hB' := h (1 - cw.bR) ⟨sub_nonneg.mpr cw.hbR_lt.le, by linarith [cw.hbR_gt]⟩
  unfold ChordWitness.ell1Partial ChordWitness.kktMirrorRootResidual
  linear_combination (-cw.wL * (1 - cw.lam)) * hL + 2 * cw.wL * cw.uL1 * hM +
    cw.wR * (1 + cw.lam) * hR + cw.uB1 * (1 - cw.lam) * hB' - cw.uB1 * (1 + cw.lam) * hB

/-- An exact interior root of the GK stationary system supplies common contact multipliers for both atoms. -/
theorem ChordWitness.kktMirror_contact_of_root (cw : ChordWitness) {g0 g1 : ℝ}
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hg0' : g0 < 1) (hg1' : g1 < 1)
    (hRoot : ∀ x, cw.kktMirrorRootResidual g0 g1 x = 0) :
    let φ := kktBinaryAtom g0 g1
    ∃ lam0 lam1, (∀ b i, 0 < φ b i) ∧ (∀ b, φ b false + φ b true = 1) ∧
      (∀ b, cw.ell1 (φ b false) (φ b true) = lam0 * φ b false + lam1 * φ b true) ∧
      (∀ b, HasDerivAt (fun t : ℝ => cw.ell1 (φ b false + t) (φ b true - t)) (lam0 - lam1) 0) := by
  let φ := kktBinaryAtom g0 g1
  let lam (x : Bool) := cw.ell1Partial (φ false false) (φ false true) x
  have hPos := kktBinaryAtom_pos hg0 hg1 hg0' hg1'
  have hSum := kktBinaryAtom_sum hg0 hg1 hg0' hg1'
  have hLam (b x : Bool) : cw.ell1Partial (φ b false) (φ b true) x = lam x := by
    cases b
    · rfl
    · exact (sub_eq_zero.mp ((cw.ell1_partial_diff_eq_root_residual hg0 hg1 hg0' hg1' x).trans (hRoot x))).symm
  refine ⟨lam false, lam true, hPos, hSum, fun b => ?_, fun b => ?_⟩
  · have he := cw.ell1_euler (hPos b false) (hPos b true)
    rw [hLam b false, hLam b true] at he
    linarith only [he]
  · have h := cw.ell1_hasDerivAt_tangent (hPos b false) (hPos b true)
    rwa [hLam b false, hLam b true] at h

/-- The one-dimensional entropy derivative `dIJ_da` in the symmetric Krawczyk system. -/
noncomputable def kktSingleResidualTerm (a p : ℝ) : ℝ :=
  (1 - 2 * p) * kktEntropySlope ((1 - p) * a + p * (1 - a)) - kktEntropySlope a

private lemma kktEntropySlope_compl (x : ℝ) : kktEntropySlope (1 - x) = -kktEntropySlope x := by
  unfold kktEntropySlope
  rw [show 1 - (1 - x) = x by ring]
  ring

private lemma kktSingleResidualTerm_compl (a p : ℝ) :
    kktSingleResidualTerm a (1 - p) = kktSingleResidualTerm a p := by
  unfold kktSingleResidualTerm
  rw [show (1 - (1 - p)) * a + (1 - p) * (1 - a) = 1 - ((1 - p) * a + p * (1 - a)) by ring,
    kktEntropySlope_compl]
  ring

private lemma kktMirrorResidualTerm_diff_single (a p : ℝ) :
    kktMirrorResidualTerm a (1 - a) p false - kktMirrorResidualTerm a (1 - a) p true =
      kktSingleResidualTerm a p := by
  simp only [kktMirrorResidualTerm, kktSingleResidualTerm, Bool.false_eq_true, ite_false, ite_true,
    kktEntropySlope_compl]
  ring

/-- The `a` equation of the symmetric single-auxiliary Krawczyk system. -/
noncomputable def ChordWitness.kktSingleRootResidual (cw : ChordWitness) (a : ℝ) : ℝ :=
  -cw.wL * kktSingleResidualTerm a cw.xL +
  2 * cw.wL * cw.uL1 * kktSingleResidualTerm a cw.rL + cw.wR * kktSingleResidualTerm a cw.xR

private lemma ChordWitness.kktMirrorRootResidual_diff_single (cw : ChordWitness) (hlam : cw.lam = 0)
    (a : ℝ) : cw.kktMirrorRootResidual a (1 - a) false - cw.kktMirrorRootResidual a (1 - a) true =
      cw.kktSingleRootResidual a := by
  have hL := kktMirrorResidualTerm_diff_single a cw.xL
  have hM := kktMirrorResidualTerm_diff_single a cw.rL
  have hR := kktMirrorResidualTerm_diff_single a cw.xR
  have hB := kktMirrorResidualTerm_diff_single a cw.bR
  have hB' := kktMirrorResidualTerm_diff_single a (1 - cw.bR)
  rw [kktSingleResidualTerm_compl] at hB'
  unfold ChordWitness.kktMirrorRootResidual ChordWitness.kktSingleRootResidual
  rw [hlam]
  linear_combination -cw.wL * hL + 2 * cw.wL * cw.uL1 * hM + cw.wR * hR + cw.uB1 * hB' - cw.uB1 * hB

private lemma kktBinaryAtom_symmetric (a : ℝ) (b x : Bool) :
    kktBinaryAtom a (1 - a) b x = if b = x then a else 1 - a := by
  cases b <;> cases x <;> simp [kktBinaryAtom] <;> ring

private lemma ChordWitness.ell1J_partial_diff_eq_root_residual (cw : ChordWitness) (hlam : cw.lam = 0)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    2 * (cw.ell1JPartial a (1 - a) false - cw.ell1JPartial a (1 - a) true) = cw.kktSingleRootResidual a := by
  have hF := cw.ell1_partial_diff_eq_root_residual ha (sub_pos.mpr ha') ha' (by linarith) false
  have hT := cw.ell1_partial_diff_eq_root_residual ha (sub_pos.mpr ha') ha' (by linarith) true
  simp only [kktBinaryAtom_symmetric, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at hF hT
  rw [← cw.kktMirrorRootResidual_diff_single hlam a]
  unfold ChordWitness.ell1JPartial
  simp only [Bool.not_false, Bool.not_true]
  linear_combination hF - hT

/-- An exact interior root for the single-auxiliary system gives stationary contacts on its two symmetric atoms. -/
theorem ChordWitness.kktSingle_contact_of_root (cw : ChordWitness) (hlam : cw.lam = 0)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) (hRoot : cw.kktSingleRootResidual a = 0) :
    let φ := kktBinaryAtom a (1 - a)
    ∃ lam, (∀ b i, 0 < φ b i) ∧ (∀ b, φ b false + φ b true = 1) ∧
      (∀ b, cw.ell1J (φ b false) (φ b true) = lam * φ b false + lam * φ b true) ∧
      (∀ b, HasDerivAt (fun t : ℝ => cw.ell1J (φ b false + t) (φ b true - t)) 0 0) := by
  let φ := kktBinaryAtom a (1 - a)
  let lam := cw.ell1J a (1 - a)
  have hPos := kktBinaryAtom_pos ha (sub_pos.mpr ha') ha' (by linarith : 1 - a < 1)
  have hSum := kktBinaryAtom_sum ha (sub_pos.mpr ha') ha' (by linarith : 1 - a < 1)
  have hRes := cw.ell1J_partial_diff_eq_root_residual hlam ha ha'
  rw [hRoot] at hRes
  have hStat (b : Bool) : cw.ell1JPartial (φ b false) (φ b true) false - cw.ell1JPartial (φ b false) (φ b true) true = 0 := by
    cases b <;> simp only [φ, kktBinaryAtom_symmetric, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
    · linarith only [hRes]
    · unfold ChordWitness.ell1JPartial at hRes ⊢
      simp only [Bool.not_false, Bool.not_true] at hRes ⊢
      linarith only [hRes]
  refine ⟨lam, hPos, hSum, fun b => ?_, fun b => ?_⟩
  · have hNa : lam * φ b false + lam * φ b true = lam := by rw [← mul_add, hSum b, mul_one]
    rw [hNa]
    cases b <;> simp only [φ, kktBinaryAtom_symmetric, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, lam]
    · unfold ChordWitness.ell1J
      ring
  · have h := cw.ell1J_hasDerivAt_tangent (hPos b false) (hPos b true)
    rwa [hStat b] at h

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_k_log_decomposition,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_k_gradient_at_prodAtom,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_kJ_gradient_at_prodAtom,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell1Partial_of_tangency,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell1J_hasDerivAt_tangent,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell1J_midpoint_curvature,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.roundedJ_midpoint_curvature,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dcLogSum_second_deriv_ge_loewner,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kkt_gap_of_second_derivative,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_k_gradient_matches_multiplier,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_kJ_gradient_matches_multiplier,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_kJ_log_decomposition,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.kktMirror_contact_of_root,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.kktSingle_contact_of_root] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
