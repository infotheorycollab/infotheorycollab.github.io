import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Lemma 4 (`lem:gauss_inj`): Gaussian-Convolution Injectivity

Complete Lean 4 formalization of Lemma 4 (`lem:gauss_inj`) from
`paper/monostatic-isac-finite-coherence-tradeoff/main.tex` (Appendix D):
If `h : EuclideanSpace ℝ (Fin d) → ℝ` is continuous with at most quadratic growth
`|h y| ≤ C (1 + ‖y‖²)` and satisfies `∫ y, h y * exp(-‖x - y‖² / (2v)) = 0` for all `x`
(`v > 0`), then `h ≡ 0`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory Filter Topology Real Complex Set Finset
open scoped RealInnerProductSpace FourierTransform

/-- A complex-differentiable function `f : ℂ → ℂ` vanishing on `ℝ` vanishes identically on `ℂ`. -/
lemma complex_entire_eq_zero_of_real {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : ∀ x : ℝ, f (x : ℂ) = 0) : ∀ z : ℂ, f z = 0 := by
  have hana : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVopen, hV0, hVU⟩ := hU
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hVopen 0 hV0
    refine ⟨((r / 2 : ℝ) : ℂ), hVU ⟨hrball ?_, ?_⟩, hreal (r / 2)⟩
    · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < r / 2)]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      linarith
  have heq := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq
  exact fun z => heq (Set.mem_univ z)

/-- A coordinate-wise entire function `L : (Fin d → ℂ) → ℂ` vanishing on `ℝ^d` vanishes on `ℂ^d`. -/
lemma multi_entire_eq_zero_of_real :
    ∀ (d : ℕ) (L : (Fin d → ℂ) → ℂ),
      (∀ (i : Fin d) (z : Fin d → ℂ), Differentiable ℂ (fun t : ℂ => L (Function.update z i t))) →
      (∀ x : Fin d → ℝ, L (fun i => (x i : ℂ)) = 0) →
      ∀ z : Fin d → ℂ, L z = 0
  | 0, L, _, hreal, z => by
    have hz : z = fun i => ((0 : ℝ) : ℂ) := Subsingleton.elim _ _
    rw [hz]
    exact hreal (fun _ => 0)
  | d + 1, L, hdiff, hreal, z => by
    -- Induction on d: for fixed real x0, z' ↦ L (Fin.cons x0 z') is coordinate-wise entire and vanishes on ℝ^d
    have hreal0 : ∀ (x0 : ℝ) (z' : Fin d → ℂ), L (Fin.cons (x0 : ℂ) z') = 0 := by
      intro x0 z'
      refine multi_entire_eq_zero_of_real d (fun w => L (Fin.cons (x0 : ℂ) w)) ?_ ?_ z'
      · intro i w
        have hupd : (fun t : ℂ => L (Fin.cons (x0 : ℂ) (Function.update w i t))) =
            (fun t : ℂ => L (Function.update (Fin.cons (x0 : ℂ) w) i.succ t)) := by
          ext t; congr 1; ext j
          refine Fin.cases ?_ ?_ j
          · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
          · intro j'; by_cases hji : j' = i <;> simp [hji, Function.update]
        rw [hupd]
        exact hdiff i.succ (Fin.cons (x0 : ℂ) w)
      · intro x'
        have hcons : Fin.cons (α := fun _ => ℂ) (x0 : ℂ) (fun i => (x' i : ℂ)) =
            fun j => (Fin.cons (α := fun _ => ℝ) x0 x' j : ℂ) := by
          ext j; refine Fin.cases (by simp) (fun j' => by simp) j
        rw [hcons]
        exact hreal (Fin.cons x0 x')
    -- Now fix z' = Fin.tail z and apply 1D identity theorem to t ↦ L (Fin.cons t z')
    let z' : Fin d → ℂ := Fin.tail z
    have h1d : Differentiable ℂ (fun t : ℂ => L (Fin.cons t z')) := by
      have hupd : (fun t : ℂ => L (Fin.cons t z')) =
          (fun t : ℂ => L (Function.update z 0 t)) := by
        ext t; congr 1; ext j
        refine Fin.cases (by simp) (fun j' => by simp [z', Fin.tail, Function.update]) j
      rw [hupd]
      exact hdiff 0 z
    have h0 := complex_entire_eq_zero_of_real h1d (fun x0 => hreal0 x0 z') (z 0)
    have hz : Fin.cons (z 0) z' = z := Fin.cons_self_tail z
    rwa [hz] at h0

/-- Product Gaussian integrability on `EuclideanSpace ℝ (Fin d)`:
`y ↦ (1 + ‖y‖²) * exp(-c * ‖y‖² + a * ‖y‖)` is integrable for `c > 0`. -/
lemma integrable_quad_mul_exp_neg_sq {d : ℕ} {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      (1 + ‖y‖ ^ 2) * Real.exp (-c * ‖y‖ ^ 2 + a * ‖y‖)) := by
  -- Bound (1 + r²) * exp(-c r² + a r) ≤ M * exp(-(c/2) r²)
  have hc2 : 0 < c / 2 := by linarith
  -- Since (1 + r²) * exp(-(c/4) r²) and exp(-(c/4) r² + a r) are bounded on [0, ∞):
  have h1 : ∀ r : ℝ, 0 ≤ r → (1 + r ^ 2) * Real.exp (-(c / 4) * r ^ 2) ≤ 1 + 4 / c := by
    intro r _
    have hexp : 1 + (c / 4) * r ^ 2 ≤ Real.exp ((c / 4) * r ^ 2) := by
      linarith [Real.add_one_le_exp ((c / 4) * r ^ 2)]
    have hpos : 0 < Real.exp ((c / 4) * r ^ 2) := Real.exp_pos _
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have hmul : (1 + 4 / c) * (1 + (c / 4) * r ^ 2) = 1 + 4 / c + (c / 4 + 1) * r ^ 2 := by
      field_simp
    have hle1 : 1 + r ^ 2 ≤ (1 + 4 / c) * (1 + (c / 4) * r ^ 2) := by
      rw [hmul]
      have : 0 ≤ 4 / c := by positivity
      have : 0 ≤ (c / 4) * r ^ 2 := by positivity
      nlinarith
    exact hle1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have h2 : ∀ r : ℝ, -(c / 4) * r ^ 2 + a * r ≤ a ^ 2 / c := by
    intro r
    have hsq : 0 ≤ (Real.sqrt (c / 4) * r - a / (2 * Real.sqrt (c / 4))) ^ 2 := sq_nonneg _
    have hsc : Real.sqrt (c / 4) ^ 2 = c / 4 := Real.sq_sqrt (by linarith)
    have hsp : 0 < Real.sqrt (c / 4) := Real.sqrt_pos.mpr (by linarith)
    have hexp : (Real.sqrt (c / 4) * r - a / (2 * Real.sqrt (c / 4))) ^ 2 =
        (c / 4) * r ^ 2 - a * r + a ^ 2 / c := by
      have hne : Real.sqrt (c / 4) ≠ 0 := hsp.ne'
      field_simp
      rw [hsc]
      ring
    linarith
  let M : ℝ := (1 + 4 / c) * Real.exp (a ^ 2 / c)
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin d) => M * Real.exp (-(c / 2) * ‖y‖ ^ 2)) := by
    have hbase : Integrable (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-(c / 2) * ‖y‖ ^ 2)) := by
      have hcexp := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := EuclideanSpace ℝ (Fin d)) (b := ((c / 2 : ℝ) : ℂ)) (by simpa using hc2) 0 0
      have hnorm := hcexp.norm
      refine hnorm.congr (Eventually.of_forall (fun y => ?_))
      simp only [zero_mul, add_zero, Complex.norm_exp]
      congr 1
      have : (-(↑(c / 2) : ℂ) * (‖y‖ : ℂ) ^ 2).re = -(c / 2) * ‖y‖ ^ 2 := by
        norm_cast
      exact this
    exact hbase.const_mul M
  refine hdom.mono' ?_ (Eventually.of_forall (fun y => ?_))
  · exact (by fun_prop : Continuous (fun y : EuclideanSpace ℝ (Fin d) =>
      (1 + ‖y‖ ^ 2) * Real.exp (-c * ‖y‖ ^ 2 + a * ‖y‖))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hsplit : -c * ‖y‖ ^ 2 + a * ‖y‖ =
        (-(c / 4) * ‖y‖ ^ 2) + (-(c / 4) * ‖y‖ ^ 2 + a * ‖y‖) + (-(c / 2) * ‖y‖ ^ 2) := by ring
    rw [hsplit, Real.exp_add, Real.exp_add]
    have ha1 := h1 ‖y‖ (norm_nonneg y)
    have ha2 : Real.exp (-(c / 4) * ‖y‖ ^ 2 + a * ‖y‖) ≤ Real.exp (a ^ 2 / c) :=
      Real.exp_le_exp.mpr (h2 ‖y‖)
    calc (1 + ‖y‖ ^ 2) * (Real.exp (-(c / 4) * ‖y‖ ^ 2) *
            Real.exp (-(c / 4) * ‖y‖ ^ 2 + a * ‖y‖) * Real.exp (-(c / 2) * ‖y‖ ^ 2))
        = ((1 + ‖y‖ ^ 2) * Real.exp (-(c / 4) * ‖y‖ ^ 2)) *
            Real.exp (-(c / 4) * ‖y‖ ^ 2 + a * ‖y‖) * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by ring
      _ ≤ (1 + 4 / c) * Real.exp (a ^ 2 / c) * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          exact mul_le_mul ha1 ha2 (Real.exp_nonneg _) (by positivity)
      _ = M * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by rfl

/-- **Lemma 4 (`lem:gauss_inj`):** Gaussian-Convolution Injectivity.
If `h : EuclideanSpace ℝ (Fin d) → ℝ` is continuous with at most quadratic growth
`|h y| ≤ C (1 + ‖y‖²)` and satisfies `∫ y, h y * exp(-‖x - y‖² / (2v)) = 0` for all `x`,
then `h ≡ 0`. -/
theorem lem_gauss_inj {d : ℕ} {v C : ℝ} (hv : 0 < v)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (hcont : Continuous h)
    (hgrowth : ∀ y, |h y| ≤ C * (1 + ‖y‖ ^ 2))
    (hconv : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ y : EuclideanSpace ℝ (Fin d), h y * Real.exp (-‖x - y‖ ^ 2 / (2 * v)) = 0) :
    ∀ y : EuclideanSpace ℝ (Fin d), h y = 0 := by
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right _ _
  have hgrowth' : ∀ y, |h y| ≤ C' * (1 + ‖y‖ ^ 2) := fun y =>
    (hgrowth y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- Define weighted function μ(y) = h(y) * exp(-‖y‖² / (2v))
  let μ : EuclideanSpace ℝ (Fin d) → ℂ := fun y =>
    ((h y * Real.exp (-‖y‖ ^ 2 / (2 * v)) : ℝ) : ℂ)
  -- Define bilateral Laplace transform L(z) = ∫ y, μ(y) * exp(∑_j z_j y_j / v)
  let L : (Fin d → ℂ) → ℂ := fun z =>
    ∫ y : EuclideanSpace ℝ (Fin d),
      μ y * Complex.exp (∑ j : Fin d, z j * ((y j : ℝ) : ℂ) / (v : ℂ))
  -- Step 1: L is coordinate-wise entire
  have hL_diff : ∀ (i : Fin d) (z : Fin d → ℂ),
      Differentiable ℂ (fun t : ℂ => L (Function.update z i t)) := by
    intro i z t0
    -- Use dominated differentiation on ball(t0, 1)
    let R : ℝ := ∑ j : Fin d, (‖z j‖ + ‖t0‖ + 1)
    have hR_nn : 0 ≤ R := Finset.sum_nonneg (fun _ _ => by positivity)
    let F : ℂ → EuclideanSpace ℝ (Fin d) → ℂ := fun t y =>
      μ y * Complex.exp (∑ j : Fin d, Function.update z i t j * ((y j : ℝ) : ℂ) / (v : ℂ))
    let F' : ℂ → EuclideanSpace ℝ (Fin d) → ℂ := fun t y =>
      F t y * (((y i : ℝ) : ℂ) / (v : ℂ))
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
      (C' / v) * (1 + ‖y‖ ^ 2) * (1 + ‖y‖) * Real.exp (-(1 / (2 * v)) * ‖y‖ ^ 2 + (R / v) * ‖y‖)
    -- Bound bound(y) by a multiple of (1 + ‖y‖²) * exp(-1/(2v) ‖y‖² + (R/v + 1) ‖y‖)
    have hbound_int : Integrable bound := by
      have hdom := (integrable_quad_mul_exp_neg_sq (d := d)
        (c := 1 / (2 * v)) (by positivity) (R / v + 1)).const_mul (C' / v)
      refine hdom.mono' (by fun_prop : Continuous bound).aestronglyMeasurable
        (Eventually.of_forall (fun y => ?_))
      rw [Real.norm_of_nonneg (by dsimp only [bound]; positivity)]
      dsimp only [bound]
      have h1y : 1 + ‖y‖ ≤ Real.exp ‖y‖ := by linarith [Real.add_one_le_exp ‖y‖]
      have hexp : Real.exp (-(1 / (2 * v)) * ‖y‖ ^ 2 + (R / v) * ‖y‖) * Real.exp ‖y‖ =
          Real.exp (-(1 / (2 * v)) * ‖y‖ ^ 2 + (R / v + 1) * ‖y‖) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (C' / v) * (1 + ‖y‖ ^ 2) * (1 + ‖y‖) * Real.exp (-(1 / (2 * v)) * ‖y‖ ^ 2 + (R / v) * ‖y‖)
          ≤ (C' / v) * (1 + ‖y‖ ^ 2) * Real.exp ‖y‖ * Real.exp (-(1 / (2 * v)) * ‖y‖ ^ 2 + (R / v) * ‖y‖) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            exact mul_le_mul_of_nonneg_left h1y (by positivity)
        _ = (C' / v) * ((1 + ‖y‖ ^ 2) * Real.exp (-(1 / (2 * v)) * ‖y‖ ^ 2 + (R / v + 1) * ‖y‖)) := by
            rw [← hexp]; ring
    have hF_meas : ∀ᶠ t in 𝓝 t0, AEStronglyMeasurable (F t) volume :=
      Eventually.of_forall (fun t => by
        dsimp only [F, μ]
        have : Continuous (fun y : EuclideanSpace ℝ (Fin d) =>
            ((h y * Real.exp (-‖y‖ ^ 2 / (2 * v)) : ℝ) : ℂ) *
              Complex.exp (∑ j : Fin d, Function.update z i t j * ((y j : ℝ) : ℂ) / (v : ℂ))) := by
          fun_prop
        exact this.aestronglyMeasurable)
    have hF_int : Integrable (F t0) volume := by
      have hdom := (integrable_quad_mul_exp_neg_sq (d := d)
        (c := 1 / (2 * v)) (by positivity) (R / v)).const_mul C'
      refine hdom.mono' (hF_meas.self_of_nhds) (Eventually.of_forall (fun y => ?_))
      dsimp only [F, μ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        Complex.norm_exp]
      have hre : (∑ j : Fin d, Function.update z i t0 j * ((y j : ℝ) : ℂ) / (v : ℂ)).re ≤
          (R / v) * ‖y‖ := by
        calc (∑ j : Fin d, Function.update z i t0 j * ((y j : ℝ) : ℂ) / (v : ℂ)).re
            ≤ ‖∑ j : Fin d, Function.update z i t0 j * ((y j : ℝ) : ℂ) / (v : ℂ)‖ := Complex.re_le_norm _
          _ ≤ ∑ j : Fin d, ‖Function.update z i t0 j * ((y j : ℝ) : ℂ) / (v : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin d, ((‖z j‖ + ‖t0‖ + 1) / v) * ‖y‖ := by
              apply Finset.sum_le_sum; intro j _
              rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_pos hv]
              have hyj : |y j| ≤ ‖y‖ := by
                rw [EuclideanSpace.norm_eq]
                have h1 : ‖y j‖ ^ 2 ≤ ∑ k : Fin d, ‖y k‖ ^ 2 :=
                  Finset.single_le_sum (f := fun k : Fin d => ‖y k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
                have := Real.sqrt_le_sqrt h1
                rwa [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at this
              have hupd : ‖Function.update z i t0 j‖ ≤ ‖z j‖ + ‖t0‖ + 1 := by
                by_cases hji : j = i
                · subst hji; simp [Function.update]; linarith [norm_nonneg (z j)]
                · simp [Function.update, hji]; linarith [norm_nonneg t0]
              rw [mul_div_right_comm]
              exact mul_le_mul (div_le_div_of_nonneg_right hupd hv.le) hyj (abs_nonneg _) (by positivity)
          _ = (R / v) * ‖y‖ := by rw [← Finset.sum_mul, ← Finset.sum_div]
      calc |h y| * Real.exp (-‖y‖ ^ 2 / (2 * v)) *
              Real.exp (∑ j : Fin d, Function.update z i t0 j * ((y j : ℝ) : ℂ) / (v : ℂ)).re
          ≤ (C' * (1 + ‖y‖ ^ 2)) * Real.exp (-‖y‖ ^ 2 / (2 * v)) * Real.exp ((R / v) * ‖y‖) := by
            apply mul_le_mul _ (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (hgrowth' y) (Real.exp_nonneg _)
        _ = C' * ((1 + ‖y‖ ^ 2) * Real.exp (-(1 / (2 * v)) * ‖y‖ ^ 2 + (R / v) * ‖y‖)) := by
            rw [Real.exp_add]; ring_nf
    have hF'_meas : AEStronglyMeasurable (F' t0) volume := by
      have : Continuous (F' t0) := by dsimp only [F', F, μ]; fun_prop
      exact this.aestronglyMeasurable
    have hF'_bound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball t0 1, ‖F' t y‖ ≤ bound y :=
      Eventually.of_forall (fun y t ht => by
        have ht_norm : ‖t‖ ≤ ‖t0‖ + 1 := by
          have := Metric.mem_ball.mp ht
          rw [dist_eq_norm] at this
          linarith [norm_sub_norm_le t t0]
        dsimp only [F', F, μ, bound]
        rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos hv, Complex.norm_exp]
        have hy_le : ∀ j : Fin d, |y j| ≤ ‖y‖ := fun j => by
          rw [EuclideanSpace.norm_eq]
          have h1 : ‖y j‖ ^ 2 ≤ ∑ k : Fin d, ‖y k‖ ^ 2 :=
            Finset.single_le_sum (f := fun k : Fin d => ‖y k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
          have := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at this
        have hre : (∑ j : Fin d, Function.update z i t j * ((y j : ℝ) : ℂ) / (v : ℂ)).re ≤
            (R / v) * ‖y‖ := by
          calc (∑ j : Fin d, Function.update z i t j * ((y j : ℝ) : ℂ) / (v : ℂ)).re
              ≤ ‖∑ j : Fin d, Function.update z i t j * ((y j : ℝ) : ℂ) / (v : ℂ)‖ := Complex.re_le_norm _
            _ ≤ ∑ j : Fin d, ‖Function.update z i t j * ((y j : ℝ) : ℂ) / (v : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ j : Fin d, ((‖z j‖ + ‖t0‖ + 1) / v) * ‖y‖ := by
                apply Finset.sum_le_sum; intro j _
                rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                  Real.norm_eq_abs, abs_of_pos hv, mul_div_right_comm]
                have hupd : ‖Function.update z i t j‖ ≤ ‖z j‖ + ‖t0‖ + 1 := by
                  by_cases hji : j = i
                  · subst hji; simp [Function.update]; linarith [norm_nonneg (z j)]
                  · simp [Function.update, hji]; linarith [norm_nonneg t0]
                exact mul_le_mul (div_le_div_of_nonneg_right hupd hv.le) (hy_le j) (abs_nonneg _) (by positivity)
            _ = (R / v) * ‖y‖ := by rw [← Finset.sum_mul, ← Finset.sum_div]
        have hyi : |y i| ≤ 1 + ‖y‖ := by linarith [hy_le i]
        calc |h y| * Real.exp (-‖y‖ ^ 2 / (2 * v)) *
                Real.exp (∑ j : Fin d, Function.update z i t j * ((y j : ℝ) : ℂ) / (v : ℂ)).re *
                (|y i| / v)
            ≤ (C' * (1 + ‖y‖ ^ 2)) * Real.exp (-‖y‖ ^ 2 / (2 * v)) *
                Real.exp ((R / v) * ‖y‖) * ((1 + ‖y‖) / v) := by
              apply mul_le_mul _ (div_le_div_of_nonneg_right hyi hv.le) (by positivity) (by positivity)
              apply mul_le_mul _ (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right (hgrowth' y) (Real.exp_nonneg _)
          _ = (C' / v) * (1 + ‖y‖ ^ 2) * (1 + ‖y‖) *
                Real.exp (-(1 / (2 * v)) * ‖y‖ ^ 2 + (R / v) * ‖y‖) := by
              rw [Real.exp_add]; ring_nf)
    have hF_deriv : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball t0 1, HasDerivAt (fun s => F s y) (F' t y) t :=
      Eventually.of_forall (fun y t _ => by
        dsimp only [F, F']
        have hsum_deriv : HasDerivAt
            (fun s : ℂ => ∑ j : Fin d, Function.update z i s j * ((y j : ℝ) : ℂ) / (v : ℂ))
            (((y i : ℝ) : ℂ) / (v : ℂ)) t := by
          have hsplit : (fun s : ℂ => ∑ j : Fin d, Function.update z i s j * ((y j : ℝ) : ℂ) / (v : ℂ)) =
              (fun s : ℂ => s * (((y i : ℝ) : ℂ) / (v : ℂ)) +
                ∑ j ∈ Finset.univ.erase i, z j * ((y j : ℝ) : ℂ) / (v : ℂ)) := by
            ext s
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [Function.update_self, mul_div_assoc]
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hsplit]
          simpa using ((hasDerivAt_id t).mul_const (((y i : ℝ) : ℂ) / (v : ℂ))).add_const
            (∑ j ∈ Finset.univ.erase i, z j * ((y j : ℝ) : ℂ) / (v : ℂ))
        have hexp_deriv := hsum_deriv.cexp.const_mul (μ y)
        convert hexp_deriv using 1
        ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t0 zero_lt_one)
      hF_meas hF_int hF'_meas hF'_bound hbound_int hF_deriv).2.differentiableAt
  -- Step 2: L vanishes on ℝ^d
  have hL_real : ∀ x : Fin d → ℝ, L (fun i => (x i : ℂ)) = 0 := by
    intro x
    let x' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hEq : ∀ y : EuclideanSpace ℝ (Fin d),
        μ y * Complex.exp (∑ j : Fin d, (x j : ℂ) * ((y j : ℝ) : ℂ) / (v : ℂ)) =
          ((Real.exp (‖x'‖ ^ 2 / (2 * v)) * (h y * Real.exp (-‖x' - y‖ ^ 2 / (2 * v))) : ℝ) : ℂ) := by
      intro y
      dsimp only [μ]
      have hsum : ∑ j : Fin d, (x j : ℂ) * ((y j : ℝ) : ℂ) / (v : ℂ) =
          (((∑ j : Fin d, x j * y j) / v : ℝ) : ℂ) := by
        push_cast
        rw [Finset.sum_div]
      rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      congr 1
      have hnorm : ‖x' - y‖ ^ 2 = ‖x'‖ ^ 2 - 2 * (∑ j : Fin d, x j * y j) + ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, x', WithLp.ofLp_toLp]
        calc ∑ j : Fin d, (x j - y j) ^ 2
            = ∑ j : Fin d, ((x j) ^ 2 - 2 * (x j * y j) + (y j) ^ 2) := by
              apply Finset.sum_congr rfl; intro j _; ring
          _ = (∑ j : Fin d, (x j) ^ 2) - 2 * (∑ j : Fin d, x j * y j) + ∑ j : Fin d, (y j) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add, hnorm]
      congr 2
      field_simp
      ring
    dsimp only [L]
    simp_rw [hEq]
    have hre_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
        Real.exp (‖x'‖ ^ 2 / (2 * v)) * (h y * Real.exp (-‖x' - y‖ ^ 2 / (2 * v)))) := by
      -- Since ‖x' - y‖² ≥ ‖y‖²/2 - ‖x'‖²
      have hdom := (integrable_quad_mul_exp_neg_sq (d := d)
        (c := 1 / (4 * v)) (by positivity) 0).const_mul (C' * Real.exp (‖x'‖ ^ 2 / v))
      refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall (fun y => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have htri : ‖y‖ ^ 2 / 2 - ‖x'‖ ^ 2 ≤ ‖x' - y‖ ^ 2 := by
        have h1 : ‖y‖ ≤ ‖x' - y‖ + ‖x'‖ := by
          calc ‖y‖ = ‖(y - x') + x'‖ := by congr 1; abel
            _ ≤ ‖y - x'‖ + ‖x'‖ := norm_add_le _ _
            _ = ‖x' - y‖ + ‖x'‖ := by rw [norm_sub_rev]
        nlinarith [sq_nonneg (‖x' - y‖ - ‖x'‖), norm_nonneg y, norm_nonneg (x' - y), norm_nonneg x']
      have hexp_le : Real.exp (‖x'‖ ^ 2 / (2 * v)) * Real.exp (-‖x' - y‖ ^ 2 / (2 * v)) ≤
          Real.exp (‖x'‖ ^ 2 / v) * Real.exp (-(1 / (4 * v)) * ‖y‖ ^ 2 + 0 * ‖y‖) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hdiv : -(‖x' - y‖ ^ 2) / (2 * v) ≤ -(‖y‖ ^ 2 / 2 - ‖x'‖ ^ 2) / (2 * v) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hlin : ‖x'‖ ^ 2 / (2 * v) + -(‖y‖ ^ 2 / 2 - ‖x'‖ ^ 2) / (2 * v) =
            ‖x'‖ ^ 2 / v + (-(1 / (4 * v)) * ‖y‖ ^ 2 + 0 * ‖y‖) := by ring
        linarith
      calc Real.exp (‖x'‖ ^ 2 / (2 * v)) * (|h y| * Real.exp (-‖x' - y‖ ^ 2 / (2 * v)))
          = |h y| * (Real.exp (‖x'‖ ^ 2 / (2 * v)) * Real.exp (-‖x' - y‖ ^ 2 / (2 * v))) := by ring
        _ ≤ (C' * (1 + ‖y‖ ^ 2)) * (Real.exp (‖x'‖ ^ 2 / v) *
              Real.exp (-(1 / (4 * v)) * ‖y‖ ^ 2 + 0 * ‖y‖)) :=
            mul_le_mul (hgrowth' y) hexp_le (by positivity) (by positivity)
        _ = C' * Real.exp (‖x'‖ ^ 2 / v) *
              ((1 + ‖y‖ ^ 2) * Real.exp (-(1 / (4 * v)) * ‖y‖ ^ 2 + 0 * ‖y‖)) := by ring
    change ∫ y : EuclideanSpace ℝ (Fin d),
      Complex.ofRealCLM (Real.exp (‖x'‖ ^ 2 / (2 * v)) * (h y * Real.exp (-‖x' - y‖ ^ 2 / (2 * v)))) = 0
    rw [Complex.ofRealCLM.integral_comp_comm hre_int, integral_const_mul, hconv x', mul_zero, map_zero]
  -- Step 3: By multi-variable identity theorem, L ≡ 0 on ℂ^d
  have hL_zero : ∀ z : Fin d → ℂ, L z = 0 := multi_entire_eq_zero_of_real d L hL_diff hL_real
  -- Step 4: Evaluate at z_j = -2π i v ξ_j to get 𝓕 μ = 0
  have hfourier_zero : 𝓕 μ = 0 := by
    ext ξ
    rw [Real.fourier_eq]
    have hEq : ∀ y : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (-⟪y, ξ⟫) • μ y =
          μ y * Complex.exp (∑ j : Fin d, (-2 * Real.pi * Complex.I * v * (ξ j : ℂ)) * ((y j : ℝ) : ℂ) / (v : ℂ)) := by
      intro y
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]
      congr 1
      have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
      have hinn : ⟪y, ξ⟫ = ∑ j : Fin d, ξ j * y j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [star_trivial]
      rw [hinn]
      congr 1
      push_cast
      rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      field_simp
    simp_rw [hEq]
    exact hL_zero (fun j => -2 * Real.pi * Complex.I * v * (ξ j : ℂ))
  -- Step 5: Fourier inversion gives μ = 0, hence h = 0
  have hμ_cont : Continuous μ := by dsimp only [μ]; fun_prop
  have hμ_int : Integrable μ := by
    have hdom := (integrable_quad_mul_exp_neg_sq (d := d)
      (c := 1 / (2 * v)) (by positivity) 0).const_mul C'
    refine hdom.mono' hμ_cont.aestronglyMeasurable (Eventually.of_forall (fun y => ?_))
    dsimp only [μ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 : -(1 / (2 * v)) * ‖y‖ ^ 2 + 0 * ‖y‖ = -‖y‖ ^ 2 / (2 * v) := by ring
    rw [h0]
    have := mul_le_mul_of_nonneg_right (hgrowth' y) (Real.exp_nonneg (-‖y‖ ^ 2 / (2 * v)))
    linarith
  have hμ_zero : μ = 0 := by
    have hinv := hμ_cont.fourierInv_fourier_eq hμ_int (by rw [hfourier_zero]; exact integrable_zero _ _ _)
    rw [hfourier_zero] at hinv
    have h0 : 𝓕⁻ (0 : EuclideanSpace ℝ (Fin d) → ℂ) = 0 := by
      ext x; simp [Real.fourierInv_eq]
    rw [h0] at hinv
    exact hinv.symm
  intro y
  have hμy : μ y = 0 := congrFun hμ_zero y
  dsimp only [μ] at hμy
  have hreal0 : h y * Real.exp (-‖y‖ ^ 2 / (2 * v)) = 0 := Complex.ofReal_eq_zero.mp hμy
  exact (mul_eq_zero.mp hreal0).resolve_right (Real.exp_pos _).ne'

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
