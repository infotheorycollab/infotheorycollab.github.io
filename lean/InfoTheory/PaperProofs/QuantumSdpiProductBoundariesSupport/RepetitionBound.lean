import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.CurvatureF
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.SkewedBkm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Noncommutative Repetition Lower Bound, Pure-Binary CQ Sharpness, and Heterogeneous Odds Bound
(Lemma 2, Theorem 2(1)–(3), Proposition 2)

This module formalizes the remaining analytic and algebraic core of Part I:
- **Lemma 2** (`bkm_pair_integral`, `bregman_le_sup_second_deriv`):
  Exact integral identity `∫_0^1 (2/((1+u)a + (1-u)b) + 2/((1+u)b + (1-u)a)) du = 2 / L(a,b)`
  connecting `g(u) = ⟨H, M_u⁻¹(H)⟩` to the BKM metric, and the second-derivative global-to-local
  domination `D_φ(p, q) ≤ C · D_Bern(p, q)` whenever `t(1-t) φ''(t) ≤ C`.
- **Theorem 2(1)** (`rKernel_hasDerivAt`, `mixture_deriv_le`, `single_crossing_integral_comparison`,
  `spectral_pair_eq_rKernel`):
  Logistic ODE `r_s'(u) = (2u/(1-u²)) r_s(u)(1 - r_s(u))`, differential inequality
  `g'(u) ≤ (2u/(1-u²)) g(u)(1 - g(u))` for any sub-probability mixture of `r_s`, single-crossing
  integral comparison `∫_0^1 f_n(g(u)) du ≥ F(f_n(s_*))`, and exact spectral pairing of `g(u)`
  as a mixture of `r_{s_{ij}}`.
- **Theorem 2(2)** (`pureBinaryPhi_hasDerivAt_pos`, `pureBinaryPhi_strictMonoOn`,
  `pureBinary_localBkm_eq`, `pureBinary_localBkm_le_half`, `pureBinary_nCopy_max_overlap`):
  Strict monotonicity of `φ(u) = 1/u² - ((1-u²)/(2u³)) log((1+u)/(1-u))` on `(0, 1)`, unique
  maximizer `q = 1/2` of `a(q) = 1 - c² φ(u(q))` giving `a(1/2) = F(1 - c²)`, and Hamming-distance
  maximization `max_{x ≠ y} F(1 - c^{2 d_H(x,y)}) = F(1 - c^{2n})`.
- **Theorem 2(3) asymptotics** (`pureBinary_exact_asymptotic`, `pureBinary_lb_asymptotic`,
  `pureBinary_overshoot_asymptotic`):
  Leading and subleading logarithmic asymptotics (eq. (10)) and the `(n/2) log n` overshoot of
  `f_n(F(δ))` over `F(1 - (1 - δ)^n)`.
- **Proposition 2** (`sherman_morrison_hetero_odds`, `hetero_odds_iff`):
  Exact Sherman–Morrison evaluation `(w^T g)^2 / (w^T M w) = S / (1 + S)` for the heterogeneous
  unital-qubit / BSC product covariance matrix `M = diag(g_i(1-g_i)) + g g^T`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### Lemma 2: Integral Representation of the BKM Kernel and Global-to-Local Domination -/

/-- Exact integral of the symmetrized `M_u⁻¹` pair kernel (Lemma 2):
`∫ u in 0..1, (2 / ((1 + u) * a + (1 - u) * b) + 2 / ((1 + u) * b + (1 - u) * a)) = 2 / logMean a b`. -/
theorem bkm_pair_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in (0 : ℝ)..1,
      (2 / ((1 + u) * a + (1 - u) * b) + 2 / ((1 + u) * b + (1 - u) * a)) =
    2 / logMean a b := by
  by_cases hab : a = b
  · subst hab
    have hsimp : ∀ u : ℝ,
        2 / ((1 + u) * a + (1 - u) * a) + 2 / ((1 + u) * a + (1 - u) * a) = 2 / a := by
      intro u
      have h1 : (1 + u) * a + (1 - u) * a = 2 * a := by ring
      rw [h1]; field_simp [ha.ne']; ring
    simp_rw [hsimp]
    rw [intervalIntegral.integral_const, smul_eq_mul, logMean_self a]
    ring
  · have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
    let F : ℝ → ℝ := fun u =>
      (2 / (a - b)) * (Real.log ((1 + u) * a + (1 - u) * b) -
        Real.log ((1 + u) * b + (1 - u) * a))
    have hpos1 : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < (1 + u) * a + (1 - u) * b := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have h1 : 0 < 1 + u := by linarith [hu.1]
      have h2 : 0 ≤ 1 - u := by linarith [hu.2]
      nlinarith
    have hpos2 : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < (1 + u) * b + (1 - u) * a := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have h1 : 0 < 1 + u := by linarith [hu.1]
      have h2 : 0 ≤ 1 - u := by linarith [hu.2]
      nlinarith
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (2 / ((1 + u) * a + (1 - u) * b) + 2 / ((1 + u) * b + (1 - u) * a)) u := by
      intro u hu
      have hp1 := (hpos1 u hu).ne'
      have hp2 := (hpos2 u hu).ne'
      have hd1 : HasDerivAt (fun t => (1 + t) * a + (1 - t) * b) (a - b) u := by
        have h1 : HasDerivAt (fun t => (1 + t) * a) ((0 + 1) * a) u :=
          ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).mul_const a
        have h2 : HasDerivAt (fun t => (1 - t) * b) ((0 - 1) * b) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul_const b
        have h3 := h1.add h2
        rw [show (0 + 1) * a + (0 - 1) * b = a - b by ring] at h3
        exact h3
      have hd2 : HasDerivAt (fun t => (1 + t) * b + (1 - t) * a) (b - a) u := by
        have h1 : HasDerivAt (fun t => (1 + t) * b) ((0 + 1) * b) u :=
          ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).mul_const b
        have h2 : HasDerivAt (fun t => (1 - t) * a) ((0 - 1) * a) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul_const a
        have h3 := h1.add h2
        rw [show (0 + 1) * b + (0 - 1) * a = b - a by ring] at h3
        exact h3
      have hF := ((hd1.log hp1).sub (hd2.log hp2)).const_mul (2 / (a - b))
      convert hF using 1
      field_simp [hsub, hp1, hp2]; ring
    have hint : IntervalIntegrable
        (fun u => 2 / ((1 + u) * a + (1 - u) * b) + 2 / ((1 + u) * b + (1 - u) * a))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      have hc1 : ContinuousOn (fun u : ℝ => (1 + u) * a + (1 - u) * b) (uIcc 0 1) :=
        ((continuousOn_const.add continuousOn_id).mul continuousOn_const).add
          ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
      have hc2 : ContinuousOn (fun u : ℝ => (1 + u) * b + (1 - u) * a) (uIcc 0 1) :=
        ((continuousOn_const.add continuousOn_id).mul continuousOn_const).add
          ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
      exact (continuousOn_const.div hc1 (fun u hu => (hpos1 u hu).ne')).add
        (continuousOn_const.div hc2 (fun u hu => (hpos2 u hu).ne'))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have h1 : (1 + (1 : ℝ)) * a + (1 - 1) * b = 2 * a := by ring
    have h2 : (1 + (1 : ℝ)) * b + (1 - 1) * a = 2 * b := by ring
    have h3 : (1 + (0 : ℝ)) * a + (1 - 0) * b = a + b := by ring
    have h4 : (1 + (0 : ℝ)) * b + (1 - 0) * a = a + b := by ring
    rw [h1, h2, h3, h4, sub_self, mul_zero, sub_zero,
      Real.log_mul (by norm_num) ha.ne', Real.log_mul (by norm_num) hb.ne',
      logMean_eq_div_log_div ha hb hab, Real.log_div ha.ne' hb.ne']
    have hlog_ne : Real.log a - Real.log b ≠ 0 :=
      sub_ne_zero.mpr (fun h => hab (Real.log_injOn_pos ha hb h))
    field_simp [hsub, hlog_ne]; ring

/-- Binary Bernoulli KL divergence in nats: `p log(p/q) + (1-p) log((1-p)/(1-q))`. -/
def bernKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- **Lemma 2 (global-to-local domination via second derivatives)**:
If `φ : ℝ → ℝ` has first derivative `φ'` and second derivative `φ''` on `(0, 1)` with
`t * (1 - t) * φ'' t ≤ C` for all `t ∈ (0, 1)`, then its Bregman divergence satisfies
`φ p - φ q - φ' q * (p - q) ≤ C * bernKL p q` for all `p, q ∈ (0, 1)`. -/
theorem bregman_le_sup_second_deriv {φ φ' φ'' : ℝ → ℝ} {C : ℝ}
    (hφ : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, t * (1 - t) * φ'' t ≤ C)
    {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    φ p - φ q - φ' q * (p - q) ≤ C * bernKL p q := by
  let ψ : ℝ → ℝ := fun t => C * bernKL t q - (φ t - φ q - φ' q * (t - q))
  let ψ' : ℝ → ℝ := fun t =>
    C * (Real.log (t / q) - Real.log ((1 - t) / (1 - q))) - (φ' t - φ' q)
  have hψ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hq0 : 0 < q := hq.1
    have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
    have hd1 : HasDerivAt (fun s => s * Real.log (s / q)) (Real.log (t / q) + 1) t := by
      have hdiv : HasDerivAt (fun s => s / q) (1 / q) t := (hasDerivAt_id t).div_const q
      have hlog := hdiv.log (div_pos ht0 hq0).ne'
      exact ((hasDerivAt_id t).mul hlog).congr_deriv (by
        simp only [id_eq]
        have hne : t / q ≠ 0 := (div_pos ht0 hq0).ne'
        field_simp [ht0.ne', hq0.ne', hne])
    have hd2 : HasDerivAt (fun s => (1 - s) * Real.log ((1 - s) / (1 - q)))
        (-Real.log ((1 - t) / (1 - q)) - 1) t := by
      have h1ms : HasDerivAt (fun s => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hdiv : HasDerivAt (fun s => (1 - s) / (1 - q)) (-1 / (1 - q)) t :=
        h1ms.div_const (1 - q)
      have hlog := hdiv.log (div_pos ht1 hq1).ne'
      exact (h1ms.mul hlog).congr_deriv (by
        have hne : (1 - t) / (1 - q) ≠ 0 := (div_pos ht1 hq1).ne'
        field_simp [ht1.ne', hq1.ne', hne]; ring)
    have hbern : HasDerivAt (fun s => bernKL s q)
        (Real.log (t / q) - Real.log ((1 - t) / (1 - q))) t := by
      have h := hd1.add hd2
      rw [show (Real.log (t / q) + 1) + (-Real.log ((1 - t) / (1 - q)) - 1) =
        Real.log (t / q) - Real.log ((1 - t) / (1 - q)) by ring] at h
      exact h
    have hsub : HasDerivAt (fun s => φ s - φ q - φ' q * (s - q)) (φ' t - φ' q) t := by
      have hlin : HasDerivAt (fun s => φ' q * (s - q)) (φ' q) t := by
        have h := ((hasDerivAt_id t).sub (hasDerivAt_const t q)).const_mul (φ' q)
        rw [show φ' q * (1 - 0) = φ' q by ring] at h; exact h
      have h := ((hφ t ht).sub (hasDerivAt_const t (φ q))).sub hlin
      rw [show φ' t - 0 - φ' q = φ' t - φ' q by ring] at h; exact h
    exact (hbern.const_mul C).sub hsub
  have hψ'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ' (C / (t * (1 - t)) - φ'' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hq0 : 0 < q := hq.1
    have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
    have hd1 : HasDerivAt (fun s => Real.log (s / q)) (1 / t) t := by
      have hdiv : HasDerivAt (fun s => s / q) (1 / q) t := (hasDerivAt_id t).div_const q
      have h := hdiv.log (div_pos ht0 hq0).ne'
      rw [show 1 / q / (t / q) = 1 / t by field_simp [ht0.ne', hq0.ne']] at h; exact h
    have hd2 : HasDerivAt (fun s => Real.log ((1 - s) / (1 - q))) (-1 / (1 - t)) t := by
      have h1ms : HasDerivAt (fun s => 1 - s) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        rw [show (0 : ℝ) - 1 = -1 by ring] at h; exact h
      have hdiv : HasDerivAt (fun s => (1 - s) / (1 - q)) (-1 / (1 - q)) t :=
        h1ms.div_const (1 - q)
      have h := hdiv.log (div_pos ht1 hq1).ne'
      rw [show -1 / (1 - q) / ((1 - t) / (1 - q)) = -1 / (1 - t) by field_simp [ht1.ne', hq1.ne']] at h
      exact h
    have h1 := ((hd1.sub hd2).const_mul C).sub ((hφ' t ht).sub (hasDerivAt_const t (φ' q)))
    rw [show C * (1 / t - -1 / (1 - t)) - (φ'' t - 0) = C / (t * (1 - t)) - φ'' t by
      field_simp [ht0.ne', ht1.ne']; ring] at h1
    exact h1
  have hψ'_mono : MonotoneOn ψ' (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun t ht => (hψ'_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hψ'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := interior_subset ht
      rw [(hψ'_deriv t ht').deriv]
      have hden : 0 < t * (1 - t) := mul_pos ht'.1 (sub_pos.mpr ht'.2)
      rw [sub_nonneg, le_div_iff₀ hden, mul_comm]
      exact hbound t ht'
  have hψq : ψ q = 0 := by
    have hq0 : q ≠ 0 := hq.1.ne'
    have hq1 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
    simp [ψ, bernKL, div_self hq0, div_self hq1]
  have hψ'q : ψ' q = 0 := by
    have hq0 : q ≠ 0 := hq.1.ne'
    have hq1 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
    simp [ψ', div_self hq0, div_self hq1]
  suffices h0 : 0 ≤ ψ p by dsimp [ψ] at h0; linarith
  rcases le_total q p with hqp | hpq
  · have hmono : MonotoneOn ψ (Icc q p) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc q p) ?_ ?_ ?_
      · exact fun t ht => (hψ_deriv t ⟨lt_of_lt_of_le hq.1 ht.1, lt_of_le_of_lt ht.2 hp.2⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hψ_deriv t ⟨lt_trans hq.1 ht.1, lt_trans ht.2 hp.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hq.1 ht.1, lt_trans ht.2 hp.2⟩
        rw [(hψ_deriv t ht_mem).deriv, ← hψ'q]
        exact hψ'_mono hq ht_mem ht.1.le
    rw [← hψq]
    exact hmono (left_mem_Icc.mpr hqp) (right_mem_Icc.mpr hqp) hqp
  · have hanti : AntitoneOn ψ (Icc p q) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc p q) ?_ ?_ ?_
      · exact fun t ht => (hψ_deriv t ⟨lt_of_lt_of_le hp.1 ht.1, lt_of_le_of_lt ht.2 hq.2⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hψ_deriv t ⟨lt_trans hp.1 ht.1, lt_trans ht.2 hq.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hp.1 ht.1, lt_trans ht.2 hq.2⟩
        rw [(hψ_deriv t ht_mem).deriv, ← hψ'q]
        exact hψ'_mono ht_mem hq ht.2.le
    rw [← hψq]
    exact hanti (left_mem_Icc.mpr hpq) (right_mem_Icc.mpr hpq) hpq

/-! ### Theorem 2(1): Spectral Pairing, Logistic Differential Inequality, and Single-Crossing Comparison -/

/-- Exact spectral pairing identity (Theorem 2(1)):
for any `λ₁, λ₂ > 0` and `u ∈ [0, 1)`,
`2 / ((1 + u) λ₁ + (1 - u) λ₂) + 2 / ((1 + u) λ₂ + (1 - u) λ₁) = (λ₁⁻¹ + λ₂⁻¹) · r_{s}(u)`
where `s = 4 λ₁ λ₂ / (λ₁ + λ₂)^2`. -/
theorem spectral_pair_eq_rKernel {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 / ((1 + u) * a + (1 - u) * b) + 2 / ((1 + u) * b + (1 - u) * a) =
      (a⁻¹ + b⁻¹) * binaryCurvature (4 * a * b / (a + b) ^ 2) u := by
  have hab : 0 < a + b := add_pos ha hb
  have hd1 : 0 < (1 + u) * a + (1 - u) * b := by nlinarith
  have hd2 : 0 < (1 + u) * b + (1 - u) * a := by nlinarith
  have hs_le : 4 * a * b / (a + b) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hab)]
    nlinarith [sq_nonneg (a - b)]
  have hden : 0 < 1 - (1 - 4 * a * b / (a + b) ^ 2) * u ^ 2 := by
    have hu2 : u ^ 2 < 1 := by nlinarith
    have h1ms : 0 ≤ 1 - 4 * a * b / (a + b) ^ 2 := sub_nonneg.mpr hs_le
    have h1ms_le : 1 - 4 * a * b / (a + b) ^ 2 ≤ 1 := by
      have : 0 < 4 * a * b / (a + b) ^ 2 := div_pos (by positivity) (sq_pos_of_pos hab)
      linarith
    nlinarith
  unfold binaryCurvature
  have h1 : 1 - (1 - 4 * a * b / (a + b) ^ 2) * u ^ 2 =
      ((1 + u) * a + (1 - u) * b) * ((1 + u) * b + (1 - u) * a) / (a + b) ^ 2 := by
    field_simp [hab.ne']; ring
  rw [h1]
  field_simp [ha.ne', hb.ne', hab.ne', hd1.ne', hd2.ne']; ring

/-- Exact logistic ODE for `binaryCurvature` (Appendix A / Theorem 2(1)):
`r_s'(u) = (2 u / (1 - u^2)) · r_s(u) · (1 - r_s(u))` for `s ∈ [0, 1]` and `u ∈ [0, 1)`. -/
theorem rKernel_hasDerivAt {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt (binaryCurvature s)
      ((2 * u / (1 - u ^ 2)) * binaryCurvature s u * (1 - binaryCurvature s u)) u := by
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · have heq : binaryCurvature 0 = fun _ => (0 : ℝ) := by funext t; simp [binaryCurvature]
    rw [heq]; simp only [mul_zero, zero_mul]
    exact hasDerivAt_const u (0 : ℝ)
  · rcases eq_or_lt_of_le hs1 with rfl | hs1'
    · have heq : binaryCurvature 1 = fun _ => (1 : ℝ) := by funext t; simp [binaryCurvature]
      rw [heq]; simp only [sub_self, mul_zero]
      exact hasDerivAt_const u (1 : ℝ)
    · exact binaryCurvature_deriv s u hs0' hs1' hu0 hu1

/-- Sub-probability concavity of `x ↦ x(1 - x)`:
for `w_k ≥ 0`, `∑ w_k ≤ 1`, and `x_k ∈ [0, 1]`,
`∑ w_k x_k (1 - x_k) ≤ (∑ w_k x_k) (1 - ∑ w_k x_k)`. -/
theorem sum_mul_one_sub_le {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i ≤ 1)
    (hx0 : ∀ i ∈ S, 0 ≤ x i) :
    ∑ i ∈ S, w i * (x i * (1 - x i)) ≤ (∑ i ∈ S, w i * x i) * (1 - ∑ i ∈ S, w i * x i) := by
  have hcs : (∑ i ∈ S, w i * x i) ^ 2 ≤ (∑ i ∈ S, w i) * (∑ i ∈ S, w i * x i ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * x i)
    have hL : ∑ i ∈ S, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = ∑ i ∈ S, w i * x i :=
      Finset.sum_congr rfl fun i hi => by
        rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
    have hR1 : ∑ i ∈ S, Real.sqrt (w i) ^ 2 = ∑ i ∈ S, w i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
    have hR2 : ∑ i ∈ S, (Real.sqrt (w i) * x i) ^ 2 = ∑ i ∈ S, w i * x i ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [hL, hR1, hR2] at h; exact h
  have hsq_nn : 0 ≤ ∑ i ∈ S, w i * x i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg (x i))
  have h1 : (∑ i ∈ S, w i * x i) ^ 2 ≤ ∑ i ∈ S, w i * x i ^ 2 :=
    le_trans hcs (by nlinarith)
  have h2 : ∑ i ∈ S, w i * (x i * (1 - x i)) =
      (∑ i ∈ S, w i * x i) - ∑ i ∈ S, w i * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Logistic differential inequality (eq. (12))**:
Any sub-probability mixture `g(u) = ∑ i, w i * rKernel (s i) u` (`w i ≥ 0`, `∑ w i ≤ 1`,
`s i ∈ [0, 1]`) satisfies `g'(u) ≤ (2u / (1 - u^2)) · g(u) · (1 - g(u))` on `[0, 1)`. -/
theorem mixture_hasDerivAt_and_le {ι : Type*} (S : Finset ι) (w s : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i ≤ 1)
    (hs0 : ∀ i ∈ S, 0 ≤ s i) (hs1 : ∀ i ∈ S, s i ≤ 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    let g : ℝ → ℝ := fun t => ∑ i ∈ S, w i * binaryCurvature (s i) t
    let g' : ℝ := ∑ i ∈ S, w i * ((2 * u / (1 - u ^ 2)) * binaryCurvature (s i) u * (1 - binaryCurvature (s i) u))
    HasDerivAt g g' u ∧ g' ≤ (2 * u / (1 - u ^ 2)) * g u * (1 - g u) := by
  intro g g'
  constructor
  · exact HasDerivAt.fun_sum fun i hi =>
      (rKernel_hasDerivAt (hs0 i hi) (hs1 i hi) hu0 hu1).const_mul (w i)
  · have hfac : g' = (2 * u / (1 - u ^ 2)) *
        ∑ i ∈ S, w i * (binaryCurvature (s i) u * (1 - binaryCurvature (s i) u)) := by
      dsimp [g']; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac, mul_assoc]
    have hcoeff : 0 ≤ 2 * u / (1 - u ^ 2) := div_nonneg (by linarith) (by nlinarith)
    refine mul_le_mul_of_nonneg_left ?_ hcoeff
    exact sum_mul_one_sub_le S w (fun i => binaryCurvature (s i) u) hw hw_sum fun i hi => by
      unfold binaryCurvature
      have hden : 0 < 1 - (1 - s i) * u ^ 2 := by
        have : u ^ 2 < 1 := by nlinarith
        nlinarith [hs0 i hi, hs1 i hi]
      exact div_nonneg (hs0 i hi) hden.le

/-- **Single-crossing integral comparison (core of Theorem 2(1))**:
If `g : ℝ → ℝ` is continuous and nondecreasing on `[0, 1]`, satisfies `0 < g u < 1` on `[0, 1)`,
satisfies the logistic differential inequality `g'(u) ≤ (2u / (1 - u²)) g(u)(1 - g(u))` on
`[0, 1)`, and has `∫ u in 0..1, g u = curvatureF sStar` for `sStar ∈ (0, 1)`, then for every `n ≥ 1`:
`∫ u in 0..1, scalarRepetition n (g u) ≥ curvatureF (scalarRepetition n sStar)`. -/
theorem single_crossing_integral_comparison {g g' : ℝ → ℝ} {sStar : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hs0 : 0 < sStar) (hs1 : sStar < 1)
    (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_mono : MonotoneOn g (Icc 0 1))
    (hg_pos : ∀ u ∈ Ico (0 : ℝ) 1, 0 < g u)
    (hg_lt1 : ∀ u ∈ Ico (0 : ℝ) 1, g u < 1)
    (hg_le1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g u ∧ g u ≤ 1)
    (hg_deriv : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt g (g' u) u)
    (hg_ode : ∀ u ∈ Ico (0 : ℝ) 1, g' u ≤ (2 * u / (1 - u ^ 2)) * g u * (1 - g u))
    (hint_eq : ∫ u in (0 : ℝ)..1, g u = curvatureF sStar) :
    curvatureF (scalarRepetition n sStar) ≤ ∫ u in (0 : ℝ)..1, scalarRepetition n (g u) := by
  have hr_cont : ContinuousOn (binaryCurvature sStar) (Icc 0 1) := by
    have hden_cont : ContinuousOn (fun u : ℝ => 1 - (1 - sStar) * u ^ 2) (Icc 0 1) :=
      continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))
    refine continuousOn_const.div hden_cont ?_
    intro u hu
    have : 0 < 1 - (1 - sStar) * u ^ 2 := by
      have : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith
    exact this.ne'
  have hr_den_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - (1 - sStar) * u ^ 2 := fun u hu => by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith [hs0, hs1]
  have hr_mono : MonotoneOn (binaryCurvature sStar) (Icc 0 1) := by
    intro u hu v hv huv
    unfold binaryCurvature
    have hdu : 0 < 1 - (1 - sStar) * u ^ 2 := hr_den_pos u hu
    have hdv : 0 < 1 - (1 - sStar) * v ^ 2 := hr_den_pos v hv
    have huv2 : u ^ 2 ≤ v ^ 2 := by nlinarith [hu.1, hv.1, huv]
    exact div_le_div_of_nonneg_left hs0.le hdv (by nlinarith [hs1, huv2])
  have hr_pos : ∀ u ∈ Ico (0 : ℝ) 1, 0 < binaryCurvature sStar u := fun u hu => by
    unfold binaryCurvature
    exact div_pos hs0 (hr_den_pos u ⟨hu.1, hu.2.le⟩)
  have hr_lt1 : ∀ u ∈ Ico (0 : ℝ) 1, binaryCurvature sStar u < 1 := fun u hu => by
    unfold binaryCurvature
    have hden : 0 < 1 - (1 - sStar) * u ^ 2 := hr_den_pos u ⟨hu.1, hu.2.le⟩
    rw [div_lt_one hden]
    have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    nlinarith [hs1]
  let h : ℝ → ℝ := fun u =>
    Real.log (g u / (1 - g u)) - Real.log (binaryCurvature sStar u / (1 - binaryCurvature sStar u))
  have hh_deriv : ∀ u ∈ Ico (0 : ℝ) 1,
      HasDerivAt h (g' u / (g u * (1 - g u)) - 2 * u / (1 - u ^ 2)) u := by
    intro u hu
    have hgu0 : 0 < g u := hg_pos u hu
    have hgu1 : 0 < 1 - g u := sub_pos.mpr (hg_lt1 u hu)
    have hru0 : 0 < binaryCurvature sStar u := hr_pos u hu
    have hru1 : 0 < 1 - binaryCurvature sStar u := sub_pos.mpr (hr_lt1 u hu)
    have hdg : HasDerivAt (fun t => Real.log (g t / (1 - g t))) (g' u / (g u * (1 - g u))) u := by
      have hq := (hg_deriv u hu).div ((hasDerivAt_const u (1 : ℝ)).sub (hg_deriv u hu)) hgu1.ne'
      exact (hq.log (div_pos hgu0 hgu1).ne').congr_deriv (by
        simp only [Pi.div_apply, Pi.sub_apply]
        have hne : g u / (1 - g u) ≠ 0 := (div_pos hgu0 hgu1).ne'
        field_simp [hgu0.ne', hgu1.ne', hne]; ring)
    have hdr : HasDerivAt (fun t => Real.log (binaryCurvature sStar t / (1 - binaryCurvature sStar t)))
        (2 * u / (1 - u ^ 2)) u := by
      have hr' := rKernel_hasDerivAt hs0.le hs1.le hu.1 hu.2
      have hq := hr'.div ((hasDerivAt_const u (1 : ℝ)).sub hr') hru1.ne'
      have hu2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
      exact (hq.log (div_pos hru0 hru1).ne').congr_deriv (by
        simp only [Pi.div_apply, Pi.sub_apply]
        have hne : binaryCurvature sStar u / (1 - binaryCurvature sStar u) ≠ 0 := (div_pos hru0 hru1).ne'
        field_simp [hru0.ne', hru1.ne', hu2, hne]; ring)
    exact hdg.sub hdr
  have hh_anti : AntitoneOn h (Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun u hu => (hh_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Ico (0 : ℝ) 1 := interior_subset hu
      rw [(hh_deriv u hu').deriv, sub_nonpos]
      have hden : 0 < g u * (1 - g u) := mul_pos (hg_pos u hu') (sub_pos.mpr (hg_lt1 u hu'))
      rw [div_le_iff₀ hden]
      simpa [mul_assoc] using hg_ode u hu'
  have hh_sign : ∀ u ∈ Ico (0 : ℝ) 1, (0 ≤ h u ↔ binaryCurvature sStar u ≤ g u) := by
    intro u hu
    have hgu0 : 0 < g u := hg_pos u hu
    have hgu1 : 0 < 1 - g u := sub_pos.mpr (hg_lt1 u hu)
    have hru0 : 0 < binaryCurvature sStar u := hr_pos u hu
    have hru1 : 0 < 1 - binaryCurvature sStar u := sub_pos.mpr (hr_lt1 u hu)
    dsimp [h]
    rw [sub_nonneg, Real.log_le_log_iff (div_pos hru0 hru1) (div_pos hgu0 hgu1),
      div_le_div_iff₀ hru1 hgu1]
    constructor <;> intro hc <;> nlinarith
  let m : ℝ → ℝ := fun u =>
    (n : ℝ) / ((1 + ((n : ℝ) - 1) * g u) * (1 + ((n : ℝ) - 1) * binaryCurvature sStar u))
  have hm_anti : AntitoneOn m (Icc 0 1) := by
    intro u hu v hv huv
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hgu := hg_le1 u hu
    have hgv := hg_le1 v hv
    have hru0 : 0 ≤ binaryCurvature sStar u := div_nonneg hs0.le (hr_den_pos u hu).le
    have hrv0 : 0 ≤ binaryCurvature sStar v := div_nonneg hs0.le (hr_den_pos v hv).le
    have hd1 : 0 < (1 + ((n : ℝ) - 1) * g u) * (1 + ((n : ℝ) - 1) * binaryCurvature sStar u) :=
      mul_pos (by nlinarith) (by nlinarith)
    have hg_le : g u ≤ g v := hg_mono hu hv huv
    have hr_le : binaryCurvature sStar u ≤ binaryCurvature sStar v := hr_mono hu hv huv
    have h1 : 1 + ((n : ℝ) - 1) * g u ≤ 1 + ((n : ℝ) - 1) * g v := by nlinarith
    have h2 : 1 + ((n : ℝ) - 1) * binaryCurvature sStar u ≤ 1 + ((n : ℝ) - 1) * binaryCurvature sStar v := by nlinarith
    have h3 : 0 ≤ 1 + ((n : ℝ) - 1) * binaryCurvature sStar u := by nlinarith
    have h4 : 0 ≤ 1 + ((n : ℝ) - 1) * g v := by nlinarith
    dsimp [m]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hd1 (mul_le_mul h1 h2 h3 h4)
  have hf_diff : ∀ u ∈ Icc (0 : ℝ) 1,
      scalarRepetition n (g u) - scalarRepetition n (binaryCurvature sStar u) =
        m u * (g u - binaryCurvature sStar u) := by
    intro u hu
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hgu := hg_le1 u hu
    have hru0 : 0 ≤ binaryCurvature sStar u := div_nonneg hs0.le (hr_den_pos u hu).le
    have hd1 : 1 + ((n : ℝ) - 1) * g u ≠ 0 := by nlinarith
    have hd2 : 1 + ((n : ℝ) - 1) * binaryCurvature sStar u ≠ 0 := by nlinarith
    unfold scalarRepetition
    dsimp [m]
    rw [div_sub_div _ _ hd1 hd2, div_mul_eq_mul_div]
    congr 1
    ring
  let A : Set ℝ := { u ∈ Ico (0 : ℝ) 1 | binaryCurvature sStar u ≤ g u }
  have hpointwise : ∃ c : ℝ, ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ (m u - c) * (g u - binaryCurvature sStar u) := by
    by_cases hA : A.Nonempty
    · let uStar := sSup A
      have hbdd : BddAbove A := ⟨1, fun u hu => hu.1.2.le⟩
      have huStar0 : 0 ≤ uStar := by
        obtain ⟨u₀, hu₀⟩ := hA
        exact le_trans hu₀.1.1 (le_csSup hbdd hu₀)
      have huStar1 : uStar ≤ 1 := csSup_le hA (fun u hu => hu.1.2.le)
      refine ⟨m uStar, fun u hu => ?_⟩
      by_cases hle : u ≤ uStar
      · have hm_ge : m uStar ≤ m u := hm_anti ⟨hu.1, hu.2.le⟩ ⟨huStar0, huStar1⟩ hle
        by_cases hlt : u < uStar
        · obtain ⟨v, hvA, huv⟩ := exists_lt_of_lt_csSup hA hlt
          have hhv : 0 ≤ h v := (hh_sign v hvA.1).mpr hvA.2
          have hhu : 0 ≤ h u := le_trans hhv (hh_anti hu hvA.1 huv.le)
          have hge : binaryCurvature sStar u ≤ g u := (hh_sign u hu).mp hhu
          exact mul_nonneg (sub_nonneg.mpr hm_ge) (sub_nonneg.mpr hge)
        · have heq : u = uStar := le_antisymm hle (not_lt.mp hlt)
          rw [heq, sub_self, zero_mul]
      · push_neg at hle
        have hm_le : m u ≤ m uStar := hm_anti ⟨huStar0, huStar1⟩ ⟨hu.1, hu.2.le⟩ hle.le
        have hnotA : u ∉ A := fun huA => not_lt.mpr (le_csSup hbdd huA) hle
        have hlt : g u < binaryCurvature sStar u := by
          by_contra hc; push_neg at hc; exact hnotA ⟨hu, hc⟩
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm_le) (sub_nonpos.mpr hlt.le)
    · refine ⟨m 0, fun u hu => ?_⟩
      have hm_le : m u ≤ m 0 := hm_anti ⟨le_rfl, by norm_num⟩ ⟨hu.1, hu.2.le⟩ hu.1
      have hnotA : u ∉ A := fun huA => hA ⟨u, huA⟩
      have hlt : g u < binaryCurvature sStar u := by
        by_contra hc; push_neg at hc; exact hnotA ⟨hu, hc⟩
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm_le) (sub_nonpos.mpr hlt.le)
  obtain ⟨c, hc⟩ := hpointwise
  have hfn_g_cont : ContinuousOn (fun u => scalarRepetition n (g u)) (Icc 0 1) := by
    unfold scalarRepetition
    refine (continuousOn_const.mul hg_cont).div (continuousOn_const.add (continuousOn_const.mul hg_cont)) ?_
    intro u hu
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have := (hg_le1 u hu).1
    linarith [mul_nonneg hn1 this]
  have hfn_r_cont : ContinuousOn (fun u => scalarRepetition n (binaryCurvature sStar u)) (Icc 0 1) := by
    unfold scalarRepetition
    refine (continuousOn_const.mul hr_cont).div (continuousOn_const.add (continuousOn_const.mul hr_cont)) ?_
    intro u hu
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hru0 : 0 ≤ binaryCurvature sStar u := div_nonneg hs0.le (hr_den_pos u hu).le
    linarith [mul_nonneg hn1 hru0]
  have hdiff_int : IntervalIntegrable (fun u => scalarRepetition n (g u) - scalarRepetition n (binaryCurvature sStar u)) volume 0 1 :=
    (hfn_g_cont.sub hfn_r_cont).intervalIntegrable_of_Icc (by norm_num)
  have hlin_int : IntervalIntegrable (fun u => c * (g u - binaryCurvature sStar u)) volume 0 1 :=
    ((hg_cont.sub hr_cont).const_mul c).intervalIntegrable_of_Icc (by norm_num)
  have hnonneg_int : 0 ≤ ∫ u in (0 : ℝ)..1,
      ((scalarRepetition n (g u) - scalarRepetition n (binaryCurvature sStar u)) -
        c * (g u - binaryCurvature sStar u)) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict (by norm_num) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    by_cases hu1 : u < 1
    · have h1 := hf_diff u hu
      have h2 := hc u ⟨hu.1, hu1⟩
      have h3 : (scalarRepetition n (g u) - scalarRepetition n (binaryCurvature sStar u)) -
          c * (g u - binaryCurvature sStar u) = (m u - c) * (g u - binaryCurvature sStar u) := by
        rw [h1]; ring
      rw [h3]; exact h2
    · have hu_eq : u = 1 := le_antisymm hu.2 (not_lt.mp hu1)
      subst hu_eq
      have hcont_fn : ContinuousOn (fun t => (m t - c) * (g t - binaryCurvature sStar t)) (Icc 0 1) := by
        have : ∀ t ∈ Icc (0 : ℝ) 1,
            (m t - c) * (g t - binaryCurvature sStar t) =
            (scalarRepetition n (g t) - scalarRepetition n (binaryCurvature sStar t)) -
              c * (g t - binaryCurvature sStar t) := by
          intro t ht; rw [hf_diff t ht]; ring
        exact ((hfn_g_cont.sub hfn_r_cont).sub ((hg_cont.sub hr_cont).const_mul c)).congr this
      have hcl : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨by norm_num, le_rfl⟩
      have hlim2 : Tendsto (fun t => (m t - c) * (g t - binaryCurvature sStar t)) (𝓝[Ioo 0 1] 1)
          (𝓝 ((m 1 - c) * (g 1 - binaryCurvature sStar 1))) :=
        (hcont_fn 1 ⟨by norm_num, le_rfl⟩).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
      have hge0 : 0 ≤ (m 1 - c) * (g 1 - binaryCurvature sStar 1) := by
        haveI : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
        exact ge_of_tendsto hlim2 (eventually_nhdsWithin_of_forall fun t ht => hc t ⟨ht.1.le, ht.2⟩)
      have h1 := hf_diff 1 ⟨by norm_num, le_rfl⟩
      have h3 : (scalarRepetition n (g 1) - scalarRepetition n (binaryCurvature sStar 1)) -
          c * (g 1 - binaryCurvature sStar 1) = (m 1 - c) * (g 1 - binaryCurvature sStar 1) := by
        rw [h1]; ring
      rw [h3]; exact hge0
  have hzero : ∫ u in (0 : ℝ)..1, c * (g u - binaryCurvature sStar u) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hg_cont.intervalIntegrable_of_Icc (by norm_num))
        (hr_cont.intervalIntegrable_of_Icc (by norm_num)),
      hint_eq]
    change c * (curvatureF sStar - curvatureF sStar) = 0
    ring
  rw [intervalIntegral.integral_sub hdiff_int hlin_int, hzero, sub_zero,
    intervalIntegral.integral_sub (hfn_g_cont.intervalIntegrable_of_Icc (by norm_num))
      (hfn_r_cont.intervalIntegrable_of_Icc (by norm_num))] at hnonneg_int
  have hcov : ∫ u in (0 : ℝ)..1, scalarRepetition n (binaryCurvature sStar u) =
      curvatureF (scalarRepetition n sStar) := by
    unfold curvatureF
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by
      simp [ae_iff]
    filter_upwards [hne1] with u hu1 hu
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    exact scalarRepetition_binaryCurvature n hn sStar u hs0 hs1 hu.1.le (lt_of_le_of_ne hu.2 hu1)
  linarith

/-! ### Theorem 2(2): Pure-Binary CQ Channel Exact Value -/

/-- The auxiliary function `φ(u) = 1/u² - ((1 - u²)/(2 u³)) log((1 + u)/(1 - u))`
appearing in the pure-binary cq local BKM ratio `a(q) = 1 - c² φ(u(q))`. -/
def pureBinaryPhi (u : ℝ) : ℝ :=
  1 / u ^ 2 - (1 - u ^ 2) / (2 * u ^ 3) * Real.log ((1 + u) / (1 - u))

/-- Exact integral representation `φ(u) = ∫_0^1 (1 - t^2) / (1 - u^2 t^2) dt` for `u ∈ (0, 1)`,
from which strict monotonicity of `φ` on `(0, 1)` follows immediately by pointwise comparison. -/
theorem pureBinaryPhi_eq_integral {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    pureBinaryPhi u = ∫ t in (0 : ℝ)..1, (1 - t ^ 2) / (1 - u ^ 2 * t ^ 2) := by
  let G : ℝ → ℝ := fun t =>
    t / u ^ 2 - (1 - u ^ 2) / (2 * u ^ 3) * Real.log ((1 + u * t) / (1 - u * t))
  have hden : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < 1 - u ^ 2 * t ^ 2 := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h2 : u ^ 2 < 1 := by nlinarith
    nlinarith
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G ((1 - t ^ 2) / (1 - u ^ 2 * t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h1p : 0 < 1 + u * t := by nlinarith [ht.1]
    have h1m : 0 < 1 - u * t := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun x => x / u ^ 2) (1 / u ^ 2) t :=
      (hasDerivAt_id t).div_const (u ^ 2)
    have hd_num : HasDerivAt (fun x => 1 + u * x) u t := by
      have h := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul u)
      rw [show (0 : ℝ) + u * 1 = u by ring] at h; exact h
    have hd_den : HasDerivAt (fun x => 1 - u * x) (-u) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul u)
      rw [show (0 : ℝ) - u * 1 = -u by ring] at h; exact h
    have hd_q := hd_num.div hd_den h1m.ne'
    have hd_log := hd_q.log (div_pos h1p h1m).ne'
    have hd := (hden t (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact ht)).ne'
    exact (hd1.sub (hd_log.const_mul ((1 - u ^ 2) / (2 * u ^ 3)))).congr_deriv (by
      simp only [Pi.div_apply]
      have hne : (1 + u * t) / (1 - u * t) ≠ 0 := (div_pos h1p h1m).ne'
      field_simp [hu0.ne', h1p.ne', h1m.ne', hd, hne]; ring)
  have hint : IntervalIntegrable (fun t => (1 - t ^ 2) / (1 - u ^ 2 * t ^ 2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc_num : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (uIcc 0 1) :=
      continuousOn_const.sub (continuousOn_id.pow 2)
    have hc_den : ContinuousOn (fun t : ℝ => 1 - u ^ 2 * t ^ 2) (uIcc 0 1) :=
      continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))
    exact hc_num.div hc_den (fun t ht => (hden t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G, pureBinaryPhi]
  simp only [mul_one, mul_zero, add_zero, sub_zero, div_one, Real.log_one, mul_zero, zero_div, sub_zero]

/-- **Theorem 2(2) (monotonicity of `φ`)**: `pureBinaryPhi` is strictly increasing on `(0, 1)`. -/
theorem pureBinaryPhi_strictMonoOn : StrictMonoOn pureBinaryPhi (Ioo 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [pureBinaryPhi_eq_integral hu₁.1 hu₁.2, pureBinaryPhi_eq_integral hu₂.1 hu₂.2]
  have hcont : ∀ u ∈ Ioo (0 : ℝ) 1,
      ContinuousOn (fun t => (1 - t ^ 2) / (1 - u ^ 2 * t ^ 2)) (Icc 0 1) := by
    intro u hu
    have hc_num : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Icc 0 1) :=
      continuousOn_const.sub (continuousOn_id.pow 2)
    have hc_den : ContinuousOn (fun t : ℝ => 1 - u ^ 2 * t ^ 2) (Icc 0 1) :=
      continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))
    refine hc_num.div hc_den fun t ht => ?_
    have h1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    linarith [mul_le_of_le_one_right (sq_nonneg u) h1]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) (hcont u₁ hu₁) (hcont u₂ hu₂) ?_ ?_
  · intro t ht
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hd2 : 0 < 1 - u₂ ^ 2 * t ^ 2 := by
      have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have : u₂ ^ 2 < 1 := by nlinarith [hu₂.1, hu₂.2]
      nlinarith
    refine div_le_div_of_nonneg_left h1 hd2 ?_
    have : u₁ ^ 2 ≤ u₂ ^ 2 := by nlinarith [hu₁.1, hu₂.1]
    nlinarith [sq_nonneg t]
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h1 : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
    have hd2 : 0 < 1 - u₂ ^ 2 * (1 / 2 : ℝ) ^ 2 := by nlinarith [hu₂.1, hu₂.2]
    refine div_lt_div_of_pos_left h1 hd2 ?_
    nlinarith [hu₁.1, hu₂.1]

/-- Pure-binary local BKM ratio `a(q) = 1 - c^2 φ(u(q))` is maximized uniquely at `q = 1/2`,
where its value equals `F(1 - c^2)` (Theorem 2(2)). -/
theorem pureBinary_localBkm_le_half {c q : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    let u := Real.sqrt (1 - 4 * q * (1 - q) * (1 - c ^ 2))
    1 - c ^ 2 * pureBinaryPhi u ≤ curvatureF (1 - c ^ 2) := by
  intro u
  have h4q : 4 * q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (2 * q - 1)]
  have h4q_pos : 0 < 4 * q * (1 - q) := by nlinarith
  have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hu_sq : c ^ 2 ≤ 1 - 4 * q * (1 - q) * (1 - c ^ 2) := by nlinarith
  have hu_lt1 : 1 - 4 * q * (1 - q) * (1 - c ^ 2) < 1 := by nlinarith
  have hc_le_u : c ≤ u := by
    have := Real.sqrt_le_sqrt hu_sq
    rwa [Real.sqrt_sq hc0.le] at this
  have hu_lt : u < 1 := by
    calc u = Real.sqrt (1 - 4 * q * (1 - q) * (1 - c ^ 2)) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by nlinarith) hu_lt1
      _ = 1 := Real.sqrt_one
  have hphi_le : pureBinaryPhi c ≤ pureBinaryPhi u := by
    rcases eq_or_lt_of_le hc_le_u with heq | hlt
    · rw [heq]
    · exact (pureBinaryPhi_strictMonoOn ⟨hc0, hc1⟩ ⟨lt_of_lt_of_le hc0 hc_le_u, hu_lt⟩ hlt).le
  have hhalf : 1 - c ^ 2 * pureBinaryPhi c = curvatureF (1 - c ^ 2) := by
    rw [curvatureF_explicit (by nlinarith) (by nlinarith)]
    have hsqrt : Real.sqrt (1 - (1 - c ^ 2)) = c := by
      rw [show 1 - (1 - c ^ 2) = c ^ 2 by ring, Real.sqrt_sq hc0.le]
    rw [hsqrt]
    unfold pureBinaryPhi
    field_simp [hc0.ne']; ring
  nlinarith [sq_nonneg c]

/-- For `n`-fold pure-binary product states `|ψ_x⟩ = ⨂_i |ψ_{x_i}⟩` (`x ∈ {0, 1}^n`),
the pairwise overlap `c^{d_H(x, y)}` is minimized (hence `F(1 - c^{2 d_H(x,y)})` is maximized)
at antipodal strings `d_H(x, y) = n`, yielding `F(1 - c^{2n})` (Theorem 2(2)). -/
theorem pureBinary_nCopy_max_overlap {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {n : ℕ}
    {x y : Fin n → Bool} (hxy : x ≠ y) :
    let d := (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card
    curvatureF (1 - c ^ (2 * d)) ≤ curvatureF (1 - c ^ (2 * n)) := by
  intro d
  have hd_le : d ≤ n := by
    calc d ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Fintype.card_fin n
  have hc_pow_le : c ^ (2 * n) ≤ c ^ (2 * d) :=
    pow_le_pow_of_le_one hc0.le hc1.le (by omega)
  have h1 : 1 - c ^ (2 * d) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · linarith [pow_le_one₀ hc0.le hc1.le (n := 2 * d)]
    · linarith [pow_nonneg hc0.le (2 * d)]
  have h2 : 1 - c ^ (2 * n) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · linarith [pow_le_one₀ hc0.le hc1.le (n := 2 * n)]
    · linarith [pow_nonneg hc0.le (2 * n)]
  exact curvatureF_strictMonoOn.monotoneOn h1 h2 (by linarith)

/-! ### Theorem 2(3): Leading & Subleading Asymptotics and Classical Overshoot -/

/-- Elementary quadratic error bound: for `n : ℕ` and `δ ∈ [0, 1]`,
`0 ≤ n * δ - (1 - (1 - δ)^n) ≤ (n : ℝ)^2 * δ^2`. -/
lemma one_sub_pow_approx (n : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    0 ≤ (n : ℝ) * δ - (1 - (1 - δ) ^ n) ∧
    (n : ℝ) * δ - (1 - (1 - δ) ^ n) ≤ (n : ℝ) ^ 2 * δ ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow_le : (1 - δ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hpow_nn : 0 ≤ (1 - δ) ^ k := pow_nonneg (by linarith) k
    have hstep : ((k + 1 : ℕ) : ℝ) * δ - (1 - (1 - δ) ^ (k + 1)) =
        ((k : ℝ) * δ - (1 - (1 - δ) ^ k)) + δ * (1 - (1 - δ) ^ k) := by
      push_cast; rw [pow_succ]; ring
    rw [hstep]
    constructor
    · nlinarith [ih.1]
    · have h1m : 1 - (1 - δ) ^ k ≤ (k : ℝ) * δ := by linarith [ih.1]
      have h2 : δ * (1 - (1 - δ) ^ k) ≤ (k : ℝ) * δ ^ 2 := by nlinarith
      have h3 : (k : ℝ) ^ 2 * δ ^ 2 + (k : ℝ) * δ ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * δ ^ 2 := by
        push_cast; nlinarith [sq_nonneg δ]
      linarith [ih.2]

/-- **Theorem 2(3) (exact asymptotic overshoot)**:
For any fixed `n ≥ 2`, as `δ → 0⁺`:
`(repeatOdds n (curvatureF δ) - curvatureF (1 - (1 - δ)^n)) / δ → (n / 2) * log n`. -/
theorem pureBinary_overshoot_asymptotic {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun δ => (scalarRepetition n (curvatureF δ) - curvatureF (1 - (1 - δ) ^ n)) / δ)
      (𝓝[>] 0) (𝓝 ((n : ℝ) / 2 * Real.log n)) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hF := curvatureF_asymptotic
  rw [Asymptotics.isBigO_iff] at hF
  obtain ⟨C, hC⟩ := hF
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨r, hr_pos, hCr⟩ := hC
  have hC_nn : 0 ≤ C := by
    let x₀ : ℝ := min (r / 2) (1 / 2)
    have hx₀_pos : 0 < x₀ := lt_min (half_pos hr_pos) (by norm_num)
    have hx₀_le : x₀ ≤ 1 / 2 := min_le_right _ _
    have hx₀_r : dist x₀ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have h1 := hCr hx₀_r hx₀_pos
    have hlog_pos : 0 < Real.log (1 / x₀) :=
      Real.log_pos (by rw [one_lt_div hx₀_pos]; linarith)
    have h3 : 0 < ‖x₀ ^ 2 * Real.log (1 / x₀)‖ :=
      norm_pos_iff.mpr (mul_pos (sq_pos_of_pos hx₀_pos) hlog_pos).ne'
    nlinarith [norm_nonneg (curvatureF x₀ - x₀ / 2 * Real.log (4 / x₀))]
  -- Basic limits as `δ → 0⁺`.
  have h_mul_log : Tendsto (fun δ : ℝ => δ * Real.log (1 / δ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ => -(δ * Real.log δ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := ((Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).neg
      simpa using h1
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [one_div, Real.log_inv]; ring
  have h_sn_div : Tendsto (fun δ : ℝ => (1 - (1 - δ) ^ n) / δ) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun δ => (n : ℝ) - (n : ℝ) ^ 2 * δ) (h := fun _ => (n : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · have h1 : Tendsto (fun δ : ℝ => (n : ℝ) - (n : ℝ) ^ 2 * δ) (𝓝[>] 0) (𝓝 ((n : ℝ) - (n : ℝ) ^ 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds))
      simpa using h1
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
      have happrox := one_sub_pow_approx n hδ.1.le hδ.2.le
      rw [le_div_iff₀ hδ.1]; linarith [happrox.2]
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
      have happrox := one_sub_pow_approx n hδ.1.le hδ.2.le
      rw [div_le_iff₀ hδ.1]; linarith [happrox.1]
  -- Decomposition: `(repeatOdds n (F δ) - F s_n) / δ = T1 + T2 + T3 + T4 + T5`,
  -- where `T1 → (n/2) log n` and `T2, T3, T4, T5 → 0`.
  let s : ℝ → ℝ := fun δ => 1 - (1 - δ) ^ n
  let E : ℝ → ℝ := fun x => curvatureF x - (x / 2) * Real.log (4 / x)
  let T1 : ℝ → ℝ := fun δ => (n : ℝ) / 2 * Real.log (s δ / δ)
  let T2 : ℝ → ℝ := fun δ => (((n : ℝ) * δ - s δ) / (2 * δ)) * Real.log (4 / s δ)
  let T3 : ℝ → ℝ := fun δ => (n : ℝ) * (E δ / δ)
  let T4 : ℝ → ℝ := fun δ => -(E (s δ) / δ)
  let T5 : ℝ → ℝ := fun δ =>
    -(((n : ℝ) - 1) * (n : ℝ) * (curvatureF δ) ^ 2 / (δ * (1 + ((n : ℝ) - 1) * curvatureF δ)))
  have hT1 : Tendsto T1 (𝓝[>] 0) (𝓝 ((n : ℝ) / 2 * Real.log n)) :=
    tendsto_const_nhds.mul ((Real.continuousAt_log hn_pos.ne').tendsto.comp h_sn_div)
  have hδ_small : ∃ δ₀ > 0, δ₀ ≤ min (r / (2 * (n : ℝ))) (1 / (4 * (n : ℝ))) :=
    ⟨min (r / (2 * (n : ℝ))) (1 / (4 * (n : ℝ))),
      lt_min (div_pos hr_pos (by linarith)) (div_pos one_pos (by linarith)), le_rfl⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := hδ_small
  have hT2 : Tendsto T2 (𝓝[>] 0) (𝓝 0) := by
    have hlim0 : Tendsto (fun δ : ℝ => (n : ℝ) ^ 2 / 2 * (δ * Real.log (4 / ((n : ℝ) / 2 * δ)))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => δ * Real.log (8 / (n : ℝ)) + δ * Real.log (1 / δ)) (𝓝[>] 0) (𝓝 0) := by
        have ha : Tendsto (fun δ : ℝ => δ * Real.log (8 / (n : ℝ))) (𝓝[>] 0) (𝓝 0) := by
          have h := ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul_const (Real.log (8 / (n : ℝ)))
          simpa using h
        simpa using ha.add h_mul_log
      have h2 := h1.const_mul ((n : ℝ) ^ 2 / 2)
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hdiv : 4 / ((n : ℝ) / 2 * δ) = (8 / (n : ℝ)) * (1 / δ) := by field_simp [hn_pos.ne', hδ.ne']; ring
      rw [hdiv, Real.log_mul (div_pos (by norm_num) hn_pos).ne' (one_div_pos.mpr hδ).ne']; ring
    refine squeeze_zero' ?_ ?_ hlim0
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀_pos (by norm_num : (0 : ℝ) < 1))] with δ hδ
      have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
      have hs_pos : 0 < s δ := by
        dsimp [s]; have : (1 - δ) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith [hδ.1]) (by omega)
        linarith
      have hs_le : s δ ≤ (n : ℝ) * δ := by linarith [(one_sub_pow_approx n hδ.1.le hδ_lt1.le).1]
      have hs_le4 : s δ ≤ 4 := by
        have h1 : (n : ℝ) * δ ≤ 1 / 4 := by
          have : δ ≤ 1 / (4 * (n : ℝ)) := le_trans (le_trans hδ.2.le (min_le_left _ _)) (le_trans hδ₀_le (min_le_right _ _))
          rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (n : ℝ))] at this; linarith
        linarith
      exact mul_nonneg (div_nonneg (by linarith) (by linarith [hδ.1]))
        (Real.log_nonneg ((one_le_div hs_pos).mpr hs_le4))
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀_pos (div_pos one_pos (by linarith : (0 : ℝ) < 2 * (n : ℝ))))] with δ hδ
      have hδ1 : δ ≤ 1 := by
        have : δ < 1 / (2 * (n : ℝ)) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
        have : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      have happrox := one_sub_pow_approx n hδ.1.le hδ1
      have hs_ge : (n : ℝ) / 2 * δ ≤ s δ := by
        have h1 : (n : ℝ) ^ 2 * δ ≤ (n : ℝ) / 2 := by
          have hle : δ ≤ 1 / (2 * (n : ℝ)) := le_trans hδ.2.le (min_le_right _ _)
          rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (n : ℝ))] at hle
          nlinarith [hn_pos]
        nlinarith [happrox.2, hδ.1]
      have hnd2_pos : 0 < (n : ℝ) / 2 * δ := mul_pos (half_pos hn_pos) hδ.1
      have hs_pos : 0 < s δ := lt_of_lt_of_le hnd2_pos hs_ge
      have hlog_le : Real.log (4 / s δ) ≤ Real.log (4 / ((n : ℝ) / 2 * δ)) :=
        Real.log_le_log (div_pos (by norm_num) hs_pos)
          (div_le_div_of_nonneg_left (by norm_num) hnd2_pos hs_ge)
      have hlog_nn : 0 ≤ Real.log (4 / ((n : ℝ) / 2 * δ)) := by
        refine Real.log_nonneg ((one_le_div hnd2_pos).mpr ?_)
        have : δ ≤ 1 / (2 * (n : ℝ)) := le_trans hδ.2.le (min_le_right _ _)
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (n : ℝ))] at this; linarith
      have hfac : ((n : ℝ) * δ - s δ) / (2 * δ) ≤ (n : ℝ) ^ 2 / 2 * δ := by
        rw [div_le_iff₀ (by linarith [hδ.1])]
        linarith [happrox.2]
      calc T2 δ = (((n : ℝ) * δ - s δ) / (2 * δ)) * Real.log (4 / s δ) := rfl
        _ ≤ (((n : ℝ) * δ - s δ) / (2 * δ)) * Real.log (4 / ((n : ℝ) / 2 * δ)) :=
            mul_le_mul_of_nonneg_left hlog_le (div_nonneg happrox.1 (by linarith [hδ.1]))
        _ ≤ ((n : ℝ) ^ 2 / 2 * δ) * Real.log (4 / ((n : ℝ) / 2 * δ)) :=
            mul_le_mul_of_nonneg_right hfac hlog_nn
        _ = (n : ℝ) ^ 2 / 2 * (δ * Real.log (4 / ((n : ℝ) / 2 * δ))) := by ring
  have hT3 : Tendsto T3 (𝓝[>] 0) (𝓝 0) := by
    have hE_div : Tendsto (fun δ => E δ / δ) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using h_mul_log.const_mul C)
      filter_upwards [Ioo_mem_nhdsGT (lt_min hr_pos (by norm_num : (0 : ℝ) < 1))] with δ hδ
      have h1 := hCr (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact lt_of_lt_of_le hδ.2 (min_le_left _ _)) hδ.1
      have hδ1 : δ < 1 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
      have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ.1).mpr hδ1.le)
      have h1' : |E δ| ≤ C * (δ ^ 2 * Real.log (1 / δ)) := by
        rw [← Real.norm_eq_abs, ← abs_of_nonneg (mul_nonneg (sq_nonneg δ) hlog_nn), ← Real.norm_eq_abs]
        exact h1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hδ.1, div_le_iff₀ hδ.1]
      calc |E δ| ≤ C * (δ ^ 2 * Real.log (1 / δ)) := h1'
        _ = C * (δ * Real.log (1 / δ)) * δ := by ring
        _ = -(C * (δ * Real.log δ)) * δ := by rw [one_div, Real.log_inv]; ring
    simpa using hE_div.const_mul (n : ℝ)
  have hT4 : Tendsto T4 (𝓝[>] 0) (𝓝 0) := by
    have hlim0 : Tendsto (fun δ : ℝ => C * (n : ℝ) ^ 2 * (δ * Real.log (2 / ((n : ℝ) * δ)))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => δ * Real.log (2 / (n : ℝ)) + δ * Real.log (1 / δ)) (𝓝[>] 0) (𝓝 0) := by
        have ha : Tendsto (fun δ : ℝ => δ * Real.log (2 / (n : ℝ))) (𝓝[>] 0) (𝓝 0) := by
          have h := ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul_const (Real.log (2 / (n : ℝ)))
          simpa using h
        simpa using ha.add h_mul_log
      have h2 := h1.const_mul (C * (n : ℝ) ^ 2)
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hdiv : 2 / ((n : ℝ) * δ) = (2 / (n : ℝ)) * (1 / δ) := by field_simp [hn_pos.ne', hδ.ne']
      rw [hdiv, Real.log_mul (div_pos (by norm_num) hn_pos).ne' (one_div_pos.mpr hδ).ne']; ring
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀_pos (div_pos one_pos (by linarith : (0 : ℝ) < 2 * (n : ℝ))))] with δ hδ
    have hδ1 : δ ≤ 1 := by
      have : δ < 1 / (2 * (n : ℝ)) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
      have : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have happrox := one_sub_pow_approx n hδ.1.le hδ1
    have hs_ge : (n : ℝ) / 2 * δ ≤ s δ := by
      have h1 : (n : ℝ) ^ 2 * δ ≤ (n : ℝ) / 2 := by
        have hle : δ ≤ 1 / (2 * (n : ℝ)) := le_trans hδ.2.le (min_le_right _ _)
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (n : ℝ))] at hle; nlinarith [hn_pos]
      nlinarith [happrox.2, hδ.1]
    have hnd2_pos : 0 < (n : ℝ) / 2 * δ := mul_pos (half_pos hn_pos) hδ.1
    have hs_pos : 0 < s δ := lt_of_lt_of_le hnd2_pos hs_ge
    have hs_le : s δ ≤ (n : ℝ) * δ := by linarith [happrox.1]
    have hs_lt_r : s δ < r := by
      have : δ < r / (2 * (n : ℝ)) := lt_of_lt_of_le hδ.2 (le_trans (min_le_left _ _) (le_trans hδ₀_le (min_le_left _ _)))
      rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (n : ℝ))] at this; linarith
    have hs_le1 : s δ ≤ 1 := by
      have : δ ≤ 1 / (4 * (n : ℝ)) := le_trans hδ.2.le (le_trans (min_le_left _ _) (le_trans hδ₀_le (min_le_right _ _)))
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (n : ℝ))] at this; linarith
    have hdist : dist (s δ) 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt_r
    have h1 := hCr hdist hs_pos
    have hlog_nn : 0 ≤ Real.log (1 / s δ) := Real.log_nonneg ((one_le_div hs_pos).mpr hs_le1)
    have h1' : |E (s δ)| ≤ C * (s δ ^ 2 * Real.log (1 / s δ)) := by
      rw [← Real.norm_eq_abs, ← abs_of_nonneg (mul_nonneg (sq_nonneg (s δ)) hlog_nn), ← Real.norm_eq_abs]
      exact h1
    have hlog_le : Real.log (1 / s δ) ≤ Real.log (2 / ((n : ℝ) * δ)) := by
      refine Real.log_le_log (one_div_pos.mpr hs_pos) ?_
      rw [show (2 : ℝ) / ((n : ℝ) * δ) = 1 / ((n : ℝ) / 2 * δ) by field_simp [hn_pos.ne', hδ.1.ne']]
      exact one_div_le_one_div_of_le hnd2_pos hs_ge
    have hlog2_nn : 0 ≤ Real.log (2 / ((n : ℝ) * δ)) := le_trans hlog_nn hlog_le
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hδ.1, div_le_iff₀ hδ.1]
    have hsq : (s δ) ^ 2 ≤ (n : ℝ) ^ 2 * δ ^ 2 := by nlinarith
    calc |E (s δ)| ≤ C * (s δ ^ 2 * Real.log (1 / s δ)) := h1'
      _ ≤ C * (((n : ℝ) ^ 2 * δ ^ 2) * Real.log (2 / ((n : ℝ) * δ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsq hlog_le hlog_nn (by positivity)) hC_nn
      _ = C * (n : ℝ) ^ 2 * (δ * Real.log (2 / ((n : ℝ) * δ))) * δ := by ring
  have hT5 : Tendsto T5 (𝓝[>] 0) (𝓝 0) := by
    -- `F δ ≤ δ * log(4/δ)` for small `δ`, so `(F δ)^2 / δ ≤ δ * (log(4/δ))^2 → 0`.
    have h_sq_log : Tendsto (fun δ : ℝ => δ * (Real.log (4 / δ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => (Real.sqrt δ * Real.log (4 / δ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hsqrt_log : Tendsto (fun δ : ℝ => Real.sqrt δ * Real.log (4 / δ)) (𝓝[>] 0) (𝓝 0) := by
          have ha : Tendsto (fun δ : ℝ => Real.sqrt δ * Real.log 4) (𝓝[>] 0) (𝓝 0) := by
            have hs0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
              simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
            simpa using hs0.mul_const (Real.log 4)
          have hb : Tendsto (fun δ : ℝ => 2 * (Real.sqrt δ * Real.log (1 / Real.sqrt δ))) (𝓝[>] 0) (𝓝 0) := by
            have hs_gt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
                (eventually_nhdsWithin_of_forall fun _ hx => Real.sqrt_pos.mpr hx)
            simpa using (h_mul_log.comp hs_gt).const_mul (2 : ℝ)
          have hsum := ha.add hb
          rw [add_zero] at hsum
          refine hsum.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          have hs_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
          rw [Real.log_div (by norm_num) hδ.ne', one_div, Real.log_inv,
            Real.log_sqrt hδ.le]; ring
        simpa using hsqrt_log.pow 2
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [mul_pow, Real.sq_sqrt hδ.le]
    refine squeeze_zero_norm' ?_ (by simpa using h_sq_log.const_mul (((n : ℝ) - 1) * (n : ℝ) * (1 + C) ^ 2))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr_pos (by norm_num : (0 : ℝ) < 1 / 2))] with δ hδ
    have hδ_lt_r : δ < r := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_lt_half : δ < 1 / 2 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have h1 := hCr (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ_lt_r) hδ.1
    have hlog1_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ.1).mpr (by linarith))
    have hlog4_ge : Real.log (1 / δ) ≤ Real.log (4 / δ) :=
      Real.log_le_log (one_div_pos.mpr hδ.1) (div_le_div_of_nonneg_right (by norm_num) hδ.1.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg δ) hlog1_nn)] at h1
    have hF_nn : 0 ≤ curvatureF δ := by
      rw [← curvatureF_zero]
      exact curvatureF_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hδ.1.le, by linarith⟩ hδ.1.le
    have hF_le : curvatureF δ ≤ (1 + C) * (δ * Real.log (4 / δ)) := by
      have hE_le : curvatureF δ - δ / 2 * Real.log (4 / δ) ≤ C * (δ ^ 2 * Real.log (1 / δ)) :=
        le_trans (le_abs_self _) h1
      have hlog4_nn : 0 ≤ Real.log (4 / δ) := le_trans hlog1_nn hlog4_ge
      have hδ2 : δ ^ 2 * Real.log (1 / δ) ≤ δ * Real.log (4 / δ) := by
        calc δ ^ 2 * Real.log (1 / δ) ≤ δ * Real.log (1 / δ) :=
              mul_le_mul_of_nonneg_right (by nlinarith [hδ.1, hδ_lt_half]) hlog1_nn
          _ ≤ δ * Real.log (4 / δ) := mul_le_mul_of_nonneg_left hlog4_ge hδ.1.le
      nlinarith
    have hden_ge : 1 ≤ 1 + ((n : ℝ) - 1) * curvatureF δ := by
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      nlinarith
    have hn1_nn : (0 : ℝ) ≤ ((n : ℝ) - 1) * (n : ℝ) := by nlinarith
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hn1_nn (sq_nonneg _)) (mul_nonneg hδ.1.le (by linarith)))]
    have hdiv_le : ((n : ℝ) - 1) * (n : ℝ) * curvatureF δ ^ 2 / (δ * (1 + ((n : ℝ) - 1) * curvatureF δ)) ≤
        ((n : ℝ) - 1) * (n : ℝ) * curvatureF δ ^ 2 / δ := by
      refine div_le_div_of_nonneg_left (mul_nonneg hn1_nn (sq_nonneg _)) hδ.1 ?_
      nlinarith [hδ.1]
    have hsq_le : curvatureF δ ^ 2 ≤ ((1 + C) * (δ * Real.log (4 / δ))) ^ 2 :=
      pow_le_pow_left₀ hF_nn hF_le 2
    calc ((n : ℝ) - 1) * (n : ℝ) * curvatureF δ ^ 2 / (δ * (1 + ((n : ℝ) - 1) * curvatureF δ))
        ≤ ((n : ℝ) - 1) * (n : ℝ) * curvatureF δ ^ 2 / δ := hdiv_le
      _ ≤ ((n : ℝ) - 1) * (n : ℝ) * ((1 + C) * (δ * Real.log (4 / δ))) ^ 2 / δ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hn1_nn) hδ.1.le
      _ = ((n : ℝ) - 1) * (n : ℝ) * (1 + C) ^ 2 * (δ * Real.log (4 / δ) ^ 2) := by
          field_simp [hδ.1.ne']
  have hsum : Tendsto (fun δ => T1 δ + T2 δ + T3 δ + T4 δ + T5 δ) (𝓝[>] 0)
      (𝓝 ((n : ℝ) / 2 * Real.log n)) := by
    have h := (((hT1.add hT2).add hT3).add hT4).add hT5
    simpa using h
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
  have hs_pos : 0 < s δ := by
    dsimp [s]; have : (1 - δ) ^ n < 1 := pow_lt_one₀ (by linarith [hδ.2]) (by linarith [hδ.1]) (by omega)
    linarith
  have hF_nn : 0 ≤ curvatureF δ := by
    rw [← curvatureF_zero]
    exact curvatureF_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hδ.1.le, hδ.2.le⟩ hδ.1.le
  have hden : 1 + ((n : ℝ) - 1) * curvatureF δ ≠ 0 := by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    nlinarith
  have hlog_eq : Real.log (4 / δ) - Real.log (4 / s δ) = Real.log (s δ / δ) := by
    rw [Real.log_div (by norm_num) hδ.1.ne', Real.log_div (by norm_num) hs_pos.ne',
      Real.log_div hs_pos.ne' hδ.1.ne']; ring
  dsimp [T1, T2, T3, T4, T5, E, scalarRepetition]
  rw [← hlog_eq]
  have hden_eq : 1 + ((n : ℝ) - 1) * curvatureF δ = 1 + (n : ℝ) * curvatureF δ - curvatureF δ := by ring
  change (n : ℝ) / 2 * (Real.log (4 / δ) - Real.log (4 / s δ)) +
      ((n : ℝ) * δ - s δ) / (2 * δ) * Real.log (4 / s δ) +
      (n : ℝ) * ((curvatureF δ - δ / 2 * Real.log (4 / δ)) / δ) +
      -((curvatureF (s δ) - s δ / 2 * Real.log (4 / s δ)) / δ) +
      -(((n : ℝ) - 1) * (n : ℝ) * curvatureF δ ^ 2 / (δ * (1 + ((n : ℝ) - 1) * curvatureF δ))) =
      ((n : ℝ) * curvatureF δ / (1 + ((n : ℝ) - 1) * curvatureF δ) - curvatureF (s δ)) / δ
  rw [hden_eq] at hden ⊢
  field_simp [hδ.1.ne', hden]; ring

/-! ### Proposition 2: Heterogeneous Odds-Additive Lower Bound (Sherman–Morrison) -/

/-- Equivalence between `η ≥ S / (1 + S)` and `η / (1 - η) ≥ S` for `η ∈ [0, 1)` and `S ≥ 0`. -/
theorem hetero_odds_iff {η S : ℝ} (hη1 : η < 1) (hS : 0 ≤ S) :
    S / (1 + S) ≤ η ↔ S ≤ η / (1 - η) := by
  have h1S : 0 < 1 + S := by linarith
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  rw [div_le_iff₀ h1S, le_div_iff₀ h1η]
  constructor <;> intro h <;> nlinarith

/-- **Proposition 2 (exact Sherman–Morrison evaluation)**:
For `g : Fin k → ℝ` with `0 < g i < 1` for all `i`, let `S := ∑ i, g i / (1 - g i)`,
`M := diag(g_i (1 - g_i)) + g gᵀ`, and `w_i := 1 / (1 - g_i)`.
Then `M *ᵥ w = (1 + S) • g`, and if `k ≥ 1` then
`(w ⬝ᵥ g)^2 / (w ⬝ᵥ (M *ᵥ w)) = S / (1 + S)`. -/
theorem sherman_morrison_hetero_odds {k : ℕ} (hk : 1 ≤ k) (g : Fin k → ℝ)
    (hg0 : ∀ i, 0 < g i) (hg1 : ∀ i, g i < 1) :
    let S : ℝ := ∑ i : Fin k, g i / (1 - g i)
    let M : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j => (if i = j then g i * (1 - g i) else 0) + g i * g j
    let w : Fin k → ℝ := fun i => 1 / (1 - g i)
    (w ⬝ᵥ g) ^ 2 / (w ⬝ᵥ (M *ᵥ w)) = S / (1 + S) := by
  intro S M w
  have hwg : w ⬝ᵥ g = S := by
    simp only [dotProduct, w, S]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hMw : M *ᵥ w = (1 + S) • g := by
    ext i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : ∀ j : Fin k,
        ((if i = j then g i * (1 - g i) else 0) + g i * g j) * w j =
        (if i = j then g i * (1 - g i) * w j else 0) + g i * (g j * w j) := fun j => by
      split_ifs <;> ring
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
    have h1 : g i * (1 - g i) * w i = g i := by
      dsimp [w]; field_simp [(sub_pos.mpr (hg1 i)).ne']
    have h2 : ∑ j : Fin k, g j * w j = S := by
      dsimp [w, S]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]; ring
  have hS_pos : 0 < S := by
    let i0 : Fin k := ⟨0, by omega⟩
    exact Finset.sum_pos (fun i _ => div_pos (hg0 i) (sub_pos.mpr (hg1 i)))
      ⟨i0, Finset.mem_univ i0⟩
  have hwMw : w ⬝ᵥ (M *ᵥ w) = (1 + S) * S := by
    rw [hMw, dotProduct_smul, smul_eq_mul, hwg]
  rw [hwg, hwMw]
  field_simp [hS_pos.ne', (by linarith : (1 : ℝ) + S ≠ 0)]

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
