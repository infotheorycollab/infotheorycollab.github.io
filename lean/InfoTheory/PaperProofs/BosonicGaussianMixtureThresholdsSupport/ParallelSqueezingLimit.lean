import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.Thresholds
import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.PerpendicularAchievability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Theorem 3(a) (Appendix B): finite-(d, t) parallel-squeezing parameters,
exact Gaussian conditioning identities, t ↓ 0 limits, two-sided concavity bounds
on f(r) = h₂((1 - √(1 - r)) / 2), large-d asymptotic exponent and prefactor
π G / (4 k), positivity for x < L(G), and strict surpassal of L(G) for
G ∈ (1, 4 / (4 - π)). -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open Filter
open scoped Topology

noncomputable section

/-- Inverse hyperbolic tangent artanh(u) = (1/2) ln((1 + u) / (1 - u)) on (-1, 1). -/
def artanh (u : ℝ) : ℝ := Real.log ((1 + u) / (1 - u)) / 2

/-- The concave binary-overlap entropy function f(r) = h₂((1 - √(1 - r)) / 2). -/
def fConcave (r : ℝ) : ℝ := binaryEntropy ((1 - Real.sqrt (1 - r)) / 2)

/-- Derivative f'(r) = artanh(√(1 - r)) / (2 √(1 - r) ln 2) on (0, 1). -/
def fConcaveDeriv (r : ℝ) : ℝ :=
  artanh (Real.sqrt (1 - r)) / (2 * Real.sqrt (1 - r) * Real.log 2)

/-- Parallel-squeezing Bob position variance u_B = G t + k ν. -/
def parUB (G ν t : ℝ) : ℝ := G * t + (G - 1) * ν

/-- Parallel-squeezing Bob momentum variance v_B = G / t + k ν. -/
def parVB (G ν t : ℝ) : ℝ := G / t + (G - 1) * ν

/-- Finite-(d, t) Bob SNR parameter s_B(t). -/
def parSBt (G ν d t : ℝ) : ℝ := d * Real.sqrt G / (2 * Real.sqrt (parUB G ν t))

/-- Finite-(d, t) Eve SNR parameter s_E(t). -/
def parSEt (G ν d t : ℝ) : ℝ := d * Real.sqrt (parUB G ν t) / (2 * Real.sqrt G * (t + ν))

/-- Finite-(d, t) conditional pure-state squared overlap z_t. -/
def parZt (G ν d t : ℝ) : ℝ :=
  Real.exp (-(d ^ 2 * (G - 1) * ν * (ν ^ 2 - 1)) / (4 * G * (t + ν) ^ 2))

/-- Limiting (t ↓ 0) Bob SNR parameter s_B. -/
def parSB0 (G ν d : ℝ) : ℝ := d * Real.sqrt G / (2 * Real.sqrt ((G - 1) * ν))

/-- Limiting (t ↓ 0) Eve SNR parameter s_E. -/
def parSE0 (G ν d : ℝ) : ℝ := d * Real.sqrt (G - 1) / (2 * Real.sqrt (G * ν))

/-- Limiting (t ↓ 0) conditional pure-state squared overlap z. -/
def parZ0 (G ν d : ℝ) : ℝ :=
  Real.exp (-(d ^ 2 * (G - 1) * (ν ^ 2 - 1)) / (4 * G * ν))

/-! ### 1. Exact Gaussian conditioning identities and t ↓ 0 limits -/

/-- Bob's excess displacement variance u_B - 1/v_B > 0 for all G > 1, ν > 1, t > 0. -/
theorem par_bob_excess_variance_pos {G ν t : ℝ} (hG : 1 < G) (hν : 1 < ν) (ht : 0 < t) :
    0 < parUB G ν t - 1 / parVB G ν t := by
  unfold parUB parVB
  have hG0 : 0 < G := by linarith
  have hk : 0 < G - 1 := sub_pos.mpr hG
  have hv : 0 < G / t + (G - 1) * ν := by positivity
  rw [sub_pos, div_lt_iff₀ hv]
  have hprod : (G * t + (G - 1) * ν) * (G / t + (G - 1) * ν) =
      G ^ 2 + ((G - 1) * ν) ^ 2 + G * ((G - 1) * ν) * (t + 1 / t) := by
    field_simp [ht.ne']; ring
  have hamgm : 2 ≤ t + 1 / t := by
    have hsq : 0 ≤ (t - 1) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
    have heq : t + 1 / t - 2 = (t - 1) ^ 2 / t := by field_simp [ht.ne']; ring
    linarith
  rw [hprod]
  have h1 : 1 < G ^ 2 := by nlinarith only [hG]
  have h2 : 0 ≤ ((G - 1) * ν) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ G * ((G - 1) * ν) * (t + 1 / t) := by positivity
  linarith

/-- Eve's conditional E₁'-mean cancellation and R-mean difference at α_t = u_B / (√G (t + ν)). -/
theorem par_eve_conditioning_identities {G ν t a : ℝ} (hG : 1 < G) (hν : 1 < ν) (ht : 0 < t) :
    let k := G - 1
    let uB := parUB G ν t
    let αt := uB / (Real.sqrt G * (t + ν))
    Real.sqrt k * a + (-αt * a / uB) * (Real.sqrt (G * k) * (t + ν)) = 0 ∧
    (-αt * a / uB) * (Real.sqrt k * Real.sqrt (ν ^ 2 - 1)) =
      -(a * Real.sqrt (k / G) * Real.sqrt (ν ^ 2 - 1) / (t + ν)) := by
  intro k uB αt
  have hG0 : 0 < G := by linarith
  have hk0 : 0 < k := sub_pos.mpr hG
  have huB : 0 < uB := by dsimp [uB, parUB]; positivity
  have htn : 0 < t + ν := by linarith
  have hGne : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG0).ne'
  constructor
  · dsimp [αt]
    rw [Real.sqrt_mul hG0.le]
    field_simp [huB.ne', hGne, htn.ne']
    ring
  · dsimp [αt]
    rw [Real.sqrt_div hk0.le]
    field_simp [huB.ne', hGne, htn.ne']

/-- Eve's homodyne conditional variance identity (Appendix B):
ν - G (ν² - 1) / (k t + G ν) = 1 / ν + k t (ν² - 1) / (ν (k t + G ν)). -/
theorem par_eve_homodyne_variance_eq {G ν t : ℝ} (hG : 1 < G) (hν : 1 < ν) (ht : 0 < t) :
    let k := G - 1
    ν - G * (ν ^ 2 - 1) / (k * t + G * ν) =
      1 / ν + k * t * (ν ^ 2 - 1) / (ν * (k * t + G * ν)) := by
  intro k
  have hk : 0 < k := sub_pos.mpr hG
  have hν0 : 0 < ν := by linarith
  have hG0 : 0 < G := by linarith
  have hden : k * t + G * ν ≠ 0 := by positivity
  field_simp [hν0.ne', hden]
  ring

/-- Exact t ↓ 0 limits of s_B(t), s_E(t), and z_t (eq. 25). -/
theorem par_params_tendsto {G ν d : ℝ} (hG : 1 < G) (hν : 1 < ν) :
    Tendsto (parSBt G ν d) (𝓝[>] 0) (𝓝 (parSB0 G ν d)) ∧
    Tendsto (parSEt G ν d) (𝓝[>] 0) (𝓝 (parSE0 G ν d)) ∧
    Tendsto (parZt G ν d) (𝓝[>] 0) (𝓝 (parZ0 G ν d)) := by
  have hk : 0 < G - 1 := sub_pos.mpr hG
  have hG0 : 0 < G := by linarith
  have hν0 : 0 < ν := by linarith
  have huB_lim : Tendsto (parUB G ν) (𝓝[>] 0) (𝓝 ((G - 1) * ν)) := by
    have hc : ContinuousAt (parUB G ν) 0 := by unfold parUB; fun_prop
    have h0 : parUB G ν 0 = (G - 1) * ν := by unfold parUB; ring
    simpa [h0] using hc.continuousWithinAt.tendsto
  refine ⟨?_, ?_, ?_⟩
  · -- s_B(t) → s_B
    unfold parSBt parSB0
    exact tendsto_const_nhds.div
      (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp huB_lim))
      (by positivity)
  · -- s_E(t) → s_E
    have hlim : Tendsto (parSEt G ν d) (𝓝[>] 0)
        (𝓝 (d * Real.sqrt ((G - 1) * ν) / (2 * Real.sqrt G * (0 + ν)))) := by
      unfold parSEt
      exact (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp huB_lim)).div
        (tendsto_const_nhds.mul
          ((continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto.add tendsto_const_nhds))
        (by positivity)
    have hval : d * Real.sqrt ((G - 1) * ν) / (2 * Real.sqrt G * (0 + ν)) = parSE0 G ν d := by
      unfold parSE0
      rw [Real.sqrt_mul hk.le, Real.sqrt_mul hG0.le]
      have hνsq : Real.sqrt ν * Real.sqrt ν = ν := Real.mul_self_sqrt hν0.le
      have hνne : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν0).ne'
      have hGne : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG0).ne'
      field_simp [hGne, hνne, hν0.ne']
      rw [Real.sq_sqrt hν0.le]; ring
    rwa [hval] at hlim
  · -- z_t → z
    have hlim : Tendsto (parZt G ν d) (𝓝[>] 0)
        (𝓝 (Real.exp (-(d ^ 2 * (G - 1) * ν * (ν ^ 2 - 1)) / (4 * G * (0 + ν) ^ 2)))) := by
      unfold parZt
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      exact tendsto_const_nhds.div
        (tendsto_const_nhds.mul
          (((continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto.add tendsto_const_nhds).pow 2))
        (by positivity)
    have hval : Real.exp (-(d ^ 2 * (G - 1) * ν * (ν ^ 2 - 1)) / (4 * G * (0 + ν) ^ 2)) =
        parZ0 G ν d := by
      unfold parZ0
      congr 1
      field_simp [hG0.ne', hν0.ne']
      ring
    rwa [hval] at hlim

/-! ### 2. Concavity of f(r) and exact identity f(sech² v) = (ln(2 cosh v) - v tanh v) / ln 2 -/

/-- Exact identity for f(sech² v) (Appendix B):
f(sech² v) = (ln(2 cosh v) - v tanh v) / ln 2. -/
theorem fConcave_sech_sq (v : ℝ) :
    fConcave ((Real.cosh v)⁻¹ ^ 2) =
      (Real.log (2 * Real.cosh v) - v * (Real.sinh v / Real.cosh v)) / Real.log 2 := by
  have hch : 0 < Real.cosh v := Real.cosh_pos v
  have hsq : Real.cosh v ^ 2 - Real.sinh v ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq v
  have h1m : 1 - (Real.cosh v)⁻¹ ^ 2 = (Real.sinh v / Real.cosh v) ^ 2 := by
    field_simp [hch.ne']; linarith
  -- Note: binaryEntropy u = binaryEntropy (1 - u), so sign of sinh v doesn't matter!
  have hsym : ∀ u : ℝ, binaryEntropy (1 - u) = binaryEntropy u := fun u => by
    unfold binaryEntropy; ring_nf
  have hsqrt : Real.sqrt (1 - (Real.cosh v)⁻¹ ^ 2) = |Real.sinh v| / Real.cosh v := by
    rw [h1m, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hch]
  have hmain : ∀ x : ℝ, 0 ≤ x →
      binaryEntropy ((1 - Real.sinh x / Real.cosh x) / 2) =
        (Real.log (2 * Real.cosh x) - x * (Real.sinh x / Real.cosh x)) / Real.log 2 := by
    intro x _
    have hcx : 0 < Real.cosh x := Real.cosh_pos x
    have h1 : (1 - Real.sinh x / Real.cosh x) / 2 = Real.exp (-x) / (2 * Real.cosh x) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      field_simp [hcx.ne', (show Real.exp x + Real.exp (-x) ≠ 0 by positivity)]
      ring
    have h2 : 1 - (1 - Real.sinh x / Real.cosh x) / 2 = Real.exp x / (2 * Real.cosh x) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      field_simp [hcx.ne', (show Real.exp x + Real.exp (-x) ≠ 0 by positivity)]
      ring
    unfold binaryEntropy
    rw [h2, h1, Real.log_div (Real.exp_ne_zero _) (by positivity),
      Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_exp]
    have hsum : Real.exp (-x) / (2 * Real.cosh x) + Real.exp x / (2 * Real.cosh x) = 1 := by
      rw [Real.cosh_eq]; field_simp [(show Real.exp x + Real.exp (-x) ≠ 0 by positivity)]; ring
    have hdiff : Real.exp x / (2 * Real.cosh x) - Real.exp (-x) / (2 * Real.cosh x) =
        Real.sinh x / Real.cosh x := by
      rw [Real.cosh_eq, Real.sinh_eq]
      field_simp [(show Real.exp x + Real.exp (-x) ≠ 0 by positivity)]
    congr 1
    have hrew : -(Real.exp (-x) / (2 * Real.cosh x) * (-x - Real.log (2 * Real.cosh x)) +
        Real.exp x / (2 * Real.cosh x) * (x - Real.log (2 * Real.cosh x))) =
        (Real.exp (-x) / (2 * Real.cosh x) + Real.exp x / (2 * Real.cosh x)) * Real.log (2 * Real.cosh x) -
        x * (Real.exp x / (2 * Real.cosh x) - Real.exp (-x) / (2 * Real.cosh x)) := by ring
    rw [hrew, hsum, hdiff, one_mul]
  unfold fConcave
  rw [hsqrt]
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hv)]
    exact hmain v hv
  · push_neg at hv
    have hsn : Real.sinh v < 0 := Real.sinh_neg_iff.mpr hv
    rw [abs_of_neg hsn]
    have hneg : 0 ≤ -v := by linarith
    have h := hmain (-v) hneg
    rw [Real.sinh_neg, Real.cosh_neg] at h
    have harg : (1 - -Real.sinh v / Real.cosh v) / 2 =
        1 - (1 - Real.sinh v / Real.cosh v) / 2 := by ring
    have harg' : (1 - -Real.sinh v / Real.cosh v) / 2 = (1 - -Real.sinh v / Real.cosh v) / 2 := rfl
    rw [h]
    congr 1
    ring

/-- Derivative of fConcave on (0, 1): f'(r) = artanh(√(1 - r)) / (2 √(1 - r) ln 2). -/
theorem hasDerivAt_fConcave {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt fConcave (fConcaveDeriv r) r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  set s := Real.sqrt (1 - r)
  have hs0 : 0 < s := Real.sqrt_pos.mpr h1r
  have hs1 : s < 1 := by
    have h : s ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt h1r.le]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h
  have hu0 : 0 < (1 - s) / 2 := by linarith
  have hu1 : (1 - s) / 2 < 1 := by linarith
  have h1u : 0 < 1 - (1 - s) / 2 := by linarith
  -- Derivative of u(r) = (1 - √(1 - r)) / 2 is 1 / (4 √(1 - r))
  have hu_d : HasDerivAt (fun x => (1 - Real.sqrt (1 - x)) / 2) (1 / (4 * s)) r := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id' r)
    have h2 : HasDerivAt (fun x => Real.sqrt (1 - x)) (-1 / (2 * s)) r :=
      h1.sqrt h1r.ne'
    have h3 := ((hasDerivAt_const r (1 : ℝ)).fun_sub h2).div_const 2
    convert h3 using 1; ring
  -- Derivative of binaryEntropy at u = (1 - s) / 2 is log((1 + s)/(1 - s)) / ln 2 = 2 artanh s / ln 2
  have hbin_d : HasDerivAt binaryEntropy (Real.log ((1 + s) / (1 - s)) / Real.log 2) ((1 - s) / 2) := by
    set u := (1 - s) / 2
    have h1 : HasDerivAt (fun x => x * Real.log x) (Real.log u + 1) u := by
      convert (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_log hu0.ne') using 1
      field_simp [hu0.ne']
    have h2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - u) + 1)) u := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
      have hb : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
        simpa [div_eq_mul_inv] using ha.log h1u.ne'
      convert ha.fun_mul hb using 1
      field_simp [h1u.ne']; ring
    have h := (h1.fun_add h2).fun_neg.div_const (Real.log 2)
    convert h using 1
    · funext x; unfold binaryEntropy; ring
    · rw [show (1 + s) / (1 - s) = (1 - u) / u by dsimp [u]; field_simp [(sub_pos.mpr hs1).ne', hu0.ne']; ring,
        Real.log_div h1u.ne' hu0.ne']
      ring
  have hcomp := hbin_d.comp r hu_d
  convert hcomp using 1
  · funext x; rfl
  · unfold fConcaveDeriv artanh
    dsimp [s]
    ring

/-- Auxiliary: u ↦ artanh(u) / u is strictly increasing on (0, 1). -/
theorem artanh_div_self_strictMono : StrictMonoOn (fun u => artanh u / u) (Set.Ioo 0 1) := by
  have hd : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => artanh x / x) ((u / (1 - u ^ 2) - artanh u) / u ^ 2) u := by
    intro u hu
    have h1m : 0 < 1 - u := sub_pos.mpr hu.2
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1sq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hdiv : HasDerivAt (fun x => (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
      convert ha.fun_div hb h1m.ne' using 1; ring
    have har : HasDerivAt artanh (1 / (1 - u ^ 2)) u := by
      have h := (hdiv.log (div_pos h1p h1m).ne').div_const 2
      have h' : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)) / 2) (1 / (1 - u ^ 2)) u := by
        convert h using 1
        field_simp [h1m.ne', h1p.ne', h1sq]; ring
      exact h'
    convert har.fun_div (hasDerivAt_id' u) hu.1.ne' using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ioo] at hu
  rw [(hd u hu).deriv]
  -- Show artanh u < u / (1 - u²) for u ∈ (0, 1): g(u) = u/(1-u²) - artanh u has g(0) = 0, g'(u) = 2u²/(1-u²)² > 0
  have hpos : 0 < u / (1 - u ^ 2) - artanh u := by
    let g : ℝ → ℝ := fun x => x / (1 - x ^ 2) - artanh x
    have hg_d : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (2 * x ^ 2 / (1 - x ^ 2) ^ 2) x := by
      intro x hx
      have h1m : 0 < 1 - x := sub_pos.mpr hx.2
      have h1p : 0 < 1 + x := by linarith [hx.1]
      have h1sq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have h1 : HasDerivAt (fun y : ℝ => y / (1 - y ^ 2)) ((1 + x ^ 2) / (1 - x ^ 2) ^ 2) x := by
        have hb : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
          have := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
          convert this using 1; ring
        convert (hasDerivAt_id' x).fun_div hb h1sq using 1; ring
      have hdiv : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
        have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
        have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
        convert ha.fun_div hb h1m.ne' using 1; ring
      have har : HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
        have h := (hdiv.log (div_pos h1p h1m).ne').div_const 2
        have h' : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)) / 2) (1 / (1 - x ^ 2)) x := by
          convert h using 1; field_simp [h1m.ne', h1p.ne', h1sq]; ring
        exact h'
      convert h1.fun_sub har using 1
      field_simp [h1sq]; ring
    have hmono : StrictMonoOn g (Set.Ico 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
        (fun x hx => (hg_d x hx).continuousAt.continuousWithinAt) ?_
      intro x hx
      rw [interior_Ico] at hx
      rw [(hg_d x ⟨hx.1.le, hx.2⟩).deriv]
      exact div_pos (mul_pos two_pos (sq_pos_of_pos hx.1)) (sq_pos_of_pos (by nlinarith [hx.1, hx.2]))
    have h0 : g 0 = 0 := by dsimp [g, artanh]; norm_num
    have hlt := hmono ⟨le_rfl, by norm_num⟩ ⟨hu.1.le, hu.2⟩ hu.1
    linarith
  exact div_pos hpos (sq_pos_of_pos hu.1)

/-- fConcaveDeriv is strictly decreasing on (0, 1) (strict concavity of f). -/
theorem fConcaveDeriv_strictAnti : StrictAntiOn fConcaveDeriv (Set.Ioo 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs1 : 0 < Real.sqrt (1 - r₁) := Real.sqrt_pos.mpr (sub_pos.mpr hr₁.2)
  have hs2 : 0 < Real.sqrt (1 - r₂) := Real.sqrt_pos.mpr (sub_pos.mpr hr₂.2)
  have hs1_lt1 : Real.sqrt (1 - r₁) < 1 := by
    have : Real.sqrt (1 - r₁) ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt (sub_pos.mpr hr₁.2).le]; linarith [hr₁.1]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
  have hs2_lt1 : Real.sqrt (1 - r₂) < 1 := by
    have : Real.sqrt (1 - r₂) ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt (sub_pos.mpr hr₂.2).le]; linarith [hr₂.1]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
  have hs_lt : Real.sqrt (1 - r₂) < Real.sqrt (1 - r₁) :=
    Real.sqrt_lt_sqrt (sub_pos.mpr hr₂.2).le (by linarith)
  have hmono := artanh_div_self_strictMono ⟨hs2, hs2_lt1⟩ ⟨hs1, hs1_lt1⟩ hs_lt
  unfold fConcaveDeriv
  have hrew : ∀ x, artanh (Real.sqrt (1 - x)) / (2 * Real.sqrt (1 - x) * Real.log 2) =
      (artanh (Real.sqrt (1 - x)) / Real.sqrt (1 - x)) / (2 * Real.log 2) := fun x => by ring
  rw [hrew r₁, hrew r₂]
  exact div_lt_div_of_pos_right hmono (by positivity)

/-- Repaired two-sided concavity bound (Appendix B, Round 2):
for r ∈ (0, 1) and z ∈ (0, 1/2],
z r f'(r) ≤ f(r) - f((1 - z) r) ≤ z r f'((1 - z) r) ≤ z r f'(r / 2). -/
theorem fConcave_two_sided_concavity {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    z * r * fConcaveDeriv r ≤ fConcave r - fConcave ((1 - z) * r) ∧
    fConcave r - fConcave ((1 - z) * r) ≤ z * r * fConcaveDeriv ((1 - z) * r) ∧
    z * r * fConcaveDeriv ((1 - z) * r) ≤ z * r * fConcaveDeriv (r / 2) := by
  have ha0 : 0 < (1 - z) * r := by nlinarith
  have ha_lt : (1 - z) * r < r := by nlinarith
  have hcont : ContinuousOn fConcave (Set.Icc ((1 - z) * r) r) := fun x hx =>
    (hasDerivAt_fConcave (ha0.trans_le hx.1) (hx.2.trans_lt hr1)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo ((1 - z) * r) r, HasDerivAt fConcave (fConcaveDeriv x) x :=
    fun x hx => hasDerivAt_fConcave (ha0.trans hx.1) (hx.2.trans hr1)
  rcases exists_hasDerivAt_eq_slope fConcave fConcaveDeriv ha_lt hcont hdiff with ⟨c, hc, hslope⟩
  have hdiff_r : r - (1 - z) * r = z * r := by ring
  have hval : fConcave r - fConcave ((1 - z) * r) = z * r * fConcaveDeriv c := by
    rw [hdiff_r] at hslope
    have hzr : z * r ≠ 0 := (mul_pos hz0 hr0).ne'
    have := (eq_div_iff hzr).mp hslope
    linarith
  rw [hval]
  refine ⟨?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (fConcaveDeriv_strictAnti ⟨ha0.trans hc.1, hc.2.trans hr1⟩ ⟨hr0, hr1⟩ hc.2).le (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (fConcaveDeriv_strictAnti ⟨ha0, ha_lt.trans hr1⟩ ⟨ha0.trans hc.1, hc.2.trans hr1⟩ hc.1).le
      (by positivity)
  · have hle : r / 2 ≤ (1 - z) * r := by nlinarith
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact mul_le_mul_of_nonneg_left
        (fConcaveDeriv_strictAnti ⟨by positivity, by linarith⟩ ⟨ha0, ha_lt.trans hr1⟩ hlt).le
        (by positivity)

/-! ### 3. Large-d asymptotic exponent and prefactor π G / (4 k) (Appendix B) -/

/-- Exact exponent and prefactor identities for the t ↓ 0 parallel-squeezing asymptotics:
(1) (s_B / s_E) * (π / 4) = π G / (4 k),
(2) z * exp((s_B² - s_E²) / 2) = exp(d² (G² + k² - 2(k + 2x)²) / (8 G k ν)),
(3) G² + k² - 2(k + 2x)² > 0 ↔ x < L(G), and = 0 ↔ x = L(G). -/
theorem par_asymptotic_identities {G ν d : ℝ} (hG : 1 < G) (hν : 1 < ν) (hd : 0 < d) :
    let k := G - 1
    let x := k * (ν - 1) / 2
    (parSB0 G ν d / parSE0 G ν d) * (Real.pi / 4) = Real.pi * G / (4 * k) ∧
    parZ0 G ν d * Real.exp ((parSB0 G ν d ^ 2 - parSE0 G ν d ^ 2) / 2) =
      Real.exp (d ^ 2 * (G ^ 2 + k ^ 2 - 2 * (k + 2 * x) ^ 2) / (8 * G * k * ν)) ∧
    (0 < G ^ 2 + k ^ 2 - 2 * (k + 2 * x) ^ 2 ↔ x < amplifierParallel k) ∧
    (G ^ 2 + k ^ 2 - 2 * (k + 2 * x) ^ 2 = 0 ↔ x = amplifierParallel k) := by
  intro k x
  have hk : 0 < k := sub_pos.mpr hG
  have hG0 : 0 < G := by linarith
  have hν0 : 0 < ν := by linarith
  have hGsq : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG0.le
  have hksq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have hνsq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν0.le
  have hGne : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG0).ne'
  have hkne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hνne : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν0).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold parSB0 parSE0
    rw [Real.sqrt_mul hk.le, Real.sqrt_mul hG0.le]
    field_simp [hd.ne', hGne, hkne, hνne, hk.ne']
    rw [hGsq]
    dsimp [k]
    have hmul : Real.sqrt (G - 1) * Real.sqrt (G - 1) = G - 1 :=
      Real.mul_self_sqrt (sub_pos.mpr hG).le
    linear_combination -G * hmul
  · unfold parZ0 parSB0 parSE0
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt hG0.le, Real.sq_sqrt (mul_pos hk hν0).le,
      Real.sq_sqrt hk.le, Real.sq_sqrt (mul_pos hG0 hν0).le]
    have hkx : k + 2 * x = k * ν := by dsimp [x]; ring
    rw [hkx]
    dsimp [k]
    field_simp [hG0.ne', (sub_pos.mpr hG).ne', hν0.ne']
    ring
  · rw [amplifierParallel_eq_gain]
    have hpos1 : 0 < k + 2 * x := by dsimp [x]; positivity
    have hpos2 : 0 < Real.sqrt (((k + 1) ^ 2 + k ^ 2) / 2) := Real.sqrt_pos.mpr (by positivity)
    have hGeq : G = k + 1 := by dsimp [k]; ring
    rw [hGeq]
    have hsq : Real.sqrt (((k + 1) ^ 2 + k ^ 2) / 2) ^ 2 = ((k + 1) ^ 2 + k ^ 2) / 2 :=
      Real.sq_sqrt (by positivity)
    constructor
    · intro h
      have hlt : (k + 2 * x) ^ 2 < Real.sqrt (((k + 1) ^ 2 + k ^ 2) / 2) ^ 2 := by linarith
      have := lt_of_pow_lt_pow_left₀ 2 hpos2.le hlt
      linarith
    · intro h
      have hlt : k + 2 * x < Real.sqrt (((k + 1) ^ 2 + k ^ 2) / 2) := by linarith
      have hlt2 := pow_lt_pow_left₀ hlt hpos1.le (by norm_num : 2 ≠ 0)
      linarith
  · rw [amplifierParallel_eq_gain]
    have hpos1 : 0 < k + 2 * x := by dsimp [x]; positivity
    have hpos2 : 0 < Real.sqrt (((k + 1) ^ 2 + k ^ 2) / 2) := Real.sqrt_pos.mpr (by positivity)
    have hGeq : G = k + 1 := by dsimp [k]; ring
    rw [hGeq]
    have hsq : Real.sqrt (((k + 1) ^ 2 + k ^ 2) / 2) ^ 2 = ((k + 1) ^ 2 + k ^ 2) / 2 :=
      Real.sq_sqrt (by positivity)
    constructor
    · intro h
      have heq : (k + 2 * x) ^ 2 = Real.sqrt (((k + 1) ^ 2 + k ^ 2) / 2) ^ 2 := by linarith
      have := (sq_eq_sq₀ hpos1.le hpos2.le).mp heq
      linarith
    · intro h
      have heq : k + 2 * x = Real.sqrt (((k + 1) ^ 2 + k ^ 2) / 2) := by linarith
      have := congrArg (· ^ 2) heq
      linarith

/-- Exact prefactor threshold (Theorem 3(a)): π G / (4 (G - 1)) > 1 ↔ G < 4 / (4 - π)
for every gain G > 1. -/
theorem par_prefactor_gt_one_iff {G : ℝ} (hG : 1 < G) :
    1 < Real.pi * G / (4 * (G - 1)) ↔ G < 4 / (4 - Real.pi) := by
  have hk : 0 < G - 1 := sub_pos.mpr hG
  have h4pi : 0 < 4 - Real.pi := by linarith [Real.pi_lt_four]
  rw [one_lt_div (by positivity), lt_div_iff₀ h4pi]
  constructor <;> intro h <;> linarith

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
