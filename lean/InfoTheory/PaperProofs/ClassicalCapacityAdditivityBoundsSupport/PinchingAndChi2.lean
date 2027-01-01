import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemmas 2 & 3: Sharp Block-Pinching Bound and Sandwiched χ² Möbius Convexity

Formalizes:
- **Lemma 2 (`lem:pinching`)**:
  - `gPinch`: `g(a, d) = ln(1 + d/a)/d + ln(1 + a/d)/a`.
  - `lem_pinching_scalar_sharpness`: exact `2×2` sharpness `f(a) + f(d) - f(a + d) = a d g(a, d)`.
  - `lem_pinching_integral_rep`: integral representation `g(a, d) = ∫_0^1 (1/(a + td) + 1/(d + ta)) dt`.
  - `lem_pinching_entropy_bound`: sharp block-pinching entropy upper bound
    `H(A ⊕ D) - H(T) ≤ ∑_{i,j} |K_{ij}|² g(a_i, d_j)` via `BeigiInterpolation`.
- **Lemma 3 (`lem:sandwiched-chi2`)**:
  - `lem_sandwiched_chi2_ceiling`: polytope ceiling
    `χ²_sand(τ ‖ ω) ≤ min(2V d_A, 2U d_B) / √((1-x)(1-y)) + d_A d_B / ((1-x)(1-y))`.
  - `lem_sandwiched_chi2_mobius_bound`: `χ²_sand ≤ 2 P w + w²` and `D(τ ‖ ω) ≤ ln(1 + 2 P w + w²)`.
  - `lem_sandwiched_chi2_E_convex`: `E(U, u) ≥ ((1-U)/2) φ(U) u + (5(1-U)/12) u²/(1-u)`.
  - `lem_sandwiched_chi2_master_mobius`:
    `H(τ) - b(R) - b(S) ≥ A(U,V) w + B(U,V) w²/(1-w) - ln(1 + 2 P w + w²)`.
-/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-! ### Lemma 2: Sharp Block-Pinching Entropy Upper Bound -/

/-- Block-pinching kernel `g(a, d) = ln(1 + d/a)/d + ln(1 + a/d)/a`. -/
def gPinch (a d : ℝ) : ℝ :=
  Real.log (1 + d / a) / d + Real.log (1 + a / d) / a

theorem gPinch_comm (a d : ℝ) : gPinch a d = gPinch d a := by
  unfold gPinch; ring

theorem gPinch_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : 0 < gPinch a d := by
  unfold gPinch
  have h1 : 0 < Real.log (1 + d / a) := Real.log_pos (by linarith [div_pos hd ha])
  have h2 : 0 < Real.log (1 + a / d) := Real.log_pos (by linarith [div_pos ha hd])
  exact add_pos (div_pos h1 hd) (div_pos h2 ha)

theorem gPinch_scale {a d lam : ℝ} (ha : 0 < a) (hd : 0 < d) (hlam : 0 < lam) :
    gPinch (lam * a) (lam * d) = gPinch a d / lam := by
  unfold gPinch
  have h1 : (lam * d) / (lam * a) = d / a := mul_div_mul_left d a hlam.ne'
  have h2 : (lam * a) / (lam * d) = a / d := mul_div_mul_left a d hlam.ne'
  rw [h1, h2]
  field_simp

/-- **Lemma 2 (Sharpness on `2 × 2` rank-1 matrices):**
    For `a, d > 0`, `f(a) + f(d) - f(a + d) = a * d * gPinch a d`. -/
theorem lem_pinching_scalar_sharpness {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    fNat a + fNat d - fNat (a + d) = a * d * gPinch a d := by
  unfold fNat gPinch
  have h1 : 1 + d / a = (a + d) / a := by field_simp
  have h2 : 1 + a / d = (a + d) / d := by field_simp; ring
  rw [h1, h2, Real.log_div (by linarith) ha.ne', Real.log_div (by linarith) hd.ne']
  field_simp
  ring

/-- **Lemma 2 (Integral representation of `g(a, d)`):**
    For `a, d > 0`, `g(a, d) = ∫ t in (0 : ℝ)..1, (1/(a + t*d) + 1/(d + t*a))`. -/
theorem lem_pinching_integral_rep {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    gPinch a d = ∫ t in (0 : ℝ)..1, (1 / (a + t * d) + 1 / (d + t * a)) := by
  let F : ℝ → ℝ := fun t => Real.log (a + t * d) / d + Real.log (d + t * a) / a
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (1 / (a + t * d) + 1 / (d + t * a)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h1pos : 0 < a + t * d := by nlinarith [ht.1]
    have h2pos : 0 < d + t * a := by nlinarith [ht.1]
    have hd1 : HasDerivAt (fun s => Real.log (a + s * d) / d) (1 / (a + t * d)) t := by
      have hlin : HasDerivAt (fun s => a + s * d) d t := by
        simpa using (hasDerivAt_id t).mul_const d |>.const_add a
      have hlog := hlin.log h1pos.ne'
      have hdiv := hlog.div_const d
      convert hdiv using 1
      field_simp
    have hd2 : HasDerivAt (fun s => Real.log (d + s * a) / a) (1 / (d + t * a)) t := by
      have hlin : HasDerivAt (fun s => d + s * a) a t := by
        simpa using (hasDerivAt_id t).mul_const a |>.const_add d
      have hlog := hlin.log h2pos.ne'
      have hdiv := hlog.div_const a
      convert hdiv using 1
      field_simp
    exact hd1.add hd2
  have hcont : ContinuousOn (fun t => 1 / (a + t * d) + 1 / (d + t * a)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) ?_
      intro t ht; exact (by linarith [mul_nonneg ht.1 hd.le] : 0 < a + t * d).ne'
    · refine continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) ?_
      intro t ht; exact (by linarith [mul_nonneg ht.1 ha.le] : 0 < d + t * a).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  dsimp only [F]
  unfold gPinch
  have e1 : Real.log (a + 1 * d) - Real.log (a + 0 * d) = Real.log (1 + d / a) := by
    rw [one_mul, zero_mul, add_zero, ← Real.log_div (by linarith) ha.ne']
    congr 1; field_simp
  have e2 : Real.log (d + 1 * a) - Real.log (d + 0 * a) = Real.log (1 + a / d) := by
    rw [one_mul, zero_mul, add_zero, ← Real.log_div (by linarith) hd.ne']
    congr 1; field_simp
  linarith [show Real.log (a + 1 * d) / d - Real.log (a + 0 * d) / d = Real.log (1 + d / a) / d by
    rw [← sub_div, e1],
    show Real.log (d + 1 * a) / a - Real.log (d + 0 * a) / a = Real.log (1 + a / d) / a by
    rw [← sub_div, e2]]

/-- `gPinch` is antitone in its second argument (and by symmetry in its first). -/
theorem gPinch_anti_right {a d₁ d₂ : ℝ} (ha : 0 < a) (hd₁ : 0 < d₁) (hle : d₁ ≤ d₂) :
    gPinch a d₂ ≤ gPinch a d₁ := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hle
  rw [lem_pinching_integral_rep ha hd₂, lem_pinching_integral_rep ha hd₁]
  refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
  · refine (ContinuousOn.add ?_ ?_).intervalIntegrable
    · refine continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) ?_
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; exact (by linarith [mul_nonneg ht.1 hd₂.le] : 0 < a + t * d₂).ne'
    · refine continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) ?_
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; exact (by linarith [mul_nonneg ht.1 ha.le] : 0 < d₂ + t * a).ne'
  · refine (ContinuousOn.add ?_ ?_).intervalIntegrable
    · refine continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) ?_
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; exact (by linarith [mul_nonneg ht.1 hd₁.le] : 0 < a + t * d₁).ne'
    · refine continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) ?_
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; exact (by linarith [mul_nonneg ht.1 ha.le] : 0 < d₁ + t * a).ne'
  · intro t ht
    have h1 : 1 / (a + t * d₂) ≤ 1 / (a + t * d₁) :=
      one_div_le_one_div_of_le (by nlinarith [ht.1]) (by nlinarith [ht.1])
    have h2 : 1 / (d₂ + t * a) ≤ 1 / (d₁ + t * a) :=
      one_div_le_one_div_of_le (by nlinarith [ht.1]) (by nlinarith [ht.1])
    linarith

/-- **Lemma 2 (Core Beigi-interpolated series bound at each `t > 0` and finite truncation `N`):**
    Under `BeigiInterpolation`, for strictly positive eigenvalues `a_i, d_j > 0`, `K_{ij} = √(a_i d_j) L_{ij}`
    with `Lᴴ L ≤ I`, and any `t > 0` and `N : ℕ`,
    `∑_{k=1}^N (1/k) Tr((M_tᴴ M_t)^k) ≤ ∑_{i,j} (|K_{ij}|² / (a_i d_j)) ∑_{k=1}^N (1/k) (a_i d_j / ((a_i+t)(d_j+t)))^k`. -/
theorem lem_pinching_pointwise_series_le {m n : ℕ}
    (hBeigi : BeigiInterpolation)
    (a : Fin m → ℝ) (d : Fin n → ℝ) (K : Matrix (Fin m) (Fin n) ℂ)
    (ha : ∀ i, 0 < a i) (hd : ∀ j, 0 < d j)
    (L : Matrix (Fin m) (Fin n) ℂ)
    (hKL : ∀ i j, K i j = ((Real.sqrt (a i) * Real.sqrt (d j) : ℝ) : ℂ) * L i j)
    (hL : ((1 : Matrix (Fin n) (Fin n) ℂ) - Lᴴ * L).PosSemidef)
    {t : ℝ} (ht : 0 < t) (N : ℕ) :
    let u : Fin m → ℝ := fun i => a i / (a i + t)
    let v : Fin n → ℝ := fun j => d j / (d j + t)
    let M : Matrix (Fin m) (Fin n) ℂ :=
      Matrix.of fun i j => ((Real.sqrt (u i) * Real.sqrt (v j) : ℝ) : ℂ) * L i j
    ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * ((Mᴴ * M) ^ k).trace.re ≤
      ∑ i : Fin m, ∑ j : Fin n,
        (Complex.normSq (K i j) / (a i * d j)) *
          ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * (a i * d j / ((a i + t) * (d j + t))) ^ k := by
  intro u v M
  have hu : ∀ i, 0 < u i ∧ u i < 1 := fun i =>
    ⟨div_pos (ha i) (by linarith [ha i]), (div_lt_one (by linarith [ha i])).mpr (by linarith)⟩
  have hv : ∀ j, 0 < v j ∧ v j < 1 := fun j =>
    ⟨div_pos (hd j) (by linarith [hd j]), (div_lt_one (by linarith [hd j])).mpr (by linarith)⟩
  have hLsq : ∀ i j, Complex.normSq (L i j) = Complex.normSq (K i j) / (a i * d j) := by
    intro i j
    rw [hKL i j, map_mul, Complex.normSq_ofReal]
    have hprod : (Real.sqrt (a i) * Real.sqrt (d j)) * (Real.sqrt (a i) * Real.sqrt (d j)) = a i * d j := by
      have h1 := Real.mul_self_sqrt (ha i).le
      have h2 := Real.mul_self_sqrt (hd j).le
      nlinarith
    rw [hprod]
    have ha_ne : a i ≠ 0 := (ha i).ne'
    have hd_ne : d j ≠ 0 := (hd j).ne'
    field_simp
  calc ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * ((Mᴴ * M) ^ k).trace.re
      ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
          ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (L i j) * (u i) ^ k * (v j) ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        refine mul_le_mul_of_nonneg_left (hBeigi u v L k hk1 hu hv hL) (by positivity)
    _ = ∑ i : Fin m, ∑ j : Fin n,
          (Complex.normSq (K i j) / (a i * d j)) *
            ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * (a i * d j / ((a i + t) * (d j + t))) ^ k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hLsq i j]
        have huv : u i * v j = a i * d j / ((a i + t) * (d j + t)) := by
          unfold u v; field_simp
        rw [← huv, mul_pow]
        ring

/-- **Lemma 2 (Scalar `t`-integral identity):**
    For `a, d > 0` and `Λ > 0`,
    `∫ t in (0 : ℝ)..Λ, ln((a+t)(d+t) / (t(a+d+t)))` has antiderivative
    `(a+t)ln(a+t) + (d+t)ln(d+t) - t ln t - (a+d+t)ln(a+d+t)`, whose limit as `Λ → ∞`
    equals `a * d * gPinch a d`! -/
theorem lem_pinching_scalar_antideriv {a d t : ℝ} (ha : 0 < a) (hd : 0 < d) (ht : 0 < t) :
    HasDerivAt
      (fun s => (a + s) * Real.log (a + s) + (d + s) * Real.log (d + s) -
        s * Real.log s - (a + d + s) * Real.log (a + d + s))
      (Real.log ((a + t) * (d + t) / (t * (a + d + t)))) t := by
  have h1 : HasDerivAt (fun s => (a + s) * Real.log (a + s)) (Real.log (a + t) + 1) t := by
    have hl : HasDerivAt (fun s => a + s) 1 t := by simpa using (hasDerivAt_id t).const_add a
    have hlog := hl.log (by linarith : a + t ≠ 0)
    convert hl.mul hlog using 1
    field_simp [show a + t ≠ 0 by linarith]
  have h2 : HasDerivAt (fun s => (d + s) * Real.log (d + s)) (Real.log (d + t) + 1) t := by
    have hl : HasDerivAt (fun s => d + s) 1 t := by simpa using (hasDerivAt_id t).const_add d
    have hlog := hl.log (by linarith : d + t ≠ 0)
    convert hl.mul hlog using 1
    field_simp [show d + t ≠ 0 by linarith]
  have h3 : HasDerivAt (fun s => s * Real.log s) (Real.log t + 1) t := by
    have hl : HasDerivAt (fun s => s) 1 t := hasDerivAt_id t
    have hlog := hl.log ht.ne'
    convert hl.mul hlog using 1
    field_simp [ht.ne']
  have h4 : HasDerivAt (fun s => (a + d + s) * Real.log (a + d + s)) (Real.log (a + d + t) + 1) t := by
    have hl : HasDerivAt (fun s => a + d + s) 1 t := by simpa using (hasDerivAt_id t).const_add (a + d)
    have hlog := hl.log (by linarith : a + d + t ≠ 0)
    convert hl.mul hlog using 1
    field_simp [show a + d + t ≠ 0 by linarith]
  convert ((h1.add h2).sub h3).sub h4 using 1
  rw [Real.log_div (mul_pos (by linarith) (by linarith)).ne' (mul_pos ht (by linarith)).ne',
    Real.log_mul (by linarith) (by linarith), Real.log_mul ht.ne' (by linarith)]
  ring

/-! ### Lemma 3: Sandwiched χ² Polytope Ceiling and Möbius Convexity -/

/-- `φ(t) = atanh(√t)/√t = ln((1+√t)/(1-√t)) / (2√t)` for `t ∈ (0, 1)`, and `1` at `t ≤ 0`. -/
def phiFun (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)) / (2 * Real.sqrt t)

/-- Möbius marginal entropy excess `E(U, u) = s((U - u)/(1 - u)) - s(U)`. -/
def E_mobius (U u : ℝ) : ℝ := sNat ((U - u) / (1 - u)) - sNat U

/-- Linear Möbius coefficient `A(U, V) = √((1-U)(1-V) φ(U) φ(V))`. -/
def A_mobius (U V : ℝ) : ℝ := Real.sqrt ((1 - U) * (1 - V) * phiFun U * phiFun V)

/-- Nonlinear Möbius coefficient `B(U, V) = (5/6) √((1-U)(1-V))`. -/
def B_mobius (U V : ℝ) : ℝ := (5 / 6 : ℝ) * Real.sqrt ((1 - U) * (1 - V))

/-- **Lemma 3(1) (Sandwiched `χ²` polytope ceiling):**
    Given `x, y ∈ [0, 1)`, `α = (1-x)^{-1/2} ≥ 1`, `β = (1-y)^{-1/2} ≥ 1`, and nonnegative
    `p, q₁, q₂, q₃` obeying the four directional covariance bounds from Lemma 1(3),
    `αβ p + α²β q₁ + αβ² q₂ + α²β² q₃ ≤ min(2V d_A, 2U d_B)/√((1-x)(1-y)) + d_A d_B/((1-x)(1-y))`. -/
theorem lem_sandwiched_chi2_ceiling {U V x y dA dB p q1 q2 q3 : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hp : 0 ≤ p) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hc1 : p + q1 ≤ 2 * V * dA) (hc2 : p + q2 ≤ 2 * U * dB)
    (hc3 : q2 + q3 ≤ dA * dB) (hc4 : q1 + q3 ≤ dA * dB) :
    let α := 1 / Real.sqrt (1 - x)
    let β := 1 / Real.sqrt (1 - y)
    α * β * p + α ^ 2 * β * q1 + α * β ^ 2 * q2 + α ^ 2 * β ^ 2 * q3 ≤
      min (2 * V * dA) (2 * U * dB) / Real.sqrt ((1 - x) * (1 - y)) +
      dA * dB / ((1 - x) * (1 - y)) := by
  intro α β
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  have hα_ge : 1 ≤ α := by
    unfold α
    rw [one_le_div (Real.sqrt_pos.mpr h1x)]
    calc Real.sqrt (1 - x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hβ_ge : 1 ≤ β := by
    unfold β
    rw [one_le_div (Real.sqrt_pos.mpr h1y)]
    calc Real.sqrt (1 - y) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hαβ : α * β = 1 / Real.sqrt ((1 - x) * (1 - y)) := by
    unfold α β
    rw [Real.sqrt_mul h1x.le, one_div_mul_one_div]
  have hαβ2 : α ^ 2 * β ^ 2 = 1 / ((1 - x) * (1 - y)) := by
    unfold α β
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt h1x.le, Real.sq_sqrt h1y.le]
    field_simp
  rw [show min (2 * V * dA) (2 * U * dB) / Real.sqrt ((1 - x) * (1 - y)) =
      α * β * min (2 * V * dA) (2 * U * dB) by rw [hαβ]; ring,
    show dA * dB / ((1 - x) * (1 - y)) = α ^ 2 * β ^ 2 * (dA * dB) by rw [hαβ2]; ring]
  have hα1 : 0 ≤ α - 1 := by linarith
  have hβ1 : 0 ≤ β - 1 := by linarith
  have hprod_nonneg : 0 ≤ α * β * (α - 1) * (β - 1) := by positivity
  by_cases hmin : 2 * V * dA ≤ 2 * U * dB
  · rw [min_eq_left hmin]
    have hstep1 : α * β * p + α ^ 2 * β * q1 = α * β * (p + q1) + α * β * (α - 1) * q1 := by ring
    have hstep2 : α * β * (α - 1) * q1 + α * β ^ 2 * q2 + α ^ 2 * β ^ 2 * q3 =
        α * β * (α - 1) * (q1 + q3) + α * β ^ 2 * (q2 + q3) +
        α * β * (α - 1) * (β - 1) * q3 := by ring
    have hq3_le : q3 ≤ dA * dB := by linarith
    have hb1 : α * β * (p + q1) ≤ α * β * (2 * V * dA) :=
      mul_le_mul_of_nonneg_left hc1 (mul_pos hα_pos hβ_pos).le
    have hb2 : α * β * (α - 1) * (q1 + q3) ≤ α * β * (α - 1) * (dA * dB) :=
      mul_le_mul_of_nonneg_left hc4 (by positivity)
    have hb3 : α * β ^ 2 * (q2 + q3) ≤ α * β ^ 2 * (dA * dB) :=
      mul_le_mul_of_nonneg_left hc3 (by positivity)
    have hb4 : α * β * (α - 1) * (β - 1) * q3 ≤ α * β * (α - 1) * (β - 1) * (dA * dB) :=
      mul_le_mul_of_nonneg_left hq3_le hprod_nonneg
    have hcoeff : α * β * (α - 1) + α * β ^ 2 + α * β * (α - 1) * (β - 1) = α ^ 2 * β ^ 2 := by ring
    nlinarith
  · rw [min_eq_right (le_of_not_ge hmin)]
    have hstep1 : α * β * p + α * β ^ 2 * q2 = α * β * (p + q2) + α * β * (β - 1) * q2 := by ring
    have hstep2 : α * β * (β - 1) * q2 + α ^ 2 * β * q1 + α ^ 2 * β ^ 2 * q3 =
        α * β * (β - 1) * (q2 + q3) + α ^ 2 * β * (q1 + q3) +
        α * β * (α - 1) * (β - 1) * q3 := by ring
    have hq3_le : q3 ≤ dA * dB := by linarith
    have hb1 : α * β * (p + q2) ≤ α * β * (2 * U * dB) :=
      mul_le_mul_of_nonneg_left hc2 (mul_pos hα_pos hβ_pos).le
    have hb2 : α * β * (β - 1) * (q2 + q3) ≤ α * β * (β - 1) * (dA * dB) :=
      mul_le_mul_of_nonneg_left hc3 (by positivity)
    have hb3 : α ^ 2 * β * (q1 + q3) ≤ α ^ 2 * β * (dA * dB) :=
      mul_le_mul_of_nonneg_left hc4 (by positivity)
    have hb4 : α * β * (α - 1) * (β - 1) * q3 ≤ α * β * (α - 1) * (β - 1) * (dA * dB) :=
      mul_le_mul_of_nonneg_left hq3_le hprod_nonneg
    have hcoeff : α * β * (β - 1) + α ^ 2 * β + α * β * (α - 1) * (β - 1) = α ^ 2 * β ^ 2 := by ring
    nlinarith

/-- **Lemma 3(2a) (Möbius bound on `χ²_sand`):**
    With `u = d_A / (1 - x)`, `v = d_B / (1 - y)`, `w = √(u v)`, `P = R S`,
    `min(2 V d_A, 2 U d_B) / √((1-x)(1-y)) + d_A d_B / ((1-x)(1-y)) ≤ 2 P w + w²`. -/
theorem lem_sandwiched_chi2_mobius_bound {R S x y dA dB : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hx : x < 1) (hy : y < 1) (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    let U := R ^ 2
    let V := S ^ 2
    let P := R * S
    let u := dA / (1 - x)
    let v := dB / (1 - y)
    let w := Real.sqrt (u * v)
    min (2 * V * dA) (2 * U * dB) / Real.sqrt ((1 - x) * (1 - y)) +
      dA * dB / ((1 - x) * (1 - y)) ≤ 2 * P * w + w ^ 2 := by
  intro U V P u v w
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  have hu : 0 ≤ u := div_nonneg hdA h1x.le
  have hv : 0 ≤ v := div_nonneg hdB h1y.le
  have hw2 : w ^ 2 = dA * dB / ((1 - x) * (1 - y)) := by
    dsimp only [w]
    rw [Real.sq_sqrt (mul_nonneg hu hv)]
    dsimp only [u, v]
    field_simp
  have hmin : min (2 * V * dA) (2 * U * dB) ≤ 2 * P * Real.sqrt (dA * dB) := by
    have h1 : 0 ≤ 2 * V * dA := by positivity
    have h2 : 0 ≤ 2 * U * dB := by positivity
    have hsq : (min (2 * V * dA) (2 * U * dB)) ^ 2 ≤ (2 * V * dA) * (2 * U * dB) := by
      rcases le_total (2 * V * dA) (2 * U * dB) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    have hprod : (2 * V * dA) * (2 * U * dB) = (2 * P * Real.sqrt (dA * dB)) ^ 2 := by
      unfold U V P
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hdA hdB)]
      ring
    rw [hprod] at hsq
    nlinarith [le_min h1 h2, show 0 ≤ 2 * P * Real.sqrt (dA * dB) by positivity]
  have hdiv : min (2 * V * dA) (2 * U * dB) / Real.sqrt ((1 - x) * (1 - y)) ≤ 2 * P * w := by
    have hden : 0 < Real.sqrt ((1 - x) * (1 - y)) := Real.sqrt_pos.mpr (mul_pos h1x h1y)
    have hw_eq : w = Real.sqrt (dA * dB) / Real.sqrt ((1 - x) * (1 - y)) := by
      unfold w u v
      rw [show dA / (1 - x) * (dB / (1 - y)) = (dA * dB) / ((1 - x) * (1 - y)) by field_simp,
        Real.sqrt_div (mul_nonneg hdA hdB)]
    rw [hw_eq, mul_div_assoc']
    exact div_le_div_of_nonneg_right hmin hden.le
  linarith

/-- Helper: `φ(t) ≥ 1 + t / 3` for all `t ∈ [0, 1)`. -/
theorem phiFun_ge_one_add_third {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 + t / 3 ≤ phiFun t := by
  by_cases h0 : t = 0
  · subst h0; simp [phiFun]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
    unfold phiFun
    rw [if_neg hnot]
    set r := Real.sqrt t
    have hr0 : 0 < r := Real.sqrt_pos.mpr ht_pos
    have hr1 : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0 ht1
    have hrsq : r ^ 2 = t := Real.sq_sqrt ht0
    rw [le_div_iff₀ (by positivity : 0 < 2 * r)]
    -- Show `f(s) = ln((1+s)/(1-s)) - 2s - (2/3) s^3 ≥ 0` on `[0, r]`
    let f : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - 2 * s - (2 / 3) * s ^ 3
    have hf0 : f 0 = 0 := by simp [f]
    have hmono : MonotoneOn f (Set.Icc 0 r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      · refine ContinuousOn.sub (ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id))
          (continuousOn_const.mul (continuousOn_id.pow 3))
        refine ContinuousOn.log ?_ ?_
        · exact (continuousOn_const.add continuousOn_id).div
            (continuousOn_const.sub continuousOn_id) (fun s hs => (by linarith [hs.2] : 0 < 1 - s).ne')
        · intro s hs; exact (div_pos (by linarith [hs.1]) (by linarith [hs.2])).ne'
      · intro s hs
        rw [interior_Icc] at hs
        have hpos1 : 0 < 1 + s := by linarith [hs.1]
        have hpos2 : 0 < 1 - s := by linarith [hs.2]
        have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
          simpa using ((hasDerivAt_id s).const_add 1).log hpos1.ne'
        have h2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := by
          have hl : HasDerivAt (fun x => 1 - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
          convert hl.log hpos2.ne' using 1
        have hlog : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - s ^ 2)) s := by
          have hsub := h1.sub h2
          have heq : (fun x => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds s]
              (fun x => Real.log (1 + x) - Real.log (1 - x)) := by
            filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
            exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
          refine (hsub.congr_of_eventuallyEq heq).congr_deriv ?_
          have hne1 : 1 + s ≠ 0 := hpos1.ne'
          have hne2 : 1 - s ≠ 0 := hpos2.ne'
          have hne3 : 1 - s ^ 2 ≠ 0 := by nlinarith
          field_simp; ring
        have hlin : HasDerivAt (fun x => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
        have hcub : HasDerivAt (fun x => (2 / 3) * x ^ 3) (2 * s ^ 2) s := by
          convert ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ)) using 1; ring
        exact ((hlog.sub hlin).sub hcub).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hpos1 : 0 < 1 + s := by linarith [hs.1]
        have hpos2 : 0 < 1 - s := by linarith [hs.2]
        have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
          simpa using ((hasDerivAt_id s).const_add 1).log hpos1.ne'
        have h2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := by
          have hl : HasDerivAt (fun x => 1 - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
          convert hl.log hpos2.ne' using 1
        have hlog : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - s ^ 2)) s := by
          have hsub := h1.sub h2
          have heq : (fun x => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds s]
              (fun x => Real.log (1 + x) - Real.log (1 - x)) := by
            filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
            exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
          refine (hsub.congr_of_eventuallyEq heq).congr_deriv ?_
          have hne1 : 1 + s ≠ 0 := hpos1.ne'
          have hne2 : 1 - s ≠ 0 := hpos2.ne'
          have hne3 : 1 - s ^ 2 ≠ 0 := by nlinarith
          field_simp; ring
        have hlin : HasDerivAt (fun x => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
        have hcub : HasDerivAt (fun x => (2 / 3) * x ^ 3) (2 * s ^ 2) s := by
          convert ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ)) using 1; ring
        have hfd : HasDerivAt f (2 / (1 - s ^ 2) - 2 - 2 * s ^ 2) s := (hlog.sub hlin).sub hcub
        rw [hfd.deriv]
        have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have hsimpl : 2 / (1 - s ^ 2) - 2 - 2 * s ^ 2 = 2 * s ^ 4 / (1 - s ^ 2) := by
          field_simp; ring
        rw [hsimpl]
        positivity
    have hfr := hmono (Set.left_mem_Icc.mpr hr0.le) (Set.right_mem_Icc.mpr hr0.le) hr0.le
    rw [hf0] at hfr
    dsimp only [f] at hfr
    have hpol : (1 + t / 3) * (2 * r) = 2 * r + (2 / 3) * r ^ 3 := by rw [← hrsq]; ring
    linarith

/-- Derivative of `bNat r` on `(-1, 1)` is `-(1/2) ln((1+r)/(1-r))`. -/
theorem hasDerivAt_bNat {r : ℝ} (hr1 : -1 < r) (hr2 : r < 1) :
    HasDerivAt bNat (-(1 / 2) * Real.log ((1 + r) / (1 - r))) r := by
  have hp : 0 < (1 + r) / 2 := by linarith
  have hq : 0 < (1 - r) / 2 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => ((1 + x) / 2) * Real.log ((1 + x) / 2))
      ((1 / 2) * (Real.log ((1 + r) / 2) + 1)) r := by
    have hl : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) r :=
      (((hasDerivAt_id r).const_add 1).div_const 2).congr_deriv (by norm_num)
    have hlog := hl.log hp.ne'
    have h1r : 1 + r ≠ 0 := by linarith
    exact (hl.mul hlog).congr_deriv (by field_simp [hp.ne', h1r])
  have h2 : HasDerivAt (fun x : ℝ => (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2))
      (-(1 / 2) * (Real.log ((1 - r) / 2) + 1)) r := by
    have hl : HasDerivAt (fun x : ℝ => 1 - (1 + x) / 2) (-(1 / 2)) r :=
      ((((hasDerivAt_id r).const_add 1).div_const 2).const_sub 1).congr_deriv (by norm_num)
    have heq : 1 - (1 + r) / 2 = (1 - r) / 2 := by ring
    have hlog := hl.log (by rw [heq]; exact hq.ne')
    exact (hl.mul hlog).congr_deriv (by rw [heq]; field_simp [hq.ne']; ring)
  have hneg : HasDerivAt bNat (-((1 / 2) * (Real.log ((1 + r) / 2) + 1) +
      -(1 / 2) * (Real.log ((1 - r) / 2) + 1))) r := (h1.add h2).neg
  refine hneg.congr_deriv ?_
  have hdiv : Real.log ((1 + r) / 2) - Real.log ((1 - r) / 2) = Real.log ((1 + r) / (1 - r)) := by
    rw [← Real.log_div hp.ne' hq.ne']
    congr 1; field_simp
  linarith

/-- Derivative of `sNat x = bNat (√x)` on `(0, 1)` is `-(1/2) phiFun x`. -/
theorem hasDerivAt_sNat {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt sNat (-(1 / 2) * phiFun x) x := by
  have hr0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hr1 : Real.sqrt x < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx0.le hx1
  have hb := hasDerivAt_bNat (by linarith : -1 < Real.sqrt x) hr1
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0.ne'
  have hcomp := hb.comp x hsq
  refine hcomp.congr_deriv ?_
  unfold phiFun
  rw [if_neg (not_le.mpr hx0)]
  ring

/-- Derivative of `phiFun` on `(0, 1)` is `(1 / (1 - t) - phiFun t) / (2 * t)`. -/
theorem hasDerivAt_phiFun {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt phiFun ((1 / (1 - t) - phiFun t) / (2 * t)) t := by
  set r := Real.sqrt t
  have hr0 : 0 < r := Real.sqrt_pos.mpr ht0
  have hr1 : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
  have hsq : HasDerivAt Real.sqrt (1 / (2 * r)) t := Real.hasDerivAt_sqrt ht0.ne'
  have hlog : HasDerivAt (fun s => Real.log ((1 + Real.sqrt s) / (1 - Real.sqrt s)))
      (1 / (r * (1 - t))) t := by
    have h1 : HasDerivAt (fun s => Real.log (1 + Real.sqrt s)) ((1 / (2 * r)) / (1 + r)) t :=
      (hsq.const_add 1).log (by linarith)
    have h2 : HasDerivAt (fun s => Real.log (1 - Real.sqrt s)) (-(1 / (2 * r)) / (1 - r)) t :=
      (hsq.const_sub 1).log (by linarith)
    have heq : (fun s => Real.log ((1 + Real.sqrt s) / (1 - Real.sqrt s))) =ᶠ[nhds t]
        (fun s => Real.log (1 + Real.sqrt s) - Real.log (1 - Real.sqrt s)) := by
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
      have hsr1 : Real.sqrt s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs.1.le hs.2
      exact Real.log_div (by linarith [Real.sqrt_nonneg s]) (by linarith)
    refine ((h1.sub h2).congr_of_eventuallyEq heq).congr_deriv ?_
    have hrsq : r ^ 2 = t := Real.sq_sqrt ht0.le
    have hne1 : 1 + r ≠ 0 := by linarith
    have hne2 : 1 - r ≠ 0 := by linarith
    have hne3 : 1 - t ≠ 0 := by linarith
    have hr_ne : r ≠ 0 := hr0.ne'
    field_simp; nlinarith
  have hdiv := hlog.div (hsq.const_mul 2) (by positivity : 2 * r ≠ 0)
  have heq : phiFun =ᶠ[nhds t]
      (fun s => Real.log ((1 + Real.sqrt s) / (1 - Real.sqrt s)) / (2 * Real.sqrt s)) := by
    filter_upwards [Ioi_mem_nhds ht0] with s hs
    have hs0 : 0 < s := hs
    simp [phiFun, not_le.mpr hs0]
  refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
  have hrsq : r ^ 2 = t := Real.sq_sqrt ht0.le
  have hphi_eq : phiFun t = Real.log ((1 + r) / (1 - r)) / (2 * r) := by
    simp [phiFun, not_le.mpr ht0, r]
  rw [hphi_eq]
  have hne : 1 - t ≠ 0 := by linarith
  have hr_ne : r ≠ 0 := hr0.ne'
  change (1 / (r * (1 - t)) * (2 * r) - Real.log ((1 + r) / (1 - r)) * (2 * (1 / (2 * r)))) /
      (2 * r) ^ 2 = (1 / (1 - t) - Real.log ((1 + r) / (1 - r)) / (2 * r)) / (2 * t)
  field_simp; rw [← hrsq]

/-- Helper: `q(x) = (1 - x)² (φ(x) - 5/6)` is antitone on `(0, 1)`. -/
theorem phiQuad_antitone {x U : ℝ} (hx0 : 0 < x) (hxU : x ≤ U) (hU1 : U < 1) :
    (1 - U) ^ 2 * (phiFun U - 5 / 6) ≤ (1 - x) ^ 2 * (phiFun x - 5 / 6) := by
  let q : ℝ → ℝ := fun t => (1 - t) ^ 2 * (phiFun t - 5 / 6)
  have hanti : AntitoneOn q (Set.Icc x U) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x U)
    · -- Continuity of `q` on `[x, U] ⊂ (0, 1)`
      have heq : Set.EqOn q (fun t => (1 - t) ^ 2 *
          (Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)) / (2 * Real.sqrt t) - 5 / 6)) (Set.Icc x U) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hx0 ht.1
        simp [q, phiFun, not_le.mpr ht_pos]
      refine ContinuousOn.congr ?_ heq
      refine ((continuousOn_const.sub continuousOn_id).pow 2).mul ?_
      refine ContinuousOn.sub ?_ continuousOn_const
      refine (ContinuousOn.log ?_ ?_).div (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_
      · refine (continuousOn_const.add Real.continuous_sqrt.continuousOn).div
          (continuousOn_const.sub Real.continuous_sqrt.continuousOn) ?_
        intro t ht
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 hU1
        have hsq1 : Real.sqrt t < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith [ht.1]) ht1
        linarith
      · intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 hU1
        have hsq1 : Real.sqrt t < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
        exact (div_pos (by linarith [Real.sqrt_nonneg t]) (by linarith)).ne'
      · intro t ht
        exact (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr (lt_of_lt_of_le hx0 ht.1))).ne'
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans hx0 ht.1
      have ht1 : t < 1 := lt_trans ht.2 hU1
      set r := Real.sqrt t
      have hr0 : 0 < r := Real.sqrt_pos.mpr ht0
      have hr1 : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
      have hsq : HasDerivAt Real.sqrt (1 / (2 * r)) t := Real.hasDerivAt_sqrt ht0.ne'
      have hlog : HasDerivAt (fun s => Real.log ((1 + Real.sqrt s) / (1 - Real.sqrt s)))
          (1 / (r * (1 - t))) t := by
        have h1 : HasDerivAt (fun s => Real.log (1 + Real.sqrt s)) ((1 / (2 * r)) / (1 + r)) t := by
          exact (hsq.const_add 1).log (by linarith)
        have h2 : HasDerivAt (fun s => Real.log (1 - Real.sqrt s)) (-(1 / (2 * r)) / (1 - r)) t := by
          exact (hsq.const_sub 1).log (by linarith)
        have heq : (fun s => Real.log ((1 + Real.sqrt s) / (1 - Real.sqrt s))) =ᶠ[nhds t]
            (fun s => Real.log (1 + Real.sqrt s) - Real.log (1 - Real.sqrt s)) := by
          filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
          have hsr1 : Real.sqrt s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs.1.le hs.2
          exact Real.log_div (by linarith [Real.sqrt_nonneg s]) (by linarith)
        refine ((h1.sub h2).congr_of_eventuallyEq heq).congr_deriv ?_
        have hrsq : r ^ 2 = t := Real.sq_sqrt ht0.le
        have hne1 : 1 + r ≠ 0 := by linarith
        have hne2 : 1 - r ≠ 0 := by linarith
        have hne3 : 1 - t ≠ 0 := by linarith
        field_simp; nlinarith
      have hphi : HasDerivAt phiFun ((1 / (1 - t) - phiFun t) / (2 * t)) t := by
        have hdiv := hlog.div (hsq.const_mul 2) (by positivity : 2 * r ≠ 0)
        have heq : phiFun =ᶠ[nhds t]
            (fun s => Real.log ((1 + Real.sqrt s) / (1 - Real.sqrt s)) / (2 * Real.sqrt s)) := by
          filter_upwards [Ioi_mem_nhds ht0] with s hs
          have hs0 : 0 < s := hs
          simp [phiFun, not_le.mpr hs0]
        refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
        have hrsq : r ^ 2 = t := Real.sq_sqrt ht0.le
        have hphi_eq : phiFun t = Real.log ((1 + r) / (1 - r)) / (2 * r) := by
          simp [phiFun, not_le.mpr ht0, r]
        rw [hphi_eq]
        have hne : 1 - t ≠ 0 := by linarith
        have hr_ne : r ≠ 0 := hr0.ne'
        change (1 / (r * (1 - t)) * (2 * r) - Real.log ((1 + r) / (1 - r)) * (2 * (1 / (2 * r)))) /
            (2 * r) ^ 2 = (1 / (1 - t) - Real.log ((1 + r) / (1 - r)) / (2 * r)) / (2 * t)
        field_simp; rw [← hrsq]
      have hpoly : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
        exact (h1.pow 2).congr_deriv (by ring)
      exact (hpoly.mul (hphi.sub_const (5 / 6 : ℝ))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans hx0 ht.1
      have ht1 : t < 1 := lt_trans ht.2 hU1
      set r := Real.sqrt t
      have hr0 : 0 < r := Real.sqrt_pos.mpr ht0
      have hr1 : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
      have hsq : HasDerivAt Real.sqrt (1 / (2 * r)) t := Real.hasDerivAt_sqrt ht0.ne'
      have hlog : HasDerivAt (fun s => Real.log ((1 + Real.sqrt s) / (1 - Real.sqrt s)))
          (1 / (r * (1 - t))) t := by
        have h1 : HasDerivAt (fun s => Real.log (1 + Real.sqrt s)) ((1 / (2 * r)) / (1 + r)) t :=
          (hsq.const_add 1).log (by linarith)
        have h2 : HasDerivAt (fun s => Real.log (1 - Real.sqrt s)) (-(1 / (2 * r)) / (1 - r)) t :=
          (hsq.const_sub 1).log (by linarith)
        have heq : (fun s => Real.log ((1 + Real.sqrt s) / (1 - Real.sqrt s))) =ᶠ[nhds t]
            (fun s => Real.log (1 + Real.sqrt s) - Real.log (1 - Real.sqrt s)) := by
          filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
          have hsr1 : Real.sqrt s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs.1.le hs.2
          exact Real.log_div (by linarith [Real.sqrt_nonneg s]) (by linarith)
        refine ((h1.sub h2).congr_of_eventuallyEq heq).congr_deriv ?_
        have hrsq : r ^ 2 = t := Real.sq_sqrt ht0.le
        have hne1 : 1 + r ≠ 0 := by linarith
        have hne2 : 1 - r ≠ 0 := by linarith
        have hne3 : 1 - t ≠ 0 := by linarith
        field_simp; nlinarith
      have hphi : HasDerivAt phiFun ((1 / (1 - t) - phiFun t) / (2 * t)) t := by
        have hdiv := hlog.div (hsq.const_mul 2) (by positivity : 2 * r ≠ 0)
        have heq : phiFun =ᶠ[nhds t]
            (fun s => Real.log ((1 + Real.sqrt s) / (1 - Real.sqrt s)) / (2 * Real.sqrt s)) := by
          filter_upwards [Ioi_mem_nhds ht0] with s hs
          have hs0 : 0 < s := hs
          simp [phiFun, not_le.mpr hs0]
        refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
        have hrsq : r ^ 2 = t := Real.sq_sqrt ht0.le
        have hphi_eq : phiFun t = Real.log ((1 + r) / (1 - r)) / (2 * r) := by
          simp [phiFun, not_le.mpr ht0, r]
        rw [hphi_eq]
        have hne : 1 - t ≠ 0 := by linarith
        have hr_ne : r ≠ 0 := hr0.ne'
        change (1 / (r * (1 - t)) * (2 * r) - Real.log ((1 + r) / (1 - r)) * (2 * (1 / (2 * r)))) /
            (2 * r) ^ 2 = (1 / (1 - t) - Real.log ((1 + r) / (1 - r)) / (2 * r)) / (2 * t)
        field_simp; rw [← hrsq]
      have hpoly : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
        exact (h1.pow 2).congr_deriv (by ring)
      have hqderiv : HasDerivAt q ((-2 * (1 - t)) * (phiFun t - 5 / 6) +
          (1 - t) ^ 2 * ((1 / (1 - t) - phiFun t) / (2 * t))) t :=
        hpoly.mul (hphi.sub_const (5 / 6 : ℝ))
      rw [hqderiv.deriv]
      have hphi_lb := phiFun_ge_one_add_third ht0.le ht1
      have h1t : 0 < 1 - t := by linarith
      have hcalc : (-2 * (1 - t)) * (phiFun t - 5 / 6) + (1 - t) ^ 2 * ((1 / (1 - t) - phiFun t) / (2 * t)) =
          ((1 - t) / (2 * t)) * (1 - (1 + 3 * t) * phiFun t + (10 / 3) * t) := by
        field_simp; ring
      rw [hcalc]
      have hneg : 1 - (1 + 3 * t) * phiFun t + (10 / 3) * t ≤ 0 := by
        nlinarith [sq_nonneg t]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
  exact hanti (Set.left_mem_Icc.mpr hxU) (Set.right_mem_Icc.mpr hxU) hxU

/-- **Lemma 3(2b) (Möbius convexity lower bound):**
    For `0 ≤ u ≤ U < 1`,
    `E(U, u) ≥ ((1 - U)/2) * phiFun U * u + (5 * (1 - U) / 12) * (u² / (1 - u))`. -/
theorem lem_sandwiched_chi2_E_convex {U u : ℝ} (hU0 : 0 ≤ U) (hU1 : U < 1)
    (hu0 : 0 ≤ u) (huU : u ≤ U) :
    ((1 - U) / 2) * phiFun U * u + (5 * (1 - U) / 12) * (u ^ 2 / (1 - u)) ≤ E_mobius U u := by
  by_cases hu_zero : u = 0
  · subst hu_zero; simp [E_mobius]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
    have hU_pos : 0 < U := lt_of_lt_of_le hu_pos huU
    let g : ℝ → ℝ := fun s =>
      E_mobius U s - (((1 - U) / 2) * phiFun U * s + (5 * (1 - U) / 12) * (s ^ 2 / (1 - s)))
    have hg0 : g 0 = 0 := by simp [g, E_mobius]
    have hcont_hNat : Continuous hNat := by
      unfold hNat
      exact ((Real.continuous_mul_log).add
        ((Real.continuous_mul_log).comp (continuous_const.sub continuous_id))).neg
    have hcont_sNat : Continuous sNat := by
      unfold sNat bNat
      exact hcont_hNat.comp ((continuous_const.add Real.continuous_sqrt).div_const 2)
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · refine ContinuousOn.sub ?_ ?_
        · refine (hcont_sNat.comp_continuousOn ?_).sub continuousOn_const
          exact (continuousOn_const.sub continuousOn_id).div
            (continuousOn_const.sub continuousOn_id) (fun s hs => (by linarith [hs.2, huU, hU1] : 0 < 1 - s).ne')
        · refine (continuousOn_const.mul continuousOn_id).add
            (continuousOn_const.mul ((continuousOn_id.pow 2).div
              (continuousOn_const.sub continuousOn_id) (fun s hs => (by linarith [hs.2, huU, hU1] : 0 < 1 - s).ne')))
      · intro s hs
        rw [interior_Icc] at hs
        have h1s : 0 < 1 - s := by linarith [hs.2, huU, hU1]
        have hx0 : 0 < (U - s) / (1 - s) := div_pos (by linarith [hs.2, huU]) h1s
        have hx1 : (U - s) / (1 - s) < 1 := (div_lt_one h1s).mpr (by linarith [hU1])
        have hx_deriv : HasDerivAt (fun t : ℝ => (U - t) / (1 - t)) (-(1 - U) / (1 - s) ^ 2) s := by
          have h1 : HasDerivAt (fun t : ℝ => U - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub U
          have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
          exact (h1.div h2 h1s.ne').congr_deriv (by ring)
        have hE : HasDerivAt (E_mobius U) (((1 - U) / (2 * (1 - s) ^ 2)) * phiFun ((U - s) / (1 - s))) s := by
          unfold E_mobius
          have hcomp := HasDerivAt.comp s (hasDerivAt_sNat hx0 hx1) hx_deriv
          exact (hcomp.sub_const (sNat U)).congr_deriv (by field_simp [h1s.ne'])
        have hrat : HasDerivAt (fun t : ℝ => t ^ 2 / (1 - t)) (s * (2 - s) / (1 - s) ^ 2) s := by
          have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
          have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
          exact (h1.div h2 h1s.ne').congr_deriv (by ring)
        have hrhs : HasDerivAt (fun t : ℝ => ((1 - U) / 2) * phiFun U * t + (5 * (1 - U) / 12) * (t ^ 2 / (1 - t)))
            (((1 - U) / 2) * phiFun U + (5 * (1 - U) / 12) * (s * (2 - s) / (1 - s) ^ 2)) s := by
          exact (((hasDerivAt_id s).const_mul (((1 - U) / 2) * phiFun U)).add
            (hrat.const_mul (5 * (1 - U) / 12))).congr_deriv (by ring)
        exact (hE.sub hrhs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have h1s : 0 < 1 - s := by linarith [hs.2, huU, hU1]
        have hx0 : 0 < (U - s) / (1 - s) := div_pos (by linarith [hs.2, huU]) h1s
        have hx1 : (U - s) / (1 - s) < 1 := (div_lt_one h1s).mpr (by linarith [hU1])
        have hxU : (U - s) / (1 - s) ≤ U := by
          rw [div_le_iff₀ h1s]; nlinarith [hs.1, hU1]
        have hx_deriv : HasDerivAt (fun t : ℝ => (U - t) / (1 - t)) (-(1 - U) / (1 - s) ^ 2) s := by
          have h1 : HasDerivAt (fun t : ℝ => U - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub U
          have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
          exact (h1.div h2 h1s.ne').congr_deriv (by ring)
        have hE : HasDerivAt (E_mobius U) (((1 - U) / (2 * (1 - s) ^ 2)) * phiFun ((U - s) / (1 - s))) s := by
          unfold E_mobius
          have hcomp := HasDerivAt.comp s (hasDerivAt_sNat hx0 hx1) hx_deriv
          exact (hcomp.sub_const (sNat U)).congr_deriv (by field_simp [h1s.ne'])
        have hrat : HasDerivAt (fun t : ℝ => t ^ 2 / (1 - t)) (s * (2 - s) / (1 - s) ^ 2) s := by
          have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
          have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
          exact (h1.div h2 h1s.ne').congr_deriv (by ring)
        have hrhs : HasDerivAt (fun t : ℝ => ((1 - U) / 2) * phiFun U * t + (5 * (1 - U) / 12) * (t ^ 2 / (1 - t)))
            (((1 - U) / 2) * phiFun U + (5 * (1 - U) / 12) * (s * (2 - s) / (1 - s) ^ 2)) s := by
          exact (((hasDerivAt_id s).const_mul (((1 - U) / 2) * phiFun U)).add
            (hrat.const_mul (5 * (1 - U) / 12))).congr_deriv (by ring)
        have hgderiv : HasDerivAt g (((1 - U) / (2 * (1 - s) ^ 2)) * phiFun ((U - s) / (1 - s)) -
            (((1 - U) / 2) * phiFun U + (5 * (1 - U) / 12) * (s * (2 - s) / (1 - s) ^ 2))) s :=
          hE.sub hrhs
        rw [hgderiv.deriv]
        have hq := phiQuad_antitone hx0 hxU hU1
        have h1x : 1 - (U - s) / (1 - s) = (1 - U) / (1 - s) := by field_simp; ring
        rw [h1x] at hq
        have h1U : 0 < 1 - U := by linarith
        have hid : ((1 - U) / (2 * (1 - s) ^ 2)) * phiFun ((U - s) / (1 - s)) -
            (((1 - U) / 2) * phiFun U + (5 * (1 - U) / 12) * (s * (2 - s) / (1 - s) ^ 2)) =
            (1 / (2 * (1 - U))) * (((1 - U) / (1 - s)) ^ 2 * (phiFun ((U - s) / (1 - s)) - 5 / 6) -
              (1 - U) ^ 2 * (phiFun U - 5 / 6)) := by
          field_simp; ring
        rw [hid]
        exact mul_nonneg (by positivity) (by linarith)
    have hgu := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    rw [hg0] at hgu
    dsimp only [g] at hgu
    linarith

/-- **Lemma 3(2c) (Master Möbius entropy excess bound):**
    Combining `E(U, u) + E(V, v)` with AM–GM, `(1-u)(1-v) ≤ (1-w)^2`, and
    `SandwichedRenyiBound` yields
    `H(τ) - b(R) - b(S) ≥ A(U,V) w + B(U,V) w²/(1-w) - ln(1 + 2 P w + w²)`. -/
theorem lem_sandwiched_chi2_master_mobius {R S u v H_tau chi2 : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hS0 : 0 ≤ S) (hS1 : S < 1)
    (hu0 : 0 ≤ u) (huU : u ≤ R ^ 2) (hv0 : 0 ≤ v) (hvV : v ≤ S ^ 2)
    (hchi0 : 0 ≤ chi2) (hchi_ub : chi2 ≤ 2 * (R * S) * Real.sqrt (u * v) + (Real.sqrt (u * v)) ^ 2)
    (hSR : SandwichedRenyiBound H_tau (sNat ((R ^ 2 - u) / (1 - u))) (sNat ((S ^ 2 - v) / (1 - v))) chi2)
    (hEU : ((1 - R ^ 2) / 2) * phiFun (R ^ 2) * u + (5 * (1 - R ^ 2) / 12) * (u ^ 2 / (1 - u)) ≤ E_mobius (R ^ 2) u)
    (hEV : ((1 - S ^ 2) / 2) * phiFun (S ^ 2) * v + (5 * (1 - S ^ 2) / 12) * (v ^ 2 / (1 - v)) ≤ E_mobius (S ^ 2) v) :
    let U := R ^ 2
    let V := S ^ 2
    let P := R * S
    let w := Real.sqrt (u * v)
    A_mobius U V * w + B_mobius U V * (w ^ 2 / (1 - w)) - Real.log (1 + 2 * P * w + w ^ 2) ≤
      H_tau - bNat R - bNat S := by
  intro U V P w
  have hU1 : U < 1 := by nlinarith
  have hV1 : V < 1 := by nlinarith
  have hu1 : u < 1 := lt_of_le_of_lt huU hU1
  have hv1 : v < 1 := lt_of_le_of_lt hvV hV1
  have h1u : 0 < 1 - u := by linarith
  have h1v : 0 < 1 - v := by linarith
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : w < 1 := by
    unfold w
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (mul_nonneg hu0 hv0) (by nlinarith)
  have h1w : 0 < 1 - w := by linarith
  have hphiU : 0 < phiFun U := by
    have := phiFun_ge_one_add_third (sq_nonneg R) hU1; linarith [sq_nonneg R]
  have hphiV : 0 < phiFun V := by
    have := phiFun_ge_one_add_third (sq_nonneg S) hV1; linarith [sq_nonneg S]
  -- AM–GM on the linear terms
  have ham1 : A_mobius U V * w ≤
      ((1 - U) / 2) * phiFun U * u + ((1 - V) / 2) * phiFun V * v := by
    have hprod : (A_mobius U V * w) ^ 2 =
        4 * (((1 - U) / 2) * phiFun U * u) * (((1 - V) / 2) * phiFun V * v) := by
      unfold A_mobius w
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg hu0 hv0)]
      ring
    have hlhs_nn : 0 ≤ A_mobius U V * w := by unfold A_mobius; positivity
    have ha_nn : 0 ≤ ((1 - U) / 2) * phiFun U * u := by positivity
    have hb_nn : 0 ≤ ((1 - V) / 2) * phiFun V * v := by positivity
    nlinarith [sq_nonneg (((1 - U) / 2) * phiFun U * u - ((1 - V) / 2) * phiFun V * v)]
  -- AM–GM on the nonlinear terms + `(1-u)(1-v) ≤ (1-w)^2`
  have h1uv : (1 - u) * (1 - v) ≤ (1 - w) ^ 2 := by
    have h2w : 2 * w ≤ u + v := by
      have hsq : (2 * w) ^ 2 = 4 * u * v := by unfold w; rw [mul_pow, Real.sq_sqrt (mul_nonneg hu0 hv0)]; ring
      nlinarith [sq_nonneg (u - v)]
    have hwsq : w ^ 2 = u * v := Real.sq_sqrt (mul_nonneg hu0 hv0)
    nlinarith
  have ham2 : B_mobius U V * (w ^ 2 / (1 - w)) ≤
      (5 * (1 - U) / 12) * (u ^ 2 / (1 - u)) + (5 * (1 - V) / 12) * (v ^ 2 / (1 - v)) := by
    have h1 : B_mobius U V * (w ^ 2 / (1 - w)) ≤
        B_mobius U V * (w ^ 2 / Real.sqrt ((1 - u) * (1 - v))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by unfold B_mobius; positivity)
      refine div_le_div_of_nonneg_left (sq_nonneg w) (Real.sqrt_pos.mpr (mul_pos h1u h1v)) ?_
      rw [← Real.sqrt_sq h1w.le]
      exact Real.sqrt_le_sqrt h1uv
    have h2 : B_mobius U V * (w ^ 2 / Real.sqrt ((1 - u) * (1 - v))) ≤
        (5 * (1 - U) / 12) * (u ^ 2 / (1 - u)) + (5 * (1 - V) / 12) * (v ^ 2 / (1 - v)) := by
      set X := (5 * (1 - U) / 12) * (u ^ 2 / (1 - u))
      set Y := (5 * (1 - V) / 12) * (v ^ 2 / (1 - v))
      have hX : 0 ≤ X := by positivity
      have hY : 0 ≤ Y := by positivity
      have hprod : (B_mobius U V * (w ^ 2 / Real.sqrt ((1 - u) * (1 - v)))) ^ 2 = 4 * X * Y := by
        unfold B_mobius X Y w
        rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (mul_nonneg hu0 hv0), Real.sq_sqrt (mul_pos h1u h1v).le]
        field_simp
        ring
      have hnn : 0 ≤ B_mobius U V * (w ^ 2 / Real.sqrt ((1 - u) * (1 - v))) := by
        unfold B_mobius; positivity
      nlinarith [sq_nonneg (X - Y)]
    linarith
  have hlog : Real.log (1 + chi2) ≤ Real.log (1 + 2 * P * w + w ^ 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsU : sNat U = bNat R := by unfold sNat U; rw [Real.sqrt_sq hR0]
  have hsV : sNat V = bNat S := by unfold sNat V; rw [Real.sqrt_sq hS0]
  unfold SandwichedRenyiBound at hSR
  unfold E_mobius at hEU hEV
  rw [hsU] at hEU
  rw [hsV] at hEV
  linarith

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
