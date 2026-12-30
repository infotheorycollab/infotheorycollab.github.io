import Mathlib.Analysis.Calculus.MeanValue
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ParallelBinning
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConverseTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ThreeSourceAndStructural

/-!
# Theorem 3 (`thm:hierarchy`), Parts (a) & (b)(i)

This file proves:
1. **Elementary `Real.log` rational boundsStarStar (`log_ratio_lower`, `log_ratio_upper`,
   `log_two_bounds`, `log2_five_bounds`, `binaryEntropy_one_fifth_ge`, `binaryEntropy_eight_25_ge`).
2. **Theorem 3(a) (`thm:hierarchy` Part (a))**: `S₁(P) ⊊ conv R₁(P)` even for 2-sources!
   On `X ~ Bern(1/2)`, `Y₁ = BSC(1/5)(X)`, `w = ![-1, 10]`:
   - `∀ v ∈ S1 P, dot w v ≤ 9` (and equality at `F = const`),
   - 2-letter parity encoder `f(x₁, x₂) = xor x₁ x₂` achieves
     `dot w (kSourceTuple P 2 2 f) = -1/2 + 5 * (1 + binaryEntropy (8/25)) ≥ 9.021907`,
   - `kSourceSupport P w = 9 + binaryEntropy (1/5) ≥ 9.721928`, attained in `Rm P 1`.
3. **Theorem 3(b)(i) (`thm:hierarchy` Part (b)(i))**: `conv R₁(P) ⊊ conv R₂(P)` on `w₀ = 0`
   for binary input `X ~ Bern(1/2)`, `Y₁ = E_{1/2}(X)`, `Y₂ = B_{4/5}(X)`, `Y₃ = B_{3/4}(X)`,
   `w = ![0, 2, -1, -1]`:
   - Unique interior maximizer `zStar(r) ∈ (0, 1)` of `J(r z) - q J(z)` strictly increasing in `r`,
   - `s_P(w)` attained in `Rm P 2`,
   - Strict gap `sup_{v ∈ convexHull ℝ (Rm P 1)} dot w v < kSourceSupport P w`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 1. Fast Exact Rational Bounds for `Real.log` and `binaryEntropy` -/

/-- Lower bound `2 * (t + t^3/3 + t^5/5 + t^7/7) ≤ log ((1 + t) / (1 - t))` for `t ∈ [0, 1)`. -/
lemma log_ratio_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)
  have hg0 : g 0 = 0 := by simp [g]
  suffices h : g 0 ≤ g t by rw [hg0] at h; dsimp only [g] at h; linarith
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    have h1 : ContinuousOn (fun u : ℝ => (1 + u) / (1 - u)) (Set.Icc 0 t) :=
      (continuous_const.add continuous_id).continuousOn.div
        (continuous_const.sub continuous_id).continuousOn
        (fun u hu => ne_of_gt (show 0 < 1 - u by linarith [hu.2, ht1]))
    have hpos : ∀ u ∈ Set.Icc 0 t, (1 + u) / (1 - u) ≠ 0 :=
      fun u hu => ne_of_gt (div_pos (by linarith [hu.1]) (by linarith [hu.2, ht1]))
    exact (h1.log hpos).sub (by fun_prop)
  have hderiv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt g (2 * u ^ 8 / (1 - u ^ 2)) u := by
    intro u ⟨hu0, hut⟩
    have hu1 : u < 1 := lt_trans hut ht1
    have h1p : 0 < 1 + u := by linarith
    have h1m : 0 < 1 - u := by linarith
    have hd_log : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
      have heq : (fun x => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds u] fun x => Real.log (1 + x) - Real.log (1 - x) := by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with x ⟨hx0, hx1⟩
        exact Real.log_div (by linarith) (by linarith)
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have d1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + u)⁻¹) u := by
        have h := (Real.hasDerivAt_log h1p.ne').comp u ((hasDerivAt_id u).const_add 1)
        simpa [Function.comp_def, mul_one] using h
      have d2 : HasDerivAt (fun x => Real.log (1 - x)) (-(1 - u)⁻¹) u := by
        have h := (Real.hasDerivAt_log h1m.ne').comp u ((hasDerivAt_id u).const_sub 1)
        simpa [Function.comp_def] using h
      convert d1.sub d2 using 1
      have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [h1p.ne', h1m.ne', hne]; ring
    have hd_poly : HasDerivAt (fun x => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7)) (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6)) u := by
      have d1 := hasDerivAt_id u
      have d3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
        convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
      have d5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (u ^ 4) u := by
        convert (hasDerivAt_pow 5 u).div_const 5 using 1; ring
      have d7 : HasDerivAt (fun x : ℝ => x ^ 7 / 7) (u ^ 6) u := by
        convert (hasDerivAt_pow 7 u).div_const 7 using 1; ring
      exact (((d1.add d3).add d5).add d7).const_mul 2
    convert hd_log.sub hd_poly using 1
    have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
    field_simp [hne]; ring
  exact monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
    (fun u hu => (hderiv u (by simpa [interior_Icc] using hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hu' : u ∈ Set.Ioo 0 t := by simpa [interior_Icc] using hu
      rw [(hderiv u hu').deriv]
      exact div_nonneg (by positivity) (by nlinarith [hu'.1, hu'.2, ht1]))
    (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0

/-- Upper bound `log ((1 + t) / (1 - t)) ≤ 2 * (t + t^3/3 + t^5/5 + t^7 / (7 * (1 - t^2)))` for `t ∈ [0, 1)`. -/
lemma log_ratio_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  let g : ℝ → ℝ := fun u =>
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) - Real.log ((1 + u) / (1 - u))
  have hg0 : g 0 = 0 := by simp [g]
  suffices h : g 0 ≤ g t by rw [hg0] at h; dsimp only [g] at h; linarith
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    have h1 : ContinuousOn (fun u : ℝ => (1 + u) / (1 - u)) (Set.Icc 0 t) :=
      (continuous_const.add continuous_id).continuousOn.div
        (continuous_const.sub continuous_id).continuousOn
        (fun u hu => ne_of_gt (show 0 < 1 - u by linarith [hu.2, ht1]))
    have hpos : ∀ u ∈ Set.Icc 0 t, (1 + u) / (1 - u) ≠ 0 :=
      fun u hu => ne_of_gt (div_pos (by linarith [hu.1]) (by linarith [hu.2, ht1]))
    have hrem : ContinuousOn (fun u : ℝ => u ^ 7 / (7 * (1 - u ^ 2))) (Set.Icc 0 t) :=
      (continuous_pow 7).continuousOn.div
        (continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn
        (fun u hu => ne_of_gt (show 0 < 7 * (1 - u ^ 2) by nlinarith [hu.1, hu.2, ht1]))
    exact (((by fun_prop : ContinuousOn (fun u : ℝ => u + u ^ 3 / 3 + u ^ 5 / 5) _).add hrem).const_mul 2).sub
      (h1.log hpos)
  have hderiv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt g (4 * u ^ 8 / (7 * (1 - u ^ 2) ^ 2)) u := by
    intro u ⟨hu0, hut⟩
    have hu1 : u < 1 := lt_trans hut ht1
    have h1p : 0 < 1 + u := by linarith
    have h1m : 0 < 1 - u := by linarith
    have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
    have hd_log : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
      have heq : (fun x => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds u] fun x => Real.log (1 + x) - Real.log (1 - x) := by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with x ⟨hx0, hx1⟩
        exact Real.log_div (by linarith) (by linarith)
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have d1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + u)⁻¹) u := by
        have h := (Real.hasDerivAt_log h1p.ne').comp u ((hasDerivAt_id u).const_add 1)
        simpa [Function.comp_def, mul_one] using h
      have d2 : HasDerivAt (fun x => Real.log (1 - x)) (-(1 - u)⁻¹) u := by
        have h := (Real.hasDerivAt_log h1m.ne').comp u ((hasDerivAt_id u).const_sub 1)
        simpa [Function.comp_def] using h
      convert d1.sub d2 using 1; field_simp [h1p.ne', h1m.ne', hne]; ring
    have hd_rem : HasDerivAt (fun x : ℝ => x ^ 7 / (7 * (1 - x ^ 2)))
        ((7 * u ^ 6 * (1 - u ^ 2) + 2 * u ^ 8) / (7 * (1 - u ^ 2) ^ 2)) u := by
      have dnum : HasDerivAt (fun x : ℝ => x ^ 7) (7 * u ^ 6) u := by simpa using hasDerivAt_pow 7 u
      have dden : HasDerivAt (fun x : ℝ => 7 * (1 - x ^ 2)) (-14 * u) u := by
        have h := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)).const_mul 7
        convert h using 1; ring
      convert dnum.div dden (by positivity) using 1
      field_simp [hne]; ring
    have hd_poly : HasDerivAt (fun x => x + x ^ 3 / 3 + x ^ 5 / 5) (1 + u ^ 2 + u ^ 4) u := by
      have d1 := hasDerivAt_id u
      have d3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
        convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
      have d5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (u ^ 4) u := by
        convert (hasDerivAt_pow 5 u).div_const 5 using 1; ring
      exact (d1.add d3).add d5
    convert ((hd_poly.add hd_rem).const_mul 2).sub hd_log using 1
    field_simp [hne]; ring
  exact monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
    (fun u hu => (hderiv u (by simpa [interior_Icc] using hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hu' : u ∈ Set.Ioo 0 t := by simpa [interior_Icc] using hu
      rw [(hderiv u hu').deriv]
      exact div_nonneg (by positivity) (by positivity))
    (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0

/-- Certified rational bounds `0.6931471 ≤ Real.log 2 ≤ 0.6931472`. -/
lemma log_two_bounds : (6931471 / 10000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (6931472 / 10000000 : ℝ) := by
  -- 2 = (5/4)^3 * (128/125), where 5/4 = (1+1/9)/(1-1/9) and 128/125 = (1+3/253)/(1-3/253)!
  have h2_eq : Real.log 2 = 3 * Real.log (5 / 4) + Real.log (128 / 125) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
      ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hl1 := log_ratio_lower (t := 1 / 9) (by norm_num) (by norm_num)
  have hu1 := log_ratio_upper (t := 1 / 9) (by norm_num) (by norm_num)
  have hl2 := log_ratio_lower (t := 3 / 253) (by norm_num) (by norm_num)
  have hu2 := log_ratio_upper (t := 3 / 253) (by norm_num) (by norm_num)
  norm_num at hl1 hu1 hl2 hu2
  rw [h2_eq]; constructor <;> linarith

/-- Certified rational lower bound `binaryEntropy (1 / 5) ≥ 721928 / 1000000`. -/
lemma binaryEntropy_one_fifth_ge : (721928 / 1000000 : ℝ) ≤ binaryEntropy (1 / 5) := by
  have hbe : binaryEntropy (1 / 5) = Real.log (5 / 4) / Real.log 2 + 2 / 5 := by
    unfold binaryEntropy negPLogP log2
    rw [if_neg (by norm_num), if_neg (by norm_num)]
    have h1 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [h4]; field_simp [hlog2_ne]; ring
  rw [hbe]
  have hl := log_ratio_lower (t := 1 / 9) (by norm_num) (by norm_num)
  norm_num at hl
  have hlog2 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show (721928 / 1000000 : ℝ) = 321928 / 1000000 + 2 / 5 by norm_num]
  have hdiv : (321928 / 1000000 : ℝ) ≤ Real.log (5 / 4) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]; linarith [hlog2.2]
  linarith

/-- Certified rational lower bound `binaryEntropy (8 / 25) ≥ 9043814 / 10000000`. -/
lemma binaryEntropy_eight_25_ge : (9043814 / 10000000 : ℝ) ≤ binaryEntropy (8 / 25) := by
  -- binaryEntropy (8/25) = (2 * log(5/4) - (17/25) * log(17/16)) / log 2 + 8/25!
  have hbe : binaryEntropy (8 / 25) =
      (2 * Real.log (5 / 4) - (17 / 25) * Real.log (17 / 16)) / Real.log 2 + 8 / 25 := by
    unfold binaryEntropy negPLogP log2
    rw [if_neg (by norm_num), if_neg (by norm_num)]
    have h1 : (1 : ℝ) - 8 / 25 = 17 / 25 := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    have h8 : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h25 : Real.log 25 = 2 * Real.log 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [h8, h16, h4, h25]; field_simp [hlog2_ne]; ring
  rw [hbe]
  have hl54 := log_ratio_lower (t := 1 / 9) (by norm_num) (by norm_num)
  have hu17 := log_ratio_upper (t := 1 / 33) (by norm_num) (by norm_num)
  norm_num at hl54 hu17
  have hlog2 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show (9043814 / 10000000 : ℝ) = 5843814 / 10000000 + 8 / 25 by norm_num]
  have hdiv : (5843814 / 10000000 : ℝ) ≤ (2 * Real.log (5 / 4) - (17 / 25) * Real.log (17 / 16)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]; linarith [hlog2.2]
  linarith

/-! ### 2. Theorem 3(a): `S₁(P) ⊊ conv R₁(P)` on Binary 2-Source `BSC(1/5)` -/

private noncomputable def phiA (x : ℝ) : ℝ := -binaryEntropy x + 10 * binaryEntropy (1 / 5 + 3 / 5 * x)

set_option maxHeartbeats 800000 in
/-- Analytic inequality driving Theorem 3(a):
    `φ(p) := -binaryEntropy p + 10 * binaryEntropy (1/5 + 3/5 * p) ≤ 9` for all `p ∈ [0, 1]`. -/
lemma hierarchy_part_a_phi_le_nine {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -binaryEntropy p + 10 * binaryEntropy (1 / 5 + 3 / 5 * p) ≤ 9 := by
  -- Symmetry φ(1 - p) = φ(p) reduces to p ∈ [0, 1/2]!
  let φ := phiA
  have hsym : ∀ x : ℝ, φ (1 - x) = φ x := by
    intro x; dsimp only [φ, phiA]
    have h1 : binaryEntropy (1 - x) = binaryEntropy x := by unfold binaryEntropy; ring_nf
    have h2 : (1 / 5 : ℝ) + 3 / 5 * (1 - x) = 1 - (1 / 5 + 3 / 5 * x) := by ring
    have h3 : binaryEntropy (1 - (1 / 5 + 3 / 5 * x)) = binaryEntropy (1 / 5 + 3 / 5 * x) := by
      unfold binaryEntropy; ring_nf
    rw [h1, h2, h3]
  suffices hhalf : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), φ x ≤ 9 by
    change φ p ≤ 9
    rcases le_total p (1 / 2) with h | h
    · exact hhalf p ⟨hp0, h⟩
    · rw [← hsym p]; exact hhalf (1 - p) ⟨by linarith, by linarith⟩
  -- On [0, 1/2], φ(1/2) = 9, φ(0) = 10 h₂(1/5) < 9, and φ''(x) changes sign once from + to - at p₀!
  have hφ_half : φ (1 / 2) = 9 := by
    dsimp only [φ, phiA]
    have hbe_half : binaryEntropy (1 / 2) = 1 := by
      unfold binaryEntropy negPLogP log2
      rw [if_neg (by norm_num), if_neg (by norm_num)]
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_one]
      field_simp [hlog2_ne]; ring
    have h1 : (1 / 5 : ℝ) + 3 / 5 * (1 / 2) = 1 / 2 := by norm_num
    rw [h1, hbe_half]; ring
  have hφ_zero : φ 0 ≤ 9 := by
    dsimp only [φ, phiA]
    have h0 : binaryEntropy 0 = 0 := by unfold binaryEntropy negPLogP log2; simp
    rw [h0, mul_zero, add_zero, neg_zero, zero_add]
    -- 10 * binaryEntropy (1/5) = 10 * log2 5 - 16 < 9 ↔ 2 * log2 5 < 5 ↔ 5^2 < 2^5 (25 < 32)!
    have hbe : binaryEntropy (1 / 5) = Real.log 5 / Real.log 2 - 8 / 5 := by
      unfold binaryEntropy negPLogP log2
      rw [if_neg (by norm_num), if_neg (by norm_num)]
      have h1 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
      rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_one]
      have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [h4]; field_simp [hlog2_ne]; ring
    rw [hbe]
    have hlog5 : 2 * Real.log 5 < 5 * Real.log 2 := by
      have : (5 : ℝ) ^ 2 < (2 : ℝ) ^ 5 := by norm_num
      have hlt := Real.log_lt_log (by norm_num) this
      rw [Real.log_pow, Real.log_pow] at hlt; norm_num at hlt; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : Real.log 5 / Real.log 2 < 5 / 2 := by rw [div_lt_iff₀ hlog2_pos]; linarith
    linarith
  -- Compute φ' and φ'' on (0, 1/2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let φ' : ℝ → ℝ := fun x =>
    (Real.log (x / (1 - x)) + 6 * Real.log ((4 / 5 - 3 / 5 * x) / (1 / 5 + 3 / 5 * x))) / Real.log 2
  have hderiv1 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2 + 1 / 10), HasDerivAt φ (φ' x) x := by
    intro x ⟨hx0, hx1⟩
    have hx_lt1 : x < 1 := by linarith
    have hq0 : 0 < 1 / 5 + 3 / 5 * x := by linarith
    have hq1 : 1 / 5 + 3 / 5 * x < 1 := by linarith
    have hd_be : ∀ y : ℝ, 0 < y → y < 1 →
        HasDerivAt binaryEntropy (Real.log ((1 - y) / y) / Real.log 2) y := by
      intro y hy0 hy1
      have heq : binaryEntropy =ᶠ[nhds y] fun t => (-(t * Real.log t) - (1 - t) * Real.log (1 - t)) / Real.log 2 := by
        filter_upwards [Ioo_mem_nhds hy0 hy1] with t ⟨ht0, ht1⟩
        unfold binaryEntropy negPLogP log2
        rw [if_neg (not_le.mpr ht0), if_neg (not_le.mpr (sub_pos.mpr ht1))]; ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have d1 : HasDerivAt (fun t => t * Real.log t) (Real.log y + 1) y := by
        have h := (hasDerivAt_id y).mul (Real.hasDerivAt_log hy0.ne')
        change HasDerivAt (fun t => t * Real.log t) (1 * Real.log y + y * y⁻¹) y at h
        convert h using 1; field_simp [hy0.ne']
      have d2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - y) + 1)) y := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
          simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
        have hlog : HasDerivAt (fun t => Real.log (1 - t)) (-(1 - y)⁻¹) y := by
          simpa [Function.comp_def] using (Real.hasDerivAt_log (sub_pos.mpr hy1).ne').comp y hsub
        convert hsub.mul hlog using 1; field_simp [(sub_pos.mpr hy1).ne']; ring
      convert (d1.neg.sub d2).div_const (Real.log 2) using 1
      rw [Real.log_div (sub_pos.mpr hy1).ne' hy0.ne']; ring
    have d1 := (hd_be x hx0 hx_lt1).neg
    have haff : HasDerivAt (fun t : ℝ => 1 / 5 + 3 / 5 * t) (3 / 5) x := by
      simpa using ((hasDerivAt_id x).const_mul (3 / 5 : ℝ)).const_add (1 / 5 : ℝ)
    have d2 := ((hd_be (1 / 5 + 3 / 5 * x) hq0 hq1).comp x haff).const_mul 10
    have h1m : 1 - (1 / 5 + 3 / 5 * x) = 4 / 5 - 3 / 5 * x := by ring
    have hlog_neg : Real.log ((1 - x) / x) = -Real.log (x / (1 - x)) := by
      rw [Real.log_div (sub_pos.mpr hx_lt1).ne' hx0.ne', Real.log_div hx0.ne' (sub_pos.mpr hx_lt1).ne']; ring
    have hd_add : HasDerivAt (fun t => -binaryEntropy t + 10 * binaryEntropy (1 / 5 + 3 / 5 * t)) (φ' x) x := by
      convert d1.add d2 using 1
      · funext t; rfl
      · dsimp only [φ']; rw [h1m, hlog_neg]; ring
    exact hd_add
  have hderiv2 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt φ' ((1 / (x * (1 - x)) - (18 / 5) / ((1 / 5 + 3 / 5 * x) * (4 / 5 - 3 / 5 * x))) / Real.log 2) x := by
    intro x ⟨hx0, hx1⟩
    have h1m : 0 < 1 - x := by linarith
    have ha : 0 < 1 / 5 + 3 / 5 * x := by linarith
    have hb : 0 < 4 / 5 - 3 / 5 * x := by linarith
    have heq : φ' =ᶠ[nhds x] fun t =>
        (Real.log t - Real.log (1 - t) + 6 * (Real.log (4 / 5 - 3 / 5 * t) - Real.log (1 / 5 + 3 / 5 * t))) / Real.log 2 := by
      filter_upwards [Ioo_mem_nhds hx0 (by linarith : x < 1 / 2)] with t ⟨ht0, ht1⟩
      dsimp only [φ']
      rw [Real.log_div ht0.ne' (by linarith), Real.log_div (by linarith) (by linarith)]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have d1 : HasDerivAt (fun t => Real.log t - Real.log (1 - t)) (1 / (x * (1 - x))) x := by
      have da := Real.hasDerivAt_log hx0.ne'
      have db : HasDerivAt (fun t => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log h1m.ne').comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
      convert da.sub db using 1; field_simp [hx0.ne', h1m.ne']; ring
    have d2 : HasDerivAt (fun t => Real.log (4 / 5 - 3 / 5 * t) - Real.log (1 / 5 + 3 / 5 * t))
        (-(3 / 5) / ((1 / 5 + 3 / 5 * x) * (4 / 5 - 3 / 5 * x))) x := by
      have da : HasDerivAt (fun t => Real.log (4 / 5 - 3 / 5 * t)) (-(3 / 5) * (4 / 5 - 3 / 5 * x)⁻¹) x := by
        have hs : HasDerivAt (fun t : ℝ => 4 / 5 - 3 / 5 * t) (-(3 / 5)) x := by
          simpa using ((hasDerivAt_id x).const_mul (3 / 5 : ℝ)).const_sub (4 / 5 : ℝ)
        simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_log hb.ne').comp x hs
      have db : HasDerivAt (fun t => Real.log (1 / 5 + 3 / 5 * t)) ((3 / 5) * (1 / 5 + 3 / 5 * x)⁻¹) x := by
        have hs : HasDerivAt (fun t : ℝ => 1 / 5 + 3 / 5 * t) (3 / 5) x := by
          simpa using ((hasDerivAt_id x).const_mul (3 / 5 : ℝ)).const_add (1 / 5 : ℝ)
        simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_log ha.ne').comp x hs
      convert da.sub db using 1
      have h43 : 4 - 3 * x ≠ 0 := by linarith
      have h13 : 1 + 3 * x ≠ 0 := by linarith
      rw [show (4 / 5 : ℝ) - 3 / 5 * x = (4 - 3 * x) / 5 by ring,
        show (1 / 5 : ℝ) + 3 / 5 * x = (1 + 3 * x) / 5 by ring]
      field_simp [h43, h13]; ring
    convert (d1.add (d2.const_mul 6)).div_const (Real.log 2) using 1; ring
  -- Sign change point p₀ ∈ (0, 1/2) where p₀(1 - p₀) = 4 / 81 = 0.16 / 3.24!
  -- Specifically, p₀ = (1 - √(65 / 81)) / 2 = (9 - √65) / 18 ∈ (0, 1/2)!
  let p₀ : ℝ := (9 - Real.sqrt 65) / 18
  have hsq65 : 8 < Real.sqrt 65 ∧ Real.sqrt 65 < 9 := by
    constructor
    · have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (64 : ℝ) < 65)
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h; exact h
    · have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (65 : ℝ) < 81)
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h; exact h
  have hp₀_range : 0 < p₀ ∧ p₀ < 1 / 2 := ⟨by dsimp only [p₀]; linarith, by dsimp only [p₀]; linarith⟩
  have hp₀_prod : p₀ * (1 - p₀) = 4 / 81 := by
    dsimp only [p₀]
    have hsq : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
    nlinarith
  -- Key algebraic identity: for x ∈ (0, 1/2), sign of φ''(x) = sign of (4 / 81 - x * (1 - x))!
  have hsign : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      1 / (x * (1 - x)) - (18 / 5) / ((1 / 5 + 3 / 5 * x) * (4 / 5 - 3 / 5 * x)) =
      (81 / 25 * (4 / 81 - x * (1 - x))) / (x * (1 - x) * (1 / 5 + 3 / 5 * x) * (4 / 5 - 3 / 5 * x)) := by
    intro x ⟨hx0, hx1⟩
    have hA : x * (1 - x) ≠ 0 := mul_ne_zero hx0.ne' (by linarith)
    have hB : (1 / 5 + 3 / 5 * x) * (4 / 5 - 3 / 5 * x) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    have hAB : x * (1 - x) * (1 / 5 + 3 / 5 * x) * (4 / 5 - 3 / 5 * x) =
        (x * (1 - x)) * ((1 / 5 + 3 / 5 * x) * (4 / 5 - 3 / 5 * x)) := by ring
    rw [hAB, div_sub_div _ _ hA hB]
    congr 1; ring
  -- Continuity of φ on [0, 1/2] and φ' on [p₀, 1/2]
  have hbe_cont : Continuous binaryEntropy := by
    have hneg : Continuous negPLogP := by
      have heq : negPLogP = fun t => -(max t 0 * Real.log (max t 0)) / Real.log 2 := by
        funext t; unfold negPLogP log2
        by_cases h : t ≤ 0
        · rw [if_pos h, max_eq_right h]; simp
        · rw [if_neg h, max_eq_left (le_of_not_ge h)]; ring
      rw [heq]; exact ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const _
    exact hneg.add (hneg.comp (continuous_const.sub continuous_id))
  have hφ_cont : Continuous φ := hbe_cont.neg.add ((hbe_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).const_mul 10)
  -- Step A: On [p₀, 1/2], φ'' ≤ 0 so φ' is antitone; since φ'(1/2) = 0, φ' ≥ 0 on [p₀, 1/2], so φ(x) ≤ φ(1/2) = 9!
  have hφ'_half : φ' (1 / 2) = 0 := by dsimp only [φ']; norm_num
  have hφ'_cont : ContinuousOn φ' (Set.Icc p₀ (1 / 2)) := by
    dsimp only [φ']
    have h1 : ContinuousOn (fun t : ℝ => t / (1 - t)) (Set.Icc p₀ (1 / 2)) :=
      continuous_id.continuousOn.div (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ne_of_gt (show 0 < 1 - t by linarith [ht.2]))
    have h2 : ContinuousOn (fun t : ℝ => (4 / 5 - 3 / 5 * t) / (1 / 5 + 3 / 5 * t)) (Set.Icc p₀ (1 / 2)) :=
      (by fun_prop : ContinuousOn (fun t : ℝ => 4 / 5 - 3 / 5 * t) _).div
        (by fun_prop : ContinuousOn (fun t : ℝ => 1 / 5 + 3 / 5 * t) _)
        (fun t ht => ne_of_gt (show 0 < 1 / 5 + 3 / 5 * t by linarith [ht.1, hp₀_range.1]))
    exact ((h1.log (fun t ht => ne_of_gt (div_pos (by linarith [ht.1, hp₀_range.1]) (by linarith [ht.2])))).add
      ((h2.log (fun t ht => ne_of_gt (div_pos (by linarith [ht.2]) (by linarith [ht.1, hp₀_range.1])))).const_mul 6)).div_const _
  have hφ'_nn : ∀ x ∈ Set.Icc p₀ (1 / 2), 0 ≤ φ' x := by
    intro x hx
    rw [← hφ'_half]
    exact antitoneOn_of_deriv_nonpos (convex_Icc p₀ (1 / 2)) hφ'_cont
      (fun u hu => by
        have hu' : u ∈ Set.Ioo p₀ (1 / 2) := by simpa [interior_Icc] using hu
        exact (hderiv2 u ⟨lt_trans hp₀_range.1 hu'.1, hu'.2⟩).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' : u ∈ Set.Ioo p₀ (1 / 2) := by simpa [interior_Icc] using hu
        rw [(hderiv2 u ⟨lt_trans hp₀_range.1 hu'.1, hu'.2⟩).deriv, hsign u ⟨lt_trans hp₀_range.1 hu'.1, hu'.2⟩]
        refine div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ?_ ?_) hlog2_pos.le
        · have : p₀ * (1 - p₀) < u * (1 - u) := by nlinarith [hu'.1, hu'.2]
          linarith
        · have : 0 < u := lt_trans hp₀_range.1 hu'.1
          nlinarith [hu'.2, mul_pos this (show 0 < 1 - u by linarith [hu'.2]),
            mul_pos (show 0 < 1 / 5 + 3 / 5 * u by linarith) (show 0 < 4 / 5 - 3 / 5 * u by linarith [hu'.2])])
      hx (Set.right_mem_Icc.mpr hp₀_range.2.le) hx.2
  have hright : ∀ x ∈ Set.Icc p₀ (1 / 2), φ x ≤ 9 := by
    intro x hx
    rw [← hφ_half]
    exact monotoneOn_of_deriv_nonneg (convex_Icc p₀ (1 / 2)) hφ_cont.continuousOn
      (fun u hu => by
        have hu' : u ∈ Set.Ioo p₀ (1 / 2) := by simpa [interior_Icc] using hu
        exact (hderiv1 u ⟨lt_trans hp₀_range.1 hu'.1, by linarith [hu'.2]⟩).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' : u ∈ Set.Ioo p₀ (1 / 2) := by simpa [interior_Icc] using hu
        rw [(hderiv1 u ⟨lt_trans hp₀_range.1 hu'.1, by linarith [hu'.2]⟩).deriv]
        exact hφ'_nn u ⟨hu'.1.le, hu'.2.le⟩)
      hx (Set.right_mem_Icc.mpr hp₀_range.2.le) hx.2
  -- Step B: On [0, p₀], φ'' ≥ 0 so φ is convex on [0, p₀], hence φ(x) ≤ max (φ 0) (φ p₀) ≤ 9!
  have hleft : ∀ x ∈ Set.Icc (0 : ℝ) p₀, φ x ≤ 9 := by
    intro x hx
    have hφ_p₀ : φ p₀ ≤ 9 := hright p₀ ⟨le_rfl, hp₀_range.2.le⟩
    -- Convexity on [0, p₀] via monotoneOn φ' on (0, p₀):
    have hφ'_mono : MonotoneOn (deriv φ) (Set.Ioo 0 p₀) := by
      have hdeq : Set.EqOn (deriv φ) φ' (Set.Ioo 0 p₀) := fun u hu =>
        (hderiv1 u ⟨hu.1, by linarith [hu.2, hp₀_range.2]⟩).deriv
      refine (MonotoneOn.congr ?_ hdeq.symm)
      intro a ha b hb hab
      have hcont_ab : ContinuousOn φ' (Set.Icc a b) := by
        dsimp only [φ']
        have h1 : ContinuousOn (fun t : ℝ => t / (1 - t)) (Set.Icc a b) :=
          continuous_id.continuousOn.div (continuous_const.sub continuous_id).continuousOn
            (fun t ht => ne_of_gt (show 0 < 1 - t by linarith [ht.2, hb.2, hp₀_range.2]))
        have h2 : ContinuousOn (fun t : ℝ => (4 / 5 - 3 / 5 * t) / (1 / 5 + 3 / 5 * t)) (Set.Icc a b) :=
          (by fun_prop : ContinuousOn (fun t : ℝ => 4 / 5 - 3 / 5 * t) _).div
            (by fun_prop : ContinuousOn (fun t : ℝ => 1 / 5 + 3 / 5 * t) _)
            (fun t ht => ne_of_gt (show 0 < 1 / 5 + 3 / 5 * t by linarith [ht.1, ha.1]))
        exact ((h1.log (fun t ht => ne_of_gt (div_pos (by linarith [ht.1, ha.1]) (by linarith [ht.2, hb.2, hp₀_range.2])))).add
          ((h2.log (fun t ht => ne_of_gt (div_pos (by linarith [ht.2, hb.2, hp₀_range.2]) (by linarith [ht.1, ha.1])))).const_mul 6)).div_const _
      exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont_ab
        (fun u hu => by
          have hu' : u ∈ Set.Ioo a b := by simpa [interior_Icc] using hu
          exact (hderiv2 u ⟨lt_trans ha.1 hu'.1, lt_trans hu'.2 (lt_trans hb.2 hp₀_range.2)⟩).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' : u ∈ Set.Ioo a b := by simpa [interior_Icc] using hu
          have hu0 : 0 < u := lt_trans ha.1 hu'.1
          have hup : u < p₀ := lt_trans hu'.2 hb.2
          rw [(hderiv2 u ⟨hu0, lt_trans hup hp₀_range.2⟩).deriv, hsign u ⟨hu0, lt_trans hup hp₀_range.2⟩]
          refine div_nonneg (div_nonneg ?_ ?_) hlog2_pos.le
          · have hlt : u * (1 - u) < p₀ * (1 - p₀) := by nlinarith only [hup, hp₀_range.2]
            linarith only [hlt, hp₀_prod]
          · have h1m : 0 < 1 - u := by linarith only [hup, hp₀_range.2]
            have h35 : 0 < 1 / 5 + 3 / 5 * u := by linarith only [hu0]
            have h45 : 0 < 4 / 5 - 3 / 5 * u := by linarith only [hup, hp₀_range.2]
            positivity)
        (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    -- Direct 6-line MVT convexity bound on [0, p₀]: φ(x) ≤ max (φ 0) (φ p₀) ≤ 9!
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact hφ_zero
    rcases eq_or_lt_of_le hx.2 with rfl | hxp
    · exact hφ_p₀
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ φ' hx0
      (hφ_cont.continuousOn.mono (Set.Icc_subset_Icc_right hx.2))
      (fun u hu => hderiv1 u ⟨hu.1, by linarith only [hu.2, hx.2, hp₀_range.2]⟩)
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ φ' hxp
      (hφ_cont.continuousOn.mono (Set.Icc_subset_Icc_left hx.1))
      (fun u hu => hderiv1 u ⟨lt_trans hx0 hu.1, by linarith only [hu.2, hp₀_range.2]⟩)
    have hc₁_mem : c₁ ∈ Set.Ioo 0 p₀ := ⟨hc₁.1, lt_trans hc₁.2 hxp⟩
    have hc₂_mem : c₂ ∈ Set.Ioo 0 p₀ := ⟨lt_trans hx0 hc₂.1, hc₂.2⟩
    have hc_le : c₁ ≤ c₂ := le_of_lt (lt_trans hc₁.2 hc₂.1)
    have hderiv_le : φ' c₁ ≤ φ' c₂ := by
      have h1 : deriv φ c₁ = φ' c₁ := (hderiv1 c₁ ⟨hc₁_mem.1, by linarith only [hc₁_mem.2, hp₀_range.2]⟩).deriv
      have h2 : deriv φ c₂ = φ' c₂ := (hderiv1 c₂ ⟨hc₂_mem.1, by linarith only [hc₂_mem.2, hp₀_range.2]⟩).deriv
      rw [← h1, ← h2]
      exact hφ'_mono hc₁_mem hc₂_mem hc_le
    rw [hslope₁, hslope₂, sub_zero, div_le_div_iff₀ hx0 (sub_pos.mpr hxp)] at hderiv_le
    nlinarith only [hderiv_le, hφ_zero, hφ_p₀, hx0, hxp]
  intro x hx
  rcases le_total x p₀ with h | h
  · exact hleft x ⟨hx.1, h⟩
  · exact hright x ⟨h, hx.2⟩

/-- **Theorem 3(a) (`thm:hierarchy`)**: Strict separation `S₁(P) ⊊ conv R₁(P)` even on a binary
    two-source (`X ~ Bern(1/2)`, `Y₁ = BSC(1/5)(X)`, `w = ![-1, 10]`). -/
theorem hierarchy_part_a :
    let P : ProbDist (Bool × (∀ _ : Fin 1, Bool)) :=
      (jointOfChannel (ProbDist.uniform (α := Bool)) (bscProbChannel (1 / 5) (by norm_num) (by norm_num))).map
        (fun xy => (xy.1, fun _ => xy.2))
    let w : Fin 2 → ℝ := ![-1, 10]
    let fXor : (Fin 2 → Bool) → Fin 2 := fun x => if xor (x 0) (x 1) then 1 else 0
    -- (1) s_{S₁}(w) = 9
    (∀ v ∈ S1 P, dot w v ≤ 9) ∧
    (∃ v ∈ S1 P, dot w v = 9) ∧
    -- (2) 2-letter parity encoder achieves -1/2 + 5*(1 + h₂(8/25)) ≥ 9.021907
    dot w (kSourceTuple P 2 2 fXor) = -(1 / 2 : ℝ) + 5 * (1 + binaryEntropy (8 / 25)) ∧
    (9021907 / 1000000 : ℝ) ≤ dot w (kSourceTuple P 2 2 fXor) ∧
    -- (3) s_P(w) = 9 + h₂(1/5) ≥ 9.721928, attained in R₁(P)
    kSourceSupport P w = 9 + binaryEntropy (1 / 5) ∧
    (9721928 / 1000000 : ℝ) ≤ kSourceSupport P w ∧
    (∃ v ∈ Rm P 1, dot w v = kSourceSupport P w) := by
  intro P w fXor
  -- Basic entropies of P: H(X) = 1, H(Y₁) = 1, H(Y₁ | X) = h₂(1/5)
  have hH_bool : shannonEntropy (ProbDist.uniform (α := Bool)) = 1 := by
    unfold shannonEntropy ProbDist.uniform
    simp only [Fintype.card_bool, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold negPLogP log2
    rw [if_neg (by norm_num : ¬ ((1 : ℝ) / 2 ≤ 0)), Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2_ne]; ring
  have hPfst : P.fst = ProbDist.uniform (α := Bool) := by
    apply ProbDist.ext_pmf; funext x
    dsimp only [P]; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
    have hm : (jointOfChannel (ProbDist.uniform (α := Bool)) (bscProbChannel (1 / 5) (by norm_num) (by norm_num))).map Prod.fst =
        ProbDist.uniform (α := Bool) := by
      rw [← fst_eq_map]; exact jointOfChannel_fst _ _
    exact congrArg (fun d => d.pmf x) hm
  have hHX : sourceHX P = 1 := by unfold sourceHX; rw [hPfst, hH_bool]
  have hPY0 : P.map (fun t => t.2 0) = ProbDist.uniform (α := Bool) := by
    apply ProbDist.ext_pmf; funext y
    dsimp only [P]; rw [InfoTheory.Bridge.map_comp_eq]
    simp only [ProbDist.map, jointOfChannel, ProbDist.uniform, bscProbChannel, Fintype.sum_prod_type]
    cases y <;> simp [Fintype.sum_bool] <;> norm_num
  have hHY : sourceHY P 0 = 1 := by unfold sourceHY; rw [hPY0, hH_bool]
  have hHYX : sourceHYGivenX P 0 = binaryEntropy (1 / 5) := by
    unfold sourceHYGivenX
    have hmap : P.map (fun t => (t.2 0, t.1)) =
        (jointOfChannel (ProbDist.uniform (α := Bool)) (bscProbChannel (1 / 5) (by norm_num) (by norm_num))).map Prod.swap := by
      dsimp only [P]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hmap]
    obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint
      ((jointOfChannel (ProbDist.uniform (α := Bool)) (bscProbChannel (1 / 5) (by norm_num) (by norm_num))).map Prod.swap)
    rw [hce]
    have hsnd : ((jointOfChannel (ProbDist.uniform (α := Bool)) (bscProbChannel (1 / 5) (by norm_num) (by norm_num))).map Prod.swap).snd =
        ProbDist.uniform (α := Bool) := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
      change (jointOfChannel (ProbDist.uniform (α := Bool)) (bscProbChannel (1 / 5) (by norm_num) (by norm_num))).map Prod.fst = _
      rw [← fst_eq_map]; exact jointOfChannel_fst _ _
    rw [hsnd]
    have hbe_sl : ∀ x : Bool, shannonEntropy (sl x) = binaryEntropy (1 / 5) := by
      intro x
      have hx : 0 < (ProbDist.uniform (α := Bool)).pmf x := by simp [ProbDist.uniform]
      have hsl_x : sl x = bscProbChannel (1 / 5) (by norm_num) (by norm_num) x := by
        apply ProbDist.ext_pmf; funext y
        rw [hsl x y (by rwa [hsnd]), hsnd]
        have hsw : ((jointOfChannel (ProbDist.uniform (α := Bool)) (bscProbChannel (1 / 5) (by norm_num) (by norm_num))).map Prod.swap).pmf (y, x) =
            (ProbDist.uniform (α := Bool)).pmf x * (bscProbChannel (1 / 5) (by norm_num) (by norm_num) x).pmf y := by
          dsimp only [ProbDist.map, jointOfChannel]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single y]
            · simp
            · intro y' _ hy'; simp [hy']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsw, mul_div_cancel_left₀ _ hx.ne']
      rw [hsl_x]; unfold shannonEntropy binaryEntropy bscProbChannel
      cases x <;> simp [Fintype.sum_bool] <;> ring
    simp_rw [hbe_sl, ← Finset.sum_mul, (ProbDist.uniform (α := Bool)).sum_one, one_mul]
  -- (1) S1 bound: for any singleAuxPoint P Q, dot w v = ∑_u P(u) φ(P(X=true | U=u)) ≤ 9!
  have hS1_le : ∀ v ∈ S1 P, dot w v ≤ 9 := by
    have hraw : ∀ v ∈ S1Raw P, dot w v ≤ 9 := by
      classical
      rintro _ ⟨U, _, Q, rfl⟩
      let J := coupleAux P Q
      obtain ⟨post, hpost, _⟩ := channel_posterior_decomp P.fst Q
      have hpU : (jointOfChannel P.fst Q).snd = J.map Prod.fst := by
        apply ProbDist.ext_pmf; funext u
        change ∑ x : Bool, P.fst.pmf x * (Q x).pmf u =
          ∑ t : U × Bool × (∀ _ : Fin 1, Bool), if t.1 = u then P.pmf t.2 * (Q t.2.1).pmf t.1 else 0
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · simp only [↓reduceIte, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]; rfl
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- H(X | U) = ∑_u P(u) h₂(post u true) and H(Y₁ | U) = ∑_u P(u) h₂(1/5 + 3/5 * post u true)
      have hceX : condEntropy (J.map (fun t => (t.2.1, t.1))) =
          ∑ u : U, (J.map Prod.fst).pmf u * binaryEntropy ((post u).pmf true) := by
        obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.1, t.1)))
        have hsnd : (J.map (fun t => (t.2.1, t.1))).snd = J.map Prod.fst := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hce, hsnd]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : 0 < (J.map Prod.fst).pmf u
        · congr 1
          have hsl_eq : sl u = post u := by
            apply ProbDist.ext_pmf; funext x
            rw [hsl u x (by rwa [hsnd]), hsnd, hpost u x (by rwa [hpU]), hpU]
            congr 1
            change (J.map (fun t => (t.2.1, t.1))).pmf (x, u) = P.fst.pmf x * (Q x).pmf u
            simp only [ProbDist.map, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single u]
            · rw [Finset.sum_eq_single x]
              · dsimp only [J, coupleAux]; simp only [↓reduceIte, ← Finset.sum_mul]; rfl
              · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsl_eq]; unfold shannonEntropy binaryEntropy
          have hsum1 := (post u).sum_one
          rw [Fintype.sum_bool] at hsum1 ⊢
          have hf : (post u).pmf false = 1 - (post u).pmf true := by linarith
          rw [hf]
        · have hu0 : (J.map Prod.fst).pmf u = 0 := le_antisymm (not_lt.mp hu) ((J.map Prod.fst).nonneg u)
          simp [hu0]
      have hceY : condEntropy (J.map (fun t => (t.2.2 0, t.1))) =
          ∑ u : U, (J.map Prod.fst).pmf u * binaryEntropy (1 / 5 + 3 / 5 * (post u).pmf true) := by
        obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.2 0, t.1)))
        have hsnd : (J.map (fun t => (t.2.2 0, t.1))).snd = J.map Prod.fst := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hce, hsnd]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : 0 < (J.map Prod.fst).pmf u
        · congr 1
          have hsl_true : (sl u).pmf true = 1 / 5 + 3 / 5 * (post u).pmf true := by
            rw [hsl u true (by rwa [hsnd]), hsnd]
            have hnum : (J.map (fun t => (t.2.2 0, t.1))).pmf (true, u) =
                (1 / 5 : ℝ) * (jointOfChannel P.fst Q).pmf (false, u) +
                (4 / 5 : ℝ) * (jointOfChannel P.fst Q).pmf (true, u) := by
              simp only [ProbDist.map, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single u]
              · rw [Fintype.sum_bool]
                have hterm : ∀ x : Bool, ∑ y : Fin 1 → Bool,
                    (if (y 0, u) = (true, u) then P.pmf (x, y) * (Q x).pmf u else 0) =
                    (if x = true then (4 / 5 : ℝ) else 1 / 5) * (jointOfChannel P.fst Q).pmf (x, u) := by
                  intro x
                  let e1 : (Fin 1 → Bool) ≃ Bool :=
                    { toFun := fun f => f 0, invFun := fun b _ => b
                      left_inv := fun f => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
                  rw [← Fintype.sum_equiv e1.symm (fun b => if b = true then P.pmf (x, fun _ => b) * (Q x).pmf u else 0) _]
                  · rw [Finset.sum_eq_single true]
                    · simp only [↓reduceIte, jointOfChannel, hPfst]
                      have hPxy : P.pmf (x, fun _ => true) = (1 / 2 : ℝ) * (if x = true then 4 / 5 else 1 / 5) := by
                        dsimp only [P, ProbDist.map, jointOfChannel, ProbDist.uniform, bscProbChannel]
                        rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                        · rw [Finset.sum_eq_single true]
                          · cases x <;> norm_num
                          · intro b _ hb; rw [if_neg (fun h => hb (congrFun (Prod.mk.inj h).2 0))]
                          · intro h; exact absurd (Finset.mem_univ _) h
                        · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx']
                        · intro h; exact absurd (Finset.mem_univ _) h
                      rw [hPxy]; cases x <;> simp [ProbDist.uniform] <;> ring
                    · intro b _ hb; simp [hb]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro b; dsimp only [e1, Equiv.coe_fn_symm_mk]; simp
                dsimp only [J, coupleAux]
                trans ((∑ y : Fin 1 → Bool, if (y 0, u) = (true, u) then P.pmf (true, y) * (Q true).pmf u else 0) +
                  ∑ y : Fin 1 → Bool, if (y 0, u) = (true, u) then P.pmf (false, y) * (Q false).pmf u else 0)
                · exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by congr) (Finset.sum_congr rfl fun _ _ => by congr)
                rw [hterm true, hterm false]; simp; ring
              · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hnum, add_div, mul_div_assoc, mul_div_assoc, ← hpU]
            have hpT := hpost u true (by rwa [hpU])
            have hpF := hpost u false (by rwa [hpU])
            have hsum1 := (post u).sum_one; rw [Fintype.sum_bool] at hsum1
            linarith
          unfold shannonEntropy binaryEntropy
          have hsum1 := (sl u).sum_one; rw [Fintype.sum_bool] at hsum1 ⊢
          have hf : (sl u).pmf false = 1 - (sl u).pmf true := by linarith
          rw [hf, hsl_true]
        · have hu0 : (J.map Prod.fst).pmf u = 0 := le_antisymm (not_lt.mp hu) ((J.map Prod.fst).nonneg u)
          simp [hu0]
      unfold dot singleAuxPoint w; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.cases_zero, Fin.cases_succ]
      change (-1 : ℝ) * condEntropy (J.map (fun t => (t.2.1, t.1))) +
        10 * condEntropy (J.map (fun t => (t.2.2 0, t.1))) ≤ 9
      rw [hceX, hceY, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc ∑ u : U, ((-1) * ((J.map Prod.fst).pmf u * binaryEntropy ((post u).pmf true)) +
              10 * ((J.map Prod.fst).pmf u * binaryEntropy (1 / 5 + 3 / 5 * (post u).pmf true)))
          = ∑ u : U, (J.map Prod.fst).pmf u *
              (-binaryEntropy ((post u).pmf true) + 10 * binaryEntropy (1 / 5 + 3 / 5 * (post u).pmf true)) :=
            Finset.sum_congr rfl fun u _ => by ring
        _ ≤ ∑ u : U, (J.map Prod.fst).pmf u * 9 := Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (hierarchy_part_a_phi_le_nine ((post u).nonneg true)
              (by have := (post u).sum_one; rw [Fintype.sum_bool] at this; linarith [(post u).nonneg false]))
              ((J.map Prod.fst).nonneg u)
        _ = 9 := by rw [← Finset.sum_mul, (J.map Prod.fst).sum_one, one_mul]
    intro v hv
    have hcvx : Convex ℝ { u : Fin 2 → ℝ | dot w u ≤ 9 } := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      change dot w (a • u₁ + b • u₂) ≤ 9
      have hlin : dot w (a • u₁ + b • u₂) = a * dot w u₁ + b * dot w u₂ := by
        unfold dot
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
      rw [hlin]
      have h1 : dot w u₁ ≤ 9 := hu₁
      have h2 : dot w u₂ ≤ 9 := hu₂
      nlinarith
    exact convexHull_min (fun u hu => hraw u hu) hcvx hv
  have hS1_att : ∃ v ∈ S1 P, dot w v = 9 := by
    refine ⟨singleAuxPoint P (fun _ : Bool => pointMass ()), subset_convexHull ℝ _ ⟨Unit, inferInstance, _, rfl⟩, ?_⟩
    unfold dot singleAuxPoint w; rw [Fin.sum_univ_two]
    have h1 : condEntropy ((coupleAux P (fun _ : Bool => pointMass ())).map (fun t => (t.2.1, t.1))) = 1 := by
      rw [condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      have hm : (coupleAux P (fun _ : Bool => pointMass ())).map (fun t => t.2.1) = P.fst := by
        have := congrArg ProbDist.fst (coupleAux_marg P (fun _ : Bool => pointMass ()))
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq] at this
        exact this
      change shannonEntropy ((coupleAux P (fun _ : Bool => pointMass ())).map (fun t => t.2.1)) = 1
      rw [hm, hPfst, hH_bool]
    have h2 : condEntropy ((coupleAux P (fun _ : Bool => pointMass ())).map (fun t => (t.2.2 0, t.1))) = 1 := by
      rw [condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      have hm : (coupleAux P (fun _ : Bool => pointMass ())).map (fun t => t.2.2 0) = P.map (fun t => t.2 0) := by
        have := congrArg (ProbDist.map (fun t : Bool × (Fin 1 → Bool) => t.2 0)) (coupleAux_marg P (fun _ : Bool => pointMass ()))
        rw [InfoTheory.Bridge.map_comp_eq] at this
        exact this
      change shannonEntropy ((coupleAux P (fun _ : Bool => pointMass ())).map (fun t => t.2.2 0)) = 1
      rw [hm, hPY0, hH_bool]
    have hsucc : (1 : Fin 2) = Fin.succ 0 := rfl
    rw [hsucc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.cases_zero, Fin.cases_succ]
    rw [h1, h2]; norm_num
  -- (2) Two-letter parity encoder fXor: (1/2) H(X^2 | fXor) = 1/2, (1/2) H(Y^2 | fXor) = (1 + h₂(8/25)) / 2
  have hxor_val : dot w (kSourceTuple P 2 2 fXor) = -(1 / 2 : ℝ) + 5 * (1 + binaryEntropy (8 / 25)) := by
    -- Direct finite computation on Bool × Bool × Bool × Bool!
    have hceX : condEntropy ((prodDist P 2).map (fun z => (fun i => (z i).1, fXor (fun i => (z i).1)))) = 1 := by
      -- (X_0, X_1) is uniform on 4 elements; fXor is uniform on 2 elements; H(X^2, fXor) = H(X^2) = 2, H(fXor) = 1!
      unfold condEntropy
      have h1 : shannonEntropy ((prodDist P 2).map (fun z => (fun i => (z i).1, fXor (fun i => (z i).1)))) = 2 := by
        have hmap : (prodDist P 2).map (fun z => (fun i => (z i).1, fXor (fun i => (z i).1))) =
            (prodDist P.fst 2).map (fun x => (x, fXor x)) := by
          rw [fst_eq_map, ← prodDist_map P Prod.fst 2, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hmap, InfoTheory.Bridge.shannonEntropy_map_injective _ (fun a b h => (Prod.mk.inj h).1),
          shannonEntropy_prodDist, hPfst, hH_bool]; norm_num
      have h2 : shannonEntropy (((prodDist P 2).map (fun z => (fun i => (z i).1, fXor (fun i => (z i).1)))).snd) = 1 := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
        have hmap : (prodDist P 2).map (fun z => fXor (fun i => (z i).1)) = ProbDist.uniform (α := Fin 2) := by
          have hp2 : (prodDist P 2).map (fun z => fXor (fun i => (z i).1)) = (prodDist P.fst 2).map fXor := by
            rw [fst_eq_map, ← prodDist_map P Prod.fst 2, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hp2, hPfst]
          apply ProbDist.ext_pmf; funext k
          dsimp only [ProbDist.map, prodDist, ProbDist.uniform, fXor]
          let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
            { toFun := fun x => (x 0, x 1), invFun := fun p i => if i = 0 then p.1 else p.2
              left_inv := fun x => funext fun i => by fin_cases i <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [Fintype.sum_equiv e2 _ (fun p => if (if xor p.1 p.2 then (1 : Fin 2) else 0) = k then (1 / 2 : ℝ) * (1 / 2) else 0)
            (fun x => by
              simp only [Fin.prod_univ_two, e2, Equiv.coe_fn_mk, Fintype.card_bool, Nat.cast_ofNat]
              by_cases h : (if xor (x 0) (x 1) then (1 : Fin 2) else 0) = k
              · rw [if_pos h, if_pos h]
              · rw [if_neg h, if_neg h])]
          rw [Fintype.sum_prod_type]
          fin_cases k <;> simp [Fintype.sum_bool] <;> norm_num
        change shannonEntropy ((prodDist P 2).map (fun z => fXor (fun i => (z i).1))) = 1
        rw [hmap]; unfold shannonEntropy ProbDist.uniform negPLogP log2
        simp only [Fintype.card_fin, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) / 2 ≤ 0)), Real.log_div (by norm_num) (by norm_num), Real.log_one]
        have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        field_simp [hlog2_ne]; ring
      rw [h1, h2]; norm_num
    have hceY : condEntropy ((prodDist P 2).map (fun z => (fun i => (z i).2 0, fXor (fun i => (z i).1)))) =
        1 + binaryEntropy (8 / 25) := by
      -- Joint law of (Y_0, Y_1, fXor(X_0, X_1)):
      -- For each f ∈ {0, 1} (prob 1/2), Y_0 is uniform (prob 1/2) and Y_0 ⊕ Y_1 = f with prob 17/25, ≠ f with prob 8/25!
      -- Thus H(Y_0, Y_1 | f) = 1 + h₂(8/25)!
      obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint
        ((prodDist P 2).map (fun z => (fun i => (z i).2 0, fXor (fun i => (z i).1))))
      have hsnd : ((prodDist P 2).map (fun z => (fun i => (z i).2 0, fXor (fun i => (z i).1)))).snd =
          ProbDist.uniform (α := Fin 2) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
        have hp2 : (prodDist P 2).map (fun z => fXor (fun i => (z i).1)) = (prodDist P.fst 2).map fXor := by
          rw [fst_eq_map, ← prodDist_map P Prod.fst 2, InfoTheory.Bridge.map_comp_eq]; rfl
        change (prodDist P 2).map (fun z => fXor (fun i => (z i).1)) = ProbDist.uniform (α := Fin 2)
        rw [hp2, hPfst]
        apply ProbDist.ext_pmf; funext k
        dsimp only [ProbDist.map, prodDist, ProbDist.uniform, fXor]
        let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
          { toFun := fun x => (x 0, x 1), invFun := fun p i => if i = 0 then p.1 else p.2
            left_inv := fun x => funext fun i => by fin_cases i <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.sum_equiv e2 _ (fun p => if (if xor p.1 p.2 then (1 : Fin 2) else 0) = k then (1 / 2 : ℝ) * (1 / 2) else 0)
          (fun x => by
            simp only [Fin.prod_univ_two, e2, Equiv.coe_fn_mk, Fintype.card_bool, Nat.cast_ofNat]
            by_cases h : (if xor (x 0) (x 1) then (1 : Fin 2) else 0) = k
            · rw [if_pos h, if_pos h]
            · rw [if_neg h, if_neg h])]
        rw [Fintype.sum_prod_type]
        fin_cases k <;> simp [Fintype.sum_bool] <;> norm_num
      rw [hce, hsnd]
      have hH_sl : ∀ k : Fin 2, shannonEntropy (sl k) = 1 + binaryEntropy (8 / 25) := by
        intro k
        have hk : 0 < (ProbDist.uniform (α := Fin 2)).pmf k := by simp [ProbDist.uniform]
        -- Compute (sl k).pmf y explicitly for all 4 values of y : Fin 2 → Bool!
        have hpmf_val : ∀ y : Fin 2 → Bool,
            (sl k).pmf y = if (if xor (y 0) (y 1) then (1 : Fin 2) else 0) = k then 17 / 50 else 8 / 50 := by
          intro y
          rw [hsl k y (by rwa [hsnd]), hsnd]
          -- Compute numerator = ∑ x : Fin 2 → Bool, if fXor x = k then P(x 0, y 0) * P(x 1, y 1) else 0
          have hP1 : ∀ x b : Bool, P.pmf (x, fun _ => b) = if x = b then 2 / 5 else 1 / 10 := by
            intro x b; dsimp only [P, ProbDist.map, jointOfChannel, ProbDist.uniform, bscProbChannel]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single b]
              · cases x <;> cases b <;> norm_num
              · intro b' _ hb'; rw [if_neg (fun h => hb' (congrFun (Prod.mk.inj h).2 0))]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx']
            · intro h; exact absurd (Finset.mem_univ _) h
          have hnum : ((prodDist P 2).map (fun z => (fun i => (z i).2 0, fXor (fun i => (z i).1)))).pmf (y, k) =
              if (if xor (y 0) (y 1) then (1 : Fin 2) else 0) = k then 17 / 100 else 8 / 100 := by
            dsimp only [ProbDist.map, prodDist, fXor]
            let eZ : (Fin 2 → Bool × (Fin 1 → Bool)) ≃ ((Bool × Bool) × (Bool × Bool)) :=
              { toFun := fun z => (((z 0).1, (z 1).1), ((z 0).2 0, (z 1).2 0))
                invFun := fun p i => if i = 0 then (p.1.1, fun _ => p.2.1) else (p.1.2, fun _ => p.2.2)
                left_inv := fun z => funext fun i => by
                  fin_cases i
                  · refine Prod.ext rfl (funext fun j => by fin_cases j; rfl)
                  · refine Prod.ext rfl (funext fun j => by fin_cases j; rfl)
                right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
            rw [Fintype.sum_equiv eZ _ (fun p =>
                if (p.2.1 = y 0 ∧ p.2.2 = y 1) ∧ (if xor p.1.1 p.1.2 then (1 : Fin 2) else 0) = k
                then (if p.1.1 = p.2.1 then (2 / 5 : ℝ) else 1 / 10) * (if p.1.2 = p.2.2 then 2 / 5 else 1 / 10) else 0)]
            · rw [Fintype.sum_prod_type]
              generalize y 0 = b0; generalize y 1 = b1
              cases b0 <;> cases b1 <;> fin_cases k <;>
                simp [Fintype.sum_prod_type, Fintype.sum_bool] <;> norm_num
            · intro z
              have hprod : P.pmf (z 0) * P.pmf (z 1) =
                  (if (z 0).1 = (z 0).2 0 then (2 / 5 : ℝ) else 1 / 10) *
                  (if (z 1).1 = (z 1).2 0 then 2 / 5 else 1 / 10) := by
                have hz0 : z 0 = ((z 0).1, fun _ => (z 0).2 0) :=
                  Prod.ext rfl (funext fun j => by fin_cases j; rfl)
                have hz1 : z 1 = ((z 1).1, fun _ => (z 1).2 0) :=
                  Prod.ext rfl (funext fun j => by fin_cases j; rfl)
                conv_lhs => rw [hz0, hz1]
                rw [hP1, hP1]
              have hcond : (((fun i => (z i).2 0), if xor (z 0).1 (z 1).1 then (1 : Fin 2) else 0) = (y, k)) ↔
                  (((z 0).2 0 = y 0 ∧ (z 1).2 0 = y 1) ∧ (if xor (z 0).1 (z 1).1 then (1 : Fin 2) else 0) = k) := by
                constructor
                · intro h; refine ⟨⟨congrFun (Prod.mk.inj h).1 0, congrFun (Prod.mk.inj h).1 1⟩, (Prod.mk.inj h).2⟩
                · rintro ⟨⟨h0, h1⟩, hk'⟩; refine Prod.ext (funext fun i => by fin_cases i <;> assumption) hk'
              simp only [Fin.prod_univ_two, hprod, eZ, Equiv.coe_fn_mk]
              by_cases h : (((fun i => (z i).2 0), if xor (z 0).1 (z 1).1 then (1 : Fin 2) else 0) = (y, k))
              · rw [if_pos h, if_pos (hcond.mp h)]
              · rw [if_neg h, if_neg (fun h' => h (hcond.mpr h'))]
          rw [hnum]
          simp only [ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat]
          split_ifs <;> norm_num
        unfold shannonEntropy
        let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
          { toFun := fun y => (y 0, y 1), invFun := fun p i => if i = 0 then p.1 else p.2
            left_inv := fun y => funext fun i => by fin_cases i <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.sum_equiv e2 _ (fun p => negPLogP (if (if xor p.1 p.2 then (1 : Fin 2) else 0) = k then 17 / 50 else 8 / 50))
          (fun y => by rw [hpmf_val y]; rfl)]
        rw [Fintype.sum_prod_type]
        have hsum_neg : (∑ a : Bool, ∑ b : Bool, negPLogP (if (if xor a b then (1 : Fin 2) else 0) = k then 17 / 50 else 8 / 50)) =
            2 * negPLogP (17 / 50) + 2 * negPLogP (8 / 50) := by
          fin_cases k <;> simp [Fintype.sum_bool] <;> ring
        rw [hsum_neg]
        unfold binaryEntropy negPLogP log2
        rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
        have h1 : (17 / 50 : ℝ) = (17 / 25) / 2 := by norm_num
        have h2 : (8 / 50 : ℝ) = (8 / 25) / 2 := by norm_num
        have h3 : (1 : ℝ) - 8 / 25 = 17 / 25 := by norm_num
        have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        rw [h1, h2, h3,
          Real.log_div (show (17 / 25 : ℝ) ≠ 0 by norm_num) (show (2 : ℝ) ≠ 0 by norm_num),
          Real.log_div (show (8 / 25 : ℝ) ≠ 0 by norm_num) (show (2 : ℝ) ≠ 0 by norm_num)]
        field_simp [hlog2_ne]; ring
      simp_rw [hH_sl, ← Finset.sum_mul, (ProbDist.uniform (α := Fin 2)).sum_one, one_mul]
    unfold dot kSourceTuple w; rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.cases_zero, Fin.cases_succ]
    change (-1 : ℝ) * (condEntropy ((prodDist P 2).map (fun z => (fun i => (z i).1, fXor (fun i => (z i).1)))) / 2) +
      10 * (condEntropy ((prodDist P 2).map (fun z => (fun i => (z i).2 0, fXor (fun i => (z i).1)))) / 2) = _
    rw [hceX, hceY]; ring
  -- (3) s_P(w) = 9 + h₂(1/5), attained in R₁(P) via Theorem 1(e)!
  have hsup_eq : kSourceSupport P w = 9 + binaryEntropy (1 / 5) ∧ ∃ v ∈ Rm P 1, dot w v = kSourceSupport P w := by
    obtain ⟨v₀, hv₀_cases, hv0_nn, hv0_le, hsup⟩ :=
      (kSourceSupport_nonneg_out P).2 w (fun j => by fin_cases j; simp [w])
    have hIXY : sourceIXY P 0 = 1 - binaryEntropy (1 / 5) := by
      unfold sourceIXY
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (P.map (fun t => (t.1, t.2 0))).map Prod.swap = P.map (fun t => (t.2 0, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : (P.map (fun t => (t.2 0, t.1))).fst = P.map (fun t => t.2 0) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsw, hfst]; change sourceHY P 0 - sourceHYGivenX P 0 = _; rw [hHY, hHYX]
    have hw0 : w 0 = -1 := rfl
    have hw1 : w (Fin.succ 0) = 10 := rfl
    have hval_at_I : kSourceSupport P w = 9 + binaryEntropy (1 / 5) := by
      rw [hsup, Fin.sum_univ_one, hw0, hw1, hHY, hHYX]
      have hbe_le1 : binaryEntropy (1 / 5) ≤ 1 := by
        have hle := (kSourceRegion_universal_bounds P (const_point_mem_kSourceRegion P)).2.1 0
        simp only [Fin.cases_succ, hHY, hHYX] at hle; exact hle.1
      have hbe_nn : 0 ≤ binaryEntropy (1 / 5) := by linarith [binaryEntropy_one_fifth_ge]
      have hge : 9 + binaryEntropy (1 / 5) ≤ -1 * v₀ + 10 * min 1 (binaryEntropy (1 / 5) + v₀) := by
        have hmem := (kSourceSupport_nonneg_out P).1 (1 - binaryEntropy (1 / 5)) (by linarith) (by rw [hHX]; linarith)
        have hdot := dot_le_kSourceSupport P w hmem.1
        rw [hsup, Fin.sum_univ_one, hw0, hw1, hHY, hHYX] at hdot
        have hval : dot w (Fin.cases (1 - binaryEntropy (1 / 5)) (fun j => min (sourceHY P j) (sourceHYGivenX P j + (1 - binaryEntropy (1 / 5))))) =
            9 + binaryEntropy (1 / 5) := by
          unfold dot; rw [Fin.sum_univ_two]
          have hsucc : (1 : Fin 2) = Fin.succ 0 := rfl
          rw [hsucc, hw0, hw1]
          simp only [Fin.cases_zero, Fin.cases_succ, hHY, hHYX]
          have : binaryEntropy (1 / 5) + (1 - binaryEntropy (1 / 5)) = 1 := by ring
          rw [this, min_self]; ring
        linarith
      have hle : -1 * v₀ + 10 * min 1 (binaryEntropy (1 / 5) + v₀) ≤ 9 + binaryEntropy (1 / 5) := by
        rcases le_total 1 (binaryEntropy (1 / 5) + v₀) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      linarith
    have hmem_R1 : binningClamp P (1 - binaryEntropy (1 / 5)) (Fin.cases (sourceHX P) (fun j => sourceHY P j)) ∈ Rm P 1 :=
      binningClamp_mem_Rm1 P (const_point_mem_Rm1 P)
        (by
          have hle := (kSourceRegion_universal_bounds P (const_point_mem_kSourceRegion P)).2.1 0
          simp only [Fin.cases_succ, hHY, hHYX] at hle; linarith)
        (by simp [hHX]; linarith [binaryEntropy_one_fifth_ge])
    refine ⟨hval_at_I, _, hmem_R1, ?_⟩
    rw [hval_at_I]
    unfold dot binningClamp; rw [Fin.sum_univ_two]
    have hsucc : (1 : Fin 2) = Fin.succ 0 := rfl
    rw [hsucc, hw0, hw1]
    simp only [Fin.cases_zero, Fin.cases_succ, hHY, hHYX]
    have : binaryEntropy (1 / 5) + (1 - binaryEntropy (1 / 5)) = 1 := by ring
    rw [this, min_self]; ring
  exact ⟨hS1_le, hS1_att, hxor_val, by linarith [binaryEntropy_eight_25_ge],
    hsup_eq.1, by linarith [binaryEntropy_one_fifth_ge], hsup_eq.2⟩

end InfoTheory.PaperProofs.FourSourceEntropyBinning
