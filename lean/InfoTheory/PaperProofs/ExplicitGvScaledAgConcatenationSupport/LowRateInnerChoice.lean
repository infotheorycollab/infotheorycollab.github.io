import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateParameters
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalGreedyInner
import Lean.Util.CollectAxioms

/-! A single injective inner matrix at each sufficiently small rate parameter. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- A positive lower bound on the weight of every nonzero input implies
injectivity of a binary linear inner map. -/
theorem innerEncode_injective_of_weightBound {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {d : ℝ} (hd : 0 < d)
    (hWeight : ∀ a : Fin k → ZMod 2, a ≠ 0 → d ≤ (hammingWt (innerEncode G a) : ℝ)) :
    Function.Injective (innerEncode G) := by
  intro a b hab
  by_contra hne
  have hZero : innerEncode G (a - b) = 0 := by
    rw [innerEncode, Matrix.sub_vecMul]
    change innerEncode G a - innerEncode G b = 0
    rw [hab, sub_self]
  have h := hWeight (a - b) (sub_ne_zero.mpr hne)
  rw [hZero, hammingWt_zero, Nat.cast_zero] at h
  exact (not_le_of_gt hd) h

/-- Positive binary dimension and length for the low-rate ceiling parameters. -/
theorem lowRate_block_parameters_pos {p c x : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < lowRateDimension p x ∧ 0 < lowRateLength c x (lowRateDimension p x) := by
  have hlog : 0 < log2 (1 / x) :=
    div_pos (Real.log_pos ((one_lt_div hx0).mpr hx1)) (Real.log_pos (by norm_num))
  have hkR : (0 : ℝ) < lowRateDimension p x :=
    (mul_pos hp hlog).trans_le (lowRateDimension_bounds hp hx0 hx1).1
  have hmR : (0 : ℝ) < lowRateLength c x (lowRateDimension p x) :=
    (div_pos hkR (mul_pos hc hx0)).trans_le (Nat.le_ceil _)
  exact ⟨by exact_mod_cast hkR, by exact_mod_cast hmR⟩

/-- Rounding the inner dimension to an even integer makes the alphabet a
square, as required by the one-point tower existence theorem. -/
theorem lowRateAlphabet_isSquare (p x : ℝ) :
    ∃ q : ℕ, 2 ^ lowRateDimension p x = q ^ 2 := by
  let j := ⌈p * log2 (1 / x) / 2⌉₊
  refine ⟨2 ^ j, ?_⟩
  change (2 : ℕ) ^ (2 * j) = (2 ^ j) ^ 2
  rw [Nat.mul_comm 2 j, pow_mul]

/-- At each sufficiently small rate parameter, one injective inner matrix
achieves the printed weight bound and the averaging estimate. -/
theorem lowRate_exists_injective_inner {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hD : 3 ≤ p * (1 - Real.sqrt (2 / Real.log 2) / c)) :
    ∃ x₀ M : ℝ, 0 < x₀ ∧ 0 < M ∧ ∀ {x : ℝ}, 0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      ∃ (b : ℝ) (s : ℚ) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
        G = lowRateGreedyMatrix k m s ∧
        0 < b ∧ b < 1 / 2 ∧ 0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 ∧
        (∀ xq : ℚ, (xq : ℝ) = x → s = lowRateAlgorithmTilt xq) ∧
        RGV ((1 - b) / 2) = x ^ 2 + x ^ 4 ∧
        balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4) ∧ Function.Injective (innerEncode G) ∧
        let Φ := ((2 : ℝ) ^ k * UParam m (s : ℝ))⁻¹ +
          ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ))
        EsVal G s ≤ Φ ∧ Φ ≤ M * x ^ 3 ∧ Φ ≤ 1 / 2 ∧ UParam m (s : ℝ) ≤ 1 / 4 ∧
        ∀ a : Fin k → ZMod 2, a ≠ 0 →
          (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) ≤ (hammingWt (innerEncode G a) : ℝ) := by
  obtain ⟨y, M, hy0, hM, htilt⟩ := lowRate_exists_innerPotential_tilt hp hc hD
  let x₀ := min y (min (1 / 2 : ℝ) (8 * c)⁻¹)
  refine ⟨x₀, M, lt_min hy0 (lt_min (by norm_num) (by positivity)), hM, ?_⟩
  intro x hx0 hx1 k m
  have hxY : x ≤ y := hx1.trans (min_le_left _ _)
  have hxcap : x ≤ min (1 / 2 : ℝ) (8 * c)⁻¹ := hx1.trans (min_le_right _ _)
  have hxlt : x < 1 := (hxcap.trans (min_le_left _ _)).trans_lt (by norm_num)
  have ⟨hk, hm⟩ : 0 < k ∧ 0 < m := lowRate_block_parameters_pos hp hc hx0 hxlt
  obtain ⟨b, s, hb0, hb1, hs0, hsb, hbs, hAlgorithm, hRate, hbdef, hCubic, hPotential, hU⟩ := htilt hx0 hxY
  have hB : ((2 : ℝ) ^ k * UParam m (s : ℝ))⁻¹ +
      ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) < 1 :=
    hPotential.trans_lt (by norm_num)
  let G := lowRateGreedyMatrix k m s
  obtain ⟨hE, hWeight⟩ := lowRateGreedyMatrix_spec hm hs0 hB
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcx : 0 < c * x := mul_pos hc hx0
  have hLength : (k : ℝ) / (c * x) ≤ m := Nat.le_ceil _
  have hInnerRate : (k : ℝ) / (m : ℝ) ≤ c * x :=
    (div_le_iff₀ hmR).mpr (by rw [mul_comm]; exact (div_le_iff₀ hcx).mp hLength)
  have hInnerSmall : c * x ≤ 1 / 8 := by
    have hInv := hxcap.trans (min_le_right _ _)
    rw [← one_div, le_div_iff₀ (by positivity : 0 < 8 * c)] at hInv
    nlinarith only [hInv]
  have hSquare : Real.sqrt ((k : ℝ) / (m : ℝ)) < 1 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by
      have h := hInnerRate.trans hInnerSmall
      norm_num
      linarith only [h])
  have hWeightPos : 0 < (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) :=
    mul_pos hmR (sub_pos.mpr hSquare)
  exact ⟨b, s, G, rfl, hb0, hb1, hs0, hsb, hbs, hAlgorithm, hRate, hbdef,
    innerEncode_injective_of_weightBound G hWeightPos hWeight, hE, hCubic, hPotential, hU, hWeight⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``innerEncode_injective_of_weightBound, ``lowRate_block_parameters_pos,
      ``lowRateAlphabet_isSquare, ``lowRate_exists_injective_inner] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
