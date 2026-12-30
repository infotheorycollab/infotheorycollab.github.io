import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryComplexPgfEquation
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.MonomialBarrierArc
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PoleFree
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQuadrantBridge
import Mathlib.Analysis.SpecificLimits.Normed

/-! The stationary equation gives the normalized oblique condition on its
actual upper kernel arc within the closed unit disk. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex
open scoped ENNReal

private lemma kernel_arrival_product_ne {P : Params3} (law : ArrivalLaw)
    {x : ℂ} {y : ℝ} (hxim : 0 < x.im)
    (hker : kernelR P law x y = 0) :
    arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y ≠ 0 := by
  intro hzero
  unfold kernelR at hker
  rw [hzero, inv_zero] at hker
  have hx : x ≠ 0 := fun h => by simp [h] at hxim
  have him := congrArg Complex.im hker
  simp only [Complex.sub_im, Complex.zero_im, Complex.one_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.inv_im, zero_mul, mul_zero,
    add_zero, sub_zero, neg_zero, zero_div] at him
  have hp : 0 < P.s2 * (x.im / Complex.normSq x) :=
    mul_pos P.s2_pos (div_pos hxim (Complex.normSq_pos.mpr hx))
  rw [neg_div] at him
  linarith

/-- At a nonsingular bidisk kernel zero, the normalized boundary PGFs satisfy the cleared linear relation. -/
theorem aloha_normalized_kernel_boundary {P : Params3} {π : PMF (ℕ × ℕ)}
    {A2 A3 : PMF ℕ} {x y : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hφ : complexArrivalPgf A2 x * complexArrivalPgf A3 y ≠ 0)
    (hzero : (complexArrivalPgf A2 x * complexArrivalPgf A3 y)⁻¹ - 1 -
      (P.s2 : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * (y⁻¹ - 1) = 0)
    (hpgf : complexPgfResidual P π A2 A3 x y = 0)
    (hm : (π (0, 0)).toReal ≠ 0) :
    let m : ℂ := (π (0, 0)).toReal
    let u := x⁻¹ - 1
    let v := y⁻¹ - 1
    ((P.c : ℂ) * u - (P.s3 : ℂ) * v) * ((complexQueuePgf π x 0 - m) / m) +
      ((P.c : ℂ) * v - (P.s2 : ℂ) * u) * ((complexQueuePgf π 0 y - m) / m) -
      ((P.s2 : ℂ) * u + (P.s3 : ℂ) * v) = 0 := by
  let φ := complexArrivalPgf A2 x * complexArrivalPgf A3 y
  change φ ≠ 0 at hφ
  let m : ℂ := (π (0, 0)).toReal
  let u := x⁻¹ - 1
  let v := y⁻¹ - 1
  have hmC : m ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hprod : (x * y) ≠ 0 := mul_ne_zero hx hy
  have hden : φ * (x * y) ≠ 0 := mul_ne_zero hφ hprod
  have hU : (x * y) * u = y * (1 - x) := by
    dsimp only [u]
    field_simp [hx]
  have hV : (x * y) * v = x * (1 - y) := by
    dsimp only [v]
    field_simp [hy]
  have hK : x * y - φ * (x * y + (P.s2 : ℂ) * (y * (1 - x)) +
      (P.s3 : ℂ) * (x * (1 - y))) = 0 := by
    change φ⁻¹ - 1 - (P.s2 : ℂ) * u - (P.s3 : ℂ) * v = 0 at hzero
    have h := congrArg (φ * ·) hzero
    rw [mul_zero, mul_sub, mul_sub, mul_sub, mul_inv_cancel₀ hφ, mul_one] at h
    rw [← hU, ← hV]
    linear_combination (x * y) * h
  unfold complexPgfResidual at hpgf
  dsimp only at hpgf
  change (x * y - φ * (x * y + (P.s2 : ℂ) * (y * (1 - x)) +
      (P.s3 : ℂ) * (x * (1 - y)))) * complexQueuePgf π x y -
    φ * ((((P.c : ℂ) * (y * (1 - x)) - (P.s3 : ℂ) * (x * (1 - y))) *
      (complexQueuePgf π x 0 - m)) +
      ((P.c : ℂ) * (x * (1 - y)) - (P.s2 : ℂ) * (y * (1 - x))) *
        (complexQueuePgf π 0 y - m) -
      ((P.s2 : ℂ) * (y * (1 - x)) + (P.s3 : ℂ) * (x * (1 - y))) * m) = 0 at hpgf
  rw [hK, zero_mul, zero_sub, neg_eq_zero, ← hU, ← hV] at hpgf
  have hbc : ((P.c : ℂ) * u - (P.s3 : ℂ) * v) * (complexQueuePgf π x 0 - m) +
    ((P.c : ℂ) * v - (P.s2 : ℂ) * u) * (complexQueuePgf π 0 y - m) -
    ((P.s2 : ℂ) * u + (P.s3 : ℂ) * v) * m = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hden
    linear_combination hpgf
  change ((P.c : ℂ) * u - (P.s3 : ℂ) * v) * ((complexQueuePgf π x 0 - m) / m) +
    ((P.c : ℂ) * v - (P.s2 : ℂ) * u) * ((complexQueuePgf π 0 y - m) / m) -
    ((P.s2 : ℂ) * u + (P.s3 : ℂ) * v) = 0
  field_simp [hmC]
  linear_combination hbc

/-- On the nonsingular part of the actual kernel in the closed bidisk,
the normalized stationary boundary PGF equals the continuation formula
whenever its denominator is nonzero. -/
theorem aloha_stationary_kernel_boundary_quotient {P : Params3} (law : ArrivalLaw)
    (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hA2 : complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (hφ : arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y ≠ 0)
    (hker : kernelR P law x y = 0) (hm : (π (0, 0)).toReal ≠ 0)
    (hden : (P.c : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * (y⁻¹ - 1) ≠ 0) :
    let m : ℂ := (π (0, 0)).toReal
    let u := x⁻¹ - 1
    let v := y⁻¹ - 1
    (complexQueuePgf π x 0 - m) / m =
      (((P.s2 : ℂ) * u + (P.s3 : ℂ) * v) -
       ((P.c : ℂ) * v - (P.s2 : ℂ) * u) * ((complexQueuePgf π 0 y - m) / m)) /
        ((P.c : ℂ) * u - (P.s3 : ℂ) * v) := by
  have hφ' : complexArrivalPgf A2 x * complexArrivalPgf A3 y ≠ 0 := by
    rwa [hA2, hA3]
  have hk : (complexArrivalPgf A2 x * complexArrivalPgf A3 y)⁻¹ - 1 -
      (P.s2 : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * (y⁻¹ - 1) = 0 := by
    rw [hA2, hA3]
    exact hker
  have he := aloha_normalized_kernel_boundary hx0 hy0 hφ' hk
    (aloha_stationary_complex_pgf P π A2 A3 hinv hx hy) hm
  dsimp only at he ⊢
  apply (eq_div_iff hden).mpr
  linear_combination he

/-- On the actual upper kernel arc inside the closed unit bidisk, stationarity
implies the oblique identity for the normalized operational boundary PGF. The
arrival PGFs need agree with their model formulas only at the two arguments. -/
theorem aloha_stationary_oblique_on_unit_arc {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hdisc : P.discX law y < 0)
    (hx : ‖P.xPlusCurve law y‖ ≤ 1)
    (hA2 : complexArrivalPgf A2 (P.xPlusCurve law y) =
      arrivalPGF law P.lam2 (P.xPlusCurve law y))
    (hA3 : complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (hm : (π (0, 0)).toReal ≠ 0) :
    let x := P.xPlusCurve law y
    let m : ℂ := (π (0, 0)).toReal
    (P.bcCoeff x y * ((complexQueuePgf π x 0 - m) / m)).im = (P.bcRhs x y).im := by
  let x := P.xPlusCurve law y
  obtain ⟨hxim, hker, _⟩ := Params3.thm2_kernel_upper_arc hB1 law hy0 hy1 hdisc
  have hx0 : x ≠ 0 := fun h => by change 0 < x.im at hxim; simp [h] at hxim
  have hyN : ‖(y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    exact hy1.le
  have hpgf := aloha_stationary_complex_pgf P π A2 A3 hinv hx hyN
  have hφ : complexArrivalPgf A2 x * complexArrivalPgf A3 y ≠ 0 := by
    change complexArrivalPgf A2 (P.xPlusCurve law y) * complexArrivalPgf A3 y ≠ 0
    rw [hA2, hA3]
    exact kernel_arrival_product_ne law hxim hker
  have hzero : (complexArrivalPgf A2 x * complexArrivalPgf A3 y)⁻¹ - 1 -
      (P.s2 : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * ((y : ℂ)⁻¹ - 1) = 0 := by
    dsimp only [x]
    rw [hA2, hA3]
    exact hker
  have hbc := aloha_normalized_kernel_boundary hx0 (Complex.ofReal_ne_zero.mpr hy0.ne')
    hφ hzero hpgf hm
  have hre : ((stationaryQueuePGF π 0 y : ℝ) : ℂ) = complexQueuePgf π 0 y := by
    simp only [stationaryQueuePGF, complexQueuePgf, Complex.ofReal_tsum, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_zero]
  rw [← hre] at hbc
  let H3 : ℝ := (stationaryQueuePGF π 0 y - (π (0, 0)).toReal) / (π (0, 0)).toReal
  apply P.lemma2_part3_oblique_bc x hxim _ H3
  dsimp only [H3]
  push_cast
  exact hbc

private theorem complex_arrival_zero (A : PMF ℕ) :
    complexArrivalPgf A 0 = ((A 0).toReal : ℂ) := by
  unfold complexArrivalPgf complexPgf
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- A Bernoulli or geometric arrival law of mean below one has positive zero-arrival mass. -/
theorem aloha_model_arrival_empty_supported (A : PMF ℕ) (law : ArrivalLaw)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hA : complexArrivalPgf A 0 = arrivalPGF law lam 0) :
    0 ∈ A.support := by
  have hφ : arrivalPGF law lam 0 ≠ 0 := by
    cases law
    · simp only [arrivalPGF, mul_zero, add_zero]
      exact_mod_cast (sub_pos.mpr h1).ne'
    · have hp : (1 + lam) ≠ 0 := (add_pos zero_lt_one h0).ne'
      simp only [arrivalPGF, sub_zero, mul_one]
      apply inv_ne_zero
      exact_mod_cast hp
  rw [complex_arrival_zero] at hA
  have hA0 : (A 0).toReal ≠ 0 := by
    apply Complex.ofReal_ne_zero.mp
    rw [hA]
    exact hφ
  rw [PMF.mem_support_iff]
  intro hz
  exact hA0 (by simp [hz])

/-- The law of the arrivals on the closed disk also gives positive empty
mass, so the operational oblique identity does not require a separate
normalization hypothesis. -/
theorem aloha_stationary_model_oblique_on_unit_arc {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ z : ℂ, ‖z‖ ≤ 1 → complexArrivalPgf A2 z = arrivalPGF law P.lam2 z)
    (hA3 : ∀ z : ℂ, ‖z‖ ≤ 1 → complexArrivalPgf A3 z = arrivalPGF law P.lam3 z)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hdisc : P.discX law y < 0)
    (hx : ‖P.xPlusCurve law y‖ ≤ 1) :
    let x := P.xPlusCurve law y
    let m : ℂ := (π (0, 0)).toReal
    (P.bcCoeff x y * ((complexQueuePgf π x 0 - m) / m)).im = (P.bcRhs x y).im := by
  have hlam2 : P.lam2 < 1 := by linarith [P.lam2_add_lam3_lt_one hB1, P.hlam3_pos]
  have ha2 := aloha_model_arrival_empty_supported A2 law P.hlam2_pos hlam2 (hA2 0 (by simp))
  have ha3 := aloha_model_arrival_empty_supported A3 law P.hlam3_pos (P.lam3_lt_one hB1) (hA3 0 (by simp))
  have hπ := aloha_invariant_empty_mem_support P π A2 A3 hinv ha2 ha3
  have hm : (π (0, 0)).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((π.mem_support_iff _).mp hπ) (π.apply_ne_top _)).ne'
  have hyN : ‖(y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    exact hy1.le
  exact aloha_stationary_oblique_on_unit_arc hB1 law π A2 A3 hinv hy0 hy1 hdisc hx
    (hA2 _ hx) (hA3 _ hyN) hm

/-- The masses of a Bernoulli arrival count give the stated complex PGF. -/
theorem aloha_bernoulli_complex_arrival_pgf (A : PMF ℕ) (lam : ℝ)
    (h0 : (A 0).toReal = 1 - lam) (h1 : (A 1).toReal = lam)
    (hs : ∀ n : ℕ, 1 < n → A n = 0) (z : ℂ) :
    complexArrivalPgf A z = arrivalPGF .bernoulli lam z := by
  unfold complexArrivalPgf complexPgf
  rw [tsum_eq_sum (s := {0, 1})]
  · simp [arrivalPGF, h0, h1]
  · intro n hn
    have hn' : 1 < n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    simp [hs n hn']

/-- The geometric masses on the nonnegative integers give the manuscript
complex PGF throughout the closed unit disk. -/
theorem aloha_geometric_complex_arrival_pgf (A : PMF ℕ) {lam : ℝ}
    (h0 : 0 ≤ lam) (hm : ∀ n : ℕ, (A n).toReal = (1 + lam)⁻¹ * (lam / (1 + lam)) ^ n)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    complexArrivalPgf A z = arrivalPGF .geometric lam z := by
  have hp : 0 < 1 + lam := add_pos_of_pos_of_nonneg zero_lt_one h0
  let r : ℝ := lam / (1 + lam)
  let b : ℂ := ((1 + lam : ℝ)⁻¹ : ℝ)
  have hr0 : 0 ≤ r := div_nonneg h0 hp.le
  have hr1 : r < 1 := (div_lt_one hp).mpr (by linarith)
  have hn : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 hz).trans_lt hr1
  have hs := (hasSum_geometric_of_norm_lt_one hn).mul_left b
  have hSeries : complexArrivalPgf A z = b * (1 - (r : ℂ) * z)⁻¹ := by
    rw [← hs.tsum_eq]
    unfold complexArrivalPgf complexPgf
    refine tsum_congr fun n => ?_
    simp only [hm n, id_eq, mul_one, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, b, r, mul_assoc]
  have hden : 1 + (lam : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hfac : b * (1 - (r : ℂ) * z)⁻¹ = (1 + (lam : ℂ) * (1 - z))⁻¹ := by
    have he : (1 + (lam : ℂ)) * (1 - (r : ℂ) * z) = 1 + (lam : ℂ) * (1 - z) := by
      dsimp only [r]
      push_cast
      field_simp [hden]
      ring
    rw [← he, mul_inv_rev]
    dsimp only [b]
    push_cast
    exact mul_comm _ _
  exact hSeries.trans hfac

open Lean Elab Command in
run_cmd do
  for n in [``aloha_normalized_kernel_boundary, ``aloha_stationary_kernel_boundary_quotient, ``aloha_stationary_oblique_on_unit_arc, ``aloha_stationary_model_oblique_on_unit_arc,
      ``aloha_model_arrival_empty_supported,
      ``aloha_bernoulli_complex_arrival_pgf, ``aloha_geometric_complex_arrival_pgf] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
