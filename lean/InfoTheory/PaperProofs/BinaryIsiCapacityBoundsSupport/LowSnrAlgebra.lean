import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar optimization for the explicit low-SNR dicode converse. -/

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

private theorem low_snr_factor_nonneg {s : ℝ} (hs : 0 < s) (hs_upper : s ≤ 1 / 16) :
    0 ≤ 1 - 24 * s ^ 2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs_upper) (show 0 ≤ 1 / 16 + s by positivity)]

/-- Equation (p-explicit-lower), from the scalar Padé rate and the energy bound on `S2`. -/
theorem low_snr_p_explicit_lower {s p S2 rate : ℝ} (hs : 0 < s) (hs_upper : s ≤ 1 / 16)
    (hp : 0 < p) (hp_upper : p < 2 * s) (hS : 1 / (3 * p) ≤ S2)
    (hrate : 2 * p * s ^ 2 + 4 * s ^ 4 * (S2 - p) ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) ≤
      2 * s ^ 2 - rate) :
    2 * p * s ^ 2 + 4 * s ^ 4 * (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2)) ≤
      2 * s ^ 2 - rate := by
  have hS0 : 0 < S2 := (show 0 < 1 / (3 * p) by positivity).trans_le hS
  have hSP : 1 ≤ 3 * p * S2 := by
    have h := (div_le_iff₀ (show 0 < 3 * p by positivity)).mp hS
    simpa only [mul_comm S2] using h
  have hD : 0 < S2 + 2 * s ^ 2 / (3 * p ^ 2) := by positivity
  have hq : 0 < 3 * (p + 2 * s ^ 2) := by positivity
  have hp2 : p ^ 2 ≤ 4 * s ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp_upper.le) (show 0 ≤ 2 * s + p by positivity)]
  have hnum : (1 - 24 * s ^ 2) * S2 ^ 2 ≤ (S2 - p) ^ 2 := by
    nlinarith only [sq_nonneg p,
      mul_le_mul_of_nonneg_left hSP (show 0 ≤ 2 * p * S2 by positivity),
      mul_le_mul_of_nonneg_right hp2 (sq_nonneg S2)]
  have hS_linear : S2 ≤ 3 * p * S2 ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hSP hS0.le]
  have hS_quadratic : 2 * s ^ 2 / (3 * p ^ 2) ≤ 6 * s ^ 2 * S2 ^ 2 := by
    rw [div_le_iff₀ (show 0 < 3 * p ^ 2 by positivity)]
    have hSP2 := mul_le_mul hSP hSP (show (0 : ℝ) ≤ 1 by norm_num)
      (show 0 ≤ 3 * p * S2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hSP2 (show 0 ≤ 2 * s ^ 2 by positivity)]
  have hratio : 1 / (3 * (p + 2 * s ^ 2)) ≤ S2 ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by
    rw [div_le_div_iff₀ hq hD, one_mul]
    calc
      _ ≤ 3 * p * S2 ^ 2 + 6 * s ^ 2 * S2 ^ 2 := add_le_add hS_linear hS_quadratic
      _ = _ := by ring
  have hfrac : (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2)) ≤
      (S2 - p) ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by
    calc
      _ = (1 - 24 * s ^ 2) * (1 / (3 * (p + 2 * s ^ 2))) := by rw [← mul_div_assoc, mul_one]
      _ ≤ (1 - 24 * s ^ 2) * (S2 ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2))) :=
        mul_le_mul_of_nonneg_left hratio (low_snr_factor_nonneg hs hs_upper)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hnum hD.le
  have hscaled := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 4 * s ^ 4 by positivity)
  rw [← mul_div_assoc, ← mul_div_assoc] at hscaled
  exact (add_le_add (le_refl (2 * p * s ^ 2)) hscaled).trans hrate

private theorem low_snr_gap_of_optimized_rate {s p rate : ℝ} (hs : 0 < s)
    (hs_upper : s ≤ 1 / 16) (hp : 0 < p)
    (hgap : 2 * p * s ^ 2 + 4 * s ^ 4 * (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2)) ≤
      2 * s ^ 2 - rate) :
    4 * Real.sqrt (2 / 3) * s ^ 3 - 4 * s ^ 4 - 96 * Real.sqrt (2 / 3) * s ^ 5 ≤
      2 * s ^ 2 - rate := by
  let k := Real.sqrt (2 / 3)
  let q := p + 2 * s ^ 2
  have hk2 : k ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hq : 0 < q := by dsimp [q]; positivity
  have hamgm : 4 * k * s ^ 3 ≤ 2 * q * s ^ 2 + 4 * s ^ 4 / (3 * q) := by
    have hsq : 4 * k * s ^ 3 - 2 * q * s ^ 2 ≤ 4 * s ^ 4 / (3 * q) := by
      rw [le_div_iff₀ (show 0 < 3 * q by positivity)]
      nlinarith only [mul_nonneg (show 0 ≤ 6 * s ^ 2 by positivity) (sq_nonneg (q - k * s)),
        congrArg (fun x : ℝ => 6 * s ^ 4 * x) hk2]
    linarith only [hsq]
  have hrearrange : 2 * p * s ^ 2 + 4 * s ^ 4 * (1 - 24 * s ^ 2) / (3 * q) =
      (1 - 24 * s ^ 2) * (2 * q * s ^ 2 + 4 * s ^ 4 / (3 * q)) +
        48 * p * s ^ 4 - 4 * (1 - 24 * s ^ 2) * s ^ 4 := by
    rw [mul_comm (4 * s ^ 4) (1 - 24 * s ^ 2), mul_div_assoc]
    dsimp only [q]
    ring
  change 2 * p * s ^ 2 + 4 * s ^ 4 * (1 - 24 * s ^ 2) / (3 * q) ≤ 2 * s ^ 2 - rate at hgap
  rw [hrearrange] at hgap
  have hscaled := mul_le_mul_of_nonneg_left hamgm (low_snr_factor_nonneg hs hs_upper)
  change 4 * k * s ^ 3 - 4 * s ^ 4 - 96 * k * s ^ 5 ≤ 2 * s ^ 2 - rate
  nlinarith only [hgap, hscaled, (show 0 ≤ 48 * p * s ^ 4 by positivity),
    (show 0 ≤ (96 : ℝ) * s ^ 6 by positivity)]

/-- The explicit dicode upper bound, conditional on the scalar rate premises in the three cases. -/
theorem low_snr_bound_of_scalar_rate {s p rate : ℝ} (hs : 0 < s) (hs_upper : s ≤ 1 / 16)
    (hp : 0 ≤ p) (hzero : p = 0 → rate = 0) (hlinear : rate ≤ 2 * s ^ 2 * (1 - p))
    (hsmall : 0 < p → p < 2 * s → ∃ S2 : ℝ, 1 / (3 * p) ≤ S2 ∧
      2 * p * s ^ 2 + 4 * s ^ 4 * (S2 - p) ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) ≤
        2 * s ^ 2 - rate) :
    rate ≤ 2 * s ^ 2 - 4 * Real.sqrt (2 / 3) * s ^ 3 + 4 * s ^ 4 +
      96 * Real.sqrt (2 / 3) * s ^ 5 := by
  let k := Real.sqrt (2 / 3)
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk1 : k ≤ 1 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  have hSimple : 4 * k * s ^ 3 - 4 * s ^ 4 - 96 * k * s ^ 5 ≤ 4 * s ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hk1 (show 0 ≤ 4 * s ^ 3 by positivity),
      (show 0 ≤ 4 * s ^ 4 by positivity), (show 0 ≤ 96 * k * s ^ 5 by positivity)]
  have hgap : 4 * k * s ^ 3 - 4 * s ^ 4 - 96 * k * s ^ 5 ≤ 2 * s ^ 2 - rate := by
    by_cases hp0 : p = 0
    · apply hSimple.trans
      rw [hzero hp0]
      nlinarith only [mul_nonneg (show 0 ≤ 2 - 4 * s by linarith only [hs_upper]) (sq_nonneg s)]
    by_cases hlarge : 2 * s ≤ p
    · apply hSimple.trans
      nlinarith only [hlinear, mul_le_mul_of_nonneg_right hlarge (show 0 ≤ 2 * s ^ 2 by positivity)]
    · have hp_pos := lt_of_le_of_ne hp (Ne.symm hp0)
      have hp_upper := lt_of_not_ge hlarge
      obtain ⟨S2, hS, hpade⟩ := hsmall hp_pos hp_upper
      exact low_snr_gap_of_optimized_rate hs hs_upper hp_pos
        (low_snr_p_explicit_lower hs hs_upper hp_pos hp_upper hS hpade)
  change rate ≤ 2 * s ^ 2 - 4 * k * s ^ 3 + 4 * s ^ 4 + 96 * k * s ^ 5
  linarith only [hgap]

open Lean Elab Command in
run_cmd do
  for n in [``low_snr_p_explicit_lower, ``low_snr_bound_of_scalar_rate] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
