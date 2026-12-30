import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.TiltedDivergences
import InfoTheory.Core.Channels
import InfoTheory.Known.Entropy
import InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport.LogBounds
import Lean.Util.CollectAxioms

/-! # Parameters of the actual binary erasure channel -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

/-- The repository's binary erasure channel expressed as a `BinaryDMC`. -/
def paperBEC (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) : BinaryDMC (Option Bool) where
  P0 := (InfoTheory.bec z hz₀ hz₁).trans false
  P1 := (InfoTheory.bec z hz₀ hz₁).trans true
  P0_nonneg := (InfoTheory.bec z hz₀ hz₁).nonneg false
  P1_nonneg := (InfoTheory.bec z hz₀ hz₁).nonneg true
  P0_sum := (InfoTheory.bec z hz₀ hz₁).sum_one false
  P1_sum := (InfoTheory.bec z hz₀ hz₁).sum_one true

@[simp] theorem paperBEC_trans {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (x : Bool) (y : Option Bool) :
    (paperBEC z hz₀ hz₁).trans x y = (InfoTheory.bec z hz₀ hz₁).trans x y := by
  cases x <;> rfl

/-- Swap the two unerased outputs and fix the erasure. -/
theorem paperBEC_isBISO {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    (paperBEC z hz₀ hz₁).IsBISO := by
  refine ⟨Equiv.swap (some false) (some true), ?_, ?_⟩
  · rintro (_ | x)
    · simp [Equiv.swap_apply_def]
    · cases x <;> simp
  · rintro (_ | x)
    · simp [Equiv.swap_apply_def, paperBEC, InfoTheory.bec]
    · cases x <;> simp [paperBEC, InfoTheory.bec]

@[simp] theorem paperBEC_zCoeff {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    (paperBEC z hz₀ hz₁).zCoeff = z := by
  simp [BinaryDMC.zCoeff, paperBEC, InfoTheory.bec, Fintype.sum_option,
    ← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg hz₀]

/-- Both moments in the triple-overlap exponent equal the erasure probability. -/
theorem paperBEC_momentA {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    (paperBEC z hz₀.le hz₁.le).momentA s = z := by
  have hs' : 1 - s ≠ 0 := (sub_pos.mpr hs₁).ne'
  have hzPow : z ^ (1 - s) * z ^ s = z := by
    rw [← Real.rpow_add hz₀, sub_add_cancel, Real.rpow_one]
  simp [BinaryDMC.momentA, Fintype.sum_option, paperBEC,
    InfoTheory.bec, Real.zero_rpow hs₀.ne', Real.zero_rpow hs', hzPow]

/-- Exact triple-overlap exponent of the binary erasure channel. -/
theorem paperBEC_kappa {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    (paperBEC z hz₀.le hz₁.le).kappaW = 1 / 2 := by
  unfold BinaryDMC.kappaW BinaryDMC.aW
  rw [paperBEC_momentA hz₀ hz₁ (s := 1 / 3) (by norm_num) (by norm_num),
    paperBEC_momentA hz₀ hz₁ (s := 2 / 3) (by norm_num) (by norm_num), max_self, paperBEC_zCoeff]
  have hzLog : log2 z < 0 := by simpa only [log2_one] using log2_lt_log2 hz₀ hz₁
  unfold bParam
  field_simp [hzLog.ne]; ring

/-- Exact critical rate obtained from the tilted mean of the actual BEC. -/
theorem paperBEC_tW {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    (paperBEC z hz₀.le hz₁.le).tW = (1 - z) / (1 + z) := by
  let W := paperBEC z hz₀.le hz₁.le
  have hZ : tiltedZ W = (1 + z) / 2 := by simp [tiltedZ, W]
  have hg0 : tiltedG W none = Real.sqrt z := by
    simp only [tiltedG, W, paperBEC, InfoTheory.bec]
    ring
  have hgn : tiltedG W (some false) = Real.sqrt (1 - z) / 2 := by
    simp [tiltedG, W, paperBEC, InfoTheory.bec]
  have hv0 : tiltedV W false none = tiltedQ W none := by
    rw [tiltedV, tiltedQ, hg0]
    simp [W, InfoTheory.bec, pow_two]
  have hv1 : tiltedV W false (some true) = 0 := by
    simp [tiltedV, W, InfoTheory.bec]
  have hvn : tiltedV W false (some false) = (1 - z) / (1 + z) := by
    have hs : Real.sqrt (1 - z) * Real.sqrt (1 - z) = 1 - z :=
      Real.mul_self_sqrt (sub_nonneg.mpr hz₁.le)
    calc
      _ = (Real.sqrt (1 - z) * Real.sqrt (1 - z) / 2) / ((1 + z) / 2) := by
        rw [tiltedV, hZ, hgn]
        simp only [paperBEC_trans, W, InfoTheory.bec, ite_true, mul_div_assoc]
      _ = _ := by
        rw [hs]
        field_simp [(by linarith : 1 + z ≠ 0)] <;> ring
  have hqn : tiltedQ W (some false) = (1 - z) / (2 * (1 + z)) := by
    rw [tiltedQ, hgn, hZ, div_pow, Real.sq_sqrt (sub_nonneg.mpr hz₁.le)]
    field_simp [(by linarith : 1 + z ≠ 0)] <;> ring
  have hratio : tiltedV W false (some false) / tiltedQ W (some false) = 2 := by
    rw [hvn, hqn]
    field_simp [(sub_pos.mpr hz₁).ne', (by linarith : 1 + z ≠ 0)] <;> ring
  have hmean := tilted_divergence_reference W (paperBEC_isBISO hz₀.le hz₁.le) false
  change W.tW = _
  rw [← hmean, Fintype.sum_option, Fintype.sum_bool, hratio]
  simp only [hv1, zero_mul, log2_two, mul_one, hvn, zero_add]
  have hq0 : 0 < tiltedQ W none := by
    rw [tiltedQ, hg0, hZ, Real.sq_sqrt hz₀.le]
    positivity
  rw [hv0, div_self hq0.ne', log2_one, mul_zero]
  simp

/-- The critical-rate comparison needed by general transfer follows for the BEC
from the elementary quadratic lower bound on binary entropy. -/
def paperBEC_alsan {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    AlsanExtremalityInput (paperBEC z hz₀.le hz₁.le) where
  biso := paperBEC_isBISO hz₀.le hz₁.le
  hz0 := by simpa only [paperBEC_zCoeff] using hz₀
  hz1 := by simpa only [paperBEC_zCoeff] using hz₁
  tW_ge_tBSC := by
    rw [paperBEC_zCoeff, paperBEC_tW hz₀ hz₁]
    let v := (1 - z) / (1 + z)
    let u := Real.sqrt v
    have hv₀ : 0 < v := div_pos (sub_pos.mpr hz₁) (by positivity)
    have hv₁ : v < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hu₀ : 0 < u := Real.sqrt_pos.mpr hv₀
    have hu_sq : u ^ 2 = v := Real.sq_sqrt hv₀.le
    have hu₁ : u < 1 := by
      dsimp [u]
      rw [Real.sqrt_lt' zero_lt_one]
      nlinarith
    have hEntropy :=
      InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport.four_mul_mul_one_sub_le_binaryEntropy
        (q := (1 - u) / 2) (by linarith) (by linarith)
    rw [InfoTheory.Known.binaryEntropy_eq_binEntropy (p := (1 - u) / 2)
      (by linarith) (by linarith)] at hEntropy
    change 4 * ((1 - u) / 2) * (1 - (1 - u) / 2) ≤ h2 ((1 - u) / 2) at hEntropy
    change 1 - h2 ((1 - u) / 2) ≤ v
    nlinarith only [hEntropy, hu_sq]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``paperBEC_trans, ``paperBEC_isBISO, ``paperBEC_zCoeff, ``paperBEC_momentA,
      ``paperBEC_kappa, ``paperBEC_tW, ``paperBEC_alsan] do
    let extra := (← collectAxioms decl).filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
