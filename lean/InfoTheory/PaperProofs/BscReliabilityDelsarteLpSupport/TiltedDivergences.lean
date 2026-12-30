import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Lean.Util.CollectAxioms

/-!
# Tilted BISO divergences

The auxiliary laws are the printed `Q = g²/Z` and
`V(· | x) = √(W(· | x)) g/Z`. Differentiating the actual Gallager
function at one gives the reference divergence. The two pointwise
log-likelihood ratios then add to the cutoff-rate contribution.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Filter Set
open scoped Topology

/-- The average square-root likelihood. -/
def tiltedG {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (y : Y) : ℝ :=
  (Real.sqrt (W.P0 y) + Real.sqrt (W.P1 y)) / 2

/-- The Gallager normalizer at one. -/
def tiltedZ {Y : Type*} [Fintype Y] (W : BinaryDMC Y) : ℝ := (1 + W.zCoeff) / 2

/-- The tilted reference output law. -/
def tiltedQ {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (y : Y) : ℝ :=
  tiltedG W y ^ 2 / tiltedZ W

/-- The tilted channel's conditional output law. -/
def tiltedV {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (x : Bool) (y : Y) : ℝ :=
  Real.sqrt (W.trans x y) * tiltedG W y / tiltedZ W

variable {Y : Type*} [Fintype Y]

private lemma trans_nonneg_tilted (W : BinaryDMC Y) (x : Bool) (y : Y) :
    0 ≤ W.trans x y := by
  cases x <;> simp [BinaryDMC.trans, W.P0_nonneg, W.P1_nonneg]

private lemma tiltedG_nonneg (W : BinaryDMC Y) (y : Y) : 0 ≤ tiltedG W y := by
  unfold tiltedG
  positivity

theorem tiltedZ_pos (W : BinaryDMC Y) : 0 < tiltedZ W := by
  have hz : 0 ≤ W.zCoeff :=
    Finset.sum_nonneg fun y _ => Real.sqrt_nonneg (W.P0 y * W.P1 y)
  unfold tiltedZ
  positivity

/-- The normalizer equals the sum of the squared average likelihoods. -/
theorem tiltedG_sq_sum (W : BinaryDMC Y) : ∑ y, tiltedG W y ^ 2 = tiltedZ W := by
  have hterm (y : Y) :
      tiltedG W y ^ 2 = (W.P0 y + W.P1 y + 2 * Real.sqrt (W.P0 y * W.P1 y)) / 4 := by
    unfold tiltedG
    rw [div_pow, add_sq, Real.sq_sqrt (W.P0_nonneg y), Real.sq_sqrt (W.P1_nonneg y),
      Real.sqrt_mul (W.P0_nonneg y)]
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, W.P0_sum, W.P1_sum,
    ← Finset.mul_sum]
  unfold tiltedZ BinaryDMC.zCoeff
  ring

theorem tiltedQ_nonneg (W : BinaryDMC Y) (y : Y) : 0 ≤ tiltedQ W y :=
  div_nonneg (sq_nonneg _) (tiltedZ_pos W).le

theorem tiltedV_nonneg (W : BinaryDMC Y) (x : Bool) (y : Y) : 0 ≤ tiltedV W x y :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (tiltedG_nonneg W y)) (tiltedZ_pos W).le

theorem tiltedQ_sum (W : BinaryDMC Y) : ∑ y, tiltedQ W y = 1 := by
  simp_rw [tiltedQ, ← Finset.sum_div, tiltedG_sq_sum, div_self (tiltedZ_pos W).ne']

theorem tiltedV_sum (W : BinaryDMC Y) (x : Bool) : ∑ y, tiltedV W x y = 1 := by
  have hZ := tiltedZ_pos W
  unfold tiltedZ at hZ
  exact tilted_channel_row_sum W (by linarith) x

private lemma tiltedG_pos_of_trans_pos (W : BinaryDMC Y) {x : Bool} {y : Y}
    (hp : 0 < W.trans x y) : 0 < tiltedG W y := by
  cases x
  · have hs := Real.sqrt_pos.mpr (show 0 < W.P0 y from hp)
    unfold tiltedG
    linarith [Real.sqrt_nonneg (W.P1 y)]
  · have hs := Real.sqrt_pos.mpr (show 0 < W.P1 y from hp)
    unfold tiltedG
    linarith [Real.sqrt_nonneg (W.P0 y)]

/-- The tilt preserves the support of each input row. -/
theorem tiltedV_pos_iff (W : BinaryDMC Y) (x : Bool) (y : Y) :
    0 < tiltedV W x y ↔ 0 < W.trans x y := by
  constructor
  · intro h
    by_contra! h'
    have hp : W.trans x y = 0 := le_antisymm h' (trans_nonneg_tilted W x y)
    simp [tiltedV, hp] at h
  · intro hp
    exact div_pos (mul_pos (Real.sqrt_pos.mpr hp) (tiltedG_pos_of_trans_pos W hp)) (tiltedZ_pos W)

theorem tiltedQ_pos_of_tiltedV_pos (W : BinaryDMC Y) {x : Bool} {y : Y}
    (h : 0 < tiltedV W x y) : 0 < tiltedQ W y :=
  div_pos (sq_pos_of_pos (tiltedG_pos_of_trans_pos W ((tiltedV_pos_iff W x y).mp h))) (tiltedZ_pos W)

private def gallagerBase (W : BinaryDMC Y) (y : Y) (ρ : ℝ) : ℝ :=
  (1 / 2) * (W.P0 y) ^ (1 / (1 + ρ)) + (1 / 2) * (W.P1 y) ^ (1 / (1 + ρ))

private def gallagerSum (W : BinaryDMC Y) (ρ : ℝ) : ℝ :=
  ∑ y, gallagerBase W y ρ ^ (1 + ρ)

private def rootLogSum (W : BinaryDMC Y) (y : Y) : ℝ :=
  Real.sqrt (W.P0 y) * Real.log (W.P0 y) + Real.sqrt (W.P1 y) * Real.log (W.P1 y)

private def gallagerSlope (W : BinaryDMC Y) (y : Y) : ℝ :=
  tiltedG W y ^ 2 * Real.log (tiltedG W y) - (tiltedG W y / 4) * rootLogSum W y

private lemma gallagerBase_one (W : BinaryDMC Y) (y : Y) :
    gallagerBase W y 1 = tiltedG W y := by
  simp only [gallagerBase, tiltedG, show (1 : ℝ) + 1 = 2 by norm_num, ← Real.sqrt_eq_rpow]
  ring

private lemma gallagerSum_one (W : BinaryDMC Y) : gallagerSum W 1 = tiltedZ W := by
  simp only [gallagerSum, gallagerBase_one, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.rpow_two, tiltedG_sq_sum]

private lemma gallager_add_one_deriv : HasDerivAt (fun ρ : ℝ => 1 + ρ) 1 1 :=
  (hasDerivAt_id (1 : ℝ)).const_add 1

private lemma gallager_normalizing_power_deriv :
    HasDerivAt (fun ρ : ℝ => 1 / (1 + ρ)) (-1 / 4) 1 := by
  have h := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_div gallager_add_one_deriv
    (by norm_num : (1 : ℝ) + 1 ≠ 0)
  exact h.congr_deriv (by norm_num)

private lemma gallager_inner_power_deriv {p : ℝ} (hp : 0 ≤ p) :
    HasDerivAt (fun ρ : ℝ => p ^ (1 / (1 + ρ))) (-(Real.sqrt p * Real.log p) / 4) 1 := by
  rcases hp.eq_or_lt with hp₀ | hpPos
  · subst p
    have hzero : (fun ρ : ℝ => (0 : ℝ) ^ (1 / (1 + ρ))) =ᶠ[𝓝 1] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num)] with ρ hρ
      exact Real.zero_rpow (div_ne_zero one_ne_zero (by
        change -1 < ρ at hρ
        linarith))
    simpa using (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
  · refine (gallager_normalizing_power_deriv.const_rpow hpPos).congr_deriv ?_
    rw [show (1 : ℝ) + 1 = 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring

private lemma gallager_summand_deriv (W : BinaryDMC Y) (y : Y) :
    HasDerivAt (fun ρ : ℝ => gallagerBase W y ρ ^ (1 + ρ)) (gallagerSlope W y) 1 := by
  by_cases hg : 0 < tiltedG W y
  · have h0 := (gallager_inner_power_deriv (W.P0_nonneg y)).const_mul (1 / 2 : ℝ)
    have h1 := (gallager_inner_power_deriv (W.P1_nonneg y)).const_mul (1 / 2 : ℝ)
    have hb : HasDerivAt (gallagerBase W y) (-(rootLogSum W y) / 8) 1 :=
      (h0.fun_add h1).congr_deriv (by unfold rootLogSum; ring)
    have hbPos : 0 < gallagerBase W y 1 := by rw [gallagerBase_one]; exact hg
    refine (hb.rpow gallager_add_one_deriv hbPos).congr_deriv ?_
    rw [gallagerBase_one]
    unfold gallagerSlope
    norm_num [Real.rpow_one, Real.rpow_two]
    ring
  · have hg₀ : tiltedG W y = 0 := le_antisymm (le_of_not_gt hg) (tiltedG_nonneg W y)
    have hRoots := hg₀
    unfold tiltedG at hRoots
    have hp₀ : Real.sqrt (W.P0 y) = 0 := by linarith [Real.sqrt_nonneg (W.P0 y), Real.sqrt_nonneg (W.P1 y)]
    have hp₁ : Real.sqrt (W.P1 y) = 0 := by linarith [Real.sqrt_nonneg (W.P0 y), Real.sqrt_nonneg (W.P1 y)]
    have hp : W.P0 y = 0 := by rw [← Real.sq_sqrt (W.P0_nonneg y), hp₀]; norm_num
    have hq : W.P1 y = 0 := by rw [← Real.sq_sqrt (W.P1_nonneg y), hp₁]; norm_num
    have hzero : (fun ρ : ℝ => gallagerBase W y ρ ^ (1 + ρ)) =ᶠ[𝓝 1] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num)] with ρ hρ
      have hden : 1 + ρ ≠ 0 := by
        change -1 < ρ at hρ
        linarith
      change gallagerBase W y ρ ^ (1 + ρ) = 0
      unfold gallagerBase
      rw [hp, hq, Real.zero_rpow (div_ne_zero one_ne_zero hden)]
      simp only [mul_zero, zero_add, Real.zero_rpow hden]
    simpa [gallagerSlope, hg₀] using (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero

private lemma tW_eq_gallagerSlope (W : BinaryDMC Y) :
    W.tW = -(∑ y, gallagerSlope W y) / (tiltedZ W * Real.log 2) := by
  have hSum : HasDerivAt (gallagerSum W) (∑ y, gallagerSlope W y) 1 := by
    unfold gallagerSum
    exact HasDerivAt.fun_sum fun y _ => gallager_summand_deriv W y
  have hZ : gallagerSum W 1 ≠ 0 := by rw [gallagerSum_one]; exact (tiltedZ_pos W).ne'
  have hE : HasDerivAt W.E0 (-(∑ y, gallagerSlope W y) / (tiltedZ W * Real.log 2)) 1 := by
    change HasDerivAt (fun ρ => -(Real.log (gallagerSum W ρ) / Real.log 2)) _ _
    refine ((hSum.log hZ).div_const (Real.log 2)).neg.congr_deriv ?_
    rw [gallagerSum_one]
    field_simp [(tiltedZ_pos W).ne', log2_pos_log2.ne']
  exact hE.deriv

private lemma tiltedV_div_tiltedQ (W : BinaryDMC Y) (x : Bool) (y : Y)
    (hG : 0 < tiltedG W y) :
    tiltedV W x y / tiltedQ W y = Real.sqrt (W.trans x y) / tiltedG W y := by
  unfold tiltedV tiltedQ
  field_simp [(tiltedZ_pos W).ne', hG.ne']

private lemma tilted_reference_log_term (W : BinaryDMC Y) (x : Bool) (y : Y) :
    tiltedV W x y * Real.log (tiltedV W x y / tiltedQ W y) =
      (tiltedG W y / tiltedZ W) *
        (Real.sqrt (W.trans x y) * (Real.log (W.trans x y) / 2 - Real.log (tiltedG W y))) := by
  rcases (trans_nonneg_tilted W x y).eq_or_lt with hp₀ | hpPos
  · simp [tiltedV, ← hp₀]
  · have hG := tiltedG_pos_of_trans_pos W hpPos
    have hs := Real.sqrt_pos.mpr hpPos
    have hLog : Real.log (Real.sqrt (W.trans x y)) = Real.log (W.trans x y) / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hpPos]
      ring
    rw [tiltedV_div_tiltedQ W x y hG, Real.log_div hs.ne' hG.ne', hLog]
    unfold tiltedV
    ring

private lemma tilted_reference_terms (W : BinaryDMC Y) (y : Y) :
    tiltedV W false y * log2 (tiltedV W false y / tiltedQ W y) +
        tiltedV W true y * log2 (tiltedV W true y / tiltedQ W y) =
      (-2) * gallagerSlope W y / (tiltedZ W * Real.log 2) := by
  simp only [log2, ← mul_div_assoc, tilted_reference_log_term, BinaryDMC.trans,
    Bool.false_eq_true, ↓reduceIte]
  unfold gallagerSlope rootLogSum
  field_simp [(tiltedZ_pos W).ne', log2_pos_log2.ne']
  unfold tiltedG
  ring

private lemma tilted_reference_means_eq (W : BinaryDMC Y) (hW : W.IsBISO) :
    (∑ y, tiltedV W false y * log2 (tiltedV W false y / tiltedQ W y)) =
      ∑ y, tiltedV W true y * log2 (tiltedV W true y / tiltedQ W y) := by
  obtain ⟨σ, hInv, hSwap⟩ := hW
  have hSwap' (y : Y) : W.P1 (σ y) = W.P0 y := by rw [← hSwap, hInv]
  have hG (y : Y) : tiltedG W (σ y) = tiltedG W y := by
    simp [tiltedG, hSwap, hSwap', add_comm]
  have hQ (y : Y) : tiltedQ W (σ y) = tiltedQ W y := by simp [tiltedQ, hG]
  have hV (y : Y) : tiltedV W false (σ y) = tiltedV W true y := by
    simp [tiltedV, BinaryDMC.trans, hG, hSwap]
  calc
    _ = ∑ y, tiltedV W false (σ y) * log2 (tiltedV W false (σ y) / tiltedQ W (σ y)) :=
      (Equiv.sum_comp σ fun y => tiltedV W false y * log2 (tiltedV W false y / tiltedQ W y)).symm
    _ = _ := by simp only [hQ, hV]

/-- Both tilted input rows have the printed reference divergence `E₀'(1,W)`. -/
theorem tilted_divergence_reference (W : BinaryDMC Y) (hW : W.IsBISO) (x : Bool) :
    (∑ y, tiltedV W x y * log2 (tiltedV W x y / tiltedQ W y)) = W.tW := by
  let D (x : Bool) := ∑ y, tiltedV W x y * log2 (tiltedV W x y / tiltedQ W y)
  have hEq : D false = D true := tilted_reference_means_eq W hW
  have hSum : D false + D true = 2 * W.tW := by
    change (∑ y, tiltedV W false y * log2 (tiltedV W false y / tiltedQ W y)) +
      (∑ y, tiltedV W true y * log2 (tiltedV W true y / tiltedQ W y)) = _
    rw [← Finset.sum_add_distrib]
    simp_rw [tilted_reference_terms]
    rw [← Finset.sum_div, ← Finset.mul_sum, tW_eq_gallagerSlope]
    ring
  change D x = W.tW
  cases x <;> linarith

/-- A BISO channel with overlapping rows has critical rate strictly below one. -/
theorem tilted_tW_lt_one (W : BinaryDMC Y) (hW : W.IsBISO) (hz : 0 < W.zCoeff) : W.tW < 1 := by
  have hex : ∃ y, 0 < Real.sqrt (W.P0 y * W.P1 y) := by
    by_contra! h
    have hz₀ : W.zCoeff = 0 :=
      Finset.sum_eq_zero fun y _ => le_antisymm (h y) (Real.sqrt_nonneg _)
    exact hz.ne' hz₀
  obtain ⟨y₀, hy₀⟩ := hex
  have hpp := Real.sqrt_pos.mp hy₀
  have hp₀ := pos_of_mul_pos_left hpp (W.P1_nonneg y₀)
  have hp₁ := pos_of_mul_pos_right hpp (W.P0_nonneg y₀)
  have hterm (y : Y) :
      tiltedV W false y * log2 (tiltedV W false y / tiltedQ W y) ≤ tiltedV W false y := by
    rcases (tiltedV_nonneg W false y).eq_or_lt with hv₀ | hv
    · simp [← hv₀]
    · have hp : 0 < W.P0 y := (tiltedV_pos_iff W false y).mp hv
      have hG := tiltedG_pos_of_trans_pos W (x := false) hp
      have hQ := tiltedQ_pos_of_tiltedV_pos W hv
      have hRatio : tiltedV W false y / tiltedQ W y ≤ 2 := by
        rw [tiltedV_div_tiltedQ W false y hG, div_le_iff₀ hG]
        change Real.sqrt (W.P0 y) ≤ 2 * tiltedG W y
        unfold tiltedG
        linarith [Real.sqrt_nonneg (W.P1 y)]
      have hlog := log2_le_log2 (div_pos hv hQ) hRatio
      rw [log2_two] at hlog
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog hv.le
  have hStrict :
      tiltedV W false y₀ * log2 (tiltedV W false y₀ / tiltedQ W y₀) < tiltedV W false y₀ := by
    have hv : 0 < tiltedV W false y₀ := (tiltedV_pos_iff W false y₀).mpr hp₀
    have hQ := tiltedQ_pos_of_tiltedV_pos W hv
    have hG := tiltedG_pos_of_trans_pos W (x := false) hp₀
    have hRatio : tiltedV W false y₀ / tiltedQ W y₀ < 2 := by
      rw [tiltedV_div_tiltedQ W false y₀ hG, div_lt_iff₀ hG]
      change Real.sqrt (W.P0 y₀) < 2 * tiltedG W y₀
      unfold tiltedG
      linarith [Real.sqrt_pos.mpr hp₁]
    have hlog := log2_lt_log2 (div_pos hv hQ) hRatio
    rw [log2_two] at hlog
    simpa only [mul_one] using mul_lt_mul_of_pos_left hlog hv
  calc
    W.tW = ∑ y, tiltedV W false y * log2 (tiltedV W false y / tiltedQ W y) :=
      (tilted_divergence_reference W hW false).symm
    _ < ∑ y, tiltedV W false y :=
      Finset.sum_lt_sum (fun y _ => hterm y) ⟨y₀, Finset.mem_univ y₀, hStrict⟩
    _ = 1 := tiltedV_sum W false

private lemma tiltedV_sq (W : BinaryDMC Y) (x : Bool) (y : Y) :
    tiltedV W x y ^ 2 = W.trans x y * tiltedQ W y / tiltedZ W := by
  unfold tiltedV tiltedQ
  rw [div_pow, mul_pow, Real.sq_sqrt (trans_nonneg_tilted W x y)]
  field_simp [(tiltedZ_pos W).ne']

private lemma tilted_log_ratios_add (W : BinaryDMC Y) (x : Bool) (y : Y) :
    tiltedV W x y * log2 (tiltedV W x y / W.trans x y) +
        tiltedV W x y * log2 (tiltedV W x y / tiltedQ W y) =
      tiltedV W x y * log2 (1 / tiltedZ W) := by
  rcases (tiltedV_nonneg W x y).eq_or_lt with hv₀ | hv
  · simp [← hv₀]
  · have hp := (tiltedV_pos_iff W x y).mp hv
    have hq := tiltedQ_pos_of_tiltedV_pos W hv
    have hZ := tiltedZ_pos W
    have hRatio : (tiltedV W x y / W.trans x y) * (tiltedV W x y / tiltedQ W y) =
        1 / tiltedZ W := by
      rw [div_mul_div_comm, ← pow_two, tiltedV_sq]
      field_simp [hp.ne', hq.ne', hZ.ne']
    rw [← mul_add, ← log2_mul (div_ne_zero hv.ne' hp.ne') (div_ne_zero hv.ne' hq.ne'), hRatio]

/-- The tilt's divergence from its original row is the cutoff rate minus the
actual Gallager derivative. Terms with zero tilted mass contribute zero. -/
theorem tilted_divergence_original (W : BinaryDMC Y) (hW : W.IsBISO) (x : Bool) :
    (∑ y, tiltedV W x y * log2 (tiltedV W x y / W.trans x y)) =
      aParam W.zCoeff - W.tW := by
  have hZ : 1 + W.zCoeff ≠ 0 := by
    have ht := tiltedZ_pos W
    unfold tiltedZ at ht
    exact (by linarith : 0 < 1 + W.zCoeff).ne'
  have ha : log2 (1 / tiltedZ W) = aParam W.zCoeff := by
    unfold tiltedZ aParam
    rw [one_div, log2_inv, log2_div hZ (by norm_num), log2_two]
    ring
  have hSum : (∑ y, tiltedV W x y * log2 (tiltedV W x y / W.trans x y)) +
      (∑ y, tiltedV W x y * log2 (tiltedV W x y / tiltedQ W y)) = aParam W.zCoeff := by
    rw [← Finset.sum_add_distrib]
    simp_rw [tilted_log_ratios_add]
    rw [← Finset.sum_mul, tiltedV_sum, one_mul, ha]
  rw [tilted_divergence_reference W hW x] at hSum
  linarith

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``tiltedZ_pos, ``tiltedG_sq_sum, ``tiltedQ_nonneg, ``tiltedV_nonneg, ``tiltedQ_sum,
      ``tiltedV_sum, ``tiltedV_pos_iff, ``tiltedQ_pos_of_tiltedV_pos,
      ``tilted_divergence_reference, ``tilted_divergence_original, ``tilted_tW_lt_one] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
