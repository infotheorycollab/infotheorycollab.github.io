import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.CitedInputs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field

/-!
# Theorem 5 (Self-Contained Subcritical Transfer for Matched BISO Channels)
# and Appendix B (Tilted Straight-Line Transfer & Exact Monotonicity)

Formalizes:
- `t_bsc_gt_half_az`: `a_z / 2 < t_BSC(z)` for all `z ∈ (0, 1)`, hence `s ≤ (1 - κ_W) a_z → s < t_W`.
- `biso_transfer_general`: Theorem 5(1) — exact transfer `E_±(W, R) = F_±(z, R)` on `(0, t_W]`
  and `E_±(W, R) = a_z - R` on `[s, t_W]`.
- Appendix B, Lemma `lem:tilted_sl`: `tilted_channel_row_sum`, `tilted_sl_interpolation`.
- Appendix B, Lemma `lem:monotonicity`:
  - `kappa_bsc_v_strictMono` & `kappa_bsc_strict_anti`: strict monotonicity of `κ_BSC(z)`.
  - `R1_div_az_strict_anti`: strict monotonicity of `R₁(z) / a_z`.
  - `f_third_concave_deriv` & `kappa_biso_le_bsc_mixture`: concavity of `f_{1/3}(z)` and
    `κ_W ≤ κ_BSC(z)` for BISO mixtures.
- Theorem 5(2): `biso_transfer_unique_root_transfer` — strict monotonicity implies any certified
  sign point `z₀` propagates to all `z ∈ [z₀, 1)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Real Finset Filter Topology

/-! ### Auxiliary Hyperbolic Identities -/

lemma sinh_three_mul (w : ℝ) : Real.sinh (3 * w) = 3 * Real.sinh w + 4 * Real.sinh w ^ 3 := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp (3 * w) = Real.exp w ^ 3 := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h2 : Real.exp (-(3 * w)) = Real.exp (-w) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2]
  linear_combination (3 / 2) * (Real.exp w - Real.exp (-w)) * h3

lemma cosh_three_mul (w : ℝ) : Real.cosh (3 * w) = 4 * Real.cosh w ^ 3 - 3 * Real.cosh w := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (3 * w) = Real.exp w ^ 3 := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h2 : Real.exp (-(3 * w)) = Real.exp (-w) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2]
  linear_combination -(3 / 2) * (Real.exp w + Real.exp (-w)) * h3

lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  linarith

lemma cosh_arcosh {x : ℝ} (hx : 1 ≤ x) : Real.cosh (arcosh x) = x := by
  unfold arcosh
  have h1 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hprod : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
    nlinarith [Real.sq_sqrt h1]
  have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
    field_simp [hpos.ne']; linarith
  rw [hinv]
  ring

lemma arcosh_pos {x : ℝ} (hx : 1 < x) : 0 < arcosh x := by
  unfold arcosh
  apply Real.log_pos
  have hpos : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

lemma arcosh_strictMono : StrictMonoOn arcosh (Set.Ici 1) := by
  intro x hx y hy hxy
  unfold arcosh
  have hx1 : 1 ≤ x := hx
  have hy1 : 1 ≤ y := hy
  have hpx : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  apply Real.log_lt_log hpx
  have hsq : Real.sqrt (x ^ 2 - 1) < Real.sqrt (y ^ 2 - 1) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  linarith

/-! ### Theorem 5(1): `a_z / 2 < t_BSC(z) ≤ t_W` and General Transfer -/

/-- Elementary inequality: for `t ∈ (0, 1)`, `-log(1 - t) < t / (1 - t)`. -/
lemma neg_log_one_sub_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    -Real.log (1 - t) < t / (1 - t) := by
  have h1t : 0 < 1 - t := by linarith
  have hinv : (1 - t)⁻¹ ≠ 1 := by
    intro h
    have : 1 - t = 1 := inv_eq_one.mp h
    linarith
  have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1t) hinv
  rw [Real.log_inv] at hlt
  have heq : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1t.ne']; ring
  linarith

/-- Elementary inequality: for `u ∈ (0, 1)`, `u² / (2 log 2) < 1 - h₂((1 - u) / 2)`. -/
lemma one_sub_h2_gt_sq_div {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u ^ 2 / (2 * Real.log 2) < 1 - h2 ((1 - u) / 2) := by
  let g : ℝ → ℝ := fun x => (1 - h2 ((1 - x) / 2)) * Real.log 2 - x ^ 2 / 2
  have hg0 : g 0 = 0 := by
    simp only [g, sub_zero, h2_half, sub_self, zero_mul, zero_pow two_ne_zero, zero_div, sub_zero]
  have hderiv_g : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((1 / 2) * Real.log ((1 + x) / (1 - x)) - x) x := by
    intro x hx
    have hx0 : 0 < (1 - x) / 2 := by linarith [hx.2]
    have hx1 : (1 - x) / 2 < 1 := by linarith [hx.1]
    have hlin : HasDerivAt (fun t => (1 - t) / 2) (-1 / 2) x := by
      have := ((hasDerivAt_id x).const_sub (1 : ℝ)).div_const 2
      exact this.congr_deriv (by ring)
    have hh2 : HasDerivAt (fun t => h2 ((1 - t) / 2))
        (log2 ((1 - (1 - x) / 2) / ((1 - x) / 2)) * (-1 / 2)) x :=
      HasDerivAt.comp x (hasDerivAt_h2 hx0 hx1) hlin
    have h1sub : HasDerivAt (fun t => (1 - h2 ((1 - t) / 2)) * Real.log 2)
        (-(log2 ((1 - (1 - x) / 2) / ((1 - x) / 2)) * (-1 / 2)) * Real.log 2) x :=
      (hh2.const_sub 1).mul_const (Real.log 2)
    have hsq : HasDerivAt (fun t => t ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      exact this.congr_deriv (by ring)
    have hcomb := h1sub.sub hsq
    refine hcomb.congr_deriv ?_
    have hrat : (1 - (1 - x) / 2) / ((1 - x) / 2) = (1 + x) / (1 - x) := by
      field_simp [(by linarith [hx.2] : 1 - x ≠ 0)]; ring
    rw [hrat, log2]
    field_simp [log2_pos_log2.ne']
  -- Show `x < (1/2) log((1 + x)/(1 - x))` on `(0, 1)`
  have hderiv_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 < (1 / 2) * Real.log ((1 + x) / (1 - x)) - x := by
    intro x hx
    let φ : ℝ → ℝ := fun t => (1 / 2) * Real.log ((1 + t) / (1 - t)) - t
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ (t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hnum : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      have hden : HasDerivAt (fun s => 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      have hdiv : HasDerivAt (fun s => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t :=
        (hnum.div hden h1mt.ne').congr_deriv (by ring)
      have hlog := (hdiv.log (div_pos h1pt h1mt).ne').const_mul (1 / 2)
      have hsub := hlog.sub (hasDerivAt_id t)
      refine hsub.congr_deriv ?_
      field_simp [h1pt.ne', h1mt.ne', (by nlinarith [ht.1, ht.2] : 1 - t ^ 2 ≠ 0)]
      ring
    have hφ_mono : StrictMonoOn φ (Set.Icc 0 x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      · intro t ht
        exact (hφ_deriv t ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hφ_deriv t ⟨ht.1.le, lt_trans ht.2 hx.2⟩).deriv]
        have ht0 : 0 < t := ht.1
        have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx.2]
        positivity
    have hgt := hφ_mono ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
    rwa [hφ0] at hgt
  have hg_mono : StrictMonoOn g (Set.Icc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 u)
    · exact (((continuous_const.sub (continuous_h2.comp
        ((continuous_const.sub continuous_id).div_const 2))).mul continuous_const).sub
        ((continuous_pow 2).div_const 2)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv_g x ⟨hx.1, lt_trans hx.2 hu1⟩).deriv]
      exact hderiv_pos x ⟨hx.1, lt_trans hx.2 hu1⟩
  have hgu : 0 < g u := by
    have := hg_mono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
    rwa [hg0] at this
  have hlog2 := log2_pos_log2
  rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.log 2)]
  simp only [g] at hgu
  linarith

/-- **Theorem 5(1) core inequality**: `a_z / 2 < t_BSC(z)` for every `z ∈ (0, 1)`. -/
theorem t_bsc_gt_half_az {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    aParam z / 2 < 1 - h2 ((1 - Real.sqrt ((1 - z) / (1 + z))) / 2) := by
  set x := 1 - z
  have hx0 : 0 < x := by linarith
  have hx1 : x < 1 := by linarith
  set u := Real.sqrt ((1 - z) / (1 + z))
  have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hu1 : u < 1 := by
    have : (1 - z) / (1 + z) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [Real.sqrt_lt' zero_lt_one]; norm_num; linarith
  have hu_sq : u ^ 2 = x / (2 - x) := by
    have h1 : (1 - z) / (1 + z) = x / (2 - x) := by simp only [x]; ring
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), h1]
  have hstep1 := one_sub_h2_gt_sq_div hu0 hu1
  have hstep2 : aParam z / 2 < u ^ 2 / (2 * Real.log 2) := by
    have haz : aParam z = -Real.log (1 - x / 2) / Real.log 2 := by
      unfold aParam log2
      have h1 : 1 + z = 2 * (1 - x / 2) := by simp only [x]; ring
      rw [h1, Real.log_mul two_ne_zero (by linarith : 1 - x / 2 ≠ 0)]
      field_simp [log2_pos_log2.ne']
      ring
    rw [haz, hu_sq]
    have hlt := neg_log_one_sub_lt (by linarith : 0 < x / 2) (by linarith : x / 2 < 1)
    have hrhs : (x / 2) / (1 - x / 2) = x / (2 - x) := by
      field_simp [(by linarith : 1 - x / 2 ≠ 0), (by linarith : 2 - x ≠ 0)]
    rw [hrhs] at hlt
    rw [div_div, mul_comm (Real.log 2) 2]
    exact div_lt_div_of_pos_right hlt (by positivity)
  linarith

/-- **Theorem 5(1) (General BISO Transfer)**: If `s ≤ (1 - κ_W) a_z` (with `κ_W ≥ 1/2`),
    then `s < t_W`, `E_±(W, R) = F_±(z, R)` on `(0, t_W]`, and `E_±(W, R) = a_z - R` on `[s, t_W]`. -/
theorem biso_transfer_general {Y : Type*} [Fintype Y] {W : BinaryDMC Y}
    (alsan : AlsanExtremalityInput W) {s : ℝ}
    (hs0 : 0 < s) (hκ_ge : 1 / 2 ≤ W.kappaW)
    (hs_cond : s ≤ (1 - W.kappaW) * aParam W.zCoeff)
    (hF_rand : ∀ R, 0 < R → R ≤ W.tW → aParam W.zCoeff - R ≤ F_minus W.zCoeff R)
    (hF_le : ∀ R, 0 < R → R ≤ W.tW → F_minus W.zCoeff R ≤ F_plus W.zCoeff R)
    (hF_sat : ∀ R, s ≤ R → R ≤ W.tW → F_plus W.zCoeff R ≤ aParam W.zCoeff - R)
    (hpair_minus : ∀ R, 0 < R → R ≤ W.tW →
      F_minus W.zCoeff R ≤ E_minus W R ∧
      E_minus W R ≤ max (F_minus W.zCoeff R) (W.kappaW * (F_minus W.zCoeff R + R)))
    (hpair_plus : ∀ R, 0 < R → R ≤ W.tW →
      F_plus W.zCoeff R ≤ E_plus W R ∧
      E_plus W R ≤ max (F_plus W.zCoeff R) (W.kappaW * (F_plus W.zCoeff R + R)))
    (hE_le : ∀ R, 0 < R → R ≤ W.tW → E_minus W R ≤ E_plus W R)
    (htilted_sl : E_plus W s ≤ aParam W.zCoeff - s →
      ∀ R, s ≤ R → R ≤ W.tW → E_plus W R ≤ aParam W.zCoeff - R) :
    s < W.tW ∧
    (∀ R, 0 < R → R ≤ W.tW → E_minus W R = F_minus W.zCoeff R ∧ E_plus W R = F_plus W.zCoeff R) ∧
    (∀ R, s ≤ R → R ≤ W.tW → E_minus W R = aParam W.zCoeff - R ∧ E_plus W R = aParam W.zCoeff - R) := by
  have haz_pos : 0 < aParam W.zCoeff := aParam_pos alsan.hz0 alsan.hz1
  have hs_lt_tW : s < W.tW := by
    have h1 : (1 - W.kappaW) * aParam W.zCoeff ≤ aParam W.zCoeff / 2 := by nlinarith
    have h2 : aParam W.zCoeff / 2 < 1 - h2 ((1 - Real.sqrt ((1 - W.zCoeff) / (1 + W.zCoeff))) / 2) :=
      t_bsc_gt_half_az alsan.hz0 alsan.hz1
    linarith [alsan.tW_ge_tBSC]
  -- On `(0, s]`, `κ_W (F + R) ≤ F`, so `E_± = F_±`
  have hlow : ∀ R, 0 < R → R ≤ s →
      E_minus W R = F_minus W.zCoeff R ∧ E_plus W R = F_plus W.zCoeff R := by
    intro R hR0 hRs
    have hRtW : R ≤ W.tW := le_trans hRs hs_lt_tW.le
    have hFm_ge : aParam W.zCoeff ≤ F_minus W.zCoeff R + R := by linarith [hF_rand R hR0 hRtW]
    have hFp_ge : aParam W.zCoeff ≤ F_plus W.zCoeff R + R := by
      linarith [hF_rand R hR0 hRtW, hF_le R hR0 hRtW]
    have h1κ : 0 ≤ 1 - W.kappaW := by
      by_contra hneg; push Not at hneg
      have : (1 - W.kappaW) * aParam W.zCoeff < 0 := mul_neg_of_neg_of_pos hneg haz_pos
      linarith
    have hkm : W.kappaW * (F_minus W.zCoeff R + R) ≤ F_minus W.zCoeff R := by nlinarith
    have hkp : W.kappaW * (F_plus W.zCoeff R + R) ≤ F_plus W.zCoeff R := by nlinarith
    have hm := hpair_minus R hR0 hRtW
    have hp := hpair_plus R hR0 hRtW
    rw [max_eq_left hkm] at hm
    rw [max_eq_left hkp] at hp
    exact ⟨le_antisymm hm.2 hm.1, le_antisymm hp.2 hp.1⟩
  -- On `[s, t_W]`, `E_+(W, s) = F_+(z, s) ≤ a_z - s`, so tilted straight-line gives `E_± = F_± = a_z - R`
  have hhigh : ∀ R, s ≤ R → R ≤ W.tW →
      E_minus W R = aParam W.zCoeff - R ∧ E_plus W R = aParam W.zCoeff - R ∧
      F_minus W.zCoeff R = aParam W.zCoeff - R ∧ F_plus W.zCoeff R = aParam W.zCoeff - R := by
    intro R hRs hRtW
    have hR0 : 0 < R := lt_of_lt_of_le hs0 hRs
    have hFm : aParam W.zCoeff - R ≤ F_minus W.zCoeff R := hF_rand R hR0 hRtW
    have hFp : F_plus W.zCoeff R ≤ aParam W.zCoeff - R := hF_sat R hRs hRtW
    have hFle : F_minus W.zCoeff R ≤ F_plus W.zCoeff R := hF_le R hR0 hRtW
    have hEs : E_plus W s ≤ aParam W.zCoeff - s := by
      rw [(hlow s hs0 le_rfl).2]
      exact hF_sat s le_rfl hs_lt_tW.le
    have hEp_le : E_plus W R ≤ aParam W.zCoeff - R := htilted_sl hEs R hRs hRtW
    have hEm_ge : aParam W.zCoeff - R ≤ E_minus W R :=
      le_trans hFm (hpair_minus R hR0 hRtW).1
    have hEle := hE_le R hR0 hRtW
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨hs_lt_tW, ?_, ?_⟩
  · intro R hR0 hRtW
    rcases le_or_gt R s with hRs | hRs
    · exact hlow R hR0 hRs
    · obtain ⟨h1, h2, h3, h4⟩ := hhigh R hRs.le hRtW
      exact ⟨by linarith, by linarith⟩
  · intro R hRs hRtW
    obtain ⟨h1, h2, _, _⟩ := hhigh R hRs hRtW
    exact ⟨h1, h2⟩

/-! ### Appendix B, Lemma `lem:tilted_sl`: Tilted Channel & Straight-Line Algebra -/

/-- For a BISO channel `W`, the tilted channel `V(y | x) = √(W(y | x)) g(y) / Z`
    (with `g(y) = (√P₀(y) + √P₁(y)) / 2` and `Z = (1 + z) / 2`) has row sums equal to `1`. -/
lemma tilted_channel_row_sum {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hz : 0 < 1 + W.zCoeff) (x : Bool) :
    let g : Y → ℝ := fun y => (Real.sqrt (W.P0 y) + Real.sqrt (W.P1 y)) / 2
    let Z : ℝ := (1 + W.zCoeff) / 2
    ∑ y : Y, Real.sqrt (W.trans x y) * g y / Z = 1 := by
  intro g Z
  have hZ : 0 < Z := by simp only [Z]; linarith
  rw [← Finset.sum_div, div_eq_one_iff_eq hZ.ne']
  cases x
  · -- `x = false`: `∑ √P₀ (√P₀ + √P₁)/2 = (∑ P₀ + ∑ √(P₀ P₁))/2 = (1 + z)/2 = Z`
    have hterm : ∀ y : Y, Real.sqrt (W.trans false y) * g y =
        (W.P0 y + Real.sqrt (W.P0 y * W.P1 y)) / 2 := by
      intro y
      simp only [BinaryDMC.trans, Bool.false_eq_true, ↓reduceIte, g]
      rw [← mul_div_assoc, mul_add, Real.mul_self_sqrt (W.P0_nonneg y),
          ← Real.sqrt_mul (W.P0_nonneg y)]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, W.P0_sum]
    rfl
  · -- `x = true`: `∑ √P₁ (√P₀ + √P₁)/2 = (∑ √(P₀ P₁) + ∑ P₁)/2 = (z + 1)/2 = Z`
    have hterm : ∀ y : Y, Real.sqrt (W.trans true y) * g y =
        (Real.sqrt (W.P0 y * W.P1 y) + W.P1 y) / 2 := by
      intro y
      simp only [BinaryDMC.trans, ↓reduceIte, g]
      rw [← mul_div_assoc, mul_add, Real.mul_self_sqrt (W.P1_nonneg y),
          ← Real.sqrt_mul (W.P1_nonneg y), mul_comm (W.P1 y) (W.P0 y)]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, W.P1_sum]
    simp only [Z, BinaryDMC.zCoeff]; ring

/-- Straight-line interpolation limit in Lemma `lem:tilted_sl`:
    for `s < R ≤ t_W`, if `E ≤ ((u - R)/(u - s)) * (a_z - s) + (1 - (u - R)/(u - s)) * (a_z - t_W)`
    for every `u > t_W`, then `E ≤ a_z - R`. -/
lemma tilted_sl_limit {s R tW az E : ℝ} (hsR : s < R) (hRtW : R ≤ tW)
    (hbound : ∀ u, tW < u →
      E ≤ ((u - R) / (u - s)) * (az - s) + (1 - (u - R) / (u - s)) * (az - tW)) :
    E ≤ az - R := by
  have hten : Tendsto
      (fun u : ℝ => ((u - R) / (u - s)) * (az - s) + (1 - (u - R) / (u - s)) * (az - tW))
      (𝓝[>] tW)
      (𝓝 (((tW - R) / (tW - s)) * (az - s) + (1 - (tW - R) / (tW - s)) * (az - tW))) := by
    have hts : tW - s ≠ 0 := by linarith
    have hfrac : Tendsto (fun u : ℝ => (u - R) / (u - s)) (𝓝[>] tW) (𝓝 ((tW - R) / (tW - s))) :=
      ((continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) hts).tendsto.mono_left nhdsWithin_le_nhds
    exact (hfrac.mul_const _).add ((tendsto_const_nhds.sub hfrac).mul_const _)
  have hle : E ≤ ((tW - R) / (tW - s)) * (az - s) + (1 - (tW - R) / (tW - s)) * (az - tW) :=
    ge_of_tendsto hten (eventually_nhdsWithin_of_forall fun u hu => hbound u hu)
  have hts : tW - s ≠ 0 := by linarith
  have halg : ((tW - R) / (tW - s)) * (az - s) + (1 - (tW - R) / (tW - s)) * (az - tW) = az - R := by
    field_simp [hts]; ring
  linarith

/-! ### Appendix B, Lemma `lem:monotonicity`(1b): Strict Monotonicity of `κ_BSC(z)` -/

/-- Exact derivative of `r(v) = (1/3) tanh(v/3) / tanh v` is strictly positive on `(0, ∞)`. -/
lemma kappa_ratio_deriv_pos {v : ℝ} (hv : 0 < v) :
    let r : ℝ → ℝ := fun x => (1 / 3) * (Real.tanh (x / 3) / Real.tanh x)
    HasDerivAt r
      (((1 / 3) * Real.sinh (2 * v) - Real.sinh (2 * v / 3)) /
        (6 * Real.cosh (v / 3) ^ 2 * Real.sinh v ^ 2)) v ∧
    0 < ((1 / 3) * Real.sinh (2 * v) - Real.sinh (2 * v / 3)) /
        (6 * Real.cosh (v / 3) ^ 2 * Real.sinh v ^ 2) := by
  intro r
  have hc3 : 0 < Real.cosh (v / 3) := Real.cosh_pos _
  have hc : 0 < Real.cosh v := Real.cosh_pos _
  have hs : 0 < Real.sinh v := sinh_pos_of_pos hv
  have ht : 0 < Real.tanh v := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hs hc
  have hdtanh : ∀ x : ℝ, HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    intro x
    have hfun : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    have := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    refine this.congr_deriv ?_
    have hsq := Real.cosh_sq_sub_sinh_sq x
    field_simp [(Real.cosh_pos x).ne']
    linarith
  have hd1 : HasDerivAt (fun x => Real.tanh (x / 3)) ((1 / Real.cosh (v / 3) ^ 2) * (1 / 3)) v := by
    have hlin : HasDerivAt (fun x => x / 3) (1 / 3) v := by
      simpa using (hasDerivAt_id v).div_const 3
    exact (hdtanh (v / 3)).comp v hlin
  have hd2 : HasDerivAt Real.tanh (1 / Real.cosh v ^ 2) v := hdtanh v
  have hdiv := (hd1.div hd2 ht.ne').const_mul (1 / 3)
  have hnum_pos : 0 < (1 / 3) * Real.sinh (2 * v) - Real.sinh (2 * v / 3) := by
    have h3 := sinh_three_mul (2 * v / 3)
    have harg : 3 * (2 * v / 3) = 2 * v := by ring
    rw [harg] at h3
    have hs23 : 0 < Real.sinh (2 * v / 3) := sinh_pos_of_pos (by linarith)
    nlinarith [pow_pos hs23 3]
  refine ⟨?_, div_pos hnum_pos (by positivity)⟩
  refine hdiv.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hs2v : Real.sinh (2 * v) = 2 * Real.sinh v * Real.cosh v := by
    rw [two_mul, Real.sinh_add]; ring
  have hs23 : Real.sinh (2 * v / 3) = 2 * Real.sinh (v / 3) * Real.cosh (v / 3) := by
    rw [show 2 * v / 3 = v / 3 + v / 3 by ring, Real.sinh_add]; ring
  rw [hs2v, hs23]
  field_simp [hc3.ne', hc.ne', hs.ne']
  ring

/-- **Appendix B, Lemma `lem:monotonicity`(1b)**: `κ_BSC_v(v)` is strictly increasing on `(0, ∞)`. -/
theorem kappa_bsc_v_strictMono : StrictMonoOn kappaBSC_v (Set.Ioi 0) := by
  let N : ℝ → ℝ := fun v => Real.log (Real.cosh (v / 3))
  let D : ℝ → ℝ := fun v => Real.log (Real.cosh v)
  let r : ℝ → ℝ := fun v => (1 / 3) * (Real.tanh (v / 3) / Real.tanh v)
  have hr_mono : StrictMonoOn r (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro v hv
      exact (kappa_ratio_deriv_pos hv).1.continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ioi] at hv
      have h := kappa_ratio_deriv_pos hv
      rw [h.1.deriv]; exact h.2
  have hN_deriv : ∀ v : ℝ, HasDerivAt N ((1 / 3) * Real.tanh (v / 3)) v := by
    intro v
    have hlin : HasDerivAt (fun x => x / 3) (1 / 3) v := by
      simpa using (hasDerivAt_id v).div_const 3
    have hc : HasDerivAt (fun x => Real.cosh (x / 3)) (Real.sinh (v / 3) * (1 / 3)) v :=
      hlin.cosh
    exact (hc.log (Real.cosh_pos (v / 3)).ne').congr_deriv (by rw [Real.tanh_eq_sinh_div_cosh]; ring)
  have hD_deriv : ∀ v : ℝ, HasDerivAt D (Real.tanh v) v := by
    intro v
    exact ((Real.hasDerivAt_cosh v).log (Real.cosh_pos v).ne').congr_deriv
      (by rw [Real.tanh_eq_sinh_div_cosh])
  have hD_pos : ∀ v : ℝ, 0 < v → 0 < D v := by
    intro v hv
    apply Real.log_pos
    have h1 : 1 < Real.cosh v := by
      have hsq := Real.cosh_sq_sub_sinh_sq v
      have hs : 0 < Real.sinh v := sinh_pos_of_pos hv
      have hc : 0 < Real.cosh v := Real.cosh_pos v
      nlinarith
    exact h1
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro v hv
    have hDv := hD_pos v hv
    exact (continuousAt_const.add (continuousAt_const.mul
      ((hN_deriv v).continuousAt.div (hD_deriv v).continuousAt hDv.ne'))).continuousWithinAt
  · intro v hv
    rw [interior_Ioi, Set.mem_Ioi] at hv
    have hDv := hD_pos v hv
    have hquot : HasDerivAt (fun x => N x / D x)
        (((1 / 3) * Real.tanh (v / 3) * D v - N v * Real.tanh v) / D v ^ 2) v :=
      (hN_deriv v).div (hD_deriv v) hDv.ne'
    have hκ_deriv : HasDerivAt kappaBSC_v
        ((3 / 2) * (((1 / 3) * Real.tanh (v / 3) * D v - N v * Real.tanh v) / D v ^ 2)) v := by
      have := (hquot.const_mul (3 / 2)).const_add (1 / 2)
      exact this
    rw [hκ_deriv.deriv]
    -- Cauchy MVT on `[0, v]` for `(N, D)` gives `c ∈ (0, v)` with `N(v)/D(v) = r(c) < r(v)`
    have hN0 : N 0 = 0 := by simp [N]
    have hD0 : D 0 = 0 := by simp [D]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      D Real.tanh hv (fun x _ => (hD_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => hD_deriv x) N (fun x => (1 / 3) * Real.tanh (x / 3))
      (fun x _ => (hN_deriv x).continuousAt.continuousWithinAt) (fun x _ => hN_deriv x)
    rw [hN0, hD0, sub_zero, sub_zero] at hc_eq
    have htc : 0 < Real.tanh c := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (sinh_pos_of_pos hc_mem.1) (Real.cosh_pos c)
    have htv : 0 < Real.tanh v := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (sinh_pos_of_pos hv) (Real.cosh_pos v)
    have hr_lt : r c < r v := hr_mono hc_mem.1 hv hc_mem.2
    have hND_eq : N v / D v = r c := by
      simp only [r]
      rw [div_eq_iff hDv.ne']
      have : N v * Real.tanh c = D v * ((1 / 3) * Real.tanh (c / 3)) := by linarith
      field_simp [htc.ne']
      linarith
    have hnum_pos : 0 < (1 / 3) * Real.tanh (v / 3) * D v - N v * Real.tanh v := by
      have h1 : N v / D v < (1 / 3) * (Real.tanh (v / 3) / Real.tanh v) := by
        rwa [hND_eq]
      rw [div_lt_iff₀ hDv] at h1
      have h2 := mul_lt_mul_of_pos_right h1 htv
      have h3 : (1 / 3) * (Real.tanh (v / 3) / Real.tanh v) * D v * Real.tanh v =
          (1 / 3) * Real.tanh (v / 3) * D v := by
        field_simp [htv.ne']
      linarith
    positivity

/-- **Appendix B, Lemma `lem:monotonicity`(1b)**: `κ_BSC(z)` is strictly decreasing on `(0, 1)`. -/
theorem kappa_bsc_strict_anti : StrictAntiOn kappaBSC (Set.Ioo 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  unfold kappaBSC
  have hinv_gt : 1 / z₂ < 1 / z₁ := one_div_lt_one_div_of_lt hz₁.1 hlt
  have h1_lt_2 : 1 < 1 / z₂ := (one_lt_div hz₂.1).mpr hz₂.2
  have h1_lt_1 : 1 < 1 / z₁ := lt_trans h1_lt_2 hinv_gt
  have harc_gt : arcosh (1 / z₂) < arcosh (1 / z₁) :=
    arcosh_strictMono h1_lt_2.le h1_lt_1.le hinv_gt
  exact kappa_bsc_v_strictMono (arcosh_pos h1_lt_2) (arcosh_pos h1_lt_1) harc_gt

/-! ### Appendix B, Lemma `lem:monotonicity`(2): Strict Monotonicity of `R₁(z) / a_z` -/

/-- Elementary inequality: `2 (1 - u) / (1 + u) < log(1 / u)` for `u ∈ (0, 1)`. -/
lemma log_inv_gt_two_frac {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * (1 - u) / (1 + u) < Real.log (1 / u) := by
  let f : ℝ → ℝ := fun x => -Real.log x - 2 * (1 - x) / (1 + x)
  have hf1 : f 1 = 0 := by simp [f]
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (-(1 - x) ^ 2 / (x * (1 + x) ^ 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t => -Real.log t) (-(1 / x)) x :=
      ((Real.hasDerivAt_log hx.1.ne').neg).congr_deriv (by rw [one_div])
    have h2 : HasDerivAt (fun t => 2 * (1 - t) / (1 + t)) (-4 / (1 + x) ^ 2) x := by
      have hnum : HasDerivAt (fun t => 2 * (1 - t)) (-2) x :=
        (((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul 2).congr_deriv (by ring)
      have hden : HasDerivAt (fun t => 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
      exact (hnum.div hden (by linarith [hx.1] : 1 + x ≠ 0)).congr_deriv (by ring)
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_
    field_simp [hx.1.ne', (by linarith [hx.1] : 1 + x ≠ 0)]
    ring
  have hf_anti : StrictAntiOn f (Set.Icc u 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc u 1)
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hu0 hx.1
      exact ((Real.continuousAt_log hx0.ne').neg.sub
        ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
          (continuousAt_const.add continuousAt_id) (by linarith : 1 + x ≠ 0))).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_trans hu0 hx.1
      rw [(hf_deriv x ⟨hx0, hx.2⟩).deriv]
      have hnum : 0 < (1 - x) ^ 2 := sq_pos_of_pos (by linarith [hx.2])
      have hden : 0 < x * (1 + x) ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden
  have hgt := hf_anti ⟨le_rfl, hu1.le⟩ ⟨hu1.le, le_rfl⟩ hu1
  rw [hf1] at hgt
  simp only [f, one_div, Real.log_inv] at hgt ⊢
  linarith

/-- Parametrized `R₁(u) = h₂(u² / (1 + u²))` and `a_z(u) = 2 log₂(1 + u) - log₂(1 + u²)`. -/
def R1_u (u : ℝ) : ℝ := h2 (u ^ 2 / (1 + u ^ 2))
def az_u (u : ℝ) : ℝ := 2 * log2 (1 + u) - log2 (1 + u ^ 2)

lemma R1_u_reparam {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    let u := (1 - Real.sqrt z) / (1 + Real.sqrt z)
    R1_u u = R1 z ∧ az_u u = aParam z := by
  intro u
  have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz0.le
  have h1p : 0 < 1 + Real.sqrt z := by linarith
  have h1z : 0 < 1 + z := by linarith
  have hu2 : 1 + u ^ 2 = 2 * (1 + z) / (1 + Real.sqrt z) ^ 2 := by
    simp only [u]; field_simp [h1p.ne']; nlinarith [hsq]
  have htau : u ^ 2 / (1 + u ^ 2) = tau1 z := by
    rw [hu2]; unfold tau1; simp only [u]
    field_simp [h1p.ne', h1z.ne']
  have h1pu : 1 + u = 2 / (1 + Real.sqrt z) := by
    simp only [u]; field_simp [h1p.ne']; ring
  constructor
  · unfold R1_u R1; rw [htau]
  · unfold az_u aParam
    rw [h1pu, hu2,
        log2_div two_ne_zero h1p.ne',
        log2_div (by positivity) (pow_pos h1p 2).ne',
        log2_mul two_ne_zero h1z.ne',
        log2_pow (1 + Real.sqrt z) 2,
        log2_two]
    push_cast
    ring

/-- **Appendix B, Lemma `lem:monotonicity`(2)**: `R₁(z) / a_z` is strictly decreasing on `(0, 1)`. -/
theorem R1_div_az_strict_anti : StrictAntiOn (fun z => R1 z / aParam z) (Set.Ioo 0 1) := by
  -- Prove `R1_u(u) / az_u(u)` is strictly increasing on `(0, 1)`
  let ρ : ℝ → ℝ := fun u => 2 * u * (1 + u) * Real.log (1 / u) / ((1 - u) * (1 + u ^ 2))
  have hR1_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt R1_u (4 * u * Real.log (1 / u) / ((1 + u ^ 2) ^ 2 * Real.log 2)) u := by
    intro u hu
    have h1u2 : 0 < 1 + u ^ 2 := by positivity
    have harg0 : 0 < u ^ 2 / (1 + u ^ 2) := div_pos (sq_pos_of_pos hu.1) h1u2
    have harg1 : u ^ 2 / (1 + u ^ 2) < 1 := (div_lt_one h1u2).mpr (by linarith)
    have hinner : HasDerivAt (fun t => t ^ 2 / (1 + t ^ 2)) (2 * u / (1 + u ^ 2) ^ 2) u := by
      have h1 : HasDerivAt (fun t => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      have h2 : HasDerivAt (fun t => 1 + t ^ 2) (2 * u) u := h1.const_add (1 : ℝ)
      exact (h1.div h2 h1u2.ne').congr_deriv (by ring)
    have hcomp : HasDerivAt R1_u
        (log2 ((1 - u ^ 2 / (1 + u ^ 2)) / (u ^ 2 / (1 + u ^ 2))) * (2 * u / (1 + u ^ 2) ^ 2)) u :=
      HasDerivAt.comp u (hasDerivAt_h2 harg0 harg1) hinner
    refine hcomp.congr_deriv ?_
    have hrat : (1 - u ^ 2 / (1 + u ^ 2)) / (u ^ 2 / (1 + u ^ 2)) = (1 / u) ^ 2 := by
      field_simp [h1u2.ne', hu.1.ne']; ring
    rw [hrat, log2, Real.log_pow]
    push_cast
    field_simp [h1u2.ne', log2_pos_log2.ne']
    ring
  have haz_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt az_u (2 * (1 - u) / ((1 + u) * (1 + u ^ 2) * Real.log 2)) u := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have h1u2 : 0 < 1 + u ^ 2 := by positivity
    have h1 : HasDerivAt (fun t => 2 * log2 (1 + t)) (2 / ((1 + u) * Real.log 2)) u := by
      unfold log2
      have hadd : HasDerivAt (fun t => 1 + t) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
      exact (((hadd.log h1u.ne').div_const (Real.log 2)).const_mul 2).congr_deriv
        (by field_simp [h1u.ne', log2_pos_log2.ne'])
    have h2 : HasDerivAt (fun t => log2 (1 + t ^ 2)) (2 * u / ((1 + u ^ 2) * Real.log 2)) u := by
      unfold log2
      have hsq : HasDerivAt (fun t => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      have hadd : HasDerivAt (fun t => 1 + t ^ 2) (2 * u) u := hsq.const_add (1 : ℝ)
      exact ((hadd.log h1u2.ne').div_const (Real.log 2)).congr_deriv
        (by field_simp [h1u2.ne', log2_pos_log2.ne'])
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_
    field_simp [h1u.ne', h1u2.ne', log2_pos_log2.ne']
    ring
  have hρ_mono : StrictMonoOn ρ (Set.Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    · intro u hu
      have hden : (1 - u) * (1 + u ^ 2) ≠ 0 := mul_ne_zero (by linarith [hu.2]) (by positivity)
      exact (((continuousAt_const.mul continuousAt_id).mul (continuousAt_const.add continuousAt_id)).mul
        ((Real.continuousAt_log (div_pos zero_lt_one hu.1).ne').comp
          (continuousAt_const.div continuousAt_id hu.1.ne')) |>.div
        ((continuousAt_const.sub continuousAt_id).mul (continuousAt_const.add (continuous_pow 2).continuousAt))
        hden).continuousWithinAt
    · intro u hu
      rw [interior_Ioo] at hu
      have h1mu : 0 < 1 - u := by linarith [hu.2]
      have h1pu : 0 < 1 + u := by linarith [hu.1]
      have h1u2 : 0 < 1 + u ^ 2 := by positivity
      have hnum_d : HasDerivAt (fun t => 2 * t * (1 + t) * Real.log (1 / t))
          ((2 + 4 * u) * Real.log (1 / u) - 2 * (1 + u)) u := by
        have hp : HasDerivAt (fun t => 2 * t * (1 + t)) (2 + 4 * u) u :=
          (((hasDerivAt_id u).const_mul 2).mul ((hasDerivAt_id u).const_add (1 : ℝ))).congr_deriv
            (by dsimp only [id]; ring)
        have hl : HasDerivAt (fun t => Real.log (1 / t)) (-(1 / u)) u := by
          have h1 : (fun t => Real.log (1 / t)) = fun t => -Real.log t := by
            ext t; simp [Real.log_inv]
          rw [h1]; exact ((Real.hasDerivAt_log hu.1.ne').neg).congr_deriv (by rw [one_div])
        exact (hp.mul hl).congr_deriv (by field_simp [hu.1.ne']; ring)
      have hden_d : HasDerivAt (fun t => (1 - t) * (1 + t ^ 2))
          (-(1 + u ^ 2) + (1 - u) * (2 * u)) u := by
        have h1 : HasDerivAt (fun t => 1 - t) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun t => 1 + t ^ 2) (2 * u) u :=
          ((by simpa using hasDerivAt_pow 2 u : HasDerivAt (fun t => t ^ 2) (2 * u) u).const_add (1 : ℝ))
        exact (h1.mul h2).congr_deriv (by ring)
      have hρ_d := hnum_d.div hden_d (mul_pos h1mu h1u2).ne'
      have hρ_eq : ρ = (fun t => 2 * t * (1 + t) * Real.log (1 / t)) / (fun t => (1 - t) * (1 + t ^ 2)) := rfl
      rw [hρ_eq, hρ_d.deriv]
      -- Simplify numerator and apply `log(1/u) > 2(1-u)/(1+u)`
      have hlog_gt := log_inv_gt_two_frac hu.1 hu.2
      have hpos_den : 0 < ((1 - u) * (1 + u ^ 2)) ^ 2 := by positivity
      apply div_pos _ hpos_den
      have hcoef : 0 < (2 + 4 * u) * ((1 - u) * (1 + u ^ 2)) -
          2 * u * (1 + u) * (-(1 + u ^ 2) + (1 - u) * (2 * u)) := by
        have halg : (2 + 4 * u) * ((1 - u) * (1 + u ^ 2)) -
            2 * u * (1 + u) * (-(1 + u ^ 2) + (1 - u) * (2 * u)) =
            2 * ((1 - u ^ 2) ^ 2 + 2 * u + 2 * u ^ 3) := by ring
        rw [halg]
        have hu0 : 0 < u := hu.1
        positivity
      have hmain : ((2 + 4 * u) * Real.log (1 / u) - 2 * (1 + u)) * ((1 - u) * (1 + u ^ 2)) -
          2 * u * (1 + u) * Real.log (1 / u) * (-(1 + u ^ 2) + (1 - u) * (2 * u)) =
          Real.log (1 / u) * ((2 + 4 * u) * ((1 - u) * (1 + u ^ 2)) -
            2 * u * (1 + u) * (-(1 + u ^ 2) + (1 - u) * (2 * u))) -
          2 * (1 + u) * ((1 - u) * (1 + u ^ 2)) := by ring
      rw [hmain]
      have hmul := mul_lt_mul_of_pos_right hlog_gt hcoef
      have hrem : 2 * (1 - u) / (1 + u) *
          ((2 + 4 * u) * ((1 - u) * (1 + u ^ 2)) -
            2 * u * (1 + u) * (-(1 + u ^ 2) + (1 - u) * (2 * u))) -
          2 * (1 + u) * ((1 - u) * (1 + u ^ 2)) =
          2 * (1 - u) ^ 3 * (1 + 4 * u + u ^ 2) / (1 + u) := by
        field_simp [h1pu.ne']; ring
      have hrem_pos : 0 < 2 * (1 - u) ^ 3 * (1 + 4 * u + u ^ 2) / (1 + u) := by
        have h14 : 0 < 1 + 4 * u + u ^ 2 := by nlinarith [hu.1]
        positivity
      linarith
  -- Now prove `R1_u / az_u` is strictly increasing on `(0, 1)` via Cauchy MVT on `[0, u]`
  have hquot_mono : StrictMonoOn (fun u => R1_u u / az_u u) (Set.Ioo 0 1) := by
    have haz_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < az_u u := by
      intro u hu
      have h1 : 1 + u ^ 2 < (1 + u) ^ 2 := by nlinarith [hu.1]
      unfold az_u
      have := log2_lt_log2 (by positivity : 0 < 1 + u ^ 2) h1
      rw [log2_pow (1 + u) 2] at this
      push_cast at this; linarith
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    · intro u hu
      exact ((hR1_deriv u hu).continuousAt.div (haz_deriv u hu).continuousAt
        (haz_pos u hu).ne').continuousWithinAt
    · intro u hu
      rw [interior_Ioo] at hu
      have hd := (hR1_deriv u hu).div (haz_deriv u hu) (haz_pos u hu).ne'
      have hq_eq : (fun t => R1_u t / az_u t) = R1_u / az_u := rfl
      rw [hq_eq, hd.deriv]
      -- Cauchy MVT on `[0, u]` for `(R1_u, az_u)`
      have hR0 : R1_u 0 = 0 := by simp [R1_u, h2_zero]
      have ha0 : az_u 0 = 0 := by simp [az_u, log2_one]
      have hcont_R : ContinuousOn R1_u (Set.Icc 0 u) := by
        intro x _
        have h1x2 : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
        exact (continuous_h2.continuousAt.comp ((continuous_pow 2).continuousAt.div
          (continuousAt_const.add (continuous_pow 2).continuousAt) h1x2)).continuousWithinAt
      have hcont_a : ContinuousOn az_u (Set.Icc 0 u) := by
        intro x hx
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have h1x2 : 0 < 1 + x ^ 2 := by positivity
        unfold az_u log2
        have hc1 : ContinuousAt (fun t : ℝ => Real.log (1 + t)) x :=
          (continuousAt_const.add continuousAt_id).log h1x.ne'
        have hc2 : ContinuousAt (fun t : ℝ => Real.log (1 + t ^ 2)) x :=
          (continuousAt_const.add (continuous_pow 2).continuousAt).log h1x2.ne'
        exact (((hc1.div_const (Real.log 2)).const_mul 2).sub (hc2.div_const (Real.log 2))).continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        az_u (fun t => 2 * (1 - t) / ((1 + t) * (1 + t ^ 2) * Real.log 2)) hu.1
        hcont_a (fun x hx => haz_deriv x ⟨hx.1, lt_trans hx.2 hu.2⟩)
        R1_u (fun t => 4 * t * Real.log (1 / t) / ((1 + t ^ 2) ^ 2 * Real.log 2))
        hcont_R (fun x hx => hR1_deriv x ⟨hx.1, lt_trans hx.2 hu.2⟩)
      rw [hR0, ha0, sub_zero, sub_zero] at hc_eq
      have hcu : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc_mem.1, lt_trans hc_mem.2 hu.2⟩
      have hρ_lt : ρ c < ρ u := hρ_mono hcu hu hc_mem.2
      have hratio_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          (4 * t * Real.log (1 / t) / ((1 + t ^ 2) ^ 2 * Real.log 2)) /
          (2 * (1 - t) / ((1 + t) * (1 + t ^ 2) * Real.log 2)) = ρ t := by
        intro t ht
        simp only [ρ]
        field_simp [(by linarith [ht.2] : 1 - t ≠ 0), (by linarith [ht.1] : 1 + t ≠ 0),
          (by positivity : 1 + t ^ 2 ≠ 0), log2_pos_log2.ne']
        ring
      have haz'_c : 0 < 2 * (1 - c) / ((1 + c) * (1 + c ^ 2) * Real.log 2) := by
        have h1 : 0 < 1 - c := by linarith [hcu.2]
        have h2 : 0 < 1 + c := by linarith [hcu.1]
        have h3 : 0 < 1 + c ^ 2 := by positivity
        have h4 := log2_pos_log2
        positivity
      have haz'_u : 0 < 2 * (1 - u) / ((1 + u) * (1 + u ^ 2) * Real.log 2) := by
        have h1 : 0 < 1 - u := by linarith [hu.2]
        have h2 : 0 < 1 + u := by linarith [hu.1]
        have h3 : 0 < 1 + u ^ 2 := by positivity
        have h4 := log2_pos_log2
        positivity
      have hRa_eq : R1_u u / az_u u = ρ c := by
        rw [← hratio_eq c hcu, div_eq_div_iff (haz_pos u hu).ne' haz'_c.ne']
        linarith
      have hnum_pos : 0 < 4 * u * Real.log (1 / u) / ((1 + u ^ 2) ^ 2 * Real.log 2) * az_u u -
          R1_u u * (2 * (1 - u) / ((1 + u) * (1 + u ^ 2) * Real.log 2)) := by
        have h1 : R1_u u / az_u u <
            (4 * u * Real.log (1 / u) / ((1 + u ^ 2) ^ 2 * Real.log 2)) /
            (2 * (1 - u) / ((1 + u) * (1 + u ^ 2) * Real.log 2)) := by
          rw [hRa_eq, hratio_eq u hu]; exact hρ_lt
        rw [div_lt_div_iff₀ (haz_pos u hu) haz'_u] at h1
        linarith
      exact div_pos hnum_pos (sq_pos_of_pos (haz_pos u hu))
  -- Compose with strictly decreasing `z ↦ (1 - √z) / (1 + √z)`
  intro z₁ hz₁ z₂ hz₂ hlt
  let u₁ := (1 - Real.sqrt z₁) / (1 + Real.sqrt z₁)
  let u₂ := (1 - Real.sqrt z₂) / (1 + Real.sqrt z₂)
  have hu_mem : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      (1 - Real.sqrt z) / (1 + Real.sqrt z) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro z hz
    have hsq0 : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz.1
    have hsq1 : Real.sqrt z < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith [hz.2]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hu_lt : u₂ < u₁ := by
    have hsq : Real.sqrt z₁ < Real.sqrt z₂ := Real.sqrt_lt_sqrt hz₁.1.le hlt
    simp only [u₁, u₂]
    rw [div_lt_div_iff₀ (by linarith [Real.sqrt_pos.mpr hz₂.1]) (by linarith [Real.sqrt_pos.mpr hz₁.1])]
    nlinarith
  have h1 := R1_u_reparam hz₁.1 hz₁.2
  have h2 := R1_u_reparam hz₂.1 hz₂.2
  dsimp only
  rw [← h1.1, ← h1.2, ← h2.1, ← h2.2]
  exact hquot_mono (hu_mem z₂ hz₂) (hu_mem z₁ hz₁) hu_lt

/-! ### Theorem 5(2): Monotone Root Propagation -/

/-- Because `κ_BSC(z)` and `R₁(z)/a_z` are strictly decreasing on `(0, 1)`, any certified
    point `z₀ ∈ (0, 1)` where `R₁(z₀) ≤ (1 - κ_BSC(z₀)) a_{z₀}` (resp. `R₁(z₀) ≤ a_{z₀}/2`)
    propagates strictly to all `z ∈ (z₀, 1)`. -/
theorem biso_transfer_monotone_propagation {z₀ z : ℝ} (hz₀0 : 0 < z₀) (hz₀1 : z₀ < 1)
    (hz1 : z < 1) (hle : z₀ ≤ z) :
    (R1 z₀ ≤ (1 - kappaBSC z₀) * aParam z₀ → R1 z ≤ (1 - kappaBSC z) * aParam z) ∧
    (R1 z₀ ≤ aParam z₀ / 2 → R1 z ≤ aParam z / 2) := by
  have hz0 : 0 < z := lt_of_lt_of_le hz₀0 hle
  have haz₀ : 0 < aParam z₀ := aParam_pos hz₀0 hz₀1
  have haz : 0 < aParam z := aParam_pos hz0 hz1
  have hR1_le : R1 z / aParam z ≤ R1 z₀ / aParam z₀ := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (R1_div_az_strict_anti ⟨hz₀0, hz₀1⟩ ⟨hz0, hz1⟩ hlt).le
  have hκ_le : kappaBSC z ≤ kappaBSC z₀ := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (kappa_bsc_strict_anti ⟨hz₀0, hz₀1⟩ ⟨hz0, hz1⟩ hlt).le
  constructor
  · intro h0
    have hdiv : R1 z₀ / aParam z₀ ≤ 1 - kappaBSC z₀ := (div_le_iff₀ haz₀).mpr h0
    have hdiv' : R1 z / aParam z ≤ 1 - kappaBSC z := by linarith
    exact (div_le_iff₀ haz).mp hdiv'
  · intro h0
    have hdiv : R1 z₀ / aParam z₀ ≤ 1 / 2 := (div_le_iff₀ haz₀).mpr (by linarith)
    have hdiv' : R1 z / aParam z ≤ 1 / 2 := le_trans hR1_le hdiv
    have := (div_le_iff₀ haz).mp hdiv'
    linarith

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
