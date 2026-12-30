import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Lemma 2: Exact closed form, derivatives, small-`k/B` asymptotics,
and integral representation of the hypercontractive envelope `G(B, k)`. -/

open Set Real
open scoped Interval

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-- The objective `φ(z) = 2Bz/(1+z) - k ln z` minimized in the definition of `G(B, k)`. -/
def Gobj (B k z : ℝ) : ℝ := 2 * B * z / (1 + z) - k * log z

/-- The hypercontractive envelope `G(B, k) = inf_{z ∈ (0, 1]} (2Bz/(1+z) - k ln z)`. -/
def G (B k : ℝ) : ℝ := sInf (Gobj B k '' Ioc 0 1)

/-- The closed-form expression for `G(B, k)` in Lemma 2(1). -/
def Gclosed (B k : ℝ) : ℝ :=
  if k ≥ B / 2 then B
  else B - Real.sqrt (B * (B - 2 * k)) +
    k * log ((B - k + Real.sqrt (B * (B - 2 * k))) / k)

/-- The partial derivative `∂_B G(B, k)` in Lemma 2(2). -/
def GderivB (B k : ℝ) : ℝ :=
  if k ≥ B / 2 then 1 else 1 - Real.sqrt (B * (B - 2 * k)) / B

private theorem Gobj_hasDerivAt (B k : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (Gobj B k) (2 * B / (1 + z) ^ 2 - k / z) z := by
  have h1z : 0 < 1 + z := by linarith
  have h1 : HasDerivAt (fun t => 2 * B * t / (1 + t)) (2 * B / (1 + z) ^ 2) z := by
    have hnum : HasDerivAt (fun t => 2 * B * t) (2 * B) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * B)
    have hden : HasDerivAt (fun t => 1 + t) 1 z :=
      (hasDerivAt_id z).const_add 1
    have hd := hnum.div hden h1z.ne'
    convert hd using 1
    field_simp [h1z.ne']; ring
  have h2 : HasDerivAt (fun t => k * log t) (k / z) z := by
    have hd := (hasDerivAt_log hz.ne').const_mul k
    convert hd using 1
    ring
  exact h1.sub h2

/-- Lemma 2(1): Exact closed form and attainment of `G(B, k)` on `(0, 1]`. -/
theorem G_eq_closedForm {B k : ℝ} (hB : 0 < B) (hk : 0 < k) :
    G B k = Gclosed B k ∧
      (∀ z ∈ Ioc (0 : ℝ) 1, Gclosed B k ≤ Gobj B k z) ∧
      ∃ z ∈ Ioc (0 : ℝ) 1, Gobj B k z = Gclosed B k := by
  have hatt_to_eq :
      (∀ z ∈ Ioc (0 : ℝ) 1, Gclosed B k ≤ Gobj B k z) →
      (∃ z ∈ Ioc (0 : ℝ) 1, Gobj B k z = Gclosed B k) →
      G B k = Gclosed B k := by
    intro hle ⟨z0, hz0, heq⟩
    apply le_antisymm
    · exact csInf_le ⟨Gclosed B k, by rintro _ ⟨z, hz, rfl⟩; exact hle z hz⟩ ⟨z0, hz0, heq⟩
    · exact le_csInf ⟨Gclosed B k, z0, hz0, heq⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hle z hz)
  by_cases hsat : k ≥ B / 2
  · have hclosed : Gclosed B k = B := if_pos hsat
    have hval1 : Gobj B k 1 = B := by unfold Gobj; norm_num
    have hle : ∀ z ∈ Ioc (0 : ℝ) 1, Gclosed B k ≤ Gobj B k z := by
      intro z hz
      have hcont : ContinuousOn (Gobj B k) (Icc z 1) := by
        unfold Gobj
        exact ((continuousOn_const.mul continuousOn_id).div
          (continuousOn_const.add continuousOn_id) (fun t ht => by
            have : 0 < 1 + t := by linarith [hz.1, ht.1]
            exact this.ne')).sub
          (continuousOn_const.mul (continuousOn_log.mono (fun t ht => (hz.1.trans_le ht.1).ne')))
      have hanti : AntitoneOn (Gobj B k) (Icc z 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
        · intro t ht; rw [interior_Icc] at ht
          exact (Gobj_hasDerivAt B k (hz.1.trans ht.1)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have ht0 : 0 < t := hz.1.trans ht.1
          rw [(Gobj_hasDerivAt B k ht0).deriv]
          have h4t : 4 * t ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg (1 - t)]
          have h1t : 0 < (1 + t) ^ 2 := by positivity
          have hdiv1 : 2 * B / (1 + t) ^ 2 ≤ B / (2 * t) := by
            rw [div_le_div_iff₀ h1t (by positivity)]
            nlinarith
          have hdiv2 : B / (2 * t) ≤ k / t := by
            rw [div_le_div_iff₀ (by positivity) ht0]
            nlinarith
          linarith
      calc Gclosed B k = B := hclosed
        _ = Gobj B k 1 := hval1.symm
        _ ≤ Gobj B k z := hanti ⟨le_rfl, hz.2⟩ ⟨hz.2, le_rfl⟩ hz.2
    have hex : ∃ z ∈ Ioc (0 : ℝ) 1, Gobj B k z = Gclosed B k :=
      ⟨1, ⟨zero_lt_one, le_rfl⟩, hval1.trans hclosed.symm⟩
    exact ⟨hatt_to_eq hle hex, hle, hex⟩
  · push Not at hsat
    have hclosed : Gclosed B k =
        B - Real.sqrt (B * (B - 2 * k)) +
          k * log ((B - k + Real.sqrt (B * (B - 2 * k))) / k) := if_neg (not_le.mpr hsat)
    let R : ℝ := Real.sqrt (B * (B - 2 * k))
    have hdisc : 0 < B * (B - 2 * k) := mul_pos hB (by linarith)
    have hRpos : 0 < R := Real.sqrt_pos.mpr hdisc
    have hRsq : R ^ 2 = B * (B - 2 * k) := Real.sq_sqrt hdisc.le
    let zs : ℝ := (B - k - R) / k
    have hRlt1 : R < B - k := by
      have : R ^ 2 < (B - k) ^ 2 := by nlinarith [hRsq, sq_pos_of_pos hk]
      nlinarith [sq_nonneg (B - k - R), hRpos, show 0 < B - k by linarith]
    have hRgt : B - 2 * k < R := by
      have : (B - 2 * k) ^ 2 < R ^ 2 := by nlinarith [hRsq, hB, hk, hsat]
      nlinarith [hRpos]
    have hzs_pos : 0 < zs := div_pos (by linarith) hk
    have hzs_lt1 : zs < 1 := (div_lt_one hk).2 (by linarith)
    have hprod_inv : zs * ((B - k + R) / k) = 1 := by
      dsimp [zs]
      have : (B - k - R) * (B - k + R) = k ^ 2 := by nlinarith [hRsq]
      field_simp [hk.ne']
      linarith
    have hinv_zs : zs⁻¹ = (B - k + R) / k := inv_eq_of_mul_eq_one_right hprod_inv
    have hval_zs : Gobj B k zs = Gclosed B k := by
      rw [hclosed]
      unfold Gobj
      have h1zs : 1 + zs = (B - R) / k := by dsimp [zs]; field_simp [hk.ne']; ring
      have hBR_pos : 0 < B - R := by linarith
      have hterm1 : 2 * B * zs / (1 + zs) = B - R := by
        rw [h1zs]
        dsimp [zs]
        field_simp [hk.ne', hBR_pos.ne']
        nlinarith [hRsq]
      have hterm2 : -k * log zs = k * log ((B - k + R) / k) := by
        rw [← hinv_zs, log_inv]; ring
      linarith [hterm1, hterm2]
    have hderiv_sign (t : ℝ) (ht : 0 < t) :
        2 * B / (1 + t) ^ 2 - k / t =
          -k * (t - zs) * (t - zs⁻¹) / (t * (1 + t) ^ 2) := by
      have hsum : zs + zs⁻¹ = 2 * (B - k) / k := by
        rw [hinv_zs]; dsimp [zs]; field_simp [hk.ne']; ring
      have hprod : zs * zs⁻¹ = 1 := mul_inv_cancel₀ hzs_pos.ne'
      have h1t : 0 < (1 + t) ^ 2 := by positivity
      have hquad : -k * (t - zs) * (t - zs⁻¹) = -k * t ^ 2 + k * (zs + zs⁻¹) * t - k * (zs * zs⁻¹) := by ring
      rw [hquad, hsum, hprod]
      field_simp [ht.ne', h1t.ne', hk.ne']
      ring
    have hle : ∀ z ∈ Ioc (0 : ℝ) 1, Gclosed B k ≤ Gobj B k z := by
      intro z hz
      rw [← hval_zs]
      rcases le_total z zs with hle_zs | hge_zs
      · have hcont : ContinuousOn (Gobj B k) (Icc z zs) := by
          unfold Gobj
          exact ((continuousOn_const.mul continuousOn_id).div
            (continuousOn_const.add continuousOn_id) (fun t ht => by
              have : 0 < 1 + t := by linarith [hz.1, ht.1]
              exact this.ne')).sub
            (continuousOn_const.mul (continuousOn_log.mono (fun t ht => (hz.1.trans_le ht.1).ne')))
        have hanti : AntitoneOn (Gobj B k) (Icc z zs) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
          · intro t ht; rw [interior_Icc] at ht
            exact (Gobj_hasDerivAt B k (hz.1.trans ht.1)).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Icc] at ht
            have ht0 : 0 < t := hz.1.trans ht.1
            rw [(Gobj_hasDerivAt B k ht0).deriv, hderiv_sign t ht0]
            have hinv_gt1 : 1 < zs⁻¹ := one_lt_inv₀ hzs_pos |>.mpr hzs_lt1
            have ht_lt_inv : t < zs⁻¹ := (ht.2.trans hzs_lt1).trans hinv_gt1
            have hnum : -k * (t - zs) * (t - zs⁻¹) ≤ 0 := by
              have h1 : 0 ≤ -k * (t - zs) := by nlinarith [ht.2]
              nlinarith [ht_lt_inv]
            exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
        exact hanti ⟨le_rfl, hle_zs⟩ ⟨hle_zs, le_rfl⟩ hle_zs
      · have hcont : ContinuousOn (Gobj B k) (Icc zs z) := by
          unfold Gobj
          exact ((continuousOn_const.mul continuousOn_id).div
            (continuousOn_const.add continuousOn_id) (fun t ht => by
              have : 0 < 1 + t := by linarith [hzs_pos, ht.1]
              exact this.ne')).sub
            (continuousOn_const.mul (continuousOn_log.mono (fun t ht => (hzs_pos.trans_le ht.1).ne')))
        have hmono : MonotoneOn (Gobj B k) (Icc zs z) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
          · intro t ht; rw [interior_Icc] at ht
            exact (Gobj_hasDerivAt B k (hzs_pos.trans ht.1)).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Icc] at ht
            have ht0 : 0 < t := hzs_pos.trans ht.1
            rw [(Gobj_hasDerivAt B k ht0).deriv, hderiv_sign t ht0]
            have hinv_gt1 : 1 < zs⁻¹ := one_lt_inv₀ hzs_pos |>.mpr hzs_lt1
            have ht_lt_inv : t < zs⁻¹ := (ht.2.le.trans hz.2).trans_lt hinv_gt1
            have hnum : 0 ≤ -k * (t - zs) * (t - zs⁻¹) := by
              have h1 : -k * (t - zs) ≤ 0 := by nlinarith [ht.1]
              nlinarith [ht_lt_inv]
            exact div_nonneg hnum (by positivity)
        exact hmono ⟨le_rfl, hge_zs⟩ ⟨hge_zs, le_rfl⟩ hge_zs
    have hex : ∃ z ∈ Ioc (0 : ℝ) 1, Gobj B k z = Gclosed B k :=
      ⟨zs, ⟨hzs_pos, hzs_lt1.le⟩, hval_zs⟩
    exact ⟨hatt_to_eq hle hex, hle, hex⟩

/-- `G(B, k) ≤ Gobj(B, k, z)` for every `z ∈ (0, 1]`. -/
theorem G_le_Gobj {B k z : ℝ} (hB : 0 < B) (hk : 0 < k) (hz : z ∈ Ioc (0 : ℝ) 1) :
    G B k ≤ Gobj B k z := by
  obtain ⟨heq, hle, _⟩ := G_eq_closedForm hB hk
  rw [heq]
  exact hle z hz

/-- `G(B, k) ≤ B` for all `B > 0, k > 0`. -/
theorem G_le_B {B k : ℝ} (hB : 0 < B) (hk : 0 < k) : G B k ≤ B := by
  have h := G_le_Gobj hB hk ⟨zero_lt_one, le_rfl⟩
  unfold Gobj at h
  norm_num at h
  exact h

/-- `G(B, k) > 0` for all `B > 0, k > 0`. -/
theorem G_pos {B k : ℝ} (hB : 0 < B) (hk : 0 < k) : 0 < G B k := by
  obtain ⟨heq, _, z, hz, hval⟩ := G_eq_closedForm hB hk
  rw [heq, ← hval]
  unfold Gobj
  have h1 : 0 < 2 * B * z / (1 + z) := div_pos (mul_pos (mul_pos (by norm_num) hB) hz.1) (by linarith [hz.1])
  have h2 : log z ≤ 0 := Real.log_nonpos hz.1.le hz.2
  nlinarith

/-! ### Part 2: Derivative in `B` and monotonicity (Lemma 2(2)) -/

/-- Bounds on `GderivB`: `0 ≤ ∂_B G(B, k) ≤ min(1, 2k/B)`. -/
theorem GderivB_bounds {B k : ℝ} (hB : 0 < B) (hk : 0 < k) :
    0 ≤ GderivB B k ∧ GderivB B k ≤ min 1 (2 * k / B) := by
  unfold GderivB
  by_cases hsat : k ≥ B / 2
  · rw [if_pos hsat]
    refine ⟨by norm_num, le_min le_rfl ?_⟩
    rw [le_div_iff₀ hB]; linarith
  · push Not at hsat
    rw [if_neg (not_le.mpr hsat)]
    let R := Real.sqrt (B * (B - 2 * k))
    have hdisc : 0 < B * (B - 2 * k) := mul_pos hB (by linarith)
    have hRpos : 0 < R := Real.sqrt_pos.mpr hdisc
    have hRsq : R ^ 2 = B * (B - 2 * k) := Real.sq_sqrt hdisc.le
    have hRltB : R < B := by nlinarith [hRsq, hB, hk]
    refine ⟨by rw [sub_nonneg, div_le_one hB]; exact hRltB.le, le_min ?_ ?_⟩
    · have : 0 ≤ R / B := div_nonneg hRpos.le hB.le
      linarith
    · -- 1 - R/B = (B - R)/B = (B^2 - R^2)/(B(B + R)) = 2Bk / (B(B + R)) = 2k/(B + R) ≤ 2k/B
      have heq : 1 - R / B = 2 * k / (B + R) := by
        field_simp [hB.ne', (show B + R ≠ 0 by linarith)]
        nlinarith [hRsq]
      rw [heq]
      exact div_le_div_of_nonneg_left (by linarith) hB (by linarith)

/-- `B ↦ G(B, k)` has derivative `GderivB B k` at every `B > 0` (including the
saturation threshold `B = 2k`). -/
theorem G_hasDerivAt_B {B k : ℝ} (hB : 0 < B) (hk : 0 < k) :
    HasDerivAt (fun B' => G B' k) (GderivB B k) B := by
  -- Use squeeze with linear envelopes from G_le_Gobj!
  -- Actually, at B < 2k: G B' k = B' on a neighborhood → deriv = 1.
  -- At B > 2k: G B' k = B' - √(B'(B'-2k)) + k log((B'-k+√(B'(B'-2k)))/k) on a neighborhood → direct HasDerivAt!
  -- At B = 2k: for B' ≤ 2k, G B' k = B'; for B' > 2k, B' - √(B'(B'-2k)) ≤ G B' k ≤ B',
  -- wait: (G(2k + h, k) - 2k) / h:
  -- Using G_le_Gobj at z = 1: G(B', k) ≤ B'.
  -- Lower bound at B' = 2k + h (h > 0): G(B', k) = Gclosed B' k;
  -- note GderivB is continuous at 2k with value 1, and we can prove HasDerivAt at 2k via
  -- the sandwich: for B' > 2k, B' - 2*(B' - 2k)^(3/2)/(...) or simpler:
  -- since Gclosed is continuous on (0, ∞) and has deriv GderivB on (0, 2k) and (2k, ∞)
  -- and GderivB → 1 at 2k from both sides, by MVT (or direct sandwich at 2k)!
  have h_gt : ∀ B' > 2 * k, HasDerivAt (fun t => G t k) (1 - Real.sqrt (B' * (B' - 2 * k)) / B') B' := by
    intro B' hB'
    have hB'pos : 0 < B' := by linarith
    have hev : (fun t => G t k) =ᶠ[nhds B']
        (fun t => t - Real.sqrt (t * (t - 2 * k)) + k * log ((t - k + Real.sqrt (t * (t - 2 * k))) / k)) := by
      filter_upwards [Ioi_mem_nhds hB'] with t ht
      have ht' : 2 * k < t := ht
      rw [(G_eq_closedForm (by linarith) hk).1]
      unfold Gclosed
      rw [if_neg (by linarith)]
    rw [hev.hasDerivAt_iff]
    let R := Real.sqrt (B' * (B' - 2 * k))
    have hdisc : 0 < B' * (B' - 2 * k) := mul_pos hB'pos (by linarith)
    have hRpos : 0 < R := Real.sqrt_pos.mpr hdisc
    have hRsq : R ^ 2 = B' * (B' - 2 * k) := Real.sq_sqrt hdisc.le
    have hd_disc : HasDerivAt (fun t => t * (t - 2 * k)) (2 * (B' - k)) B' := by
      have hd := (hasDerivAt_id B').mul ((hasDerivAt_id B').sub_const (2 * k))
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    have hd_R : HasDerivAt (fun t => Real.sqrt (t * (t - 2 * k))) ((B' - k) / R) B' := by
      have hd := hd_disc.sqrt hdisc.ne'
      refine hd.congr_deriv ?_
      dsimp [R]
      field_simp [hRpos.ne']
    have harg_pos : 0 < B' - k + R := by linarith
    have hd_arg : HasDerivAt (fun t => (t - k + Real.sqrt (t * (t - 2 * k))) / k)
        ((1 + (B' - k) / R) / k) B' :=
      (((hasDerivAt_id B').sub_const k).add hd_R).div_const k
    have hd_log : HasDerivAt (fun t => k * log ((t - k + Real.sqrt (t * (t - 2 * k))) / k))
        (k / R) B' := by
      have hl := (hd_arg.log (div_pos harg_pos hk).ne').const_mul k
      refine hl.congr_deriv ?_
      change k * (((1 + (B' - k) / R) / k) / ((B' - k + R) / k)) = k / R
      field_simp [hRpos.ne', hk.ne', harg_pos.ne']
      ring
    have hsum : HasDerivAt (fun t => t - Real.sqrt (t * (t - 2 * k)) +
        k * log ((t - k + Real.sqrt (t * (t - 2 * k))) / k)) (1 - (B' - k) / R + k / R) B' :=
      ((hasDerivAt_id B').sub hd_R).add hd_log
    have hval : 1 - (B' - k) / R + k / R = 1 - R / B' := by
      field_simp [hRpos.ne', hB'pos.ne']
      nlinarith [hRsq]
    rwa [hval] at hsum
  have h_lt : ∀ B' ∈ Ioo 0 (2 * k), HasDerivAt (fun t => G t k) 1 B' := by
    intro B' hB'
    have hev : (fun t => G t k) =ᶠ[nhds B'] (fun t => t) := by
      filter_upwards [Ioo_mem_nhds hB'.1 hB'.2] with t ht
      rw [(G_eq_closedForm ht.1 hk).1]
      unfold Gclosed
      rw [if_pos (by linarith [ht.2])]
    rw [hev.hasDerivAt_iff]
    exact hasDerivAt_id B'
  rcases lt_trichotomy B (2 * k) with hlt | heq | hgt
  · unfold GderivB; rw [if_pos (by linarith)]
    exact h_lt B ⟨hB, hlt⟩
  · subst heq
    unfold GderivB; rw [if_pos (by linarith)]
    -- Prove HasDerivAt at B = 2k directly from left and right limits!
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp_rw [smul_eq_mul]
    rw [show nhdsWithin (0 : ℝ) ({0}ᶜ) = nhdsWithin 0 (Iio 0) ⊔ nhdsWithin 0 (Ioi 0) by
      rw [← nhdsWithin_union, Iio_union_Ioi], Filter.tendsto_sup]
    constructor
    · -- Left limit: for t < 0 near 0, G(2k + t, k) = 2k + t, so slope = 1
      have hev : (fun t : ℝ => t⁻¹ * (G (2 * k + t) k - G (2 * k) k)) =ᶠ[nhdsWithin 0 (Iio 0)]
          (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioo_mem_nhdsLT (show -k < 0 by linarith)] with t ht
        have h1 : G (2 * k + t) k = 2 * k + t := by
          rw [(G_eq_closedForm (by linarith [ht.1]) hk).1]; unfold Gclosed; rw [if_pos (by linarith [ht.2])]
        have h2 : G (2 * k) k = 2 * k := by
          rw [(G_eq_closedForm (by linarith) hk).1]; unfold Gclosed; rw [if_pos (by linarith)]
        rw [h1, h2]
        have ht0 : t ≠ 0 := ht.2.ne
        field_simp [ht0]
        ring
      rw [Filter.tendsto_congr' hev]
      exact tendsto_const_nhds
    · -- Right limit: for t > 0, G(2k+t, k) ≤ 2k+t (slope ≤ 1), and by MVT on [2k, 2k+t]:
      -- wait: easier! For t > 0, G(2k+t, k) = 2k + t - R + k log((k + t + R)/k),
      -- and log(1 + u) ≥ u - u^2/2 for u ≥ 0! With u = (t + R)/k:
      -- k log(1 + (t+R)/k) ≥ t + R - (t+R)^2/(2k),
      -- so G(2k+t, k) - 2k ≥ 2t - (t+R)^2/(2k) = t - t^2/(2k) - tR/k!
      -- Wait: R^2 = (2k+t)t = 2kt + t^2, so (t+R)^2/(2k) = (t^2 + 2tR + 2kt + t^2)/(2k) = t + t^2/k + tR/k!
      -- Hence 2t - (t+R)^2/(2k) = t - t^2/k - tR/k!
      -- Divide by t: 1 - t/k - R/k → 1 as t → 0⁺! GENIUS!
      have hG2k : G (2 * k) k = 2 * k := by
        rw [(G_eq_closedForm (by linarith) hk).1]; unfold Gclosed; rw [if_pos (by linarith)]
      have hlow : ∀ t ∈ Ioo (0 : ℝ) k,
          1 - t / k - Real.sqrt ((2 * k + t) * t) / k ≤
            t⁻¹ * (G (2 * k + t) k - G (2 * k) k) := by
        intro t ht
        have hGt : G (2 * k + t) k =
            2 * k + t - Real.sqrt ((2 * k + t) * t) +
              k * log (1 + (t + Real.sqrt ((2 * k + t) * t)) / k) := by
          rw [(G_eq_closedForm (by linarith [ht.1]) hk).1]
          unfold Gclosed
          rw [if_neg (by linarith [ht.1])]
          congr 2
          · ring
          · congr 1
            have : 2 * k + t - 2 * k = t := by ring
            rw [this]
            field_simp [hk.ne']
            ring
        let u := (t + Real.sqrt ((2 * k + t) * t)) / k
        have hu_nn : 0 ≤ u := div_nonneg (add_nonneg ht.1.le (Real.sqrt_nonneg _)) hk.le
        -- Elementary inequality: u - u^2/2 ≤ log(1 + u) for u ≥ 0
        have hlog_lb : u - u ^ 2 / 2 ≤ log (1 + u) := by
          have hcont : ContinuousOn (fun x => log (1 + x) - (x - x ^ 2 / 2)) (Icc 0 u) := by
            refine (ContinuousOn.log (continuousOn_const.add continuousOn_id)
              (fun x hx => (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne')).sub ?_
            fun_prop
          have hmono : MonotoneOn (fun x => log (1 + x) - (x - x ^ 2 / 2)) (Icc 0 u) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
            · intro x hx; rw [interior_Icc] at hx
              have hd1 := ((hasDerivAt_id x).const_add 1).log (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
              have hd2 : HasDerivAt (fun s => s - s ^ 2 / 2) (1 - x) x :=
                ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
              exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
            · intro x hx; rw [interior_Icc] at hx
              have hd1 := ((hasDerivAt_id x).const_add 1).log (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
              have hd2 : HasDerivAt (fun s => s - s ^ 2 / 2) (1 - x) x :=
                ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
              have hd12 : HasDerivAt (fun s => log (1 + s) - (s - s ^ 2 / 2)) (1 / (1 + x) - (1 - x)) x :=
                hd1.sub hd2
              rw [hd12.deriv]
              have h1x : 0 < 1 + x := by linarith [hx.1]
              have heq : 1 / (1 + x) - (1 - x) = x ^ 2 / (1 + x) := by field_simp [h1x.ne']; ring
              rw [heq]
              positivity
          have h0 := hmono ⟨le_rfl, hu_nn⟩ ⟨hu_nn, le_rfl⟩ hu_nn
          simp only [add_zero, log_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
          linarith
        rw [hGt, hG2k]
        have hRsq : Real.sqrt ((2 * k + t) * t) ^ 2 = (2 * k + t) * t :=
          Real.sq_sqrt (mul_nonneg (by linarith [ht.1]) ht.1.le)
        have hmul : k * (u - u ^ 2 / 2) ≤ k * log (1 + u) :=
          mul_le_mul_of_nonneg_left hlog_lb hk.le
        have hdiff_ge : t - t ^ 2 / k - t * Real.sqrt ((2 * k + t) * t) / k ≤
            2 * k + t - Real.sqrt ((2 * k + t) * t) + k * log (1 + u) - 2 * k := by
          have halg : k * (u - u ^ 2 / 2) =
              t + Real.sqrt ((2 * k + t) * t) - (t + Real.sqrt ((2 * k + t) * t)) ^ 2 / (2 * k) := by
            dsimp [u]; field_simp [hk.ne']
          have hsq : (t + Real.sqrt ((2 * k + t) * t)) ^ 2 =
              2 * k * t + 2 * t ^ 2 + 2 * t * Real.sqrt ((2 * k + t) * t) := by
            nlinarith [hRsq]
          have halg2 : (t + Real.sqrt ((2 * k + t) * t)) ^ 2 / (2 * k) =
              t + t ^ 2 / k + t * Real.sqrt ((2 * k + t) * t) / k := by
            rw [hsq]; field_simp [hk.ne']
          linarith
        have hdiv := mul_le_mul_of_nonneg_left hdiff_ge (inv_nonneg.mpr ht.1.le)
        convert hdiv using 1
        field_simp [ht.1.ne', hk.ne']
      have hhigh : ∀ t ∈ Ioo (0 : ℝ) k,
          t⁻¹ * (G (2 * k + t) k - G (2 * k) k) ≤ 1 := by
        intro t ht
        rw [hG2k]
        have hle := G_le_B (by linarith [ht.1] : 0 < 2 * k + t) hk
        have h1 : t⁻¹ * (G (2 * k + t) k - 2 * k) ≤ t⁻¹ * t :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.1.le)
        rwa [inv_mul_cancel₀ ht.1.ne'] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hk) hlow)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hk) hhigh)
      have h1 : Filter.Tendsto (fun t : ℝ => 1 - t / k - Real.sqrt ((2 * k + t) * t) / k)
          (nhdsWithin 0 (Ioi 0)) (nhds (1 - 0 / k - Real.sqrt ((2 * k + 0) * 0) / k)) :=
        ((show Continuous (fun t : ℝ => 1 - t / k - Real.sqrt ((2 * k + t) * t) / k) by fun_prop).tendsto 0).mono_left
          nhdsWithin_le_nhds
      simpa using h1
  · unfold GderivB; rw [if_neg (by linarith)]
    exact h_gt B hgt

/-- `B ↦ G(B, k)` is continuous on `(0, ∞)`. -/
theorem G_continuousOn_B {k : ℝ} (hk : 0 < k) : ContinuousOn (fun B => G B k) (Ioi 0) :=
  fun B hB => (G_hasDerivAt_B hB hk).continuousAt.continuousWithinAt

/-- `B ↦ G(B, k)` is nondecreasing on `(0, ∞)`. -/
theorem G_mono_B {k : ℝ} (hk : 0 < k) : MonotoneOn (fun B => G B k) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0) (G_continuousOn_B hk)
  · intro B hB; rw [interior_Ioi] at hB
    exact (G_hasDerivAt_B hB hk).differentiableAt.differentiableWithinAt
  · intro B hB; rw [interior_Ioi] at hB
    rw [(G_hasDerivAt_B hB hk).deriv]
    exact (GderivB_bounds hB hk).1

/-- Lipschitz bound in `B` (used in Theorem 3(3)):
`|G(B₁, k) - G(B₂, k)| ≤ min(1, 2k / min(B₁, B₂)) * |B₁ - B₂|`. -/
theorem G_lipschitz_B {B₁ B₂ k : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hk : 0 < k) :
    |G B₁ k - G B₂ k| ≤ min 1 (2 * k / min B₁ B₂) * |B₁ - B₂| := by
  wlog hle : B₁ ≤ B₂ generalizing B₁ B₂
  · rw [abs_sub_comm (G B₁ k), abs_sub_comm B₁, min_comm B₁]
    exact this hB₂ hB₁ (le_of_not_ge hle)
  have hmin : min B₁ B₂ = B₁ := min_eq_left hle
  rw [hmin, abs_sub_comm B₁, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hmono := G_mono_B hk hB₁ hB₂ hle
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
  let C := min 1 (2 * k / B₁)
  -- Apply MVT to g(t) = C * t - G(t, k) on [B₁, B₂]
  have hcont : ContinuousOn (fun t => C * t - G t k) (Icc B₁ B₂) :=
    (continuousOn_const.mul continuousOn_id).sub
      ((G_continuousOn_B hk).mono (fun t ht => hB₁.trans_le ht.1))
  have hinc : MonotoneOn (fun t => C * t - G t k) (Icc B₁ B₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    · intro t ht; rw [interior_Icc] at ht
      exact (((hasDerivAt_id t).const_mul C).sub (G_hasDerivAt_B (hB₁.trans ht.1) hk)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have ht0 : 0 < t := hB₁.trans ht.1
      have hd : HasDerivAt (fun s => C * s - G s k) (C * 1 - GderivB t k) t :=
        ((hasDerivAt_id t).const_mul C).sub (G_hasDerivAt_B ht0 hk)
      rw [hd.deriv]
      have hb := (GderivB_bounds ht0 hk).2
      have hdiv : 2 * k / t ≤ 2 * k / B₁ :=
        div_le_div_of_nonneg_left (by linarith) hB₁ ht.1.le
      have hleC : GderivB t k ≤ C := hb.trans (min_le_min_left 1 hdiv)
      linarith
  have h0 := hinc ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  linarith

/-! ### Part 3: Small-`k/B` asymptotics (Lemma 2(2)) -/

set_option maxHeartbeats 800000 in
/-- Explicit non-asymptotic small-`k/B` expansion (Lemma 2(2)):
for `0 < k ≤ B / 4`, `|G(B, k) - (k ln(2eB/k) - k²/(2B))| ≤ 4 k³ / B²`. -/
theorem G_small_ratio_bound {B k : ℝ} (hB : 0 < B) (hk : 0 < k) (hu : k / B ≤ 1 / 4) :
    |G B k - (k * log (2 * Real.exp 1 * B / k) - k ^ 2 / (2 * B))| ≤ 4 * k ^ 3 / B ^ 2 := by
  let u := k / B
  have hu0 : 0 < u := div_pos hk hB
  have hsat : k < B / 2 := by
    have : k ≤ B / 4 := (div_le_iff₀ hB).1 hu |>.trans_eq (by ring)
    linarith
  rw [(G_eq_closedForm hB hk).1]
  unfold Gclosed
  rw [if_neg (not_le.mpr hsat)]
  -- Rewrite in terms of u = k / B ∈ (0, 1/4] and s = √(1 - 2u) ∈ [√(1/2), 1)
  let s := Real.sqrt (1 - 2 * u)
  have h12u : 1 / 2 ≤ 1 - 2 * u := by dsimp [u]; linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - 2 * u := Real.sq_sqrt (by linarith)
  have hR_eq : Real.sqrt (B * (B - 2 * k)) = B * s := by
    have : B * (B - 2 * k) = B ^ 2 * (1 - 2 * u) := by dsimp [u]; field_simp [hB.ne']
    rw [this, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le]
  have hs_ge : 1 / 2 ≤ s := by
    have : (1 / 2 : ℝ) ^ 2 ≤ s ^ 2 := by linarith [hs_sq, h12u]
    nlinarith [hs_pos]
  -- Bounds on 1 - s: 1 - s = 2u / (1 + s), and s = 1 - u - u^2/2 - ...
  -- Specifically: u + u^2/2 ≤ 1 - s ≤ u + u^2/2 + 2 u^3
  have h1ms_lo : u + u ^ 2 / 2 ≤ 1 - s := by
    -- Equivalent to s ≤ 1 - u - u^2/2, i.e., 1 - 2u ≤ (1 - u - u^2/2)^2 = 1 - 2u + u^3 + u^4/4
    have h1 : 0 ≤ 1 - u - u ^ 2 / 2 := by nlinarith [hu, hu0]
    have h2 : s ^ 2 ≤ (1 - u - u ^ 2 / 2) ^ 2 := by
      rw [hs_sq]; nlinarith [pow_pos hu0 3, pow_pos hu0 4]
    nlinarith [hs_pos]
  have h1ms_hi : 1 - s ≤ u + u ^ 2 / 2 + 2 * u ^ 3 := by
    -- Equivalent to 1 - u - u^2/2 - 2u^3 ≤ s
    have h2 : (1 - u - u ^ 2 / 2 - 2 * u ^ 3) ^ 2 ≤ s ^ 2 := by
      rw [hs_sq]
      -- (1 - u - u^2/2 - 2u^3)^2 - (1 - 2u) = -3 u^3 + 17/4 u^4 + 2 u^5 + 4 u^6 ≤ 0 on (0, 1/4]
      have hdiff : (1 - u - u ^ 2 / 2 - 2 * u ^ 3) ^ 2 - (1 - 2 * u) =
          u ^ 3 * (-3 + 17 / 4 * u + 2 * u ^ 2 + 4 * u ^ 3) := by ring
      have hneg : -3 + 17 / 4 * u + 2 * u ^ 2 + 4 * u ^ 3 ≤ 0 := by nlinarith [hu, hu0]
      nlinarith [pow_nonneg hu0.le 3]
    nlinarith [hs_pos]
  -- Now rewrite the log term:
  -- (B - k + B*s) / k = (2B / k) * (1 - (u + (1 - s)) / 2)
  let v := (u + (1 - s)) / 2
  have hv_lo : u + u ^ 2 / 4 ≤ v := by dsimp [v]; linarith
  have hv_hi : v ≤ u + u ^ 2 / 4 + u ^ 3 := by dsimp [v]; linarith
  have hv_le_half : v ≤ 1 / 2 := by nlinarith [hv_hi, hu, hu0]
  have h1mv_pos : 0 < 1 - v := by linarith
  have harg : (B - k + B * s) / k = (2 * B / k) * (1 - v) := by
    dsimp [v, u]; field_simp [hB.ne', hk.ne']; ring
  -- Log bounds: -v - 2v^2 ≤ log(1 - v) ≤ -v for v ∈ (0, 1/2]
  have hlog_hi : log (1 - v) ≤ -v := by
    have := Real.log_le_sub_one_of_pos h1mv_pos; linarith
  have hlog_lo' : -v - 2 * v ^ 2 ≤ log (1 - v) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mv_pos)
    rw [log_inv] at h
    have hle2 : (1 - v)⁻¹ - 1 ≤ v + 2 * v ^ 2 := by
      have h1 : (1 - v)⁻¹ - 1 = v / (1 - v) := by field_simp [h1mv_pos.ne']; ring
      rw [h1, div_le_iff₀ h1mv_pos]
      nlinarith [hv_le_half, hv_lo, hu0]
    linarith
  -- Combine!
  have hlog_exp : log (2 * Real.exp 1 * B / k) = 1 + log (2 * B / k) := by
    have h1 : 2 * Real.exp 1 * B / k = Real.exp 1 * (2 * B / k) := by ring
    rw [h1, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  rw [hR_eq, harg, Real.log_mul (by positivity) h1mv_pos.ne', hlog_exp]
  have hdiff_eq :
      B - B * s + k * (log (2 * B / k) + log (1 - v)) -
        (k * (1 + log (2 * B / k)) - k ^ 2 / (2 * B)) =
      B * (1 - s - u + u ^ 2 / 2) + k * log (1 - v) := by
    dsimp [u]; field_simp [hB.ne']; ring
  rw [hdiff_eq]
  -- Upper bound: B*(u^2 + 2u^3) + k*(-u - u^2/4) = B*(2u^3 - u^3/4) = 7/4 B u^3 ≤ 4 B u^3
  -- Lower bound: B*(u^2) + k*(-u - u^2/4 - u^3 - 2 v^2) ≥ B*(u^2 - u^2 - u^3/4 - u^4 - 2 u v^2)
  -- Since v ≤ 5/4 u, 2 u v^2 ≤ 25/8 u^3, total ≥ -(1/4 + 1/4 + 25/8) B u^3 = -29/8 B u^3 ≥ -4 B u^3!
  have hv_bound : v ≤ (5 / 4 : ℝ) * u := by nlinarith [hv_hi, hu, hu0]
  have hBu3 : 4 * (B * u ^ 3) = 4 * k ^ 3 / B ^ 2 := by dsimp [u]; field_simp [hB.ne']
  have hku : k = B * u := by dsimp [u]; field_simp [hB.ne']
  rw [abs_le]
  constructor
  · have h1 : B * (u ^ 2) ≤ B * (1 - s - u + u ^ 2 / 2) := by
      nlinarith [h1ms_lo, hB]
    have h2 : k * (-v - 2 * v ^ 2) ≤ k * log (1 - v) :=
      mul_le_mul_of_nonneg_left hlog_lo' hk.le
    have h3 : -(4 : ℝ) * (B * u ^ 3) ≤ B * u ^ 2 + B * u * (-v - 2 * v ^ 2) := by
      have hv2 : v ^ 2 ≤ (25 / 16 : ℝ) * u ^ 2 := by nlinarith [hv_bound, hv_lo, hu0]
      have hu4 : u ^ 4 ≤ (1 / 4 : ℝ) * u ^ 3 := by
        have : u ^ 4 = u * u ^ 3 := by ring
        rw [this]; nlinarith [hu, pow_pos hu0 3]
      have hcore : -(4 : ℝ) * u ^ 3 ≤ u ^ 2 + u * (-v - 2 * v ^ 2) := by
        have h1' : -(u + u ^ 2 / 4 + u ^ 3) - 2 * ((25 / 16 : ℝ) * u ^ 2) ≤ -v - 2 * v ^ 2 := by linarith
        have h2' : u * (-(u + u ^ 2 / 4 + u ^ 3) - 2 * ((25 / 16 : ℝ) * u ^ 2)) ≤ u * (-v - 2 * v ^ 2) :=
          mul_le_mul_of_nonneg_left h1' hu0.le
        have h3' : u ^ 2 + u * (-(u + u ^ 2 / 4 + u ^ 3) - 2 * ((25 / 16 : ℝ) * u ^ 2)) =
            -(27 / 8 : ℝ) * u ^ 3 - u ^ 4 := by ring
        linarith
      have := mul_le_mul_of_nonneg_left hcore hB.le
      linarith
    rw [← hBu3]; rw [← hku] at h3; linarith
  · have h1 : B * (1 - s - u + u ^ 2 / 2) ≤ B * (u ^ 2 + 2 * u ^ 3) := by
      nlinarith [h1ms_hi, hB]
    have h2 : k * log (1 - v) ≤ k * (-v) := mul_le_mul_of_nonneg_left hlog_hi hk.le
    have h3 : B * (u ^ 2 + 2 * u ^ 3) + B * u * (-v) ≤ 4 * (B * u ^ 3) := by
      nlinarith [hB, hu0, hv_lo, pow_pos hu0 3]
    rw [← hBu3]; rw [← hku] at h3; linarith

/-! ### Part 4: Integral identity (Lemma 2(3)) -/

/-- For `0 < x < A`, `2 arcosh(√(A/x)) = log((2A - x + √(4A(A-x))) / x)`. -/
theorem two_arcosh_sqrt_eq_log {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (hxA : x ≤ A) :
    2 * Real.arcosh (Real.sqrt (A / x)) =
      log ((2 * A - x + Real.sqrt (4 * A * (A - x))) / x) := by
  have hge1 : 1 ≤ Real.sqrt (A / x) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    rw [one_pow, one_le_div hx]; exact hxA
  unfold Real.arcosh
  have hpos : 0 < Real.sqrt (A / x) + Real.sqrt (Real.sqrt (A / x) ^ 2 - 1) := by positivity
  rw [show (2 : ℝ) * log (Real.sqrt (A / x) + Real.sqrt (Real.sqrt (A / x) ^ 2 - 1)) =
      log ((Real.sqrt (A / x) + Real.sqrt (Real.sqrt (A / x) ^ 2 - 1)) ^ 2) by
    rw [Real.log_pow]; norm_num]
  congr 1
  have hsq1 : Real.sqrt (A / x) ^ 2 = A / x := Real.sq_sqrt (by positivity)
  have hsub_nn : 0 ≤ A / x - 1 := by rw [sub_nonneg, one_le_div hx]; exact hxA
  have hsq2 : Real.sqrt (Real.sqrt (A / x) ^ 2 - 1) ^ 2 = A / x - 1 := by
    rw [hsq1, Real.sq_sqrt hsub_nn]
  have hcross : 2 * Real.sqrt (A / x) * Real.sqrt (Real.sqrt (A / x) ^ 2 - 1) =
      Real.sqrt (4 * A * (A - x)) / x := by
    rw [hsq1, mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hprod : (A / x) * (A / x - 1) = A * (A - x) / x ^ 2 := by field_simp [hx.ne']
    rw [hprod, Real.sqrt_div (by nlinarith), Real.sqrt_sq hx.le]
    have h4 : Real.sqrt (4 * A * (A - x)) = 2 * Real.sqrt (A * (A - x)) := by
      rw [show 4 * A * (A - x) = 2 ^ 2 * (A * (A - x)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [h4]; ring
  rw [add_sq, hcross, hsq2, hsq1]
  field_simp [hx.ne']
  ring

/-- Derivative of `x ↦ G(2A, x)` for `0 < x < A` is `2 arcosh(√(A/x))`. -/
theorem G_hasDerivAt_k {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (hxA : x < A) :
    HasDerivAt (fun t => G (2 * A) t) (2 * Real.arcosh (Real.sqrt (A / x))) x := by
  have hev : (fun t => G (2 * A) t) =ᶠ[nhds x]
      (fun t => 2 * A - Real.sqrt (2 * A * (2 * A - 2 * t)) +
        t * log ((2 * A - t + Real.sqrt (2 * A * (2 * A - 2 * t))) / t)) := by
    filter_upwards [Ioo_mem_nhds hx hxA] with t ht
    rw [(G_eq_closedForm (by linarith) ht.1).1]
    unfold Gclosed
    rw [if_neg (by linarith [ht.2])]
  rw [hev.hasDerivAt_iff, two_arcosh_sqrt_eq_log hA hx hxA.le]
  let R := Real.sqrt (2 * A * (2 * A - 2 * x))
  have hdisc : 0 < 2 * A * (2 * A - 2 * x) := by nlinarith
  have hRpos : 0 < R := Real.sqrt_pos.mpr hdisc
  have hRsq : R ^ 2 = 4 * A * (A - x) := by
    dsimp [R]; rw [Real.sq_sqrt hdisc.le]; ring
  have hReq : R = Real.sqrt (4 * A * (A - x)) := by
    dsimp [R]; congr 1; ring
  have hd_disc : HasDerivAt (fun t => 2 * A * (2 * A - 2 * t)) (-4 * A) x := by
    have hd := ((hasDerivAt_const x (2 * A)).sub ((hasDerivAt_id x).const_mul 2)).const_mul (2 * A)
    exact hd.congr_deriv (by ring)
  have hd_R : HasDerivAt (fun t => Real.sqrt (2 * A * (2 * A - 2 * t))) (-2 * A / R) x := by
    have hd := hd_disc.sqrt hdisc.ne'
    refine hd.congr_deriv ?_
    dsimp [R]
    field_simp [hRpos.ne']
    ring
  have hnum_pos : 0 < 2 * A - x + R := by linarith
  have hd_num : HasDerivAt (fun t => 2 * A - t + Real.sqrt (2 * A * (2 * A - 2 * t)))
      (-1 + -2 * A / R) x :=
    (((hasDerivAt_const x (2 * A)).sub (hasDerivAt_id x)).add hd_R).congr_deriv (by ring)
  have hd_arg : HasDerivAt (fun t => (2 * A - t + Real.sqrt (2 * A * (2 * A - 2 * t))) / t)
      (((-1 + -2 * A / R) * x - (2 * A - x + R) * 1) / x ^ 2) x :=
    (hd_num.div (hasDerivAt_id x) hx.ne').congr_deriv (by rfl)
  have hd_log := hd_arg.log (div_pos hnum_pos hx).ne'
  have hd_prod := (hasDerivAt_id x).mul hd_log
  have htotal : HasDerivAt (fun t => 2 * A - Real.sqrt (2 * A * (2 * A - 2 * t)) +
      t * log ((2 * A - t + Real.sqrt (2 * A * (2 * A - 2 * t))) / t))
      (0 - -2 * A / R + (1 * log ((2 * A - x + R) / x) +
        x * (((-1 + -2 * A / R) * x - (2 * A - x + R) * 1) / x ^ 2 / ((2 * A - x + R) / x)))) x :=
    ((hasDerivAt_const x (2 * A)).sub hd_R).add hd_prod
  have hval : 0 - -2 * A / R + (1 * log ((2 * A - x + R) / x) +
        x * (((-1 + -2 * A / R) * x - (2 * A - x + R) * 1) / x ^ 2 / ((2 * A - x + R) / x))) =
      log ((2 * A - x + Real.sqrt (4 * A * (A - x))) / x) := by
    rw [← hReq]
    have halg : -(-2 * A / R) +
        x * (((-1 + -2 * A / R) * x - (2 * A - x + R) * 1) / x ^ 2 / ((2 * A - x + R) / x)) = 0 := by
      field_simp [hRpos.ne', hx.ne', hnum_pos.ne']
      nlinarith [hRsq]
    linarith
  rwa [hval] at htotal

/-- `G(2A, x) → 0` as `x → 0⁺`. -/
theorem G_tendsto_zero_right {A : ℝ} (hA : 0 < A) :
    Filter.Tendsto (fun x => G (2 * A) x) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hlo : ∀ x ∈ Ioo (0 : ℝ) (A / 2), 0 ≤ G (2 * A) x :=
    fun x hx => (G_pos (by linarith) hx.1).le
  have hhi : ∀ x ∈ Ioo (0 : ℝ) (A / 2),
      G (2 * A) x ≤ x * log (4 * Real.exp 1 * A / x) + 4 * x ^ 3 / (2 * A) ^ 2 := by
    intro x hx
    have hu : x / (2 * A) ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith [hx.2]
    have hb := G_small_ratio_bound (by linarith : 0 < 2 * A) hx.1 hu
    have hle := (abs_le.mp hb).2
    have hsq_nn : 0 ≤ x ^ 2 / (2 * (2 * A)) := by positivity
    have hmul : 2 * Real.exp 1 * (2 * A) / x = 4 * Real.exp 1 * A / x := by ring
    rw [hmul] at hle
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity : 0 < A / 2)) hlo)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity : 0 < A / 2)) hhi)
  have hlog : Filter.Tendsto (fun x : ℝ => x * log (4 * Real.exp 1 * A / x))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have heq : (fun x : ℝ => x * log (4 * Real.exp 1 * A / x)) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun x : ℝ => x * log (4 * Real.exp 1 * A) - x * log x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.log_div (by positivity) hx.ne']; ring
    rw [Filter.tendsto_congr' heq]
    have h1 : Filter.Tendsto (fun x : ℝ => x * log (4 * Real.exp 1 * A))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun x : ℝ => x * log (4 * Real.exp 1 * A)) :=
        continuous_id.mul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun x : ℝ => x * log x) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have ha : Filter.Tendsto (fun y : ℝ => log y / y) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hcomp := (ha.comp tendsto_inv_nhdsGT_zero).neg
      rw [neg_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Function.comp_apply, Real.log_inv, div_inv_eq_mul]; ring
    simpa using h1.sub h2
  have hcub : Filter.Tendsto (fun x : ℝ => 4 * x ^ 3 / (2 * A) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun x : ℝ => 4 * x ^ 3 / (2 * A) ^ 2) (nhds 0) (nhds 0) := by
      simpa using (show Continuous (fun x : ℝ => 4 * x ^ 3 / (2 * A) ^ 2) by fun_prop).tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  simpa using hlog.add hcub

/-- Lemma 2(3): Exact integral identity `G(2A, k) = ∫₀^{min(k, A)} 2 arcosh(√(A/x)) dx`. -/
theorem G_integral_identity {A k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    G (2 * A) k = ∫ x in (0 : ℝ)..min k A, 2 * Real.arcosh (Real.sqrt (A / x)) := by
  let m := min k A
  have hm_pos : 0 < m := lt_min hk hA
  have hm_le_A : m ≤ A := min_le_right k A
  have hGm : G (2 * A) k = G (2 * A) m := by
    by_cases h : k ≤ A
    · simp [m, min_eq_left h]
    · push Not at h
      simp only [m, min_eq_right h.le]
      rw [(G_eq_closedForm (by linarith) hk).1, (G_eq_closedForm (by linarith) hA).1]
      unfold Gclosed
      rw [if_pos (by linarith), if_pos (by linarith)]
  rw [hGm]
  -- For any 0 < ε < m, ∫_ε^m f(x) dx = G(2A, m) - G(2A, ε)
  -- First show f is intervalIntegrable on [0, m] by dominating with log(4A/x)
  let f : ℝ → ℝ := fun x => 2 * Real.arcosh (Real.sqrt (A / x))
  have hf_nn : ∀ x ∈ Ioc (0 : ℝ) m, 0 ≤ f x := fun x hx => by
    dsimp [f]; unfold Real.arcosh
    have hge1 : 1 ≤ Real.sqrt (A / x) := by
      rw [Real.le_sqrt (by norm_num) (div_nonneg hA.le hx.1.le), one_pow, one_le_div hx.1]
      exact hx.2.trans hm_le_A
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.sqrt_nonneg (Real.sqrt (A / x) ^ 2 - 1)]))
  have hf_le : ∀ x ∈ Ioc (0 : ℝ) m, f x ≤ log (4 * A) - log x := by
    intro x hx
    have hxA : x ≤ A := hx.2.trans hm_le_A
    rw [show f x = log ((2 * A - x + Real.sqrt (4 * A * (A - x))) / x) from
      two_arcosh_sqrt_eq_log hA hx.1 hxA]
    rw [Real.log_div (by have : 0 ≤ Real.sqrt (4 * A * (A - x)) := Real.sqrt_nonneg _; linarith) hx.1.ne']
    have hsqrt_le : Real.sqrt (4 * A * (A - x)) ≤ 2 * A := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith [hx.1]⟩
    have hnum_le : 2 * A - x + Real.sqrt (4 * A * (A - x)) ≤ 4 * A := by linarith [hx.1]
    have hnum_pos : 0 < 2 * A - x + Real.sqrt (4 * A * (A - x)) := by
      have := Real.sqrt_nonneg (4 * A * (A - x)); linarith
    linarith [Real.log_le_log hnum_pos hnum_le]
  have hf_cont_on : ∀ ε ∈ Ioo (0 : ℝ) m, ContinuousOn f (Icc ε m) := by
    intro ε hε
    have heq : EqOn f (fun x => log ((2 * A - x + Real.sqrt (4 * A * (A - x))) / x)) (Icc ε m) :=
      fun x hx => two_arcosh_sqrt_eq_log hA (hε.1.trans_le hx.1) (hx.2.trans hm_le_A)
    refine ContinuousOn.congr ?_ heq
    refine ContinuousOn.log ?_ ?_
    · refine ((continuousOn_const.sub continuousOn_id).add
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sqrt)).div
        continuousOn_id (fun x hx => (hε.1.trans_le hx.1).ne')
    · intro x hx
      have hx0 : 0 < x := hε.1.trans_le hx.1
      have hxA : x ≤ A := hx.2.trans hm_le_A
      have hnn := Real.sqrt_nonneg (4 * A * (A - x))
      exact (div_pos (by linarith) hx0).ne'
  have hFTC : ∀ ε ∈ Ioo (0 : ℝ) m,
      ∫ x in ε..m, f x = G (2 * A) m - G (2 * A) ε := by
    intro ε hε
    have hint : IntervalIntegrable f MeasureTheory.volume ε m :=
      (hf_cont_on ε hε).intervalIntegrable_of_Icc hε.2.le
    have hcontG : ContinuousOn (fun t => G (2 * A) t) (Icc ε m) := by
      have heq : EqOn (fun t => G (2 * A) t)
          (fun t => 2 * A - Real.sqrt (2 * A * (2 * A - 2 * t)) +
            t * log ((2 * A - t + Real.sqrt (2 * A * (2 * A - 2 * t))) / t)) (Icc ε m) := by
        intro t ht
        have ht0 : 0 < t := hε.1.trans_le ht.1
        have htA : t ≤ A := ht.2.trans hm_le_A
        dsimp only
        rw [(G_eq_closedForm (by linarith) ht0).1]
        unfold Gclosed
        by_cases hteq : t = A
        · rw [hteq]
          simp only [show A ≥ 2 * A / 2 by linarith, ↓reduceIte,
            show 2 * A - 2 * A = 0 by ring, mul_zero, Real.sqrt_zero, sub_zero, add_zero]
          have : (2 * A - A) / A = 1 := by field_simp [hA.ne']; ring
          rw [this, Real.log_one, mul_zero, add_zero]
        · rw [if_neg (by linarith [lt_of_le_of_ne htA hteq])]
      refine ContinuousOn.congr ?_ heq
      refine (continuousOn_const.sub
        ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))).sqrt)).add ?_
      refine continuousOn_id.mul (ContinuousOn.log ?_ ?_)
      · refine ((continuousOn_const.sub continuousOn_id).add
          ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))).sqrt)).div
          continuousOn_id (fun t ht => (hε.1.trans_le ht.1).ne')
      · intro t ht
        have ht0 : 0 < t := hε.1.trans_le ht.1
        have htA : t ≤ A := ht.2.trans hm_le_A
        have hnn := Real.sqrt_nonneg (2 * A * (2 * A - 2 * t))
        exact (div_pos (by linarith) ht0).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le hcontG
      (fun x hx => G_hasDerivAt_k hA (hε.1.trans hx.1) (hx.2.trans_le hm_le_A)) hint
  -- Show f is integrable on [0, m] via domination by log(4A) - log x
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 m := by
    have hdom : IntervalIntegrable (fun x => log (4 * A) - log x) MeasureTheory.volume 0 m :=
      intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm_pos.le] at hdom ⊢
    refine hdom.mono' ?_ ?_
    · have hcont_Ioc : ContinuousOn f (Ioc 0 m) := by
        have heq : EqOn f (fun x => log ((2 * A - x + Real.sqrt (4 * A * (A - x))) / x)) (Ioc 0 m) :=
          fun x hx => two_arcosh_sqrt_eq_log hA hx.1 (hx.2.trans hm_le_A)
        refine ContinuousOn.congr ?_ heq
        refine ContinuousOn.log ?_ ?_
        · refine ((continuousOn_const.sub continuousOn_id).add
            ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sqrt)).div
            continuousOn_id (fun x hx => hx.1.ne')
        · intro x hx
          have hnn := Real.sqrt_nonneg (4 * A * (A - x))
          exact (div_pos (by linarith [hx.1, hx.2.trans hm_le_A]) hx.1).ne'
      exact hcont_Ioc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x hx)]
      exact hf_le x hx
  -- Take ε → 0⁺ in hFTC!
  have htend_int : Filter.Tendsto (fun ε => ∫ x in ε..m, f x) (nhdsWithin 0 (Ioi 0))
      (nhds (∫ x in (0 : ℝ)..m, f x)) := by
    have hf_uIcc : MeasureTheory.IntegrableOn f (uIcc 0 m) MeasureTheory.volume := by
      rw [uIcc_of_le hm_pos.le]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm_pos.le).mp hf_int).congr_set_ae
        MeasureTheory.Ioc_ae_eq_Icc.symm
    have hc := intervalIntegral.continuousOn_primitive_interval_left hf_uIcc 0
      Set.left_mem_uIcc
    have hsub : Ioo (0 : ℝ) m ⊆ uIcc 0 m := fun x hx => by
      rw [uIcc_of_le hm_pos.le]; exact ⟨hx.1.le, hx.2.le⟩
    exact hc.tendsto.mono_left (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hm_pos) hsub))
  have htend_G : Filter.Tendsto (fun ε => G (2 * A) m - G (2 * A) ε) (nhdsWithin 0 (Ioi 0))
      (nhds (G (2 * A) m)) := by
    simpa using tendsto_const_nhds.sub (G_tendsto_zero_right hA)
  have hev : (fun ε => ∫ x in ε..m, f x) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun ε => G (2 * A) m - G (2 * A) ε) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hm_pos) hFTC
  exact tendsto_nhds_unique htend_G (htend_int.congr' hev)

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
