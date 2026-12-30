import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateCurve

/-!
# Appendix A (Part 4): Subsequence Localization & Primal Recovery (Theorem 5(2))

Proves:
1. `twoPtJ_ge_branch_of_small_lam`: global two-point dual optimality via subsequence localization
   on the compact normalized box `[0, 8] × [0, 1] × [0, 8] × [0, 1]`.
2. **Theorem 5(2)** (`exact_lowrate_bt_curve`): exact single-letter Berger–Tung curve
   `R_sum^{BT}(D, D)` for `D = 1/2 - ε` and all sufficiently small `ε > 0`.
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. A Priori Sum-Rate Lower Bounds & Swap Symmetry -/

private lemma psiNats_pair (z : ℝ) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    (psiNats z + psiNats (-z)) / 2 = phiNats z := by
  have hpsi_eq : ∀ w : ℝ, -1 ≤ w → psiNats w = (1 + w) * Real.log (1 + w) := fun w hw => by
    unfold psiNats
    rcases hw.eq_or_lt with rfl | hlt
    · simp
    · rw [if_neg (not_le.mpr (by linarith))]
  rw [hpsi_eq z hz1, hpsi_eq (-z) (by linarith), phiNats_eq hz1 hz2]
  unfold Real.binEntropy
  rw [show 1 - (1 + z) / 2 = (1 - z) / 2 by ring, Real.log_inv, Real.log_inv]
  have ha' : (1 + z) / 2 * Real.log ((1 + z) / 2) = (1 + z) / 2 * Real.log (1 + z) - (1 + z) / 2 * Real.log 2 := by
    rcases (show 0 ≤ 1 + z by linarith).eq_or_lt with h0 | hpos
    · have : 1 + z = 0 := h0.symm; simp [this]
    · rw [Real.log_div hpos.ne' two_ne_zero]; ring
  have hb' : (1 - z) / 2 * Real.log ((1 - z) / 2) = (1 - z) / 2 * Real.log (1 - z) - (1 - z) / 2 * Real.log 2 := by
    rcases (show 0 ≤ 1 - z by linarith).eq_or_lt with h0 | hpos
    · have : 1 - z = 0 := h0.symm; simp [this]
    · rw [Real.log_div hpos.ne' two_ne_zero]; ring
  rw [show 1 + -z = 1 - z by ring]
  linarith

set_option maxHeartbeats 600000 in
/-- A priori lower bounds on `twoPtS`:
    `(1 - ρ² / 2) * ((ap * am + bp * bm) / 2) ≤ twoPtS` and
    `(ap * am + bp * bm) / 2 - ρ² * (ap * am) * (bp * bm) ≤ twoPtS`. -/
lemma twoPtS_lower_bounds {ρ ap am bp bm : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hap0 : 0 ≤ ap) (hap1 : ap ≤ 1) (ham0 : 0 ≤ am) (ham1 : am ≤ 1)
    (hbp0 : 0 ≤ bp) (hbp1 : bp ≤ 1) (hbm0 : 0 ≤ bm) (hbm1 : bm ≤ 1) :
    (1 - ρ ^ 2 / 2) * ((ap * am + bp * bm) / 2) ≤ twoPtS ρ ap am bp bm ∧
    (ap * am + bp * bm) / 2 - ρ ^ 2 * (ap * am) * (bp * bm) ≤ twoPtS ρ ap am bp bm := by
  have hP0 := twoPtP_nonneg hap0 ham0
  have hQ0 := twoPtQ_nonneg hap0 ham0
  have hPb0 := twoPtP_nonneg hbp0 hbm0
  have hQb0 := twoPtQ_nonneg hbp0 hbm0
  have hrateA : (ap * am) / 2 ≤ twoPtRate ap am := by
    unfold twoPtRate
    have h1 := phiNats_ge_half_sq (by linarith : -1 ≤ ap) hap1
    have h2 := phiNats_ge_half_sq (by linarith : -1 ≤ am) ham1
    have hv := twoPt_var hap0 ham0
    nlinarith [mul_le_mul_of_nonneg_left h1 hP0, mul_le_mul_of_nonneg_left h2 hQ0]
  have hrateB : (bp * bm) / 2 ≤ twoPtRate bp bm := by
    unfold twoPtRate
    have h1 := phiNats_ge_half_sq (by linarith : -1 ≤ bp) hbp1
    have h2 := phiNats_ge_half_sq (by linarith : -1 ≤ bm) hbm1
    have hv := twoPt_var hbp0 hbm0
    nlinarith [mul_le_mul_of_nonneg_left h1 hPb0, mul_le_mul_of_nonneg_left h2 hQb0]
  have hMI_quad : twoPtMI ρ ap am bp bm ≤ ρ ^ 2 * (ap * am) * (bp * bm) := by
    unfold twoPtMI
    have hle1 : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → ρ * x * y ≤ 1 := fun x y hx0 hx1 hy0 hy1 =>
      (mul_le_mul (mul_le_mul hρ1 hx1 hx0 zero_le_one |>.trans_eq (one_mul 1)) hy1 hy0 zero_le_one).trans_eq (one_mul 1)
    have h1 := psiNats_le_add_sq (by linarith [mul_nonneg (mul_nonneg hρ0 hap0) hbp0] : -1 ≤ ρ * ap * bp)
    have h2 := psiNats_le_add_sq (by linarith [hle1 ap bm hap0 hap1 hbm0 hbm1] : -1 ≤ -(ρ * ap * bm))
    have h3 := psiNats_le_add_sq (by linarith [hle1 am bp ham0 ham1 hbp0 hbp1] : -1 ≤ -(ρ * am * bp))
    have h4 := psiNats_le_add_sq (by linarith [mul_nonneg (mul_nonneg hρ0 ham0) hbm0] : -1 ≤ ρ * am * bm)
    have hlin : twoPtP ap am * twoPtP bp bm * (ρ * ap * bp) +
        twoPtP ap am * twoPtQ bp bm * (-(ρ * ap * bm)) +
        twoPtQ ap am * twoPtP bp bm * (-(ρ * am * bp)) +
        twoPtQ ap am * twoPtQ bp bm * (ρ * am * bm) = 0 := by
      have hA := twoPt_mean_zero hap0 ham0
      have hB := twoPt_mean_zero hbp0 hbm0
      have : (twoPtP ap am * ap + twoPtQ ap am * (-am)) *
          (twoPtP bp bm * bp + twoPtQ bp bm * (-bm)) = 0 := by rw [hA, zero_mul]
      linear_combination ρ * this
    have hsq : twoPtP ap am * twoPtP bp bm * (ρ * ap * bp) ^ 2 +
        twoPtP ap am * twoPtQ bp bm * (-(ρ * ap * bm)) ^ 2 +
        twoPtQ ap am * twoPtP bp bm * (-(ρ * am * bp)) ^ 2 +
        twoPtQ ap am * twoPtQ bp bm * (ρ * am * bm) ^ 2 = ρ ^ 2 * (ap * am) * (bp * bm) := by
      have hA := twoPt_var hap0 ham0
      have hB := twoPt_var hbp0 hbm0
      have : (twoPtP ap am * ap ^ 2 + twoPtQ ap am * (-am) ^ 2) *
          (twoPtP bp bm * bp ^ 2 + twoPtQ bp bm * (-bm) ^ 2) = (ap * am) * (bp * bm) := by rw [hA, hB]
      linear_combination ρ ^ 2 * this
    have hsum := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg hP0 hPb0))
                  (mul_le_mul_of_nonneg_left h2 (mul_nonneg hP0 hQb0)))
      (add_le_add (mul_le_mul_of_nonneg_left h3 (mul_nonneg hQ0 hPb0))
                  (mul_le_mul_of_nonneg_left h4 (mul_nonneg hQ0 hQb0)))
    linarith
  have hpsi_conv : ∀ (t y : ℝ), -1 ≤ t → t ≤ 1 → -1 ≤ y → y ≤ 1 →
      psiNats (t * y) ≤ ((1 + y) / 2) * psiNats t + ((1 - y) / 2) * psiNats (-t) := by
    intro t y ht1 ht2 hy1 hy2
    have hconv := Real.convexOn_mul_log
    have hcomb := hconv.2 (show 1 + t ∈ Ici (0 : ℝ) by simp; linarith)
      (show 1 - t ∈ Ici (0 : ℝ) by simp; linarith) (by linarith : 0 ≤ (1 + y) / 2)
      (by linarith : 0 ≤ (1 - y) / 2) (by ring)
    simp only [smul_eq_mul] at hcomb
    have heq : (1 + y) / 2 * (1 + t) + (1 - y) / 2 * (1 - t) = 1 + t * y := by ring
    rw [heq] at hcomb
    have hpsi_eq : ∀ z : ℝ, -1 ≤ z → psiNats z = (1 + z) * Real.log (1 + z) := fun z hz => by
      unfold psiNats
      rcases hz.eq_or_lt with rfl | hlt
      · simp
      · rw [if_neg (not_le.mpr (by linarith))]
    rw [hpsi_eq (t * y) (by nlinarith), hpsi_eq t ht1, hpsi_eq (-t) (by linarith)]
    simpa [sub_eq_add_neg] using hcomb
  have hMI_le_A : twoPtMI ρ ap am bp bm ≤ ρ ^ 2 * twoPtRate ap am := by
    unfold twoPtMI twoPtRate
    have hPbQ := twoPtP_add_twoPtQ hbp0 hbm0
    have hBmean := twoPt_mean_zero hbp0 hbm0
    have hrow : ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        twoPtP bp bm * psiNats (ρ * x * bp) + twoPtQ bp bm * psiNats (ρ * x * (-bm)) ≤
        ρ ^ 2 * phiNats x := by
      intro x hx1 hx2
      have hc1 := hpsi_conv (ρ * x) bp (by nlinarith) (by nlinarith) (by linarith) hbp1
      have hc2 := hpsi_conv (ρ * x) (-bm) (by nlinarith) (by nlinarith) (by linarith) (by linarith)
      have hsum := add_le_add (mul_le_mul_of_nonneg_left hc1 hPb0) (mul_le_mul_of_nonneg_left hc2 hQb0)
      have hsimp : twoPtP bp bm * ((1 + bp) / 2 * psiNats (ρ * x) + (1 - bp) / 2 * psiNats (-(ρ * x))) +
          twoPtQ bp bm * ((1 + -bm) / 2 * psiNats (ρ * x) + (1 - -bm) / 2 * psiNats (-(ρ * x))) =
          (psiNats (ρ * x) + psiNats (-(ρ * x))) / 2 := by
        linear_combination (psiNats (ρ * x) + psiNats (-(ρ * x))) / 2 * hPbQ +
          (psiNats (ρ * x) - psiNats (-(ρ * x))) / 2 * hBmean
      rw [hsimp, psiNats_pair (ρ * x) (by nlinarith) (by nlinarith)] at hsum
      exact le_trans hsum (phiNats_scale_le hρ0 hρ1 hx1 hx2)
    have hr1 := hrow ap (by linarith) hap1
    have hr2 := hrow (-am) (by linarith) (by linarith)
    rw [phiNats_neg] at hr2
    have h1 : ρ * ap * -bm = -(ρ * ap * bm) := by ring
    have h2 : ρ * -am * bp = -(ρ * am * bp) := by ring
    have h3 : ρ * -am * -bm = ρ * am * bm := by ring
    rw [h1] at hr1; rw [h2, h3] at hr2
    nlinarith [mul_le_mul_of_nonneg_left hr1 hP0, mul_le_mul_of_nonneg_left hr2 hQ0]
  have hMI_le_B : twoPtMI ρ ap am bp bm ≤ ρ ^ 2 * twoPtRate bp bm := by
    unfold twoPtMI twoPtRate
    have hPQ := twoPtP_add_twoPtQ hap0 ham0
    have hAmean := twoPt_mean_zero hap0 ham0
    have hrow : ∀ y : ℝ, -1 ≤ y → y ≤ 1 →
        twoPtP ap am * psiNats (ρ * y * ap) + twoPtQ ap am * psiNats (ρ * y * (-am)) ≤
        ρ ^ 2 * phiNats y := by
      intro y hy1 hy2
      have hc1 := hpsi_conv (ρ * y) ap (by nlinarith) (by nlinarith) (by linarith) hap1
      have hc2 := hpsi_conv (ρ * y) (-am) (by nlinarith) (by nlinarith) (by linarith) (by linarith)
      have hsum := add_le_add (mul_le_mul_of_nonneg_left hc1 hP0) (mul_le_mul_of_nonneg_left hc2 hQ0)
      have hsimp : twoPtP ap am * ((1 + ap) / 2 * psiNats (ρ * y) + (1 - ap) / 2 * psiNats (-(ρ * y))) +
          twoPtQ ap am * ((1 + -am) / 2 * psiNats (ρ * y) + (1 - -am) / 2 * psiNats (-(ρ * y))) =
          (psiNats (ρ * y) + psiNats (-(ρ * y))) / 2 := by
        linear_combination (psiNats (ρ * y) + psiNats (-(ρ * y))) / 2 * hPQ +
          (psiNats (ρ * y) - psiNats (-(ρ * y))) / 2 * hAmean
      rw [hsimp, psiNats_pair (ρ * y) (by nlinarith) (by nlinarith)] at hsum
      exact le_trans hsum (phiNats_scale_le hρ0 hρ1 hy1 hy2)
    have hr1 := hrow bp (by linarith) hbp1
    have hr2 := hrow (-bm) (by linarith) (by linarith)
    rw [phiNats_neg] at hr2
    have h1 : ρ * bp * ap = ρ * ap * bp := by ring
    have h2 : ρ * bp * -am = -(ρ * am * bp) := by ring
    have h3 : ρ * -bm * ap = -(ρ * ap * bm) := by ring
    have h4 : ρ * -bm * -am = ρ * am * bm := by ring
    rw [h1, h2] at hr1; rw [h3, h4] at hr2
    nlinarith [mul_le_mul_of_nonneg_left hr1 hPb0, mul_le_mul_of_nonneg_left hr2 hQb0]
  unfold twoPtS
  constructor
  · have havg : twoPtMI ρ ap am bp bm ≤ (ρ ^ 2 / 2) * (twoPtRate ap am + twoPtRate bp bm) := by linarith
    have hc_nn : 0 ≤ 1 - ρ ^ 2 / 2 := by nlinarith
    nlinarith
  · linarith

lemma twoPtJ_swap (ρ lam ap am bp bm : ℝ) :
    twoPtJ ρ lam bp bm ap am = twoPtJ ρ lam ap am bp bm := by
  unfold twoPtJ twoPtS twoPtMI twoPtF
  have h1 : ρ * bp * ap = ρ * ap * bp := by ring
  have h2 : -(ρ * bp * am) = -(ρ * am * bp) := by ring
  have h3 : -(ρ * bm * ap) = -(ρ * ap * bm) := by ring
  have h4 : ρ * bm * am = ρ * am * bm := by ring
  have a1 : |bp + ρ * ap| = |ρ * ap + bp| := by ring_nf
  have a2 : |ρ * bp + ap| = |ap + ρ * bp| := by ring_nf
  have a3 : |bp - ρ * am| = |-ρ * am + bp| := by ring_nf
  have a4 : |ρ * bp - am| = |-am + ρ * bp| := by ring_nf
  have a5 : |-bm + ρ * ap| = |ρ * ap - bm| := by ring_nf
  have a6 : |-ρ * bm + ap| = |ap - ρ * bm| := by ring_nf
  have a7 : |-bm - ρ * am| = |-ρ * am - bm| := by ring_nf
  have a8 : |-ρ * bm - am| = |-am - ρ * bm| := by ring_nf
  rw [h1, h2, h3, h4, a1, a2, a3, a4, a5, a6, a7, a8]; ring

/-! ### 2. Global Two-Point Dual Optimality (Appendix A Steps 1–3) -/

set_option maxHeartbeats 600000 in
/-- A sequence with a one-encoder limit eventually enters the local G1 neighborhood. -/
private lemma one_encoder_limit_lower_bound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρt : Real.sqrt 2 - 1 ≤ ρ)
    (corr lam ap am bp bm : ℕ → ℝ)
    (hcorr0 : ∀ n, 0 < corr n) (hcorr1 : ∀ n, corr n < 1) (hlam : ∀ n, 0 < lam n)
    (hap : ∀ n, ap n ∈ Icc (0 : ℝ) 1) (ham : ∀ n, am n ∈ Icc (0 : ℝ) 1)
    (hbp : ∀ n, bp n ∈ Icc (0 : ℝ) 1) (hbm : ∀ n, bm n ∈ Icc (0 : ℝ) 1)
    (φ : ℕ → ℕ) (hcorr_lim : Tendsto (fun k => corr (φ k)) atTop (nhds ρ))
    (hlam_lim : Tendsto (fun k => lam (φ k)) atTop (nhds 0))
    (hsA_lim : Tendsto (fun k => Real.sqrt (ap (φ k) * am (φ k)) / lam (φ k)) atTop (nhds (1 + ρ)))
    (hP_lim : Tendsto (fun k => twoPtP (ap (φ k)) (am (φ k))) atTop (nhds (1 / 2))) :
    ∃ n, G1Branch (corr n) (lam n) ≤ twoPtJ (corr n) (lam n) (ap n) (am n) (bp n) (bm n) := by
  set sA : ℕ → ℝ := fun n => Real.sqrt (ap n * am n) / lam n
  set P : ℕ → ℝ := fun n => twoPtP (ap n) (am n)
  have hrat_lt := hinge_ratio_lt_half hρt hρ1.le
  have hlim_ratio : Tendsto (fun k => (max (P (φ k)) (1 - P (φ k)) /
      (2 * (sA (φ k) * min (Real.sqrt ((1 - P (φ k)) / P (φ k))) (Real.sqrt (P (φ k) / (1 - P (φ k))))))) *
      (corr (φ k) ^ 2 + 1 / corr (φ k)) + corr (φ k) ^ 2 * (lam (φ k) * sA (φ k)) ^ 2)
      atTop (nhds ((ρ ^ 2 + 1 / ρ) / (4 * (1 + ρ)))) := by
    have h1 : Tendsto (fun k => max (P (φ k)) (1 - P (φ k))) atTop (nhds (1 / 2)) := by
      have hsub : Tendsto (fun k => 1 - P (φ k)) atTop (nhds (1 / 2)) := by
        convert (tendsto_const_nhds (x := (1 : ℝ))).sub hP_lim using 1; norm_num
      simpa [max_self] using hP_lim.max hsub
    have h2 : Tendsto (fun k => Real.sqrt ((1 - P (φ k)) / P (φ k))) atTop (nhds 1) := by
      have hsub : Tendsto (fun k => 1 - P (φ k)) atTop (nhds (1 / 2)) := by
        convert (tendsto_const_nhds (x := (1 : ℝ))).sub hP_lim using 1; norm_num
      simpa using (hsub.div hP_lim (by norm_num)).sqrt
    have h3 : Tendsto (fun k => Real.sqrt (P (φ k) / (1 - P (φ k)))) atTop (nhds 1) := by
      have hsub : Tendsto (fun k => 1 - P (φ k)) atTop (nhds (1 / 2)) := by
        convert (tendsto_const_nhds (x := (1 : ℝ))).sub hP_lim using 1; norm_num
      simpa using (hP_lim.div hsub (by norm_num)).sqrt
    have h4 : Tendsto (fun k => 2 * (sA (φ k) * min (Real.sqrt ((1 - P (φ k)) / P (φ k)))
        (Real.sqrt (P (φ k) / (1 - P (φ k)))))) atTop (nhds (2 * (1 + ρ))) := by
      simpa using (hsA_lim.mul (h2.min h3)).const_mul (2 : ℝ)
    have h5 : Tendsto (fun k => max (P (φ k)) (1 - P (φ k)) /
        (2 * (sA (φ k) * min (Real.sqrt ((1 - P (φ k)) / P (φ k))) (Real.sqrt (P (φ k) / (1 - P (φ k)))))) *
        (corr (φ k) ^ 2 + 1 / corr (φ k))) atTop (nhds ((ρ ^ 2 + 1 / ρ) / (4 * (1 + ρ)))) := by
      have hsum := (hcorr_lim.pow 2).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div hcorr_lim hρ0.ne')
      have := (h1.div h4 (by linarith)).mul hsum
      convert this using 1; field_simp [show 1 + ρ ≠ 0 by linarith]; ring
    have h6 : Tendsto (fun k => corr (φ k) ^ 2 * (lam (φ k) * sA (φ k)) ^ 2) atTop (nhds 0) := by
      simpa using (hcorr_lim.pow 2).mul ((hlam_lim.mul hsA_lim).pow 2)
    simpa using h5.add h6
  have hev_rat := (tendsto_order.mp hlim_ratio).2 (1 / 2) hrat_lt
  have hev_sA := (tendsto_order.mp hsA_lim).1 0 (by linarith)
  have hev_P1 := (tendsto_order.mp hP_lim).1 0 (by norm_num)
  have hev_P2 := (tendsto_order.mp hP_lim).2 1 (by norm_num)
  obtain ⟨k, hrat_k, hsA_k, hP1_k, hP2_k⟩ :=
    (hev_rat.and (hev_sA.and (hev_P1.and hev_P2))).exists
  set n := φ k
  have hl0 : 0 < lam n := hlam n
  have hap_pos : 0 < ap n := by
    by_contra h0; push Not at h0
    have : ap n = 0 := le_antisymm h0 (hap n).1
    have : sA n = 0 := by dsimp only [sA]; simp [this]
    linarith
  have ham_pos : 0 < am n := by
    by_contra h0; push Not at h0
    have : am n = 0 := le_antisymm h0 (ham n).1
    have : sA n = 0 := by dsimp only [sA]; simp [this]
    linarith
  have hmin_eq : min (ap n) (am n) =
      lam n * (sA n * min (Real.sqrt ((1 - P n) / P n)) (Real.sqrt (P n / (1 - P n)))) := by
    have hne : ap n + am n ≠ 0 := by linarith
    have hPdef : P n = am n / (ap n + am n) := by dsimp only [P]; unfold twoPtP; rw [if_neg hne]
    have h1mP : 1 - P n = ap n / (ap n + am n) := by rw [hPdef]; field_simp [hne]; ring
    have hap_eq : ap n = lam n * sA n * Real.sqrt ((1 - P n) / P n) := by
      rw [h1mP, hPdef]; dsimp only [sA]
      have hdiv : ap n / (ap n + am n) / (am n / (ap n + am n)) = ap n / am n := by field_simp [hne, ham_pos.ne']
      rw [hdiv, mul_div_cancel₀ _ hl0.ne', ← Real.sqrt_mul (mul_nonneg hap_pos.le ham_pos.le),
          show ap n * am n * (ap n / am n) = ap n ^ 2 by field_simp [ham_pos.ne'], Real.sqrt_sq hap_pos.le]
    have ham_eq : am n = lam n * sA n * Real.sqrt (P n / (1 - P n)) := by
      rw [h1mP, hPdef]; dsimp only [sA]
      have hdiv : am n / (ap n + am n) / (ap n / (ap n + am n)) = am n / ap n := by field_simp [hne, hap_pos.ne']
      rw [hdiv, mul_div_cancel₀ _ hl0.ne', ← Real.sqrt_mul (mul_nonneg hap_pos.le ham_pos.le),
          show ap n * am n * (am n / ap n) = am n ^ 2 by field_simp [hap_pos.ne'], Real.sqrt_sq ham_pos.le]
    rw [hap_eq, ham_eq, ← mul_min_of_nonneg _ _ (mul_nonneg hl0.le hsA_k.le), mul_assoc]
  have hmargin : lam n * (max (twoPtP (ap n) (am n)) (twoPtQ (ap n) (am n)) / (2 * min (ap n) (am n))) *
      (corr n ^ 2 + 1 / corr n) ≤ 1 / 2 - corr n ^ 2 * (ap n * am n) := by
    have hQ_eq : twoPtQ (ap n) (am n) = 1 - P n := by linarith [twoPtP_add_twoPtQ (hap n).1 (ham n).1]
    have hvar_eq : ap n * am n = (lam n * sA n) ^ 2 := by
      dsimp only [sA]; rw [mul_div_cancel₀ _ hl0.ne', Real.sq_sqrt (mul_nonneg hap_pos.le ham_pos.le)]
    rw [hQ_eq, hmin_eq, hvar_eq]
    have hpos_m : 0 < sA n * min (Real.sqrt ((1 - P n) / P n)) (Real.sqrt (P n / (1 - P n))) :=
      mul_pos hsA_k (lt_min (Real.sqrt_pos.mpr (div_pos (by linarith) hP1_k))
        (Real.sqrt_pos.mpr (div_pos hP1_k (by linarith))))
    have hcancel : lam n * (max (P n) (1 - P n) /
        (2 * (lam n * (sA n * min (Real.sqrt ((1 - P n) / P n)) (Real.sqrt (P n / (1 - P n))))))) *
        (corr n ^ 2 + 1 / corr n) =
        max (P n) (1 - P n) /
          (2 * (sA n * min (Real.sqrt ((1 - P n) / P n)) (Real.sqrt (P n / (1 - P n))))) *
        (corr n ^ 2 + 1 / corr n) := by field_simp [hl0.ne', hpos_m.ne']
    dsimp only [P] at hcancel ⊢; linarith
  have hge := one_encoder_nbhd_ge_G1 (hcorr0 n) (hcorr1 n).le hl0.le hap_pos (hap n).2 ham_pos (ham n).2
    (hbp n).1 (hbp n).2 (hbm n).1 (hbm n).2 hmargin
  exact ⟨n, hge⟩

/-- The leading-order branch selection agrees with the one-encoder lower bound at
the threshold, including the fourth-order tie. -/
private lemma selected_branch_le_G1 {ρ lam : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρt : Real.sqrt 2 - 1 ≤ ρ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1 / 20) :
    (if ρ ≤ Real.sqrt 2 - 1 then G2Branch ρ lam else G1Branch ρ lam) ≤ G1Branch ρ lam := by
  split_ifs with hρle
  · have hG2_ub := (G2Branch_expansion hρ0.le hρ1.le hl0.le (by linarith)).2
    have hG1_lb := (neg_log_cosh_bounds (u := (1 + ρ) * lam) (by nlinarith) (by nlinarith)).1
    have hρeq : ρ = Real.sqrt 2 - 1 := le_antisymm hρle hρt
    have h1ρ_sq : (1 + ρ) ^ 2 = 2 := by
      rw [hρeq]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h1ρ_4 : (1 + ρ) ^ 4 / 12 = 1 / 3 := by nlinarith [h1ρ_sq]
    have h1ρ_6 : (1 + ρ) ^ 6 / 45 ≤ 1 := by nlinarith [h1ρ_sq]
    have hlam2 : lam ^ 2 ≤ 1 / 400 := by nlinarith
    unfold G1Branch
    rw [mul_pow, mul_pow, mul_pow] at hG1_lb
    nlinarith [h1ρ_sq, h1ρ_4, h1ρ_6, pow_nonneg hl0.le 4, pow_nonneg hl0.le 6]
  · exact le_rfl

private lemma selected_branch_quartic_upper {ρ lam : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hl0 : 0 < lam) (hl1 : lam ≤ 1 / 20) :
    (if ρ ≤ Real.sqrt 2 - 1 then G2Branch ρ lam else G1Branch ρ lam) ≤
      -(gRho ρ ^ 2 / 2) * lam ^ 2 + 4 * lam ^ 4 := by
    split_ifs with hρt
    · have hg : gRho ρ ^ 2 = 2 := by
        unfold gRho; rw [max_eq_left (by linarith), Real.sq_sqrt (by norm_num)]
      rw [hg]
      have h2 := (G2Branch_expansion hρ0.le hρ1.le hl0.le (by linarith)).2
      have hlam2 : lam ^ 2 ≤ 1 / 400 := by nlinarith
      nlinarith [sq_nonneg ρ, pow_nonneg hl0.le 4]
    · push Not at hρt
      have hg : gRho ρ = 1 + ρ := by unfold gRho; rw [max_eq_right (by linarith)]
      rw [hg]; unfold G1Branch
      have h1 := (neg_log_cosh_bounds (u := (1 + ρ) * lam) (by nlinarith) (by nlinarith)).2
      have h1ρ : (1 + ρ) ^ 4 / 12 ≤ 4 := by
        have h16 : (1 + ρ) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        linarith
      rw [mul_pow, mul_pow] at h1; nlinarith [pow_nonneg hl0.le 4]

set_option maxHeartbeats 1200000 in
/-- Compactness of the normalized two-point variables with a convergent correlation
parameter. Any counterexample sequence has a limit in one of the two local neighborhoods. -/
private lemma twoPtJ_limit_contradiction {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (corr lam ap am bp bm target : ℕ → ℝ)
    (hcorr0 : ∀ n, 0 < corr n) (hcorr1 : ∀ n, corr n < 1)
    (hcorr_lim : Tendsto corr atTop (nhds ρ))
    (hlam : ∀ n : ℕ, lam n ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 20)))
    (hap : ∀ n, ap n ∈ Icc (0 : ℝ) 1) (ham : ∀ n, am n ∈ Icc (0 : ℝ) 1)
    (hbp : ∀ n, bp n ∈ Icc (0 : ℝ) 1) (hbm : ∀ n, bm n ∈ Icc (0 : ℝ) 1)
    (hlt : ∀ n, twoPtJ (corr n) (lam n) (ap n) (am n) (bp n) (bm n) < target n)
    (htarget_ub : ∀ n, target n ≤ -(gRho (corr n) ^ 2 / 2) * lam n ^ 2 + 4 * lam n ^ 4)
    (hG2 : ρ ≤ Real.sqrt 2 - 1 → ∀ n, target n ≤ G2Branch (corr n) (lam n))
    (hG1 : Real.sqrt 2 - 1 ≤ ρ → ∀ n, target n ≤ G1Branch (corr n) (lam n)) : False := by
  set sA : ℕ → ℝ := fun n => Real.sqrt (ap n * am n) / lam n
  set P : ℕ → ℝ := fun n => twoPtP (ap n) (am n)
  set sB : ℕ → ℝ := fun n => Real.sqrt (bp n * bm n) / lam n
  set Q : ℕ → ℝ := fun n => twoPtP (bp n) (bm n)
  have hvar_bd : ∀ n : ℕ, sA n ^ 2 + sB n ^ 2 ≤ 64 := by
    intro n
    let rCorr := corr n
    have hc0 : 0 < rCorr := hcorr0 n
    have hc1 : rCorr < 1 := hcorr1 n
    have hl0 : 0 < lam n := (hlam n).1
    have hl1 : lam n ≤ 1 / 20 := le_trans (hlam n).2.le (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hS_lo := (twoPtS_lower_bounds hc0.le hc1.le (hap n).1 (hap n).2 (ham n).1 (ham n).2
      (hbp n).1 (hbp n).2 (hbm n).1 (hbm n).2).1
    have hF_hi : twoPtF rCorr (ap n) (am n) (bp n) (bm n) ≤ gRho rCorr * Real.sqrt (ap n * am n + bp n * bm n) := by
      have h1 := normF_le_gRho (sA := sA n) (sB := sB n) (P := P n) (Q := Q n) hc0.le hc1.le
        (div_nonneg (Real.sqrt_nonneg _) hl0.le) (div_nonneg (Real.sqrt_nonneg _) hl0.le)
        (twoPtP_nonneg (hap n).1 (ham n).1)
        (by linarith [twoPtP_add_twoPtQ (hap n).1 (ham n).1, twoPtQ_nonneg (hap n).1 (ham n).1])
        (twoPtP_nonneg (hbp n).1 (hbm n).1)
        (by linarith [twoPtP_add_twoPtQ (hbp n).1 (hbm n).1, twoPtQ_nonneg (hbp n).1 (hbm n).1])
      rw [← twoPtF_div_eq_normF hl0 (hap n).1 (ham n).1 (hbp n).1 (hbm n).1] at h1
      have hsq_eq : Real.sqrt ((Real.sqrt (ap n * am n) / lam n) ^ 2 + (Real.sqrt (bp n * bm n) / lam n) ^ 2) =
          Real.sqrt (ap n * am n + bp n * bm n) / lam n := by
        rw [div_pow, div_pow, Real.sq_sqrt (mul_nonneg (hap n).1 (ham n).1),
            Real.sq_sqrt (mul_nonneg (hbp n).1 (hbm n).1), ← add_div,
            Real.sqrt_div (by nlinarith [(hap n).1, (ham n).1, (hbp n).1, (hbm n).1]), Real.sqrt_sq hl0.le]
      rw [hsq_eq, div_le_iff₀ hl0] at h1
      have : gRho rCorr * (Real.sqrt (ap n * am n + bp n * bm n) / lam n) * lam n =
          gRho rCorr * Real.sqrt (ap n * am n + bp n * bm n) := by field_simp [hl0.ne']
      linarith
    have hJ_lt : twoPtJ rCorr (lam n) (ap n) (am n) (bp n) (bm n) < 0 := by
      have ht_ub := htarget_ub n
      have hg_ge : 2 ≤ gRho rCorr ^ 2 := by
        unfold gRho; have : Real.sqrt 2 ≤ max (Real.sqrt 2) (1 + rCorr) := le_max_left _ _
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hlam2 : lam n ^ 2 ≤ 1 / 400 := by nlinarith
      nlinarith [hlt n, sq_pos_of_pos hl0]
    unfold twoPtJ at hJ_lt
    set r := Real.sqrt (ap n * am n + bp n * bm n)
    have hr_sq : r ^ 2 = ap n * am n + bp n * bm n :=
      Real.sq_sqrt (add_nonneg (mul_nonneg (hap n).1 (ham n).1) (mul_nonneg (hbp n).1 (hbm n).1))
    have hc_ge : 1 / 4 ≤ (1 - rCorr ^ 2 / 2) / 2 := by nlinarith
    have hg_le : gRho rCorr ≤ 2 := by unfold gRho; refine max_le ?_ (by linarith); rw [Real.sqrt_le_iff]; norm_num
    have hr_le : r ≤ 8 * lam n := by
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hS4 : r ^ 2 / 4 ≤ twoPtS rCorr (ap n) (am n) (bp n) (bm n) := by
        calc r ^ 2 / 4 = (1 / 4) * r ^ 2 := by ring
          _ ≤ ((1 - rCorr ^ 2 / 2) / 2) * r ^ 2 := mul_le_mul_of_nonneg_right hc_ge (sq_nonneg r)
          _ = (1 - rCorr ^ 2 / 2) * ((ap n * am n + bp n * bm n) / 2) := by rw [hr_sq]; ring
          _ ≤ twoPtS rCorr (ap n) (am n) (bp n) (bm n) := hS_lo
      have hF2 : twoPtF rCorr (ap n) (am n) (bp n) (bm n) ≤ 2 * r :=
        hF_hi.trans (mul_le_mul_of_nonneg_right hg_le hr0)
      nlinarith [mul_le_mul_of_nonneg_left hF2 hl0.le]
    have hs_eq : sA n ^ 2 + sB n ^ 2 = r ^ 2 / lam n ^ 2 := by
      dsimp only [sA, sB]
      rw [div_pow, div_pow, Real.sq_sqrt (mul_nonneg (hap n).1 (ham n).1),
          Real.sq_sqrt (mul_nonneg (hbp n).1 (hbm n).1), ← add_div, hr_sq]
    rw [hs_eq, div_le_iff₀ (sq_pos_of_pos hl0)]; nlinarith [Real.sqrt_nonneg (ap n * am n + bp n * bm n)]
  let K : Set (ℝ × ℝ × ℝ × ℝ) := Icc 0 8 ×ˢ (Icc 0 1 ×ˢ (Icc 0 8 ×ˢ Icc 0 1))
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let x : ℕ → ℝ × ℝ × ℝ × ℝ := fun n => (sA n, P n, sB n, Q n)
  have hx_mem : ∀ n : ℕ, x n ∈ K := fun n => by
    have hbd := hvar_bd n
    have hsA0 : 0 ≤ sA n := div_nonneg (Real.sqrt_nonneg _) (hlam n).1.le
    have hsB0 : 0 ≤ sB n := div_nonneg (Real.sqrt_nonneg _) (hlam n).1.le
    refine ⟨⟨hsA0, by nlinarith [sq_nonneg (sB n)]⟩,
      ⟨twoPtP_nonneg (hap n).1 (ham n).1,
       by linarith [twoPtP_add_twoPtQ (hap n).1 (ham n).1, twoPtQ_nonneg (hap n).1 (ham n).1]⟩,
      ⟨hsB0, by nlinarith [sq_nonneg (sA n)]⟩,
      ⟨twoPtP_nonneg (hbp n).1 (hbm n).1,
       by linarith [twoPtP_add_twoPtQ (hbp n).1 (hbm n).1, twoPtQ_nonneg (hbp n).1 (hbm n).1]⟩⟩
  obtain ⟨⟨sA₀, P₀, sB₀, Q₀⟩, hlim_mem, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hx_mem
  have hcorr_subseq := hcorr_lim.comp hφ_mono.tendsto_atTop
  have hlam_lim : Tendsto (fun k => lam (φ k)) atTop (nhds 0) := by
    refine squeeze_zero (fun k => (hlam (φ k)).1.le) (fun k => (hlam (φ k)).2.le) ?_
    convert ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 19)).comp hφ_mono.tendsto_atTop using 1
    ext k; simp only [Function.comp_apply]; congr 1; push_cast; ring
  have hsA_lim : Tendsto (fun k => sA (φ k)) atTop (nhds sA₀) := (continuous_fst.tendsto _).comp hφ_lim
  have hP_lim : Tendsto (fun k => P (φ k)) atTop (nhds P₀) := ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
  have hsB_lim : Tendsto (fun k => sB (φ k)) atTop (nhds sB₀) := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_lim
  have hQ_lim : Tendsto (fun k => Q (φ k)) atTop (nhds Q₀) := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_lim
  have hlim_ineq : (sA₀ ^ 2 + sB₀ ^ 2) / 2 - normF ρ sA₀ P₀ sB₀ Q₀ ≤ -(gRho ρ ^ 2 / 2) := by
    have hLHS_lim : Tendsto (fun k => (sA (φ k) ^ 2 + sB (φ k) ^ 2) / 2 -
        normF (corr (φ k)) (sA (φ k)) (P (φ k)) (sB (φ k)) (Q (φ k)) - 4096 * lam (φ k) ^ 2)
        atTop (nhds ((sA₀ ^ 2 + sB₀ ^ 2) / 2 - normF ρ sA₀ P₀ sB₀ Q₀)) := by
      have h1 := ((hsA_lim.pow 2).add (hsB_lim.pow 2)).div_const 2
      have hC : Continuous (fun y : ℝ × ℝ × ℝ × ℝ × ℝ =>
          normF y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) := by
        unfold normF
        fun_prop
      have h2 := (hC.tendsto (ρ, sA₀, P₀, sB₀, Q₀)).comp (hcorr_subseq.prodMk_nhds hφ_lim)
      have h3 := (hlam_lim.pow 2).const_mul (4096 : ℝ)
      simpa using (h1.sub h2).sub h3
    have hRHS_lim : Tendsto (fun k => -(gRho (corr (φ k)) ^ 2 / 2) + 4 * lam (φ k) ^ 2)
        atTop (nhds (-(gRho ρ ^ 2 / 2))) := by
      have hC : Continuous gRho := by unfold gRho; fun_prop
      have hLead := ((((hC.tendsto ρ).comp hcorr_subseq).pow 2).div_const 2).neg
      simpa using hLead.add ((hlam_lim.pow 2).const_mul (4 : ℝ))
    refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall fun k => ?_)
    set n := φ k
    let rCorr := corr n
    have hc0 : 0 < rCorr := hcorr0 n
    have hc1 : rCorr < 1 := hcorr1 n
    have hl0 : 0 < lam n := (hlam n).1
    have hS2 := (twoPtS_lower_bounds hc0.le hc1.le (hap n).1 (hap n).2 (ham n).1 (ham n).2
      (hbp n).1 (hbp n).2 (hbm n).1 (hbm n).2).2
    have hF_eq := twoPtF_div_eq_normF (ρ := rCorr) hl0 (hap n).1 (ham n).1 (hbp n).1 (hbm n).1
    have hJ_lt := lt_of_lt_of_le (hlt n) (htarget_ub n)
    unfold twoPtJ at hJ_lt
    have hdiv := div_le_div_of_nonneg_right hJ_lt.le (sq_nonneg (lam n))
    have hbd := hvar_bd n
    have hprod_le : rCorr ^ 2 * (ap n * am n) * (bp n * bm n) / lam n ^ 2 ≤ 4096 * lam n ^ 2 := by
      have hA_le : ap n * am n ≤ 64 * lam n ^ 2 := by
        have : sA n ^ 2 ≤ 64 := by nlinarith [sq_nonneg (sB n)]
        dsimp only [sA] at this
        rwa [div_pow, Real.sq_sqrt (mul_nonneg (hap n).1 (ham n).1), div_le_iff₀ (sq_pos_of_pos hl0)] at this
      have hB_le : bp n * bm n ≤ 64 * lam n ^ 2 := by
        have : sB n ^ 2 ≤ 64 := by nlinarith [sq_nonneg (sA n)]
        dsimp only [sB] at this
        rwa [div_pow, Real.sq_sqrt (mul_nonneg (hbp n).1 (hbm n).1), div_le_iff₀ (sq_pos_of_pos hl0)] at this
      rw [div_le_iff₀ (sq_pos_of_pos hl0)]
      have hρ2 : rCorr ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul hA_le hB_le (mul_nonneg (hbp n).1 (hbm n).1) (by positivity),
        mul_nonneg (hap n).1 (ham n).1]
    have hS_div : (sA n ^ 2 + sB n ^ 2) / 2 - 4096 * lam n ^ 2 ≤
        twoPtS rCorr (ap n) (am n) (bp n) (bm n) / lam n ^ 2 := by
      have heq : (ap n * am n + bp n * bm n) / 2 / lam n ^ 2 = (sA n ^ 2 + sB n ^ 2) / 2 := by
        dsimp only [sA, sB]
        rw [div_pow, div_pow, Real.sq_sqrt (mul_nonneg (hap n).1 (ham n).1),
            Real.sq_sqrt (mul_nonneg (hbp n).1 (hbm n).1)]
        field_simp [hl0.ne']
      have h2 := div_le_div_of_nonneg_right hS2 (sq_nonneg (lam n))
      rw [sub_div, heq] at h2; linarith
    have hF_div : lam n * twoPtF rCorr (ap n) (am n) (bp n) (bm n) / lam n ^ 2 =
        normF rCorr (sA n) (P n) (sB n) (Q n) := by rw [← hF_eq]; field_simp [hl0.ne']
    have hR_div : (-(gRho rCorr ^ 2 / 2) * lam n ^ 2 + 4 * lam n ^ 4) / lam n ^ 2 =
        -(gRho rCorr ^ 2 / 2) + 4 * lam n ^ 2 := by field_simp [hl0.ne']
    rw [sub_div, hF_div, hR_div] at hdiv; linarith
  have hnorm_le := normF_le_gRho hρ0.le hρ1.le hlim_mem.1.1 hlim_mem.2.2.1.1
    hlim_mem.2.1.1 hlim_mem.2.1.2 hlim_mem.2.2.2.1 hlim_mem.2.2.2.2
  have hsum_eq : sA₀ ^ 2 + sB₀ ^ 2 = gRho ρ ^ 2 := by
    set r₀ := Real.sqrt (sA₀ ^ 2 + sB₀ ^ 2)
    have hr₀_sq : r₀ ^ 2 = sA₀ ^ 2 + sB₀ ^ 2 := Real.sq_sqrt (by positivity)
    have hcs : (r₀ - gRho ρ) ^ 2 ≤ 0 := by nlinarith
    have hr₀_eq : r₀ = gRho ρ := by nlinarith [sq_nonneg (r₀ - gRho ρ)]
    rw [← hr₀_sq, hr₀_eq]
  have hnorm_eq : normF ρ sA₀ P₀ sB₀ Q₀ = gRho ρ ^ 2 := by
    rw [hsum_eq, Real.sqrt_sq (by unfold gRho; positivity)] at hnorm_le; linarith
  rcases normF_equality_classify hρ0 hρ1 hlim_mem.1.1 hlim_mem.2.2.1.1
      hlim_mem.2.1.1 hlim_mem.2.1.2 hlim_mem.2.2.2.1 hlim_mem.2.2.2.2 hsum_eq hnorm_eq with
    ⟨hρt, rfl, rfl, rfl, rfl⟩ | ⟨hρt, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · -- Two-encoder limit `(1, 1/2, 1, 1/2)` with `ρ ≤ t`: apply `two_encoder_nbhd_ge_G2`!
    have hε_pos : 0 < (1 - ρ) / 16 := by linarith
    have hev1 : ∀ᶠ k in atTop, |sA (φ k) - 1| < (1 - ρ) / 16 :=
      (Metric.tendsto_nhds.mp hsA_lim _ hε_pos).mono fun k hk => by rwa [Real.dist_eq] at hk
    have hev2 : ∀ᶠ k in atTop, |sB (φ k) - 1| < (1 - ρ) / 16 :=
      (Metric.tendsto_nhds.mp hsB_lim _ hε_pos).mono fun k hk => by rwa [Real.dist_eq] at hk
    have hev3 : ∀ᶠ k in atTop, |P (φ k) - 1 / 2| < (1 - ρ) / 16 :=
      (Metric.tendsto_nhds.mp hP_lim _ hε_pos).mono fun k hk => by rwa [Real.dist_eq] at hk
    have hev4 : ∀ᶠ k in atTop, |Q (φ k) - 1 / 2| < (1 - ρ) / 16 :=
      (Metric.tendsto_nhds.mp hQ_lim _ hε_pos).mono fun k hk => by rwa [Real.dist_eq] at hk
    have hev5 : ∀ᶠ k in atTop, lam (φ k) < 1 / 32 :=
      (Metric.tendsto_nhds.mp hlam_lim (1 / 32) (by norm_num)).mono fun k hk => by
        rw [Real.dist_eq, sub_zero, abs_of_pos (hlam (φ k)).1] at hk; exact hk
    have hρ_limit_bound : ρ < 42 / 100 := by
      have h : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hevρ : ∀ᶠ k in atTop, corr (φ k) < 42 / 100 :=
      (tendsto_order.mp hcorr_subseq).2 _ hρ_limit_bound
    obtain ⟨k, hk1, hk2, hk3, hk4, hk5, hkρ⟩ :=
      (hev1.and (hev2.and (hev3.and (hev4.and (hev5.and hevρ))))).exists
    set n := φ k
    have hl0 : 0 < lam n := (hlam n).1
    have hP_lo : 3 / 8 < P n := by linarith [(abs_lt.mp hk3).1]
    have hP_hi : P n < 5 / 8 := by linarith [(abs_lt.mp hk3).2]
    have hQ_lo : 3 / 8 < Q n := by linarith [(abs_lt.mp hk4).1]
    have hQ_hi : Q n < 5 / 8 := by linarith [(abs_lt.mp hk4).2]
    have hsA_lo : 15 / 16 < sA n := by linarith [(abs_lt.mp hk1).1]
    have hsA_hi : sA n < 17 / 16 := by linarith [(abs_lt.mp hk1).2]
    have hsB_lo : 15 / 16 < sB n := by linarith [(abs_lt.mp hk2).1]
    have hsB_hi : sB n < 17 / 16 := by linarith [(abs_lt.mp hk2).2]
    have hap_pos : 0 < ap n := by
      by_contra h0; push Not at h0
      have : ap n = 0 := le_antisymm h0 (hap n).1
      have : sA n = 0 := by dsimp only [sA]; simp [this]
      linarith
    have ham_pos : 0 < am n := by
      by_contra h0; push Not at h0
      have : am n = 0 := le_antisymm h0 (ham n).1
      have : sA n = 0 := by dsimp only [sA]; simp [this]
      linarith
    have hbp_pos : 0 < bp n := by
      by_contra h0; push Not at h0
      have : bp n = 0 := le_antisymm h0 (hbp n).1
      have : sB n = 0 := by dsimp only [sB]; simp [this]
      linarith
    have hbm_pos : 0 < bm n := by
      by_contra h0; push Not at h0
      have : bm n = 0 := le_antisymm h0 (hbm n).1
      have : sB n = 0 := by dsimp only [sB]; simp [this]
      linarith
    have hap_am_eq : ap n / am n = (1 - P n) / P n := by
      have hne : ap n + am n ≠ 0 := by linarith
      have hPdef : P n = am n / (ap n + am n) := by dsimp only [P]; unfold twoPtP; rw [if_neg hne]
      rw [hPdef]; field_simp [hne, ham_pos.ne']; ring
    have hbp_bm_eq : bp n / bm n = (1 - Q n) / Q n := by
      have hne : bp n + bm n ≠ 0 := by linarith
      have hQdef : Q n = bm n / (bp n + bm n) := by dsimp only [Q]; unfold twoPtP; rw [if_neg hne]
      rw [hQdef]; field_simp [hne, hbm_pos.ne']; ring
    have ha_bias : |(am n - ap n) / (ap n + am n)| ≤ 1 / 4 := by
      have hne : ap n + am n ≠ 0 := by linarith
      have hPdef : P n = am n / (ap n + am n) := by dsimp only [P]; unfold twoPtP; rw [if_neg hne]
      have heq : (am n - ap n) / (ap n + am n) = 2 * P n - 1 := by rw [hPdef]; field_simp [hne]; ring
      rw [heq, abs_le]; constructor <;> linarith
    have hb_bias : |(bm n - bp n) / (bp n + bm n)| ≤ 1 / 4 := by
      have hne : bp n + bm n ≠ 0 := by linarith
      have hQdef : Q n = bm n / (bp n + bm n) := by dsimp only [Q]; unfold twoPtP; rw [if_neg hne]
      have heq : (bm n - bp n) / (bp n + bm n) = 2 * Q n - 1 := by rw [hQdef]; field_simp [hne]; ring
      rw [heq, abs_le]; constructor <;> linarith
    have hc_small : 2 * ap n * am n / (ap n + am n) ≤ 1 / 8 := by
      have ham_gm : 2 * ap n * am n / (ap n + am n) ≤ Real.sqrt (ap n * am n) := by
        rw [div_le_iff₀ (by linarith : 0 < ap n + am n)]
        have h1 : 2 * Real.sqrt (ap n * am n) ≤ ap n + am n := by
          have := sq_nonneg (Real.sqrt (ap n) - Real.sqrt (am n))
          rw [sub_sq, Real.sq_sqrt hap_pos.le, Real.sq_sqrt ham_pos.le, mul_assoc, ← Real.sqrt_mul hap_pos.le] at this
          linarith
        nlinarith [Real.mul_self_sqrt (mul_nonneg hap_pos.le ham_pos.le), Real.sqrt_nonneg (ap n * am n)]
      have hsA_eq : Real.sqrt (ap n * am n) = lam n * sA n := by dsimp only [sA]; field_simp [hl0.ne']
      nlinarith
    have hd_small : 2 * bp n * bm n / (bp n + bm n) ≤ 1 / 8 := by
      have ham_gm : 2 * bp n * bm n / (bp n + bm n) ≤ Real.sqrt (bp n * bm n) := by
        rw [div_le_iff₀ (by linarith : 0 < bp n + bm n)]
        have h1 : 2 * Real.sqrt (bp n * bm n) ≤ bp n + bm n := by
          have := sq_nonneg (Real.sqrt (bp n) - Real.sqrt (bm n))
          rw [sub_sq, Real.sq_sqrt hbp_pos.le, Real.sq_sqrt hbm_pos.le, mul_assoc, ← Real.sqrt_mul hbp_pos.le] at this
          linarith
        nlinarith [Real.mul_self_sqrt (mul_nonneg hbp_pos.le hbm_pos.le), Real.sqrt_nonneg (bp n * bm n)]
      have hsB_eq : Real.sqrt (bp n * bm n) = lam n * sB n := by dsimp only [sB]; field_simp [hl0.ne']
      nlinarith
    have hsep_aux : ∀ x y s pv : ℝ, 0 < x → 0 < y → 3 / 8 < pv → pv < 5 / 8 →
        x / y = (1 - pv) / pv → Real.sqrt (x * y) = lam n * s → 15 / 16 < s → s < 17 / 16 →
        (7 / 10 : ℝ) * lam n ≤ min x y ∧ max x y ≤ (3 / 2 : ℝ) * lam n := by
      intro x y s pv hx hy hp1 hp2 hrat hsq hs1 hs2
      have hxy : x * y = (lam n * s) ^ 2 := by rw [← hsq, Real.sq_sqrt (mul_nonneg hx.le hy.le)]
      have hx_sq : x ^ 2 = (lam n * s) ^ 2 * ((1 - pv) / pv) := by
        have : x ^ 2 = (x * y) * (x / y) := by field_simp [hy.ne']
        rw [this, hxy, hrat]
      have hy_sq : y ^ 2 = (lam n * s) ^ 2 * (pv / (1 - pv)) := by
        have : y ^ 2 = (x * y) / (x / y) := by field_simp [hx.ne', hy.ne']
        rw [this, hxy, hrat]; field_simp [show pv ≠ 0 by linarith, show 1 - pv ≠ 0 by linarith]
      have hr1 : 3 / 5 < (1 - pv) / pv := by rw [lt_div_iff₀ (by linarith)]; linarith
      have hr2 : (1 - pv) / pv < 5 / 3 := by rw [div_lt_iff₀ (by linarith)]; linarith
      have hr3 : 3 / 5 < pv / (1 - pv) := by rw [lt_div_iff₀ (by linarith)]; linarith
      have hr4 : pv / (1 - pv) < 5 / 3 := by rw [div_lt_iff₀ (by linarith)]; linarith
      have hls_lo : (15 / 16) * lam n ≤ lam n * s := by
        calc (15 / 16) * lam n = lam n * (15 / 16) := by ring
          _ ≤ lam n * s := mul_le_mul_of_nonneg_left hs1.le hl0.le
      have hls_hi : lam n * s ≤ (17 / 16) * lam n := by
        calc lam n * s ≤ lam n * (17 / 16) := mul_le_mul_of_nonneg_left hs2.le hl0.le
          _ = (17 / 16) * lam n := by ring
      have hls2_lo : (225 / 256 : ℝ) * lam n ^ 2 ≤ (lam n * s) ^ 2 := by
        calc (225 / 256 : ℝ) * lam n ^ 2 = ((15 / 16) * lam n) ^ 2 := by ring
          _ ≤ (lam n * s) ^ 2 := pow_le_pow_left₀ (by positivity) hls_lo 2
      have hls2_hi : (lam n * s) ^ 2 ≤ (289 / 256 : ℝ) * lam n ^ 2 := by
        calc (lam n * s) ^ 2 ≤ ((17 / 16) * lam n) ^ 2 := pow_le_pow_left₀ (by positivity) hls_hi 2
          _ = (289 / 256 : ℝ) * lam n ^ 2 := by ring
      constructor
      · refine le_min ?_ ?_
        · have hsq_le : ((7 / 10) * lam n) ^ 2 ≤ x ^ 2 := by
            rw [hx_sq]
            calc ((7 / 10) * lam n) ^ 2 = (49 / 100 : ℝ) * lam n ^ 2 := by ring
              _ ≤ (225 / 256 : ℝ) * lam n ^ 2 * (3 / 5) := by linarith [sq_nonneg (lam n)]
              _ ≤ (lam n * s) ^ 2 * ((1 - pv) / pv) := mul_le_mul hls2_lo hr1.le (by norm_num) (sq_nonneg _)
          exact le_of_pow_le_pow_left₀ two_ne_zero hx.le hsq_le
        · have hsq_le : ((7 / 10) * lam n) ^ 2 ≤ y ^ 2 := by
            rw [hy_sq]
            calc ((7 / 10) * lam n) ^ 2 = (49 / 100 : ℝ) * lam n ^ 2 := by ring
              _ ≤ (225 / 256 : ℝ) * lam n ^ 2 * (3 / 5) := by linarith [sq_nonneg (lam n)]
              _ ≤ (lam n * s) ^ 2 * (pv / (1 - pv)) := mul_le_mul hls2_lo hr3.le (by norm_num) (sq_nonneg _)
          exact le_of_pow_le_pow_left₀ two_ne_zero hy.le hsq_le
      · refine max_le ?_ ?_
        · have hsq_le : x ^ 2 ≤ ((3 / 2) * lam n) ^ 2 := by
            rw [hx_sq]
            calc (lam n * s) ^ 2 * ((1 - pv) / pv) ≤ (289 / 256 : ℝ) * lam n ^ 2 * (5 / 3) :=
                  mul_le_mul hls2_hi hr2.le (by positivity) (by positivity)
              _ ≤ (9 / 4 : ℝ) * lam n ^ 2 := by linarith [sq_nonneg (lam n)]
              _ = ((3 / 2) * lam n) ^ 2 := by ring
          exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
        · have hsq_le : y ^ 2 ≤ ((3 / 2) * lam n) ^ 2 := by
            rw [hy_sq]
            calc (lam n * s) ^ 2 * (pv / (1 - pv)) ≤ (289 / 256 : ℝ) * lam n ^ 2 * (5 / 3) :=
                  mul_le_mul hls2_hi hr4.le (by positivity) (by positivity)
              _ ≤ (9 / 4 : ℝ) * lam n ^ 2 := by linarith [sq_nonneg (lam n)]
              _ = ((3 / 2) * lam n) ^ 2 := by ring
          exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
    have hA_rng := hsep_aux (ap n) (am n) (sA n) (P n) hap_pos ham_pos hP_lo hP_hi hap_am_eq
      (by dsimp only [sA]; field_simp [hl0.ne']) hsA_lo hsA_hi
    have hB_rng := hsep_aux (bp n) (bm n) (sB n) (Q n) hbp_pos hbm_pos hQ_lo hQ_hi hbp_bm_eq
      (by dsimp only [sB]; field_simp [hl0.ne']) hsB_lo hsB_hi
    have hcorr_bound : corr n ≤ 42 / 100 := hkρ.le
    have hsep {x y : ℝ} (hx : (7 / 10 : ℝ) * lam n ≤ x)
        (hy : y ≤ (3 / 2 : ℝ) * lam n) (hy0 : 0 ≤ y) : corr n * y ≤ x := by
      have hmul := mul_le_mul hcorr_bound hy hy0 (by norm_num : (0 : ℝ) ≤ 42 / 100)
      linarith
    have hge := two_encoder_nbhd_ge_G2 (lam := lam n) (hcorr0 n).le (hcorr1 n).le
      hap_pos (hap n).2 ham_pos (ham n).2 hbp_pos (hbp n).2 hbm_pos (hbm n).2
      (hsep hA_rng.1 hB_rng.2 (hbp_pos.le.trans (le_max_left _ _)))
      (hsep hB_rng.1 hA_rng.2 (hap_pos.le.trans (le_max_left _ _)))
      ha_bias hb_bias hc_small hd_small
    exact (not_lt_of_ge (hge.trans' (hG2 hρt n))) (hlt n)
  · obtain ⟨n, hge⟩ := one_encoder_limit_lower_bound hρ0 hρ1 hρt corr lam ap am bp bm
      hcorr0 hcorr1 (fun n => (hlam n).1) hap ham hbp hbm φ hcorr_subseq hlam_lim hsA_lim hP_lim
    exact (not_lt_of_ge (hge.trans' (hG1 hρt n))) (hlt n)
  · obtain ⟨n, hge⟩ := one_encoder_limit_lower_bound hρ0 hρ1 hρt corr lam bp bm ap am
      hcorr0 hcorr1 (fun n => (hlam n).1) hbp hbm hap ham φ hcorr_subseq hlam_lim hsB_lim hQ_lim
    rw [twoPtJ_swap] at hge
    exact (not_lt_of_ge (hge.trans' (hG1 hρt n))) (hlt n)

set_option maxHeartbeats 800000 in
/-- **Global two-point dual optimality (Appendix A Steps 1–3):**
    For every fixed `ρ ∈ (0, 1)`, there exists `λ₀ > 0` such that for all `λ ∈ (0, λ₀)` and
    all `ap, am, bp, bm ∈ [0, 1]`,
    `twoPtJ ρ lam ap am bp bm ≥ (if ρ ≤ √2 - 1 then G2Branch ρ lam else G1Branch ρ lam)`. -/
theorem twoPtJ_ge_branch_of_small_lam {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ lam₀ > 0, ∀ lam ∈ Ioo (0 : ℝ) lam₀, ∀ ap am bp bm : ℝ,
      ap ∈ Icc (0 : ℝ) 1 → am ∈ Icc (0 : ℝ) 1 → bp ∈ Icc (0 : ℝ) 1 → bm ∈ Icc (0 : ℝ) 1 →
      (if ρ ≤ Real.sqrt 2 - 1 then G2Branch ρ lam else G1Branch ρ lam) ≤
        twoPtJ ρ lam ap am bp bm := by
  set t := Real.sqrt 2 - 1
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ lam ap am bp bm : ℝ,
      lam ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 20)) ∧
      ap ∈ Icc (0 : ℝ) 1 ∧ am ∈ Icc (0 : ℝ) 1 ∧ bp ∈ Icc (0 : ℝ) 1 ∧ bm ∈ Icc (0 : ℝ) 1 ∧
      twoPtJ ρ lam ap am bp bm < (if ρ ≤ t then G2Branch ρ lam else G1Branch ρ lam) := fun n => by
    obtain ⟨lam, hlam, ap, am, bp, bm, hap, ham, hbp, hbm, hlt⟩ := hnot (1 / ((n : ℝ) + 20)) (by positivity)
    exact ⟨lam, ap, am, bp, bm, hlam, hap, ham, hbp, hbm, hlt⟩
  choose lam ap am bp bm hlam hap ham hbp hbm hlt using hseq
  have hlam20 (n : ℕ) : lam n ≤ 1 / 20 := le_trans (hlam n).2.le (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n])
  refine twoPtJ_limit_contradiction hρ0 hρ1 (fun _ => ρ) lam ap am bp bm
    (fun n => if ρ ≤ t then G2Branch ρ (lam n) else G1Branch ρ (lam n))
    (fun _ => hρ0) (fun _ => hρ1) tendsto_const_nhds hlam hap ham hbp hbm hlt ?_ ?_ ?_
  · exact fun n => selected_branch_quartic_upper hρ0 hρ1 (hlam n).1 (hlam20 n)
  · intro hρt n
    dsimp only [t] at *
    rw [if_pos hρt]
  · exact fun hρt n => selected_branch_le_G1 hρ0 hρ1 hρt (hlam n).1 (hlam20 n)

/-- Near an interior correlation, the two-point objective is uniformly bounded
below by the smaller of the two local branch objectives for sufficiently small slopes. -/
theorem twoPtJ_ge_min_branch_uniform {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) :
    ∃ δ > 0, ∃ lam₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < 1 → |ρ - ρ₀| < δ →
      ∀ lam ∈ Ioo (0 : ℝ) lam₀, ∀ ap am bp bm : ℝ,
      ap ∈ Icc (0 : ℝ) 1 → am ∈ Icc (0 : ℝ) 1 → bp ∈ Icc (0 : ℝ) 1 → bm ∈ Icc (0 : ℝ) 1 →
      min (G1Branch ρ lam) (G2Branch ρ lam) ≤ twoPtJ ρ lam ap am bp bm := by
  by_contra hnot
  push Not at hnot
  have hseq (n : ℕ) : ∃ ρ lam ap am bp bm : ℝ,
      0 < ρ ∧ ρ < 1 ∧ |ρ - ρ₀| < 1 / ((n : ℝ) + 20) ∧
      lam ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 20)) ∧
      ap ∈ Icc (0 : ℝ) 1 ∧ am ∈ Icc (0 : ℝ) 1 ∧ bp ∈ Icc (0 : ℝ) 1 ∧ bm ∈ Icc (0 : ℝ) 1 ∧
      twoPtJ ρ lam ap am bp bm < min (G1Branch ρ lam) (G2Branch ρ lam) := by
    obtain ⟨r, ha, hb, hdist, lam, hlam, ap, am, bp, bm, hap, ham, hbp, hbm, hlt⟩ :=
      hnot (1 / ((n : ℝ) + 20)) (by positivity) (1 / ((n : ℝ) + 20)) (by positivity)
    exact ⟨r, lam, ap, am, bp, bm, ha, hb, hdist, hlam, hap, ham, hbp, hbm, hlt⟩
  choose corr lam ap am bp bm hca hcb hδ hlam hap ham hbp hbm hlt using hseq
  have hscale : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 20)) atTop (nhds 0) := by
    convert ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 19)) using 1
    ext n; simp only [Function.comp_apply]; congr 1; push_cast; ring
  have hclim : Tendsto corr atTop (nhds ρ₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_order.mp hscale).2 ε hε] with n hn
    rw [Real.dist_eq]
    exact (hδ n).trans hn
  refine twoPtJ_limit_contradiction hρ0 hρ1 corr lam ap am bp bm
    (fun n => min (G1Branch (corr n) (lam n)) (G2Branch (corr n) (lam n)))
    hca hcb hclim hlam hap ham hbp hbm hlt ?_ (fun _ _ => min_le_right _ _)
      (fun _ _ => min_le_left _ _)
  intro n
  have hsmall : lam n ≤ 1 / 20 := le_trans (hlam n).2.le (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n])
  refine le_trans ?_ (selected_branch_quartic_upper (hca n) (hcb n) (hlam n).1 hsmall)
  split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- Values of the DSBS dual objective in the finite posterior-law representation.
    The two marginal laws have support in `[-1, 1]` and mean zero. -/
noncomputable def posteriorLagrangianValues (ρ lam : ℝ) : Set ℝ :=
  {s | ∃ (k₁ k₂ : ℕ) (P₁ : ProbDist (Fin k₁)) (P₂ : ProbDist (Fin k₂))
      (a : Fin k₁ → ℝ) (b : Fin k₂ → ℝ),
    (∀ u, -1 ≤ a u ∧ a u ≤ 1) ∧ (∀ v, -1 ≤ b v ∧ b v ≤ 1) ∧
    (∑ u, P₁.pmf u * a u) = 0 ∧ (∑ v, P₂.pmf v * b v) = 0 ∧
    s = (∑ u, P₁.pmf u * phiNats (a u)) + (∑ v, P₂.pmf v * phiNats (b v)) -
      (∑ u, ∑ v, P₁.pmf u * P₂.pmf v * psiNats (ρ * a u * b v)) -
      lam * (∑ u, ∑ v, P₁.pmf u * P₂.pmf v * (|a u + ρ * b v| + |ρ * a u + b v|)) }

/-- The DSBS low-rate Lagrangian infimum in nats, over all finite posterior laws. -/
noncomputable def dsbsPosteriorLagrangian (ρ lam : ℝ) : ℝ :=
  sInf (posteriorLagrangianValues ρ lam)

private noncomputable def centeredTwoPtDist (p m : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m) :
    ProbDist (Fin 2) where
  pmf := ![twoPtP p m, twoPtQ p m]
  nonneg := by
    intro i
    fin_cases i
    · exact twoPtP_nonneg hp hm
    · exact twoPtQ_nonneg hp hm
  sum_one := by
    rw [Fin.sum_univ_two]
    exact twoPtP_add_twoPtQ hp hm

private lemma twoPtJ_mem_values {ρ lam ap am bp bm : ℝ}
    (hap : ap ∈ Icc (0 : ℝ) 1) (ham : am ∈ Icc (0 : ℝ) 1)
    (hbp : bp ∈ Icc (0 : ℝ) 1) (hbm : bm ∈ Icc (0 : ℝ) 1) :
    twoPtJ ρ lam ap am bp bm ∈ posteriorLagrangianValues ρ lam := by
  refine ⟨2, 2, centeredTwoPtDist ap am hap.1 ham.1, centeredTwoPtDist bp bm hbp.1 hbm.1,
    ![ap, -am], ![bp, -bm], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change -1 ≤ ap ∧ ap ≤ 1
      exact ⟨by linarith [hap.1], hap.2⟩
    · change -1 ≤ -am ∧ -am ≤ 1
      exact ⟨by linarith [ham.2], by linarith [ham.1]⟩
  · intro i
    fin_cases i
    · change -1 ≤ bp ∧ bp ≤ 1
      exact ⟨by linarith [hbp.1], hbp.2⟩
    · change -1 ≤ -bm ∧ -bm ≤ 1
      exact ⟨by linarith [hbm.2], by linarith [hbm.1]⟩
  · rw [Fin.sum_univ_two]
    exact twoPt_mean_zero hap.1 ham.1
  · rw [Fin.sum_univ_two]
    exact twoPt_mean_zero hbp.1 hbm.1
  · simp only [twoPtJ, twoPtS, twoPtRate, twoPtMI, twoPtF, Fin.sum_univ_two, centeredTwoPtDist,
      Matrix.cons_val_zero, Matrix.cons_val_one, phiNats_neg]
    ring

private lemma twoPtP_balanced {a : ℝ} (ha : 0 < a) : twoPtP a a = 1 / 2 := by
  unfold twoPtP
  rw [if_neg (by linarith : a + a ≠ 0)]
  field_simp
  ring

private lemma twoPtQ_balanced {a : ℝ} (ha : 0 < a) : twoPtQ a a = 1 / 2 := by
  linarith [twoPtP_add_twoPtQ ha.le ha.le, twoPtP_balanced ha]

private lemma twoPtJ_one_encoder {ρ lam a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a) :
    twoPtJ ρ lam a a 0 0 = phiNats a - (1 + ρ) * lam * a := by
  have hψ : psiNats 0 = 0 := by simp [psiNats]
  have hra : 0 ≤ ρ * a := mul_nonneg hρ ha.le
  have hp0 : twoPtP 0 0 = 0 := by norm_num [twoPtP]
  have hq0 : twoPtQ 0 0 = 1 := by norm_num [twoPtQ]
  simp only [twoPtJ, twoPtS, twoPtRate, twoPtMI, twoPtF, twoPtP_balanced ha,
    twoPtQ_balanced ha, hp0, hq0, zero_add, mul_zero, zero_mul, add_zero,
    sub_zero, neg_zero, hψ, phiNats_zero, abs_of_nonneg ha.le, abs_of_nonneg hra, abs_neg,
    neg_mul]
  ring

private lemma twoPtJ_two_encoder {ρ lam a : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) : twoPtJ ρ lam a a a a = twoEncObj ρ lam a := by
  rcases ha.1.eq_or_lt with h | ha_pos
  · simp [← h, twoPtJ, twoPtF, twoPtS, twoPtP, twoPtQ, twoPtRate, twoPtMI,
      twoEncObj, psiNats, phiNats_zero]
  have hρa : 0 ≤ ρ * a := mul_nonneg hρ.1 ha.1
  have hρa_le : ρ * a ≤ a := mul_le_of_le_one_left ha.1 hρ.2
  have hρaa : 0 ≤ ρ * a * a := mul_nonneg hρa ha.1
  have hρaa_le : ρ * a * a ≤ 1 := by nlinarith [hρa_le, ha.1, ha.2]
  have hpair := psiNats_pair (ρ * a * a) (by linarith) hρaa_le
  have habs1 : 0 ≤ a + ρ * a := by linarith
  have habs2 : 0 ≤ ρ * a + a := by linarith
  have hneg1 : -a + ρ * a ≤ 0 := by linarith
  have hneg2 : -a - ρ * a ≤ 0 := by linarith
  have hneg3 : -(ρ * a) + a ≥ 0 := by linarith
  have hneg4 : -(ρ * a) - a ≤ 0 := by linarith
  simp only [twoPtJ, twoPtS, twoPtRate, twoPtMI, twoPtF, twoEncObj, twoPtP_balanced ha_pos,
    twoPtQ_balanced ha_pos, neg_mul, abs_of_nonneg habs1, abs_of_nonneg habs2,
    abs_of_nonneg (sub_nonneg.mpr hρa_le), abs_of_nonpos (sub_nonpos.mpr hρa_le),
    abs_of_nonpos hneg1, abs_of_nonpos hneg2, abs_of_nonneg hneg3, abs_of_nonpos hneg4]
  rw [show ρ * a ^ 2 = ρ * a * a by ring]
  linear_combination -hpair

private lemma G1Branch_mem_values {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : 0 < lam) :
    G1Branch ρ lam ∈ posteriorLagrangianValues ρ lam := by
  set u := (1 + ρ) * lam
  have hu : 0 < u := mul_pos (by linarith) hlam
  set a := Real.tanh u
  have ha0 : 0 < a := by
    dsimp only [a]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)
  have ha1 : a < 1 := by
    dsimp only [a]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos u)]
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  have hp : 1 + a = Real.exp u / Real.cosh u := by
    dsimp only [a]; rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos u).ne']; rw [Real.sinh_eq, Real.cosh_eq]; ring
  have hm : 1 - a = Real.exp (-u) / Real.cosh u := by
    dsimp only [a]; rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos u).ne']; rw [Real.sinh_eq, Real.cosh_eq]; ring
  have hbranch : twoPtJ ρ lam a a 0 0 = G1Branch ρ lam := by
    rw [twoPtJ_one_encoder hρ ha0, G1Branch]
    change phiNats a - u * a = -Real.log (Real.cosh u)
    rw [phiNats_eq_half_sum (by linarith) ha1]
    have hpLog : Real.log (1 + a) = u - Real.log (Real.cosh u) := by
      rw [hp, Real.log_div (Real.exp_pos u).ne' (Real.cosh_pos u).ne', Real.log_exp]
    have hmLog : Real.log (1 - a) = -u - Real.log (Real.cosh u) := by
      rw [hm, Real.log_div (Real.exp_pos (-u)).ne' (Real.cosh_pos u).ne', Real.log_exp]
    rw [hpLog, hmLog]
    ring
  rw [← hbranch]
  exact twoPtJ_mem_values ha ha ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩

/-- The minimum of the one- and two-encoder branches is the exact dual optimum
    on a uniform neighborhood of the limiting phase boundary. -/
theorem dsbs_lagrangian_min_branch_uniform :
    ∃ δ > 0, ∃ lam₀ > 0, ∀ ρ : ℝ, |ρ - (Real.sqrt 2 - 1)| < δ →
      ∀ lam ∈ Ioo (0 : ℝ) lam₀,
      dsbsPosteriorLagrangian ρ lam = min (G1Branch ρ lam) (G2Branch ρ lam) := by
  have ht0 : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  have ht1 : Real.sqrt 2 - 1 < 1 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  obtain ⟨δ, hδ, lam₀, hlam₀, hlocal⟩ := twoPtJ_ge_min_branch_uniform ht0 ht1
  refine ⟨min δ (min ((Real.sqrt 2 - 1) / 2) ((1 - (Real.sqrt 2 - 1)) / 2)),
    lt_min hδ (lt_min (by linarith) (by linarith)), min lam₀ (1 / 20),
    lt_min hlam₀ (by norm_num), fun ρ hρ lam hlam => ?_⟩
  have hρ_left := (abs_lt.mp (hρ.trans_le (min_le_right _ _))).1
  have hρ_right := (abs_lt.mp (hρ.trans_le (min_le_right _ _))).2
  have hρ0 : 0 < ρ := by linarith [min_le_left ((Real.sqrt 2 - 1) / 2) ((1 - (Real.sqrt 2 - 1)) / 2)]
  have hρ1 : ρ < 1 := by linarith [min_le_right ((Real.sqrt 2 - 1) / 2) ((1 - (Real.sqrt 2 - 1)) / 2)]
  have hρmem : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ1.le⟩
  have hbound : ∀ s ∈ posteriorLagrangianValues ρ lam,
      min (G1Branch ρ lam) (G2Branch ρ lam) ≤ s := by
    rintro _ ⟨k₁, k₂, P₁, P₂, a, b, ha, hb, haMean, hbMean, rfl⟩
    exact twoPt_bilinear_reduction P₁ P₂ a b ha hb haMean hbMean
      (hlocal ρ hρ0 hρ1 (hρ.trans_le (min_le_left _ _)) lam
        ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩)
  have hG1 := G1Branch_mem_values hρ0.le hlam.1
  have hG2 : G2Branch ρ lam ∈ posteriorLagrangianValues ρ lam := by
    obtain ⟨c, hc, hval⟩ := G2Branch_attained hρmem hlam.1 (hlam.2.le.trans (min_le_right _ _))
    have hc' : c ∈ Icc (0 : ℝ) 1 :=
      ⟨hc.1, by linarith [hc.2, hlam.2.le.trans (min_le_right lam₀ (1 / 20))]⟩
    rw [hval, ← twoPtJ_two_encoder hρmem hc']
    exact twoPtJ_mem_values hc' hc' hc' hc'
  have hleast : IsLeast (posteriorLagrangianValues ρ lam)
      (min (G1Branch ρ lam) (G2Branch ρ lam)) := by
    refine ⟨?_, hbound⟩
    rcases le_total (G1Branch ρ lam) (G2Branch ρ lam) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  exact hleast.csInf_eq

/-- **Theorem 5(3).** For all sufficiently small positive slopes, the exact
    two- and one-encoder Lagrangian branches have one crossing near `sqrt 2 - 1`.
    Both the uniform optimality statement and the quartic crossing error are included. -/
theorem dsbs_lagrangian_phase_boundary :
    ∃ δ > 0, ∃ lam₀ > 0,
      (∀ ρ : ℝ, |ρ - (Real.sqrt 2 - 1)| < δ → ∀ lam ∈ Ioo (0 : ℝ) lam₀,
        dsbsPosteriorLagrangian ρ lam = min (G1Branch ρ lam) (G2Branch ρ lam)) ∧
      ∀ lam ∈ Ioo (0 : ℝ) lam₀, ∃ ρstar : ℝ, |ρstar - (Real.sqrt 2 - 1)| < δ ∧
        G1Branch ρstar lam = G2Branch ρstar lam ∧
        (∀ ρ : ℝ, |ρ - (Real.sqrt 2 - 1)| < δ →
          G1Branch ρ lam = G2Branch ρ lam → ρ = ρstar) ∧
        |ρstar - ((Real.sqrt 2 - 1) + (5 * Real.sqrt 2 / 6 - 1) * lam ^ 2)| ≤ 10 * lam ^ 4 := by
  set t := Real.sqrt 2 - 1
  set A := 5 * Real.sqrt 2 / 6 - 1
  have htlo : 2 / 5 < t := by
    have h : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [t]; linarith
  have hthi : t < 1 / 2 := by
    have h : Real.sqrt 2 < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp only [t]; linarith
  obtain ⟨δ₀, hδ₀, lam₁, hlam₁, hlocal⟩ := dsbs_lagrangian_min_branch_uniform
  set δ := min δ₀ (1 / 20)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ_small : δ ≤ 1 / 20 := min_le_right _ _
  set K := |A| + 10
  have hK : 0 < K := by dsimp only [K]; linarith [abs_nonneg A]
  set lam₀ := min lam₁ (min (1 / 20) (δ / K))
  have hlam₀ : 0 < lam₀ := lt_min hlam₁ (lt_min (by norm_num) (div_pos hδ hK))
  refine ⟨δ, hδ, lam₀, hlam₀, ?_, ?_⟩
  · intro ρ hρ lam hlam
    exact hlocal ρ (hρ.trans_le (min_le_left _ _)) lam ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
  · intro lam hlam
    have hlam20 : lam ≤ 1 / 20 := hlam.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hlamδ : lam < δ / K := hlam.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨ρstar, _, heq, huniq, herr⟩ := local_lagrangian_phase_boundary hlam.1 hlam20
    have h2 : lam ^ 2 ≤ lam := by nlinarith [hlam.1]
    have h4 : lam ^ 4 ≤ lam := by
      calc lam ^ 4 = lam ^ 2 * lam ^ 2 := by ring
        _ ≤ lam * lam := mul_le_mul h2 h2 (sq_nonneg _) hlam.1.le
        _ = lam ^ 2 := by ring
        _ ≤ lam := h2
    have hρstar : |ρstar - t| < δ := by
      calc |ρstar - t| = |(ρstar - (t + A * lam ^ 2)) + A * lam ^ 2| := by congr 1; ring
        _ ≤ |ρstar - (t + A * lam ^ 2)| + |A * lam ^ 2| := abs_add_le _ _
        _ ≤ 10 * lam ^ 4 + |A| * lam ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg lam)]; linarith
        _ ≤ lam * K := by
          dsimp only [K]
          nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg A)]
        _ < δ := (lt_div_iff₀ hK).mp hlamδ
    refine ⟨ρstar, hρstar, heq, ?_, herr⟩
    intro ρ hρ heq'
    have hclose := abs_lt.mp (hρ.trans_le hδ_small)
    exact huniq ρ ⟨by linarith [hclose.1, htlo], by linarith [hclose.2, hthi]⟩ heq'

/-! ### 3. Primal Recovery: Exact Single-Letter Berger–Tung Curve (Theorem 5(2)) -/

set_option maxHeartbeats 1200000 in
/-- **Theorem 5(2) (`thm:lowrate-exact` Part 2 — Exact Single-Letter Berger–Tung Curve Near `D = 1/2`):**
    For every fixed `p ∈ (0, 1/2)` with `ρ = 1 - 2p ∈ (0, 1)`, there exists `ε₀ > 0` such that
    for all `ε ∈ (0, ε₀)` and `D = 1/2 - ε`:
    - if `ρ ≤ √2 - 1`: `minSumRateBT p D D = 2 * phiBits (2 * ε) - phiBits (4 * ρ * ε ^ 2)`;
    - if `√2 - 1 < ρ`: `minSumRateBT p D D = phiBits (4 * ε / (1 + ρ))`. -/
theorem exact_lowrate_bt_curve {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      let D := 1 / 2 - ε
      minSumRateBT p hp0.le (by linarith) D D =
        if rho p ≤ Real.sqrt 2 - 1 then
          2 * phiBits (2 * ε) - phiBits (4 * rho p * ε ^ 2)
        else
          phiBits (4 * ε / (1 + rho p)) := by
  have hp1' : p ≤ 1 := by linarith
  have hρ0 : 0 < rho p := by unfold rho; linarith
  have hρ1 : rho p < 1 := by unfold rho; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨lam₀, hlam₀_pos, hdual⟩ := twoPtJ_ge_branch_of_small_lam hρ0 hρ1
  refine ⟨min (lam₀ / 8) (min ((1 - p) / 4) (1 / 16)),
    lt_min (by positivity) (lt_min (by linarith) (by norm_num)), fun ε hε => ?_⟩
  intro D
  have hε0 : 0 < ε := hε.1
  have hε_lam : ε < lam₀ / 8 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_p : ε < (1 - p) / 4 := lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_16 : ε < 1 / 16 := lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hD0 : 0 < D := by dsimp only [D]; linarith
  have hD_half : D < 1 / 2 := by dsimp only [D]; linarith
  have hbdd : BddBelow { s : ℝ | ∃ R₁ R₂ : ℝ,
      InBergerTungClosure (dsbsDist p hp0.le hp1') binHamming binHamming R₁ R₂ D D ∧ s = R₁ + R₂ } :=
    ⟨0, by
      rintro s ⟨R₁, R₂, hcl, rfl⟩
      refine le_of_forall_pos_le_add fun ζ hζ => ?_
      obtain ⟨m, w, r₁, r₂, _, _, hw0, _, hin, hr1, hr2, -, -⟩ := hcl (ζ / 2) (half_pos hζ)
      have h1 : 0 ≤ ∑ i : Fin m, w i * r₁ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).1
      have h2 : 0 ≤ ∑ i : Fin m, w i * r₂ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).2.1
      linarith⟩
  have hne : { s : ℝ | ∃ R₁ R₂ : ℝ,
      InBergerTungClosure (dsbsDist p hp0.le hp1') binHamming binHamming R₁ R₂ D D ∧ s = R₁ + R₂ }.Nonempty := by
    obtain ⟨R₁, R₂, hmem, _⟩ := bsc_quantizers_in_bt hp0.le hp1' hD0.le hD_half.le hD0.le hD_half.le
    refine ⟨R₁ + R₂, R₁, R₂, fun δ hδ => ?_, rfl⟩
    exact ⟨1, fun _ => 1, fun _ => R₁, fun _ => R₂, fun _ => D, fun _ => D,
      fun _ => zero_le_one, by simp, fun _ => hmem,
      by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
  have hprimal_of_dual : ∀ (lam B_nats : ℝ), 0 < lam →
      (∀ ap am bp bm : ℝ, ap ∈ Icc (0 : ℝ) 1 → am ∈ Icc (0 : ℝ) 1 →
        bp ∈ Icc (0 : ℝ) 1 → bm ∈ Icc (0 : ℝ) 1 → B_nats ≤ twoPtJ (rho p) lam ap am bp bm) →
      (B_nats + 4 * lam * ε) / Real.log 2 ≤ minSumRateBT p hp0.le hp1' D D := by
    intro lam B_nats hlam_pos hB
    have hbase : ∀ (δ₁ δ₂ : ℝ) (r : ℝ × ℝ),
        r ∈ bergerTungInnerBound (dsbsDist p hp0.le hp1') binHamming binHamming δ₁ δ₂ →
        (B_nats + 2 * lam * (1 - δ₁ - δ₂)) / Real.log 2 ≤ r.1 + r.2 := by
      rintro δ₁ δ₂ ⟨R₁, R₂⟩ ⟨_, _, kU₁, kU₂, Q, g₁, g₂, hmarg, hmk1, hmk2, hd1, hd2, _, _, hR12⟩
      have hMI := bt_mutualInfo_X1X2_U1U2 hp0.le hp1' Q hmarg hmk1 hmk2
      have hmap := bt_map_distortion_ge hp0.le hp1' Q hmarg hmk1 hmk2 g₁ g₂
      have hF_ge : 2 * (1 - δ₁ - δ₂) ≤ ∑ u₁ : Fin kU₁, ∑ u₂ : Fin kU₂,
          (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
            (|btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂| +
             |rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂|) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        linarith [hmap.1, hmap.2]
      have hred := twoPt_bilinear_reduction (margU₁ Q) (margU₂ Q)
        (btPosteriorA Q) (btPosteriorB Q) (btPosteriorA_mem_Icc Q) (btPosteriorB_mem_Icc Q)
        (btPosteriorA_mean_zero hp0.le hp1' Q hmarg) (btPosteriorB_mean_zero hp0.le hp1' Q hmarg) hB
      have hpsi_conv : ∀ z : ℝ, Real.log 2 * psiBits z = psiNats z := fun z => by
        unfold psiBits psiNats log2; split_ifs <;> [simp; field_simp [hlog2.ne']]
      have hS_nats : Real.log 2 * mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) =
          (∑ u₁ : Fin kU₁, (margU₁ Q).pmf u₁ * phiNats (btPosteriorA Q u₁)) +
          (∑ u₂ : Fin kU₂, (margU₂ Q).pmf u₂ * phiNats (btPosteriorB Q u₂)) -
          (∑ u₁ : Fin kU₁, ∑ u₂ : Fin kU₂,
            (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * psiNats (rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂)) := by
        rw [hMI]; unfold phiNats; simp_rw [mul_sub, mul_add, Finset.mul_sum]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun u₁ _ => by ring
        · refine Finset.sum_congr rfl fun u₂ _ => by ring
        · refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
          rw [← hpsi_conv]; ring
      rw [div_le_iff₀ hlog2]
      nlinarith [mul_le_mul_of_nonneg_left hR12 hlog2.le, mul_le_mul_of_nonneg_left hF_ge hlam_pos.le]
    unfold minSumRateBT
    refine le_csInf hne ?_
    rintro _ ⟨R₁, R₂, hclos, rfl⟩
    refine le_of_forall_pos_le_add fun ζ hζ => ?_
    set η := ζ / (2 + 4 * lam / Real.log 2)
    have hη_pos : 0 < η := div_pos hζ (by positivity)
    obtain ⟨m, w, r₁, r₂, δ₁, δ₂, hw0, hw1, hin, hr1, hr2, hd1, hd2⟩ := hclos η hη_pos
    have hsum_le : ∑ i : Fin m, w i * ((B_nats + 2 * lam * (1 - δ₁ i - δ₂ i)) / Real.log 2) ≤
        ∑ i : Fin m, w i * (r₁ i + r₂ i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbase (δ₁ i) (δ₂ i) (r₁ i, r₂ i) (hin i)) (hw0 i)
    have hLHS : ∑ i : Fin m, w i * ((B_nats + 2 * lam * (1 - δ₁ i - δ₂ i)) / Real.log 2) =
        (B_nats + 2 * lam * (1 - (∑ i : Fin m, w i * δ₁ i) - (∑ i : Fin m, w i * δ₂ i))) / Real.log 2 := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      congr 1
      have h1 : ∑ i : Fin m, w i * (B_nats + 2 * lam * (1 - δ₁ i - δ₂ i)) =
          (B_nats + 2 * lam) * (∑ i : Fin m, w i) - 2 * lam * (∑ i : Fin m, w i * δ₁ i) -
          2 * lam * (∑ i : Fin m, w i * δ₂ i) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hw1]; ring
    have hRHS : ∑ i : Fin m, w i * (r₁ i + r₂ i) ≤ R₁ + R₂ + 2 * η := by
      simp_rw [mul_add, Finset.sum_add_distrib]; linarith
    have hD_comb : 4 * ε - 4 * η ≤ 2 * (1 - (∑ i : Fin m, w i * δ₁ i) - (∑ i : Fin m, w i * δ₂ i)) := by
      dsimp only [D] at hd1 hd2; linarith
    have hmul_lam : (B_nats + 4 * lam * ε) / Real.log 2 - (4 * lam / Real.log 2) * η ≤
        (B_nats + 2 * lam * (1 - (∑ i : Fin m, w i * δ₁ i) - (∑ i : Fin m, w i * δ₂ i))) / Real.log 2 := by
      rw [sub_le_iff_le_add, div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hlog2]
      have := mul_le_mul_of_nonneg_left hD_comb hlam_pos.le
      linarith
    have hη_eq : (2 + 4 * lam / Real.log 2) * η = ζ := by
      dsimp only [η]; exact mul_div_cancel₀ _ (by positivity)
    linarith
  split_ifs with hρt
  · -- Branch 1 (`ρ ≤ √2 - 1`)
    have hub : minSumRateBT p hp0.le hp1' D D ≤ 2 * phiBits (2 * ε) - phiBits (4 * rho p * ε ^ 2) := by
      obtain ⟨R₁, R₂, hmem, hsum_eq⟩ := bsc_quantizers_in_bt hp0.le hp1' hD0.le hD_half.le hD0.le hD_half.le
      have hle : minSumRateBT p hp0.le hp1' D D ≤
          1 + binaryEntropy (binaryConv (binaryConv p D) D) - binaryEntropy D - binaryEntropy D := by
        unfold minSumRateBT
        refine csInf_le hbdd ⟨R₁, R₂, fun δ hδ => ?_, hsum_eq.symm⟩
        exact ⟨1, fun _ => 1, fun _ => R₁, fun _ => R₂, fun _ => D, fun _ => D,
          fun _ => zero_le_one, by simp, fun _ => hmem,
          by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
      have hid : 1 + binaryEntropy (binaryConv (binaryConv p D) D) - binaryEntropy D - binaryEntropy D =
          2 * phiBits (2 * ε) - phiBits (4 * rho p * ε ^ 2) := by
        unfold phiBits
        have h1 : (1 + 2 * ε) / 2 = 1 - D := by dsimp only [D]; ring
        have h2 : (1 + 4 * rho p * ε ^ 2) / 2 = 1 - binaryConv (binaryConv p D) D := by
          dsimp only [D]; unfold rho binaryConv; ring
        rw [h1, h2, ← binaryEntropy_symm, ← binaryEntropy_symm]; ring
      linarith
    set c₀ := 2 * ε
    set lam := (Real.log (1 + c₀) - Real.log (1 - c₀)) / 2 -
      rho p * c₀ * ((Real.log (1 + rho p * c₀ ^ 2) - Real.log (1 - rho p * c₀ ^ 2)) / 2)
    have hc₀_0 : 0 < c₀ := by dsimp only [c₀]; linarith
    have hc₀_le : c₀ ≤ 1 / 8 := by dsimp only [c₀]; linarith
    have hlam_pos : 0 < lam := by
      have ha1 : (17 / 18 : ℝ) * c₀ ≤ (Real.log (1 + c₀) - Real.log (1 - c₀)) / 2 := by
        have h1 : Real.log (1 + c₀) ≥ c₀ / (1 + c₀) := by
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + c₀))
          rw [Real.log_inv] at this
          have : 1 - (1 + c₀)⁻¹ = c₀ / (1 + c₀) := by field_simp [show 1 + c₀ ≠ 0 by linarith]; ring
          linarith
        have h2 : -Real.log (1 - c₀) ≥ c₀ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - c₀)]
        have h3 : (8 / 9 : ℝ) * c₀ ≤ c₀ / (1 + c₀) := by rw [le_div_iff₀ (by linarith : 0 < 1 + c₀)]; nlinarith
        linarith
      have ha2 : (Real.log (1 + rho p * c₀ ^ 2) - Real.log (1 - rho p * c₀ ^ 2)) / 2 ≤ 2 * (rho p * c₀ ^ 2) := by
        set u := rho p * c₀ ^ 2
        have hu1 : u ≤ 1 / 2 := by dsimp only [u]; nlinarith
        have h1 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u)]
        have h2 : -Real.log (1 - u) ≤ u / (1 - u) := by
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - u))
          rw [Real.log_inv] at this
          have : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [show 1 - u ≠ 0 by linarith]; ring
          linarith
        have h3 : u / (1 - u) ≤ 2 * u := by
          rw [div_le_iff₀ (by linarith : 0 < 1 - u)]
          have : 0 ≤ u * (1 - 2 * u) := mul_nonneg (by positivity) (by linarith)
          linarith
        change (Real.log (1 + u) - Real.log (1 - u)) / 2 ≤ 2 * u
        linarith [show 0 ≤ u by positivity]
      have hterm : rho p * c₀ * ((Real.log (1 + rho p * c₀ ^ 2) - Real.log (1 - rho p * c₀ ^ 2)) / 2) ≤
          2 * rho p ^ 2 * c₀ ^ 3 := by
        have := mul_le_mul_of_nonneg_left ha2 (mul_nonneg hρ0.le hc₀_0.le)
        linarith [show rho p * c₀ * (2 * (rho p * c₀ ^ 2)) = 2 * rho p ^ 2 * c₀ ^ 3 by ring]
      have hcub : 2 * rho p ^ 2 * c₀ ^ 3 ≤ (1 / 32 : ℝ) * c₀ := by
        have hρ2 : rho p ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
        have hc2 : c₀ ^ 2 ≤ 1 / 64 := (pow_le_pow_left₀ hc₀_0.le hc₀_le 2).trans_eq (by norm_num)
        calc 2 * rho p ^ 2 * c₀ ^ 3 = 2 * rho p ^ 2 * c₀ ^ 2 * c₀ := by ring
          _ ≤ 2 * 1 * (1 / 64) * c₀ := mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith) hc2 (sq_nonneg c₀) (by norm_num)) hc₀_0.le
          _ = (1 / 32 : ℝ) * c₀ := by ring
      dsimp only [lam]; linarith
    have hlam_lt : lam < lam₀ := by
      have ha1 : (Real.log (1 + c₀) - Real.log (1 - c₀)) / 2 ≤ 2 * c₀ := by
        have h1 : Real.log (1 + c₀) ≤ c₀ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + c₀)]
        have h2 : -Real.log (1 - c₀) ≤ c₀ / (1 - c₀) := by
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - c₀))
          rw [Real.log_inv] at this
          have : (1 - c₀)⁻¹ - 1 = c₀ / (1 - c₀) := by field_simp [show 1 - c₀ ≠ 0 by linarith]; ring
          linarith
        have h3 : c₀ / (1 - c₀) ≤ 2 * c₀ := by rw [div_le_iff₀ (by linarith : 0 < 1 - c₀)]; nlinarith
        linarith
      have ha2 : 0 ≤ (Real.log (1 + rho p * c₀ ^ 2) - Real.log (1 - rho p * c₀ ^ 2)) / 2 := by
        have hu1 : rho p * c₀ ^ 2 < 1 := by
          calc rho p * c₀ ^ 2 < 1 * 1 := mul_lt_mul' hρ1.le (by nlinarith) (sq_nonneg _) zero_lt_one
            _ = 1 := one_mul 1
        linarith [Real.log_le_log (by linarith : 0 < 1 - rho p * c₀ ^ 2) (by linarith [mul_nonneg hρ0.le (sq_nonneg c₀)] : 1 - rho p * c₀ ^ 2 ≤ 1 + rho p * c₀ ^ 2)]
      have hneg : 0 ≤ rho p * c₀ * ((Real.log (1 + rho p * c₀ ^ 2) - Real.log (1 - rho p * c₀ ^ 2)) / 2) :=
        mul_nonneg (mul_nonneg hρ0.le hc₀_0.le) ha2
      dsimp only [lam, c₀] at ha1 hneg ⊢; linarith
    have hG2_eq : G2Branch (rho p) lam = twoEncObj (rho p) lam c₀ := by
      have hderiv_twoEnc : ∀ c ∈ Ico (0 : ℝ) 1,
          HasDerivAt (twoEncObj (rho p) lam)
            (2 * ((Real.log (1 + c) - Real.log (1 - c)) / 2 -
              rho p * c * ((Real.log (1 + rho p * c ^ 2) - Real.log (1 - rho p * c ^ 2)) / 2) - lam)) c := by
        intro c hc
        have hphi_d : ∀ x : ℝ, -1 < x → x < 1 →
            HasDerivAt phiNats ((Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
          intro x hx1 hx2
          have h1 : 0 < 1 + x := by linarith
          have h2 : 0 < 1 - x := by linarith
          have hA : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
          have hB : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
          have hd1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + x) + 1) x := by
            convert hA.mul (hA.log h1.ne') using 1; field_simp [h1.ne']
          have hd2 : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-Real.log (1 - x) - 1) x := by
            convert hB.mul (hB.log h2.ne') using 1; field_simp [h2.ne']; ring
          have hd : HasDerivAt (fun y => ((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y)) / 2)
              ((Real.log (1 + x) - Real.log (1 - x)) / 2) x := by convert (hd1.add hd2).div_const 2 using 1; ring
          refine hd.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy; exact phiNats_eq_half_sum hy.1 hy.2
        have h1 := (hphi_d c (by linarith [hc.1]) hc.2).const_mul 2
        have harg : HasDerivAt (fun y : ℝ => rho p * y ^ 2) (2 * rho p * c) c := by
          convert (hasDerivAt_pow 2 c).const_mul (rho p) using 1; ring
        have h2 := (hphi_d (rho p * c ^ 2) (by nlinarith [hc.1]) (by nlinarith [hc.1, hc.2])).comp c harg
        have h3 : HasDerivAt (fun y : ℝ => 2 * lam * y) (2 * lam) c := by simpa using (hasDerivAt_id c).const_mul (2 * lam)
        convert (h1.sub h2).sub h3 using 1
        · ext y; unfold twoEncObj; simp [Pi.sub_apply]
        · ring
      let q : ℝ → ℝ := fun c => (Real.log (1 + c) - Real.log (1 - c)) / 2 -
        rho p * c * ((Real.log (1 + rho p * c ^ 2) - Real.log (1 - rho p * c ^ 2)) / 2)
      have hq_mono : MonotoneOn q (Ico 0 1) := by
        have hq_d : ∀ c ∈ Ico (0 : ℝ) 1,
            HasDerivAt q (1 / (1 - c ^ 2) -
              rho p * ((Real.log (1 + rho p * c ^ 2) - Real.log (1 - rho p * c ^ 2)) / 2) -
              2 * rho p ^ 2 * c ^ 2 / (1 - (rho p * c ^ 2) ^ 2)) c := by
          intro c hc
          have h1 : 0 < 1 + c := by linarith [hc.1]
          have h2 : 0 < 1 - c := by linarith [hc.2]
          have h3 : 0 < 1 + rho p * c ^ 2 := by nlinarith [hc.1]
          have h4 : 0 < 1 - rho p * c ^ 2 := by nlinarith [hc.1, hc.2]
          have ha := ((hasDerivAt_id c).const_add 1).log h1.ne'
          have hb := ((hasDerivAt_id c).const_sub 1).log h2.ne'
          have hrc : HasDerivAt (fun y : ℝ => rho p * y ^ 2) (2 * rho p * c) c := by
            convert (hasDerivAt_pow 2 c).const_mul (rho p) using 1; ring
          have hc1 := (hrc.const_add 1).log h3.ne'
          have hc2 := (hrc.const_sub 1).log h4.ne'
          have hlin : HasDerivAt (fun y : ℝ => rho p * y) (rho p) c := by simpa using (hasDerivAt_id c).const_mul (rho p)
          convert ((ha.sub hb).div_const 2).sub (hlin.mul ((hc1.sub hc2).div_const 2)) using 1
          · ext y; dsimp only [q, Pi.sub_apply, Pi.mul_apply, id]
          · simp only [id, Pi.sub_apply]
            have hfrac1 : (1 / (1 + c) - -1 / (1 - c)) / 2 = 1 / (1 - c ^ 2) := by
              rw [show 1 - c ^ 2 = (1 + c) * (1 - c) by ring]
              field_simp [h1.ne', h2.ne']; ring
            have hfrac2 : (2 * rho p * c / (1 + rho p * c ^ 2) - -(2 * rho p * c) / (1 - rho p * c ^ 2)) / 2 =
                2 * rho p * c / (1 - (rho p * c ^ 2) ^ 2) := by
              rw [show 1 - (rho p * c ^ 2) ^ 2 = (1 + rho p * c ^ 2) * (1 - rho p * c ^ 2) by ring]
              field_simp [h3.ne', h4.ne']; ring
            rw [hfrac1, hfrac2]; ring
        refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
          (fun c hc => (hq_d c hc).continuousAt.continuousWithinAt)
          (fun c hc => by rw [interior_Ico] at hc; exact (hq_d c ⟨hc.1.le, hc.2⟩).differentiableAt.differentiableWithinAt)
          (fun c hc => by
            rw [interior_Ico] at hc; rw [(hq_d c ⟨hc.1.le, hc.2⟩).deriv]
            have hρ_le : rho p < 42 / 100 := by
              have : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
              linarith
            have hcsq : c ^ 2 ≤ 1 := pow_le_one₀ hc.1.le hc.2.le
            have hu_le : rho p * c ^ 2 ≤ 42 / 100 :=
              (mul_le_mul hρ_le.le hcsq (sq_nonneg c) (by norm_num)).trans_eq (mul_one _)
            have h1 : 1 ≤ 1 / (1 - c ^ 2) := by
              have hc2_lt : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
              rw [le_div_iff₀ (by linarith)]; linarith [sq_nonneg c]
            have h2 : (Real.log (1 + rho p * c ^ 2) - Real.log (1 - rho p * c ^ 2)) / 2 ≤ 1 := by
              set u := rho p * c ^ 2
              have hl1 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u)]
              have hl2 : -Real.log (1 - u) ≤ u / (1 - u) := by
                have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - u))
                rw [Real.log_inv] at this
                have : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [show 1 - u ≠ 0 by linarith]; ring
                linarith
              have hl3 : u / (1 - u) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
              linarith
            have h3 : 2 * rho p ^ 2 * c ^ 2 / (1 - (rho p * c ^ 2) ^ 2) ≤ 1 / 2 := by
              have hu2 : (rho p * c ^ 2) ^ 2 ≤ (42 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hu_le 2
              rw [div_le_iff₀ (by linarith)]
              have hρsq : rho p ^ 2 ≤ (42 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hρ_le.le 2
              have hρc2 : rho p ^ 2 * c ^ 2 ≤ (42 / 100 : ℝ) ^ 2 :=
                (mul_le_mul hρsq hcsq (sq_nonneg c) (by norm_num)).trans_eq (mul_one _)
              linarith
            have h4 : rho p * ((Real.log (1 + rho p * c ^ 2) - Real.log (1 - rho p * c ^ 2)) / 2) ≤ 42 / 100 :=
              (mul_le_mul_of_nonneg_left h2 hρ0.le).trans (by linarith)
            linarith)
      have hmin_lt : ∀ c ∈ Ico (0 : ℝ) 1, twoEncObj (rho p) lam c₀ ≤ twoEncObj (rho p) lam c := by
        intro c hc
        rcases le_total c₀ c with hle | hle
        · have hm : MonotoneOn (twoEncObj (rho p) lam) (Icc c₀ c) :=
            monotoneOn_of_deriv_nonneg (convex_Icc c₀ c)
              (fun y hy => (hderiv_twoEnc y ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 hc.2⟩).continuousAt.continuousWithinAt)
              (fun y hy => by rw [interior_Icc] at hy; exact (hderiv_twoEnc y ⟨by linarith [hy.1], lt_trans hy.2 hc.2⟩).differentiableAt.differentiableWithinAt)
              (fun y hy => by
                rw [interior_Icc] at hy; have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hy.1], lt_trans hy.2 hc.2⟩
                rw [(hderiv_twoEnc y hy').deriv]
                have := hq_mono ⟨hc₀_0.le, by linarith⟩ hy' hy.1.le
                dsimp only [q, lam] at this ⊢; linarith)
          exact hm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
        · have ha : AntitoneOn (twoEncObj (rho p) lam) (Icc c c₀) :=
            antitoneOn_of_deriv_nonpos (convex_Icc c c₀)
              (fun y hy => (hderiv_twoEnc y ⟨le_trans hc.1 hy.1, by linarith [hy.2]⟩).continuousAt.continuousWithinAt)
              (fun y hy => by rw [interior_Icc] at hy; exact (hderiv_twoEnc y ⟨le_trans hc.1 hy.1.le, by linarith [hy.2]⟩).differentiableAt.differentiableWithinAt)
              (fun y hy => by
                rw [interior_Icc] at hy; have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨le_trans hc.1 hy.1.le, by linarith [hy.2]⟩
                rw [(hderiv_twoEnc y hy').deriv]
                have := hq_mono hy' ⟨hc₀_0.le, by linarith⟩ hy.2.le
                dsimp only [q, lam] at this ⊢; linarith)
          exact ha ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      refine le_antisymm ?_ ?_
      · refine csInf_le ?_ ⟨c₀, ⟨hc₀_0.le, by linarith⟩, rfl⟩
        refine ⟨-2 - 2 * |lam|, ?_⟩; rintro _ ⟨x, hx, rfl⟩; unfold twoEncObj
        have h1 : 0 ≤ phiNats x := le_trans (by positivity) (phiNats_ge_half_sq (by linarith [hx.1]) hx.2)
        have h2 : phiNats (rho p * x ^ 2) ≤ Real.log 2 := by
          have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
          have hrc : rho p * x ^ 2 ≤ 1 := (mul_le_mul hρ1.le hx2 (sq_nonneg x) zero_le_one).trans_eq (one_mul 1)
          have h := phiNats_scale_le (by positivity : 0 ≤ rho p * x ^ 2) hrc (by norm_num) le_rfl
          rw [mul_one, phiNats_one] at h
          exact h.trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hrc) (Real.log_nonneg one_le_two)).trans_eq (one_mul _))
        have hlam_bd : -2 * |lam| ≤ -2 * lam * x := by
          have : lam * x ≤ |lam| * 1 := by
            calc lam * x ≤ |lam * x| := le_abs_self _
              _ = |lam| * x := by rw [abs_mul, abs_of_nonneg hx.1]
              _ ≤ |lam| * 1 := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
          linarith
        linarith [Real.log_two_lt_d9]
      · refine le_csInf ⟨twoEncObj (rho p) lam 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
        rintro _ ⟨c, hc, rfl⟩
        rcases hc.2.eq_or_lt with rfl | hclt
        · have hcont : Continuous (fun y : ℝ => 2 * (Real.log 2 - Real.binEntropy ((1 + y) / 2)) -
              (Real.log 2 - Real.binEntropy ((1 + rho p * y ^ 2) / 2)) - 2 * lam * y) := by
            have h1 : Continuous (fun y : ℝ => Real.binEntropy ((1 + y) / 2)) :=
              Real.binEntropy_continuous.comp ((continuous_const.add continuous_id).div_const 2)
            have h2 : Continuous (fun y : ℝ => Real.binEntropy ((1 + rho p * y ^ 2) / 2)) :=
              Real.binEntropy_continuous.comp ((continuous_const.add (continuous_const.mul (continuous_pow 2))).div_const 2)
            exact ((continuous_const.mul (continuous_const.sub h1)).sub (continuous_const.sub h2)).sub
              (continuous_const.mul continuous_id)
          have hge := ge_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ))))
            (by
              filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with y hy
              have hm := hmin_lt y ⟨hy.1.le, hy.2⟩; unfold twoEncObj at hm
              have hy2 : rho p * y ^ 2 ≤ 1 :=
                (mul_le_mul hρ1.le (pow_le_one₀ hy.1.le hy.2.le) (sq_nonneg y) zero_le_one).trans_eq (one_mul 1)
              rw [phiNats_eq (by linarith [hy.1]) hy.2.le,
                  phiNats_eq (by linarith [mul_nonneg hρ0.le (sq_nonneg y)]) hy2] at hm; exact hm)
          unfold twoEncObj
          have hphi1 : phiNats 1 = Real.log 2 - Real.binEntropy ((1 + 1) / 2) := phiNats_eq (by norm_num) le_rfl
          have hphiρ : phiNats (rho p * 1 ^ 2) = Real.log 2 - Real.binEntropy ((1 + rho p * 1 ^ 2) / 2) :=
            phiNats_eq (by linarith [hρ0]) (by linarith [hρ1])
          rw [hphi1, hphiρ]; exact hge
        · exact hmin_lt c ⟨hc.1, hclt⟩
    have hlb := hprimal_of_dual lam (G2Branch (rho p) lam) hlam_pos
      (fun ap am bp bm hap ham hbp hbm => by
        have h := hdual lam ⟨hlam_pos, hlam_lt⟩ ap am bp bm hap ham hbp hbm
        rwa [if_pos hρt] at h)
    rw [hG2_eq] at hlb
    have heq_rhs : (twoEncObj (rho p) lam c₀ + 4 * lam * ε) / Real.log 2 =
        2 * phiBits (2 * ε) - phiBits (4 * rho p * ε ^ 2) := by
      unfold twoEncObj phiNats; dsimp only [c₀]
      rw [show rho p * (2 * ε) ^ 2 = 4 * rho p * ε ^ 2 by ring]; field_simp [hlog2.ne']; ring
    rw [heq_rhs] at hlb; exact le_antisymm hub hlb
  · -- Branch 2 (`√2 - 1 < ρ`)
    push Not at hρt
    set a₀ := 4 * ε / (1 + rho p)
    have ha₀_0 : 0 < a₀ := by dsimp only [a₀]; positivity
    have ha₀_lt : a₀ < 1 / 2 := by
      dsimp only [a₀]; rw [div_lt_iff₀ (by linarith : 0 < 1 + rho p)]
      have : 1 + rho p = 2 * (1 - p) := by unfold rho; ring
      linarith
    have hub : minSumRateBT p hp0.le hp1' D D ≤ phiBits a₀ := by
      set q := (2 * D - p) / (2 * (1 - p))
      have hq_eq : q = (1 - a₀) / 2 := by
        dsimp only [q, D, a₀]
        have h1ρ : 1 + rho p = 2 * (1 - p) := by unfold rho; ring
        rw [h1ρ]; field_simp [show 1 - p ≠ 0 by linarith]; ring
      have hD_lo : p / 2 ≤ D := by dsimp only [D]; linarith
      have hmem := one_encoder_ts_in_closure hp0 hp1 hD_lo hD_half.le
      have hle : minSumRateBT p hp0.le hp1' D D ≤ 1 - binaryEntropy q := by
        unfold minSumRateBT
        calc _ ≤ (1 - binaryEntropy q) / 2 + (1 - binaryEntropy q) / 2 :=
              csInf_le hbdd ⟨_, _, hmem, rfl⟩
          _ = 1 - binaryEntropy q := by ring
      have hid : 1 - binaryEntropy q = phiBits a₀ := by
        unfold phiBits; rw [hq_eq, show (1 + a₀) / 2 = 1 - (1 - a₀) / 2 by ring, ← binaryEntropy_symm]
      linarith
    set lam := ((Real.log (1 + a₀) - Real.log (1 - a₀)) / 2) / (1 + rho p)
    have hlam_pos : 0 < lam := by
      dsimp only [lam]; refine div_pos ?_ (by linarith)
      linarith [Real.log_lt_log (by linarith : 0 < 1 - a₀) (by linarith : 1 - a₀ < 1 + a₀)]
    have hlam_lt : lam < lam₀ := by
      have ha_le : (Real.log (1 + a₀) - Real.log (1 - a₀)) / 2 ≤ 2 * a₀ := by
        have h1 : Real.log (1 + a₀) ≤ a₀ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + a₀)]
        have h2 : -Real.log (1 - a₀) ≤ a₀ / (1 - a₀) := by
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - a₀))
          rw [Real.log_inv] at this
          have : (1 - a₀)⁻¹ - 1 = a₀ / (1 - a₀) := by field_simp [show 1 - a₀ ≠ 0 by linarith]; ring
          linarith
        have h3 : a₀ / (1 - a₀) ≤ 2 * a₀ := by rw [div_le_iff₀ (by linarith : 0 < 1 - a₀)]; nlinarith
        linarith
      have hlam_bd : lam ≤ 8 * ε / (1 + rho p) ^ 2 := by
        dsimp only [lam, a₀] at ha_le ⊢
        calc (Real.log (1 + 4 * ε / (1 + rho p)) - Real.log (1 - 4 * ε / (1 + rho p))) / 2 / (1 + rho p)
            ≤ (2 * (4 * ε / (1 + rho p))) / (1 + rho p) := div_le_div_of_nonneg_right ha_le (by linarith)
          _ = 8 * ε / (1 + rho p) ^ 2 := by field_simp [show 1 + rho p ≠ 0 by linarith]; ring
      have h8 : 8 * ε / (1 + rho p) ^ 2 < 8 * ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1sq : 1 < (1 + rho p) ^ 2 := by nlinarith
        exact lt_of_eq_of_lt (mul_one (8 * ε)).symm (mul_lt_mul_of_pos_left h1sq (by positivity))
      linarith
    have hlb := hprimal_of_dual lam (G1Branch (rho p) lam) hlam_pos
      (fun ap am bp bm hap ham hbp hbm => by
        have h := hdual lam ⟨hlam_pos, hlam_lt⟩ ap am bp bm hap ham hbp hbm
        rwa [if_neg (not_le.mpr hρt)] at h)
    have hG1_eq : G1Branch (rho p) lam + 4 * lam * ε = phiNats a₀ := by
      set u := (1 + rho p) * lam
      have hu_eq : u = (Real.log (1 + a₀) - Real.log (1 - a₀)) / 2 := by
        dsimp only [u, lam]; field_simp [show 1 + rho p ≠ 0 by linarith]
      have hexp_u : Real.exp u = Real.sqrt ((1 + a₀) / (1 - a₀)) := by
        rw [hu_eq, ← Real.log_div (by linarith) (by linarith),
            ← Real.log_sqrt (div_nonneg (by linarith) (by linarith)),
            Real.exp_log (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))]
      have hexp_nu : Real.exp (-u) = Real.sqrt ((1 - a₀) / (1 + a₀)) := by
        rw [Real.exp_neg, hexp_u, ← Real.sqrt_inv, inv_div]
      have ha₀_sq_lt : a₀ ^ 2 < 1 := by
        calc a₀ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ ha₀_0.le ha₀_lt.le 2
          _ < 1 := by norm_num
      have hcosh : Real.cosh u = 1 / Real.sqrt (1 - a₀ ^ 2) := by
        rw [Real.cosh_eq, hexp_u, hexp_nu]
        have h1 : Real.sqrt ((1 + a₀) / (1 - a₀)) = (1 + a₀) / Real.sqrt (1 - a₀ ^ 2) := by
          rw [show (1 + a₀) / (1 - a₀) = (1 + a₀) ^ 2 / (1 - a₀ ^ 2) by
            field_simp [show 1 - a₀ ≠ 0 by linarith, show 1 - a₀ ^ 2 ≠ 0 by linarith]; ring]
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)]
        have h2 : Real.sqrt ((1 - a₀) / (1 + a₀)) = (1 - a₀) / Real.sqrt (1 - a₀ ^ 2) := by
          rw [show (1 - a₀) / (1 + a₀) = (1 - a₀) ^ 2 / (1 - a₀ ^ 2) by
            field_simp [show 1 + a₀ ≠ 0 by linarith, show 1 - a₀ ^ 2 ≠ 0 by linarith]; ring]
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)]
        rw [h1, h2]; ring
      have hlog_cosh : -Real.log (Real.cosh u) = (Real.log (1 + a₀) + Real.log (1 - a₀)) / 2 := by
        rw [hcosh, one_div, Real.log_inv, neg_neg, Real.log_sqrt (by linarith),
            show 1 - a₀ ^ 2 = (1 + a₀) * (1 - a₀) by ring, Real.log_mul (by linarith) (by linarith)]
      have h4lam : 4 * lam * ε = a₀ * u := by dsimp only [a₀, u]; field_simp [show 1 + rho p ≠ 0 by linarith]
      unfold G1Branch
      rw [show (1 + rho p) * lam = u from rfl, hlog_cosh, h4lam, hu_eq,
          phiNats_eq_half_sum (by linarith) (by linarith)]; ring
    rw [hG1_eq] at hlb
    have hphi_div : phiNats a₀ / Real.log 2 = phiBits a₀ := by unfold phiNats; field_simp [hlog2.ne']
    rw [hphi_div] at hlb; exact le_antisymm hub hlb

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
