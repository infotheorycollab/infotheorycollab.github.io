import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.MeasurePrepare
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.OneCopy
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.BiasThreshold

/-!
# `R_Q` lies strictly below the convex envelope of `E_p^{(1)}` near `D = 3/4`

For the maximally mixed qubit:

* `E1_half_ge` : `E₁(1/2, D) ≥ h((4/3)(√(1-D) - 1/2)²)` for `0 ≤ D ≤ 3/4` (from Lemma 1 at
  `p = 1/2`: the top squared singular value `λ₁` of a purification satisfies
  `1 - λ₁ ≥ (4/3)(√(1-D) - 1/2)²` when `λ₁ > 1/2`, and `S ≥ 1` otherwise).
* `line_le_E1` : the affine function `ℓ(D) = (3/4 - D - 0.00291)/5` satisfies `ℓ ≤ E₁(1/2, ·)` on
  `[0, ∞)`, so `ℓ` is below the lower convex envelope of `E₁(1/2, ·)`.
* `high_distortion_separation` : `R_Q(I/2, 0.74) ≤ 1 - h(0.48) < 0.001158 < 0.001418 = ℓ(0.74)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

theorem one_le_neg_log2 {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 1 / 2) : 1 ≤ -log2 x := by
  have := log_le_log hx hx2
  rw [one_div, log_inv] at this
  have hl := log_pos one_lt_two
  rw [log2, le_neg, div_le_iff₀ hl]
  linarith

/-- The one-copy converse at `p = 1/2` for one purification of one feasible channel. -/
theorem converse_half_purif {D : ℝ} (hD : 0 ≤ D) (hDm : D ≤ 3 / 4)
    {N : KChan (Fin 1 → Fin 2) (Fin 1 → Fin 2)} (hN : avgDist (qw (1 / 2)) 1 N ≤ D)
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {M : Matrix ((Fin 1 → Fin 2) × X) ((Fin 1 → Fin 2) × Y) ℂ}
    (hM : IsPurif (omega (prodW (qw (1 / 2)) 1) N) M) :
    binaryEntropy (4 / 3 * (Real.sqrt (1 - D) - 1 / 2) ^ 2) ≤ S (M * Mᴴ) := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set z := Real.sqrt (1 - D) with hzdef
  have hz2 : z ^ 2 = 1 - D := Real.sq_sqrt (by linarith)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hpz : (1 / 2 : ℝ) ≤ z := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hz1 : z ≤ 1 := by nlinarith
  have hG : z ^ 2 ≤ frob (Gmat (1 / 2) (red M)) := by
    rw [← copyFid_eq_frob hp0 hp1 hM, hz2]
    rw [avgDist_one] at hN; linarith
  obtain ⟨s, m, F⟩ := conv_facts (le_refl (1 / 2 : ℝ)) (by norm_num)
    (refMarg_red hp0 hp1 hM) hpz hG
  rw [S_red] at F
  have hq : (z - 1 / 2) ^ 2 / (1 - 1 / 2) = 2 * (z - 1 / 2) ^ 2 := by ring
  set v := 4 / 3 * (z - 1 / 2) ^ 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 / 3 := by nlinarith
  have hs0 := F.s0
  have hs1 := F.s1
  by_cases hbig : 1 / 2 < 1 - s
  · have hfw := F.fw hbig
    rw [hq] at hfw
    have hs12 : s < 1 / 2 := by linarith
    have hfrac : 1 / 2 ≤ (1 / 2) / (1 - s) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hvs : v ≤ s := by nlinarith
    have hent : binaryEntropy s ≤ S (M * Mᴴ) := by
      have hg := F.grp
      have hadd := negPLogP_add_le F.m0 (by linarith [F.ms] : 0 ≤ s - m)
      rw [add_sub_cancel] at hadd
      rw [binaryEntropy]
      linarith
    exact (binaryEntropy_mono hv0 hvs hs12.le).trans hent
  · push Not at hbig
    have hspos : 0 < s := by linarith
    have hm := F.mpos hspos
    have hmin := F.minent hm
    have hlogm : 1 ≤ -log2 m := one_le_neg_log2 hm (F.m1.trans hbig)
    have hl1 : 1 - s ≤ negPLogP (1 - s) := by
      rcases (show (0 : ℝ) ≤ 1 - s by linarith).eq_or_lt with h | h
      · rw [← h]; simp [negPLogP]
      · rw [negPLogP, if_neg (not_le.mpr h)]
        have := one_le_neg_log2 h hbig
        nlinarith
    have hh : binaryEntropy v ≤ 1 := Known.binaryEntropy_le_one hv0 (by linarith)
    have := mul_le_mul_of_nonneg_left hlogm hspos.le
    linarith

/-- **Converse at `p = 1/2`.** `E₁(1/2, D) ≥ h((4/3)(√(1-D) - 1/2)²)` for `0 ≤ D ≤ 3/4`. -/
theorem E1_half_ge {D : ℝ} (hD : 0 ≤ D) (hDm : D ≤ 3 / 4) :
    binaryEntropy (4 / 3 * (Real.sqrt (1 - D) - 1 / 2) ^ 2) ≤ E1 (1 / 2) D := by
  have h1 : (1 : ℝ) ^ 2 ≤ 1 := by norm_num
  have hne : ∃ N : KChan (Fin 1 → Fin 2) (Fin 1 → Fin 2), avgDist (qw (1 / 2)) 1 N ≤ D :=
    ⟨lift (adChan 1 h1), by rw [avgDist_ad (by norm_num) (by norm_num)]; nlinarith⟩
  exact le_Ek hne fun N hN => le_Ep N fun X Y _ _ _ _ M hM => converse_half_purif hD hDm hN hM

/-! ### An explicit affine minorant -/

/-- `h(w) ≥ w (L + 1.4426 (1 - w))` when `0 < w ≤ min(1/2, 2^{-L})`. -/
theorem binaryEntropy_ge_lin {w : ℝ} {L : ℕ} (hw0 : 0 < w) (hw1 : w ≤ 1 / 2)
    (hwL : w ≤ (1 / 2) ^ L) :
    w * (L + 14426 / 10000 * (1 - w)) ≤ binaryEntropy w := by
  have hl := log_two_pos'
  have hlc := log_two_certificate.2
  have h1w : 0 < 1 - w := by linarith
  rw [binaryEntropy, negPLogP, if_neg (not_le.mpr hw0), negPLogP, if_neg (not_le.mpr h1w),
    log2, log2]
  have hlogw : log w ≤ -(L * log 2) := by
    have := Real.log_le_log hw0 hwL
    rw [Real.log_pow, one_div, Real.log_inv] at this
    linarith
  have hlog1 : log (1 - w) ≤ -w := by have := Real.log_le_sub_one_of_pos h1w; linarith
  have a1 : log w / log 2 ≤ -L := by rw [div_le_iff₀ hl]; linarith
  have a2 : log (1 - w) / log 2 ≤ -w / log 2 := div_le_div_of_nonneg_right hlog1 hl.le
  have a3 : 14426 / 10000 * w ≤ w / log 2 := by rw [le_div_iff₀ hl]; nlinarith
  have b1 := mul_le_mul_of_nonneg_left a1 hw0.le
  have b2 := mul_le_mul_of_nonneg_left a2 h1w.le
  have b3 := mul_le_mul_of_nonneg_left a3 h1w.le
  have e : (1 - w) * (-w / log 2) = -((1 - w) * (w / log 2)) := by ring
  rw [e] at b2
  nlinarith

/-- `u/(1+u) ≤ √(1/4 + u) - 1/2`. -/
theorem t_lower {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ Real.sqrt (1 / 4 + u) - 1 / 2 := by
  have h1 : 0 < 1 + u := by linarith
  have : 1 / 2 + u / (1 + u) ≤ Real.sqrt (1 / 4 + u) := by
    apply Real.le_sqrt_of_sq_le
    have e : (1 / 2 + u / (1 + u)) ^ 2 = 1 / 4 + u - u ^ 3 / (1 + u) ^ 2 := by
      field_simp; ring
    rw [e]
    have : 0 ≤ u ^ 3 / (1 + u) ^ 2 := by positivity
    linarith
  linarith

/-- One piece of the minorant check. -/
theorem piece_bound {u b : ℝ} {L : ℕ} (hu0 : 0 < u) (hub : u ≤ b) (hb : b ≤ 3 / 4)
    (hvmax : 4 / 3 * (b / (1 + b)) ^ 2 ≤ (1 / 2) ^ L)
    (hq : (u - 291 / 100000) / 5 ≤
      4 / 3 * (u / (1 + b)) ^ 2 * (L + 14426 / 10000 * (1 - 4 / 3 * (b / (1 + b)) ^ 2))) :
    (u - 291 / 100000) / 5 ≤ binaryEntropy (4 / 3 * (u / (1 + u)) ^ 2) := by
  have h1u : 0 < 1 + u := by linarith
  have h1b : 0 < 1 + b := by linarith
  have hb0 : 0 ≤ b / (1 + b) := div_nonneg (by linarith) h1b.le
  have hub0 : 0 ≤ u / (1 + b) := div_nonneg hu0.le h1b.le
  have hr0 : 0 < u / (1 + u) := div_pos hu0 h1u
  have hrb : u / (1 + u) ≤ b / (1 + b) := by
    rw [div_le_div_iff₀ h1u h1b]; nlinarith
  have hrb' : b / (1 + b) ≤ 3 / 7 := by
    rw [div_le_iff₀ h1b]; linarith
  have hlow : u / (1 + b) ≤ u / (1 + u) :=
    div_le_div_of_nonneg_left hu0.le h1u (by linarith)
  set w := 4 / 3 * (u / (1 + u)) ^ 2 with hw
  have hw0 : 0 < w := by positivity
  have hwv : w ≤ 4 / 3 * (b / (1 + b)) ^ 2 := by
    have := pow_le_pow_left₀ hr0.le hrb 2; rw [hw]; linarith
  have hw12 : w ≤ 1 / 2 := by
    have := pow_le_pow_left₀ hb0 hrb' 2; nlinarith
  have hent := binaryEntropy_ge_lin hw0 hw12 (hwv.trans hvmax)
  have hwlow : 4 / 3 * (u / (1 + b)) ^ 2 ≤ w := by
    have := pow_le_pow_left₀ hub0 hlow 2; rw [hw]; linarith
  have hfac0 : 0 ≤ (L : ℝ) + 14426 / 10000 * (1 - 4 / 3 * (b / (1 + b)) ^ 2) := by
    have := pow_le_pow_left₀ hb0 hrb' 2
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have hfac : (L : ℝ) + 14426 / 10000 * (1 - 4 / 3 * (b / (1 + b)) ^ 2) ≤
      L + 14426 / 10000 * (1 - w) := by linarith
  calc (u - 291 / 100000) / 5
      ≤ 4 / 3 * (u / (1 + b)) ^ 2 *
          (L + 14426 / 10000 * (1 - 4 / 3 * (b / (1 + b)) ^ 2)) := hq
    _ ≤ w * (L + 14426 / 10000 * (1 - w)) :=
        mul_le_mul hwlow hfac hfac0 hw0.le
    _ ≤ binaryEntropy w := hent

/-- **Affine minorant.** `ℓ(D) = (3/4 - D - 0.00291)/5 ≤ E₁(1/2, D)` for every `D ≥ 0`. -/
theorem line_le_E1 (D : ℝ) (hD : 0 ≤ D) : (3 / 4 - D - 291 / 100000) / 5 ≤ E1 (1 / 2) D := by
  have hw0 := qw_nonneg (p := 1 / 2) (by norm_num) (by norm_num)
  by_cases hsmall : 3 / 4 - D ≤ 291 / 100000
  · have := Ek_nonneg' (k := 1) (D := D) hw0 (sum_qw' (1 / 2))
    have e : E1 (1 / 2) D = Ek (qw (1 / 2)) 1 D := rfl
    rw [e]; linarith
  push Not at hsmall
  set u := 3 / 4 - D with hu
  have hu0 : 0 < u := by linarith
  have hu34 : u ≤ 3 / 4 := by linarith
  have hD34 : D ≤ 3 / 4 := by linarith
  have hE := E1_half_ge hD hD34
  rw [show 1 - D = 1 / 4 + u by rw [hu]; ring] at hE
  have ht := t_lower hu0.le
  have hr0 : 0 ≤ u / (1 + u) := div_nonneg hu0.le (by linarith)
  have hsq1 : Real.sqrt (1 / 4 + u) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hmono : binaryEntropy (4 / 3 * (u / (1 + u)) ^ 2) ≤
      binaryEntropy (4 / 3 * (Real.sqrt (1 / 4 + u) - 1 / 2) ^ 2) := by
    apply binaryEntropy_mono (by positivity)
    · have := pow_le_pow_left₀ hr0 ht 2; linarith
    · have h0 : 0 ≤ Real.sqrt (1 / 4 + u) - 1 / 2 := hr0.trans ht
      nlinarith
  suffices hS : (u - 291 / 100000) / 5 ≤ binaryEntropy (4 / 3 * (u / (1 + u)) ^ 2) by linarith
  rcases le_or_gt (1 / 2) u with h1 | h1
  · exact piece_bound (b := 3 / 4) (L := 2) hu0 hu34 le_rfl (by norm_num)
      (by norm_num; nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), sub_nonneg.2 h1])
  rcases le_or_gt (1 / 4) u with h2 | h2
  · exact piece_bound (b := 1 / 2) (L := 2) hu0 h1.le (by norm_num) (by norm_num)
      (by norm_num; nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2), sub_nonneg.2 h2])
  rcases le_or_gt (1 / 8) u with h3 | h3
  · exact piece_bound (b := 1 / 4) (L := 4) hu0 h2.le (by norm_num) (by norm_num)
      (by norm_num; nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3), sub_nonneg.2 h3])
  rcases le_or_gt (1 / 16) u with h4 | h4
  · exact piece_bound (b := 1 / 8) (L := 5) hu0 h3.le (by norm_num) (by norm_num)
      (by norm_num; nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h4), sub_nonneg.2 h4])
  rcases le_or_gt (1 / 32) u with h5 | h5
  · exact piece_bound (b := 1 / 16) (L := 7) hu0 h4.le (by norm_num) (by norm_num)
      (by norm_num; nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h5), sub_nonneg.2 h5])
  rcases le_or_gt (1 / 64) u with h6 | h6
  · exact piece_bound (b := 1 / 32) (L := 9) hu0 h5.le (by norm_num) (by norm_num)
      (by norm_num; nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h6), sub_nonneg.2 h6])
  rcases le_or_gt (1 / 128) u with h7 | h7
  · exact piece_bound (b := 1 / 64) (L := 11) hu0 h6.le (by norm_num) (by norm_num)
      (by norm_num; nlinarith [mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 h7), sub_nonneg.2 h7])
  rcases le_or_gt (1 / 256) u with h8 | h8
  · exact piece_bound (b := 1 / 128) (L := 13) hu0 h7.le (by norm_num) (by norm_num)
      (by norm_num; nlinarith [sq_nonneg (u - 527 / 100000)])
  · exact piece_bound (b := 1 / 256) (L := 15) hu0 h8.le (by norm_num) (by norm_num)
      (by norm_num; nlinarith [sq_nonneg (u - 460 / 100000)])

/-- `1 - h(12/25) < 0.001158`. -/
theorem one_sub_h_12_25 : 1 - binaryEntropy (12 / 25) < 1158 / 1000000 := by
  have hl := log_two_pos'
  have hl1 := log_two_certificate.1
  have hA : Real.log (12 / 25) + Real.log (13 / 25) = Real.log (624 / 625) - 2 * Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      show (2 : ℝ) * Real.log 2 = Real.log 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num,
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hB : Real.log (13 / 25) - Real.log (12 / 25) = Real.log ((1 + 1 / 25) / (1 - 1 / 25)) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have h1 : Real.log (624 / 625) ≤ 624 / 625 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 := (log_scaled_bounds (x := 1 / 25) (by norm_num) (by norm_num) 1).2
  simp only [Finset.sum_range_one] at h2
  norm_num at h2
  have key : 12 / 25 * Real.log (12 / 25) + 13 / 25 * Real.log (13 / 25) <
      (1158 / 1000000 - 1) * Real.log 2 := by
    have e : 12 / 25 * Real.log (12 / 25) + 13 / 25 * Real.log (13 / 25) =
        1 / 2 * (Real.log (12 / 25) + Real.log (13 / 25)) +
          1 / 50 * (Real.log (13 / 25) - Real.log (12 / 25)) := by ring
    rw [e, hA, hB]
    norm_num
    linarith
  rw [binaryEntropy, negPLogP, if_neg (by norm_num), negPLogP, if_neg (by norm_num), log2, log2,
    show (1 : ℝ) - 12 / 25 = 13 / 25 by norm_num]
  have e2 : -(12 / 25 : ℝ) * (Real.log (12 / 25) / Real.log 2) +
      -(13 / 25) * (Real.log (13 / 25) / Real.log 2) =
      -((12 / 25 * Real.log (12 / 25) + 13 / 25 * Real.log (13 / 25)) / Real.log 2) := by ring
  rw [e2]
  have := (div_lt_iff₀ hl).2 key
  linarith

/-- **Theorem (high-distortion separation).** The affine function
`ℓ(D) = (3/4 - D - 0.00291)/5` lies below `E₁(1/2, ·)` on `[0, ∞)`, hence below its lower convex
envelope, while `R_Q(I/2, 0.74) < ℓ(0.74) = 0.001418`. -/
theorem high_distortion_separation :
    (∀ D : ℝ, 0 ≤ D → (3 / 4 - D - 291 / 100000) / 5 ≤ E1 (1 / 2) D) ∧
      RQ (qw (1 / 2)) (37 / 50) < (3 / 4 - 37 / 50 - 291 / 100000) / 5 := by
  refine ⟨line_le_E1, ?_⟩
  have h := RQ_half_le_measure (D := 37 / 50) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (37 / 50) - 1 = 12 / 25 by norm_num] at h
  have := one_sub_h_12_25
  norm_num
  linarith

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
