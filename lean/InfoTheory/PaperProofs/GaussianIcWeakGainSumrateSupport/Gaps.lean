import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.HighPower
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Corollary 1 and the two rational finite-power certificates
-/

noncomputable section
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open Real Set Filter Topology
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap cap_mono cap_nonneg cap_zero)

lemma symHK_le (hHK : HanKobayashiAchievability) (g : ℝ) {P : ℝ} (hP : 0 < P) :
    symHK g P ≤ symCap g P := sumHK_le_sumCap hHK √g √g hP hP

/-- `r ≤ 2^y` from an exponential partial sum. -/
lemma log2_le_of_exp {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y)
    (h : r ≤ 1 + y * 0.6931471803 + (y * 0.6931471803) ^ 2 / 2 + (y * 0.6931471803) ^ 3 / 6 +
      (y * 0.6931471803) ^ 4 / 24) : log2 r ≤ y := by
  have l : 0.6931471803 < log 2 := log_two_gt_d9
  rw [log2, div_le_iff₀ l2, log_le_iff_le_exp hr]
  refine h.trans (le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left l.le hy)))
  have := sum_le_exp_of_nonneg (show 0 ≤ y * 0.6931471803 by positivity) 5
  refine le_trans (le_of_eq ?_) this
  simp [Finset.sum_range_succ, Nat.factorial]

/-- The gain threshold of Corollary 1(a) is below `0.08738`. -/
lemma gstar_bound {g : ℝ} (g0 : 0 < g) (h : g ^ 3 + 5 * g ^ 2 + 11 * g ≤ 1) : g < 0.08738 := by
  by_contra hh
  rw [not_lt] at hh
  have h2 := pow_le_pow_left₀ (by norm_num) hh 2
  have h3 := pow_le_pow_left₀ (by norm_num) hh 3
  norm_num at h2 h3 hh
  linarith

/-- **Corollary 1(a).** -/
theorem weak_gap (hHK : HanKobayashiAchievability) {g P : ℝ} (g0 : 0 < g)
    (hbr : g ^ 3 + 5 * g ^ 2 + 11 * g ≤ 1) (hP : (1 - g ^ 3) / (g ^ 3 * (1 + g)) ≤ P) :
    0 ≤ symCap g P - symHK g P ∧
    symCap g P - symHK g P ≤ 1 / 2 * log2 ((1 + 4 * g) / (1 + g) ^ 2) ∧
    1 / 2 * log2 ((1 + 4 * g) / (1 + g) ^ 2) ≤ 0.0954 := by
  have gs := gstar_bound g0 hbr
  have g1 : g < 1 := by norm_num at gs; linarith
  have P0 : 0 < P := lt_of_lt_of_le (div_pos (by
    have : g ^ 3 < 1 := pow_lt_one₀ g0.le g1 (by norm_num)
    linarith) (by positivity)) hP
  have s2 : √g ^ 2 = g := sq_sqrt g0.le
  refine ⟨sub_nonneg.2 (symHK_le hHK g P0), ?_, ?_⟩
  · have u := two_genie_symmetric (a := √g) (b := √g) P0 P0 g0 s2 s2
    have e := hk_exact (a := √g) (P := P) (by rw [s2]; exact g0) (by rw [s2]; exact g1)
      (by rw [s2]; exact hbr) (by rw [s2]; exact hP)
    rw [s2] at e
    have r : (1 + 4 * g) / (1 + g) ^ 2 = (1 + 1 / (4 * g)) / ((1 + g) ^ 2 / (4 * g)) := by
      field_simp; ring
    rw [r, log2_div' (by positivity) (by positivity)]
    rw [show 1 + P + g * P = 1 + (1 + g) * P by ring] at u
    unfold symCap symHK
    rw [e]; unfold cap; linarith
  · have : log2 ((1 + 4 * g) / (1 + g) ^ 2) ≤ 0.1908 := by
      refine log2_le_of_exp (by positivity) (by norm_num) ?_
      refine le_trans (b := 1.14136) ?_ (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      norm_num at gs ⊢
      nlinarith [mul_nonneg g0.le g0.le, sq_nonneg (g - 4369 / 50000)]
    linarith

/-- The weak-branch bound vanishes like `g / ln 2`. -/
theorem weak_gap_asymptotic :
    Tendsto (fun g : ℝ => 1 / 2 * log2 ((1 + 4 * g) / (1 + g) ^ 2) / g) (𝓝[>] 0)
      (𝓝 (1 / log 2)) := by
  have l := l2
  have d1 : HasDerivAt (fun g : ℝ => log (1 + 4 * g)) 4 0 := by
    have : HasDerivAt (fun g : ℝ => 1 + 4 * g) 4 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 4).const_add 1
    simpa using this.log (by norm_num)
  have d2 : HasDerivAt (fun g : ℝ => log (1 + g)) 1 0 := by
    have : HasDerivAt (fun g : ℝ => 1 + g) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using this.log (by norm_num)
  have d : HasDerivAt (fun g : ℝ => 1 / (2 * log 2) * (log (1 + 4 * g) - 2 * log (1 + g)))
      (1 / log 2) 0 := by
    have := (d1.sub (d2.const_mul 2)).const_mul (1 / (2 * log 2))
    convert this using 1
    field_simp; norm_num
  have := (hasDerivAt_iff_tendsto_slope.mp d).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun x hx => ne_of_gt hx)
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg : 0 < g := hg
  rw [slope_def_field]
  simp only [mul_zero, add_zero, log_one, sub_zero, log2]
  rw [log_div (by positivity) (by positivity), log_pow]
  push_cast
  field_simp

/-- `T(g)`: the Gaussian Han--Kobayashi offset relative to `C((1+g)P)`, both branches. -/
theorem hk_private_offset {g : ℝ} (g0 : 0 < g) (g1 : g < 1) :
    Tendsto (fun P => symHK g P - cap ((1 + g) * P)) atTop
      (𝓝 (1 / 4 * log2 (max (1 / g) (((1 + g) ^ 2 / (4 * g)) ^ 2)))) := by
  have s2 : √g ^ 2 = g := sq_sqrt g0.le
  have fac : g ^ 2 * (1 / g - ((1 + g) ^ 2 / (4 * g)) ^ 2) =
      (1 - g) * (g ^ 3 + 5 * g ^ 2 + 11 * g - 1) / 16 := by field_simp; ring
  have g2 : 0 < g ^ 2 := by positivity
  rcases le_or_gt (g ^ 3 + 5 * g ^ 2 + 11 * g) 1 with h | h
  · have : 1 / g ≤ ((1 + g) ^ 2 / (4 * g)) ^ 2 := by
      by_contra hh
      rw [not_le] at hh
      have a1 := mul_pos g2 (sub_pos.2 hh)
      rw [fac] at a1
      have := mul_nonneg (sub_pos.2 g1).le (sub_nonneg.2 h)
      linarith
    rw [max_eq_right this]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ((1 - g ^ 3) / (g ^ 3 * (1 + g)))] with P hP
    have e := hk_exact (a := √g) (P := P) (by rw [s2]; exact g0) (by rw [s2]; exact g1)
      (by rw [s2]; exact h) (by rw [s2]; exact hP)
    rw [s2] at e
    unfold symHK
    rw [e]; simp only [log2]; rw [log_pow]; push_cast; ring
  · have : ((1 + g) ^ 2 / (4 * g)) ^ 2 ≤ 1 / g := by
      by_contra hh
      rw [not_le] at hh
      have a1 := mul_neg_of_pos_of_neg g2 (sub_neg.2 hh)
      rw [fac] at a1
      have := mul_pos (sub_pos.2 g1) (sub_pos.2 h)
      linarith
    rw [max_eq_left this]
    obtain ⟨K, hK⟩ := hk_deficit_upper s2 g0 g1
    have t : Tendsto (fun P : ℝ => 1 / 4 * log2 (1 / g) - K / P) atTop
        (𝓝 (1 / 4 * log2 (1 / g))) := by
      simpa using (tendsto_const_nhds (x := 1 / 4 * log2 (1 / g))).sub (inv_lim K)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds ?_ ?_
    · filter_upwards [hK] with P k
      unfold Ucorner at k; unfold symHK; linarith
    · filter_upwards [eventually_gt_atTop 0] with P hP
      obtain ⟨k1, k2⟩ := hk_deficit s2 g0 g1 h hP
      unfold Ucorner at k2; unfold symHK; linarith

/-- **Corollary 1(b).** -/
theorem upper_half_gap (hC : CostaConcavity) (hHK : HanKobayashiAchievability) {g : ℝ}
    (g5 : 1 / 2 ≤ g) (g1 : g < 1) :
    0 ≤ Hoff g - 1 / 4 * log2 (1 / g) ∧
    Hoff g - 1 / 4 * log2 (1 / g) ≤
      min (1 / 4 * log2 (4 * g ^ 2 / (4 * g - 1))) (cap ((1 - √g) ^ 2 / (4 * √g))) ∧
    min (1 / 4 * log2 (4 * g ^ 2 / (4 * g - 1))) (cap ((1 - √g) ^ 2 / (4 * √g))) ≤ 0.0113 := by
  have g0 : 0 < g := by linarith
  have q : 0 < 4 * g - 1 := by linarith
  have s2 : √g ^ 2 = g := sq_sqrt g0.le
  have sp : 0 < √g := sqrt_pos.mpr g0
  obtain ⟨k1, k2⟩ := Hoff_bounds hC hHK g0 g1
  refine ⟨k1, le_min ?_ k2, ?_⟩
  · have dl : delta1g g g ≤ 1 / 4 * log2 (4 * g / (4 * g - 1)) := by
      unfold delta1g
      split_ifs with c1 c2
      · have := log2_le (show 0 < 1 / g by positivity) (show 1 / g ≤ 4 * g / (4 * g - 1) by
          rw [div_le_div_iff₀ g0 q]; nlinarith [sq_nonneg (2 * g - 1)])
        linarith
      · have h1 : 0 < 1 - g := by linarith
        have := log2_le (lt_min (show 0 < 1 / (4 * g * g * (1 - g)) by positivity)
          (show 0 < 4 * g / (4 * g - 1) by positivity)) (min_le_right _ _)
        linarith
      · linarith
    have t : Tendsto (fun P : ℝ => (0 : ℝ) + delta1g g g) atTop (𝓝 (delta1g g g)) := by simp
    have := le_of_tendsto_of_tendsto (Hoff_lim hHK g0) t (by
      filter_upwards [eventually_gt_atTop 0] with P hP
      have u := (one_genie_bound (a := √g) (b := √g) hP hP sp.ne' sp.ne' (by rw [s2]; exact g1)
        (by rw [s2]; exact g1)).1
      rw [s2, show 1 + P + g * P = 1 + (1 + g) * P by ring] at u
      unfold symCap cap; linarith)
    have e : 4 * g ^ 2 / (4 * g - 1) = 4 * g / (4 * g - 1) / (1 / g) := by field_simp
    rw [e, log2_div' (show 0 < 4 * g / (4 * g - 1) by positivity) (show 0 < 1 / g by positivity)]
    linarith
  · rcases le_total g 0.6063 with h | h
    · refine (min_le_left _ _).trans ?_
      have : log2 (4 * g ^ 2 / (4 * g - 1)) ≤ 0.0452 := by
        refine log2_le_of_exp (by positivity) (by norm_num) ?_
        refine le_trans (b := 1.0318) ?_ (by norm_num)
        rw [div_le_iff₀ q]
        norm_num at h ⊢
        nlinarith [mul_nonneg (sub_nonneg.2 g5) (sub_nonneg.2 h)]
      linarith
    · refine (min_le_right _ _).trans ?_
      have s7 : 0.7786 ≤ √g := by
        rw [le_sqrt (by norm_num) g0.le]; norm_num at h ⊢; linarith
      have s1 : √g < 1 := by rw [sqrt_lt' one_pos]; simpa using g1
      have : log2 (1 + (1 - √g) ^ 2 / (4 * √g)) ≤ 0.0226 := by
        refine log2_le_of_exp (by positivity) (by norm_num) ?_
        refine le_trans (b := 1.01578) ?_ (by norm_num)
        rw [show 1 + (1 - √g) ^ 2 / (4 * √g) = (1 + √g) ^ 2 / (4 * √g) by field_simp; ring,
          div_le_iff₀ (by positivity)]
        norm_num at s7 ⊢
        nlinarith [mul_nonneg (sub_nonneg.2 s7) (sub_nonneg.2 s1.le)]
      unfold cap; linarith

/-! ### Rational certificates at finite power -/

lemma half_log2_lt {r : ℝ} {k : ℕ} (hr : 0 < r) (hk : 0 < k) (h : r ^ k < 2) :
    1 / 2 * log2 r < 1 / (2 * k) := by
  have k0 : (0 : ℝ) < k := by positivity
  have := log_lt_log (by positivity) h
  rw [log_pow] at this
  rw [log2, show (1 : ℝ) / (2 * k) = 1 / 2 * (1 / k) by field_simp]
  have : log r / log 2 < 1 / k := by
    rw [div_lt_div_iff₀ l2 k0]; linarith
  linarith

/-- `S(1) - C(2) < 1/40` at `g = 1/2`. -/
theorem benchmark_one_half (hC : CostaConcavity) : symCap (1 / 2) 1 - cap 2 < 1 / 40 := by
  have s2 : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := sq_sqrt (by norm_num)
  have k := thm_sym_finite hC s2 s2 (by norm_num) (by norm_num) one_pos one_pos (t := 11 / 16)
    (by norm_num)
  have r : (121 / 117 : ℝ) = (1 + (1 + 1 / 2 * 1)) ^ 2 * ((11 / 16) ^ 2 * (1 - 1 / 2) ^ 2 /
      (4 * (1 / 2) * (11 / 16 - 1 / 2) * (1 - 11 / 16))) /
      ((1 + 11 / 16 * (1 + 1 / 2 * 1)) * (1 + 2)) := by norm_num
  have h := half_log2_lt (r := 121 / 117) (k := 20) (by norm_num) (by norm_num) (by norm_num)
  rw [r, log2_div' (by norm_num) (by norm_num), log2_mul' (by norm_num) (by norm_num),
    log2_mul' (by norm_num) (by norm_num), sq, log2_mul' (by norm_num) (by norm_num)] at h
  unfold symCap cap at *
  norm_num at h k ⊢
  linarith

/-- `S(10) - C(20) < 1/98` at `g = 3/4`. -/
theorem benchmark_ten_three_quarters (hC : CostaConcavity) :
    symCap (3 / 4) 10 - cap 20 < 1 / 98 := by
  have s2 : √(3 / 4 : ℝ) ^ 2 = 3 / 4 := sq_sqrt (by norm_num)
  have k := thm_sym_finite hC s2 s2 (by norm_num) (by norm_num) (P₁ := 10) (P₂ := 10)
    (by norm_num) (by norm_num) (t := 13 / 15) (by norm_num)
  have r : (231361 / 228144 : ℝ) = (1 + (10 + 3 / 4 * 10)) ^ 2 * ((13 / 15) ^ 2 * (1 - 3 / 4) ^ 2 /
      (4 * (3 / 4) * (13 / 15 - 3 / 4) * (1 - 13 / 15))) /
      ((1 + 13 / 15 * (10 + 3 / 4 * 10)) * (1 + 20)) := by norm_num
  have h := half_log2_lt (r := 231361 / 228144) (k := 49) (by norm_num) (by norm_num) (by norm_num)
  rw [r, log2_div' (by norm_num) (by norm_num), log2_mul' (by norm_num) (by norm_num),
    log2_mul' (by norm_num) (by norm_num), sq, log2_mul' (by norm_num) (by norm_num)] at h
  unfold symCap cap at *
  norm_num at h k ⊢
  linarith

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
