import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaGreedyInner
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateRounding
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalDyadicInterval
import Lean.Util.CollectAxioms

/-! Rounded alphabet and rational tilted-moment parameters at constant distance. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Round the binary dimension upward to an even integer for the square alphabet. -/
noncomputable def constDeltaDimension (r : ℝ) (m : ℕ) : ℕ := 2 * ⌈r * (m : ℝ) / 2⌉₊

/-- Rounding raises the binary dimension by less than two. -/
theorem constDeltaDimension_bounds {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    r * (m : ℝ) ≤ (constDeltaDimension r m : ℝ) ∧
      (constDeltaDimension r m : ℝ) < r * (m : ℝ) + 2 := by
  have hLo := Nat.le_ceil (r * (m : ℝ) / 2)
  have hHi := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hr (Nat.cast_nonneg m)) (by norm_num : (0 : ℝ) ≤ 2))
  unfold constDeltaDimension
  push_cast
  constructor <;> linarith only [hLo, hHi]

/-- A fixed inner-rate parameter below one leaves room for rounding the
dimension to the next even integer at every sufficiently large length. -/
theorem constDeltaDimension_eventually_le_length {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ᶠ m : ℕ in atTop, constDeltaDimension r m ≤ m := by
  have hCast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hCast.eventually_ge_atTop (2 / (1 - r))] with m hm
  have hSize := (div_le_iff₀ (sub_pos.mpr hr1)).mp hm
  have hRound := (constDeltaDimension_bounds hr0 m).2
  have hResult : (constDeltaDimension r m : ℝ) < (m : ℝ) := by nlinarith only [hSize, hRound]
  exact_mod_cast hResult.le

/-- The grid scale determining the rational tilt's precision. -/
noncomputable def constDeltaTiltScale (δ ε : ℝ) : ℝ :=
  let s := 1 - 2 * δ
  min (1 / 2) (min (s / 2) (Real.sqrt (ε / 8 * ((1 - s ^ 2) * Real.log 2))))

/-- A dyadic tilt between half the optimal tilt and the optimum incurs at
most one eighth of the requested rate gap. -/
theorem constDelta_exists_rational_tilt {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε : 0 < ε) :
    ∃ s' : ℚ, (1 - 2 * δ) / 2 < (s' : ℝ) ∧ (s' : ℝ) < 1 - 2 * δ ∧
      Bdelta δ (s' : ℝ) ≤ -RGV δ + ε / 8 ∧
      ∃ bits numerator : ℕ, numerator < 2 ^ bits ∧
        s' = (numerator : ℚ) / (2 : ℚ) ^ bits ∧
        (bits : ℝ) < log2 (1 / constDeltaTiltScale δ ε) + 3 := by
  let s := 1 - 2 * δ
  let D := (1 - s ^ 2) * Real.log 2
  let e := min (s / 2) (Real.sqrt (ε / 8 * D))
  have hs0 : 0 < s := by dsimp only [s]; linarith only [hδ1]
  have hs1 : s < 1 := by dsimp only [s]; linarith only [hδ0]
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by
    have h := pow_lt_pow_left₀ hs1 hs0.le (by decide : (2 : ℕ) ≠ 0)
    have hSq : s ^ 2 < 1 := by simpa only [one_pow] using h
    exact mul_pos (sub_pos.mpr hSq) hln
  have he : 0 < e := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hSemi : s / 2 ≤ s - e := by
    have heHalf : e ≤ s / 2 := min_le_left _ _
    linarith only [heHalf]
  let a := min (1 / 2 : ℝ) e
  let bits := lowRateDimension 1 a + 1
  have ha : 0 < a := lt_min (by norm_num) he
  have ha1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hQ := (lowRateAlphabet_bounds (p := 1) (by norm_num) ha ha1).1
  rw [Real.rpow_neg ha.le, Real.rpow_one] at hQ
  have hInv := inv_anti₀ (inv_pos.mpr ha) hQ
  rw [inv_inv] at hInv
  have hStep : ((2 : ℝ) ^ bits)⁻¹ < s - (s - e) := by
    dsimp only [bits]
    rw [pow_succ, mul_inv]
    have h := mul_le_mul_of_nonneg_right hInv (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
    have haE : a ≤ e := min_le_right _ _
    linarith only [h, haE, he]
  obtain ⟨numerator, _, hNumerator, hLeftCast, hRightCast⟩ := exists_dyadic_between
    ((by positivity : 0 ≤ s / 2).trans hSemi) hs1.le hStep
  let s' : ℚ := (numerator : ℚ) / (2 : ℚ) ^ bits
  have hLeft : s - e < (s' : ℝ) := by
    simpa only [s', Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hLeftCast
  have hRight : (s' : ℝ) < s := by
    simpa only [s', Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hRightCast
  have hPos : 0 < (s' : ℝ) := (by positivity : 0 < s / 2).trans_le (hSemi.trans hLeft.le)
  have hSq : ((s' : ℝ) - s) ^ 2 ≤ ε / 8 * D := by
    have hErr : |(s' : ℝ) - s| ≤ Real.sqrt (ε / 8 * D) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hRight.le)]
      have hSmall : e ≤ Real.sqrt (ε / 8 * D) := min_le_right _ _
      linarith only [hLeft, hSmall]
    have h := pow_le_pow_left₀ (abs_nonneg ((s' : ℝ) - s)) hErr 2
    rwa [sq_abs, Real.sq_sqrt (by positivity)] at h
  have hDen : D ≤ (1 - (s' : ℝ) ^ 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ hPos.le hRight.le 2) _) hln.le
  have hPenalty : ((s' : ℝ) - s) ^ 2 / ((1 - (s' : ℝ) ^ 2) * Real.log 2) ≤ ε / 8 :=
    (div_le_iff₀ (hD.trans_le hDen)).mpr (hSq.trans (mul_le_mul_of_nonneg_left hDen (by positivity)))
  have h := (Bdelta_sub_opt_le hδ0 (hδ1.trans (by norm_num))
    (show -1 < (s' : ℝ) by linarith only [hPos]) (hRight.trans hs1)).trans hPenalty
  rw [Bdelta_at_opt hδ0 hδ1] at h
  have hBits : (bits : ℝ) < log2 (1 / constDeltaTiltScale δ ε) + 3 := by
    have hDepth := (lowRateDimension_bounds (p := 1) (by norm_num) ha ha1).2
    change ((lowRateDimension 1 a + 1 : ℕ) : ℝ) < log2 (1 / a) + 3
    push_cast
    linarith only [hDepth]
  exact ⟨s', hSemi.trans_lt hLeft, hRight, by linarith only [h], bits, numerator,
    hNumerator, rfl, hBits⟩

/-- Every suboptimal tilt on the chosen side of the optimum has inverse
alphabet mass at most `2^(-η m)`. -/
theorem constDelta_inverseMass_le {δ r s : ℝ} {m : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hr : 0 ≤ r) (hs0 : 0 ≤ s) (hs : s ≤ 1 - 2 * δ) :
    ((2 : ℝ) ^ constDeltaDimension r m * UParam m s)⁻¹ ≤
      (2 : ℝ) ^ (-(r - rCrit δ) * (m : ℝ)) := by
  let k := constDeltaDimension r m
  let W := ((2 : ℝ) ^ k * UParam m s)⁻¹
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsPos : 0 < 1 + s := by positivity
  have hdPos : 0 < 1 - δ := by linarith only [hδ1]
  have hk := (constDeltaDimension_bounds hr m).1
  have hsLog : Real.log (1 + s) ≤ rCrit δ * Real.log 2 := by
    calc
      _ ≤ Real.log (2 * (1 - δ)) := Real.log_le_log hsPos (by linarith only [hs])
      _ = _ := by
        rw [Real.log_mul (by norm_num) hdPos.ne']
        unfold rCrit log2
        field_simp [hlog2.ne']
        <;> ring
  have hW : 0 < W := by unfold W UParam; positivity
  have hR : 0 < (2 : ℝ) ^ (-(r - rCrit δ) * (m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  change W ≤ _
  apply (Real.log_le_log_iff hW hR).mp
  dsimp only [W]
  rw [Real.log_inv, Real.log_mul (pow_ne_zero _ (by norm_num)) (by unfold UParam; positivity),
    UParam, Real.log_inv, Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num)]
  have h1 := mul_le_mul_of_nonneg_right hk hlog2.le
  have h2 := mul_le_mul_of_nonneg_left hsLog (Nat.cast_nonneg m)
  nlinarith only [h1, h2]

/-- The manuscript's logarithmic block-length threshold is sufficient for the
uniform exponential mass bound to fit the chosen fractional rate budget. -/
theorem constDelta_massBudget {η ε : ℝ} {m : ℕ}
    (hε : 0 < ε) (hm : log2 (40 / (ε * Real.log 2)) ≤ η * (m : ℝ)) :
    (2 : ℝ) ^ (-η * (m : ℝ)) ≤ ε * Real.log 2 / 40 := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRight : 0 < ε * Real.log 2 / 40 := by positivity
  have h := (div_le_iff₀ hln).mp hm
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) hRight).mp
  rw [Real.log_rpow (by norm_num), show ε * Real.log 2 / 40 = (40 / (ε * Real.log 2))⁻¹ by
    rw [inv_div], Real.log_inv]
  nlinarith only [h]

/-- The dyadic tilt requires at most a linear number of bits in the inner
length when the requested rate gap is at least exponentially small. -/
theorem constDelta_tilt_precision_length {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ C : ℝ, ∀ (m : ℕ) {ε : ℝ}, ((2 : ℝ) ^ m)⁻¹ ≤ ε →
      log2 (1 / constDeltaTiltScale δ ε) ≤ (m : ℝ) + C := by
  let s := 1 - 2 * δ
  let D := (1 - s ^ 2) * Real.log 2
  let a := min (1 / 2 : ℝ) (min (s / 2) (Real.sqrt (D / 8)))
  have hs0 : 0 < s := by dsimp only [s]; linarith only [hδ1]
  have hs1 : s < 1 := by dsimp only [s]; linarith only [hδ0]
  have hln := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hD : 0 < D := by
    have hSq : s ^ 2 < 1 := by
      simpa only [one_pow] using pow_lt_pow_left₀ hs1 hs0.le (by decide : (2 : ℕ) ≠ 0)
    exact mul_pos (sub_pos.mpr hSq) hln
  have ha : 0 < a := lt_min (by norm_num) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨log2 (1 / a), fun m ε hε => ?_⟩
  let t := ((2 : ℝ) ^ m)⁻¹
  have ht : 0 < t := by dsimp only [t]; positivity
  have hε0 : 0 < ε := ht.trans_le hε
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have htSq : t ^ 2 ≤ ε := by
    rw [pow_two]
    exact (mul_le_of_le_one_right ht.le ht1).trans hε
  have haSq : a ^ 2 ≤ D / 8 := by
    have haBound : a ≤ Real.sqrt (D / 8) := (min_le_right _ _).trans (min_le_right _ _)
    have h := pow_le_pow_left₀ ha.le haBound 2
    rwa [Real.sq_sqrt (by positivity : 0 ≤ D / 8)] at h
  have hSqrt : a * t ≤ Real.sqrt (ε / 8 * D) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow]
    exact (mul_le_mul haSq htSq (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hScale : a * t ≤ constDeltaTiltScale δ ε := by
    change a * t ≤ min (1 / 2) (min (s / 2) (Real.sqrt (ε / 8 * D)))
    exact le_min ((mul_le_of_le_one_right ha.le ht1).trans (min_le_left _ _))
      (le_min ((mul_le_of_le_one_right ha.le ht1).trans ((min_le_right _ _).trans (min_le_left _ _))) hSqrt)
  have hLog := Real.log_le_log (one_div_pos.mpr ((mul_pos ha ht).trans_le hScale))
    (one_div_le_one_div_of_le (mul_pos ha ht) hScale)
  have hEval : 1 / (a * t) = (2 : ℝ) ^ m * (1 / a) := by
    simp only [one_div, mul_inv, t, inv_inv, mul_comm]
  rw [hEval, Real.log_mul (by positivity) (one_div_pos.mpr ha).ne', Real.log_pow] at hLog
  unfold log2
  apply (div_le_iff₀ hln).mpr
  simpa only [add_mul, div_mul_cancel₀ _ hln.ne'] using hLog

/-- The same block-length condition used in the rate proof bounds the
precision of the supplied dyadic tilt by the inner length plus a constant. -/
theorem constDelta_tilt_precision_of_length {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hη : η ≤ 1) :
    ∃ C : ℝ, ∀ (m : ℕ) {ε : ℝ}, 0 < ε →
      log2 (40 / (ε * Real.log 2)) ≤ η * (m : ℝ) →
      log2 (1 / constDeltaTiltScale δ ε) ≤ (m : ℝ) + C := by
  obtain ⟨C, hC⟩ := constDelta_tilt_precision_length hδ0 hδ1
  refine ⟨C, fun m ε hε hLength => hC m ?_⟩
  have hExponent : -(m : ℝ) ≤ -η * (m : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg m)]
  have hPower := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hExponent
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast] at hPower
  have hLog : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hBudget := constDelta_massBudget hε hLength
  exact hPower.trans (hBudget.trans (by
    linarith only [mul_le_mul_of_nonneg_left hLog hε.le, hε]))

private theorem constDelta_expDecay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => (2 : ℝ) ^ (-a * (m : ℝ))) atTop (𝓝 0) := by
  have hpos : 0 ≤ (2 : ℝ) ^ (-a) := Real.rpow_nonneg (by norm_num) _
  have hlt : (2 : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ha)
  simpa only [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] using
    tendsto_pow_atTop_nhds_zero_of_lt_one hpos hlt

/-- The weight-count, normalizer, and rounded inner-rate margins hold beyond
one block-length cutoff independent of the eventual rate gap. -/
theorem constDelta_exists_uniform_inner_margins {δ r δin : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hr0 : 0 < r) (hr1 : r < 1)
    (hη : 0 < r - rCrit δ) (hκ : 0 < RGV δin - r) :
    ∃ m₁ : ℕ, ∀ {m : ℕ}, m₁ ≤ m → ∀ {s : ℝ}, (1 - 2 * δ) / 2 ≤ s → s ≤ 1 - 2 * δ →
      let k := constDeltaDimension r m
      0 < m ∧ 0 < k ∧ (k : ℝ) / (m : ℝ) < 1 ∧
      16 ≤ (2 : ℝ) ^ k * UParam m s ∧ UParam m s < 5 / 12 ∧
      2 * ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (-(m : ℝ) * RGV δin) < 1 / 2 := by
  let a := 1 + (1 - 2 * δ) / 2
  have ha : 1 < a := by dsimp only [a]; linarith only [hδ1]
  have hAInv : 0 < a⁻¹ := inv_pos.mpr (zero_lt_one.trans ha)
  have hU := (tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one hAInv.le
    (inv_lt_one_of_one_lt₀ ha))).2 (5 / 12 : ℝ) (by norm_num)
  have hUinv := (tendsto_order.1 (constDelta_expDecay hη)).2 (1 / 16 : ℝ) (by norm_num)
  have hBad := (tendsto_order.1 (constDelta_expDecay hκ)).2 (1 / 16 : ℝ) (by norm_num)
  have hCast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmLarge := hCast.eventually_gt_atTop (2 / (1 - r))
  let claim := fun m : ℕ => ∀ {s : ℝ}, (1 - 2 * δ) / 2 ≤ s → s ≤ 1 - 2 * δ →
    let k := constDeltaDimension r m
    0 < m ∧ 0 < k ∧ (k : ℝ) / (m : ℝ) < 1 ∧
    16 ≤ (2 : ℝ) ^ k * UParam m s ∧ UParam m s < 5 / 12 ∧
    2 * ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (-(m : ℝ) * RGV δin) < 1 / 2
  have hClaim : ∀ᶠ m in atTop, claim m := by
    filter_upwards [hU, hUinv, hBad, hmLarge, hCast.eventually_gt_atTop 0] with m hUm hInv hBadm hLarge hmR
    intro s hs0 hs1 k
    have hs : 0 < s := (by linarith only [hδ1] : 0 < (1 - 2 * δ) / 2).trans_le hs0
    have hm : 0 < m := by exact_mod_cast hmR
    obtain ⟨hkLo, hkHi⟩ := constDeltaDimension_bounds hr0.le m
    have hkR : (0 : ℝ) < k := (mul_pos hr0 hmR).trans_le hkLo
    have hk : 0 < k := by exact_mod_cast hkR
    have hM : 2 < (m : ℝ) * (1 - r) := (div_lt_iff₀ (sub_pos.mpr hr1)).mp hLarge
    have hR : (k : ℝ) / (m : ℝ) < 1 := by
      rw [div_lt_one hmR]
      nlinarith only [hkHi, hM]
    have hU0 : 0 < UParam m s := by unfold UParam; positivity
    have hMass : 16 ≤ (2 : ℝ) ^ k * UParam m s := by
      have hProd : 0 < (2 : ℝ) ^ k * UParam m s := mul_pos (by positivity) hU0
      have h := (constDelta_inverseMass_le hδ0 hδ1 hr0.le hs.le hs1).trans hInv.le
      have hDiv : 16 / ((2 : ℝ) ^ k * UParam m s) ≤ 1 := by
        rw [div_eq_mul_inv]
        nlinarith only [h]
      simpa only [one_mul] using (div_le_iff₀ hProd).mp hDiv
    have hNormal : UParam m s < 5 / 12 := by
      have hapow : 0 < a ^ m := pow_pos (zero_lt_one.trans ha) _
      have hPowLe : a ^ m ≤ (1 + s) ^ m := by
        apply pow_le_pow_left₀ (zero_lt_one.trans ha).le _ m
        dsimp only [a]
        linarith only [hs0]
      have hUle := inv_anti₀ hapow hPowLe
      rw [← inv_pow a] at hUle
      exact hUle.trans_lt hUm
    have hQLe : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (r * (m : ℝ) + 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hkHi.le
    have hBadFinal : 2 * ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (-(m : ℝ) * RGV δin) < 1 / 2 := by
      have hProdEq : 2 * (2 : ℝ) ^ (r * (m : ℝ) + 2) * (2 : ℝ) ^ (-(m : ℝ) * RGV δin) =
          8 * (2 : ℝ) ^ (-(RGV δin - r) * (m : ℝ)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        calc
          _ = 8 * ((2 : ℝ) ^ (r * (m : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * RGV δin)) := by ring
          _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2 <;> ring
      have hBase := sub_le_self ((2 : ℝ) ^ k) (show (0 : ℝ) ≤ 1 by norm_num)
      calc
        _ ≤ 2 * (2 : ℝ) ^ (r * (m : ℝ) + 2) * (2 : ℝ) ^ (-(m : ℝ) * RGV δin) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBase.trans hQLe) (by norm_num)) (by positivity)
        _ = _ := hProdEq
        _ < _ := by linarith only [hBadm]
    exact ⟨hm, hk, hR, hMass, hNormal, hBadFinal⟩
  obtain ⟨m₁, hAfter⟩ := eventually_atTop.1 hClaim
  refine ⟨m₁, ?_⟩
  intro m hm
  exact hAfter m hm

/-- As the rounded alphabet grows, both the genus ratio and its logarithmic
alphabet cost vanish. -/
theorem constDelta_genus_scales {r : ℝ} (hr : 0 < r) :
    let Q := fun m : ℕ => (2 : ℝ) ^ constDeltaDimension r m
    let γ := fun m => (Real.sqrt (Q m) - 1)⁻¹
    Tendsto γ atTop (𝓝 0) ∧ Tendsto (fun m => γ m * Real.log (Q m)) atTop (𝓝 0) := by
  intro Q γ
  have hCast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hKReal : Tendsto (fun m => (constDeltaDimension r m : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun m => (constDeltaDimension_bounds hr.le m).1) (hCast.const_mul_atTop hr)
  have hK := (tendsto_natCast_atTop_iff (R := ℝ)).mp hKReal
  have hQ : Tendsto Q atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hK
  have hRoot := Real.tendsto_sqrt_atTop.comp hQ
  have hInv := (tendsto_inv_atTop_zero.comp hRoot).const_mul (2 : ℝ)
  have hLog := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hRoot).const_mul (4 : ℝ)
  have hInvLimit : Tendsto (fun m => 2 / Real.sqrt (Q m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using hInv
  have hLogLimit : Tendsto (fun m => 4 * (Real.log (Real.sqrt (Q m)) / Real.sqrt (Q m))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using hLog
  have hRatio : ∀ᶠ m in atTop, 0 ≤ γ m ∧ γ m ≤ 2 / Real.sqrt (Q m) := by
    filter_upwards [hQ.eventually_ge_atTop 4] with m hm
    have hroot : 2 ≤ Real.sqrt (Q m) := by
      have h := Real.sqrt_le_sqrt hm
      simpa only [show Real.sqrt (4 : ℝ) = 2 by norm_num] using h
    have hHalf : 0 < Real.sqrt (Q m) / 2 := by linarith only [hroot]
    have hLe : Real.sqrt (Q m) / 2 ≤ Real.sqrt (Q m) - 1 := by linarith only [hroot]
    have h := inv_anti₀ hHalf hLe
    rw [inv_div] at h
    exact ⟨inv_nonneg.mpr (hHalf.le.trans hLe), h⟩
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInvLimit
      (hRatio.mono fun _ h => h.1) (hRatio.mono fun _ h => h.2)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLogLimit ?_ ?_
    · filter_upwards [hRatio, hQ.eventually_ge_atTop 1] with m hRatio hQ1
      exact mul_nonneg hRatio.1 (Real.log_nonneg hQ1)
    · filter_upwards [hRatio, hQ.eventually_ge_atTop 1] with m hRatio hQ1
      calc
        _ ≤ (2 / Real.sqrt (Q m)) * Real.log (Q m) :=
          mul_le_mul_of_nonneg_right hRatio.2 (Real.log_nonneg hQ1)
        _ = _ := by rw [Real.log_sqrt (zero_le_one.trans hQ1)]; ring

/-- A single constant-distance block-length cutoff places the outer code on
the tower and controls the genus-weighted zero-set tail for both multiplier laws. -/
theorem constDelta_exists_uniform_outer_margins {R r η : ℝ}
    (hR : 0 < R) (hr : R < r) (hr1 : r < 1) (hη : 0 < η) :
    ∃ m₁ : ℕ, ∀ {m : ℕ}, m₁ ≤ m → ∀ {ε q : ℝ}, 0 < ε → ε ≤ R / 2 →
      0 < q → q ≤ 2 * (2 : ℝ) ^ (-η * (m : ℝ)) →
      let k := constDeltaDimension r m
      let Q := (2 : ℝ) ^ k
      let γ := (Real.sqrt Q - 1)⁻¹
      let u := (R - ε) / ((k : ℝ) / (m : ℝ))
      0 < u ∧ u < 1 ∧ γ < u ∧ u + γ < 1 ∧
      Q ^ γ * (Real.exp 1 * q / (u - γ)) ^ (u - γ) < 1 := by
  let A := 3 * R / 8
  let Q := fun m : ℕ => (2 : ℝ) ^ constDeltaDimension r m
  let γ := fun m => (Real.sqrt (Q m) - 1)⁻¹
  have hA : 0 < A := by dsimp only [A]; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr0 := hR.trans hr
  obtain ⟨hγ, hγLog⟩ := constDelta_genus_scales hr0
  have hγSmall : 0 < min (R / 8) (1 - R / r) :=
    lt_min (by positivity) (sub_pos.mpr ((div_lt_one hr0).mpr hr))
  have hγEventually := (tendsto_order.1 hγ).2 _ hγSmall
  have hLogEventually := (tendsto_order.1 hγLog).2 (A * Real.log 2) (mul_pos hA hl)
  have hQEventually := (tendsto_order.1 (constDelta_expDecay hη)).2 (A / (8 * Real.exp 1)) (by positivity)
  have hCast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hMEv := hCast.eventually_gt_atTop (2 / (1 - r))
  let claim := fun m : ℕ => ∀ {ε q : ℝ}, 0 < ε → ε ≤ R / 2 →
    0 < q → q ≤ 2 * (2 : ℝ) ^ (-η * (m : ℝ)) →
    let u := (R - ε) / ((constDeltaDimension r m : ℝ) / (m : ℝ))
    0 < u ∧ u < 1 ∧ γ m < u ∧ u + γ m < 1 ∧
    Q m ^ (γ m) * (Real.exp 1 * q / (u - γ m)) ^ (u - γ m) < 1
  have hClaim : ∀ᶠ m in atTop, claim m := by
    filter_upwards [hγEventually, hLogEventually, hQEventually, hMEv, hCast.eventually_gt_atTop 0]
      with m hγm hLogm hExp hLarge hmR
    intro ε q hε hεR hq hqR u
    let k := constDeltaDimension r m
    let ρ := (k : ℝ) / (m : ℝ)
    have ⟨hkLo, hkHi⟩ := constDeltaDimension_bounds hr0.le m
    have hρLo : r ≤ ρ := (le_div_iff₀ hmR).mpr hkLo
    have hρ0 : 0 < ρ := hr0.trans_le hρLo
    have hρHi : ρ < 1 := by
      have hM : 2 < (m : ℝ) * (1 - r) := (div_lt_iff₀ (sub_pos.mpr hr1)).mp hLarge
      change (k : ℝ) / (m : ℝ) < 1
      rw [div_lt_one hmR]
      nlinarith only [hkHi, hM]
    have huLo : R / 2 ≤ u := by
      apply (le_div_iff₀ hρ0).mpr
      have h := mul_le_of_le_one_right (show 0 ≤ R / 2 by positivity) hρHi.le
      linarith only [h, hεR]
    have huHi : u ≤ R / r :=
      (div_le_div_of_nonneg_right (sub_le_self _ hε.le) hρ0.le).trans
        (div_le_div_of_nonneg_left hR.le hr0 hρLo)
    have hu0 : 0 < u := (by positivity : 0 < R / 2).trans_le huLo
    have hu1 : u < 1 := huHi.trans_lt ((div_lt_one hr0).mpr hr)
    have hGap : A ≤ u - γ m := by
      have hγR := hγm.trans_le (min_le_left _ _)
      dsimp only [A]
      linarith only [hγR, huLo]
    have hGap0 : 0 < u - γ m := hA.trans_le hGap
    have hPole : u + γ m < 1 := by
      have hγR := hγm.trans_le (min_le_right _ _)
      linarith only [hγR, huHi]
    have hBase : Real.exp 1 * q / (u - γ m) ≤ 1 / 4 := by
      apply (div_le_iff₀ hGap0).mpr
      have hLeft := mul_le_mul_of_nonneg_left hqR (Real.exp_nonneg 1)
      have hRight := (lt_div_iff₀ (show 0 < 8 * Real.exp 1 by positivity)).mp hExp
      nlinarith only [hLeft, hRight, hGap]
    have hQ0 : 0 < Q m := by unfold Q; positivity
    have hBase0 : 0 < Real.exp 1 * q / (u - γ m) := div_pos (mul_pos (Real.exp_pos _) hq) hGap0
    refine ⟨hu0, hu1, sub_pos.mp hGap0, hPole, ?_⟩
    apply (Real.log_lt_log_iff (mul_pos (Real.rpow_pos_of_pos hQ0 _) (Real.rpow_pos_of_pos hBase0 _))
      zero_lt_one).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos hQ0 _).ne' (Real.rpow_pos_of_pos hBase0 _).ne',
      Real.log_rpow hQ0, Real.log_rpow hBase0, Real.log_one]
    have hLogBase := Real.log_le_log hBase0 hBase
    rw [one_div, Real.log_inv, Real.log_four_eq] at hLogBase
    have hWeighted := mul_le_mul_of_nonneg_left hLogBase hGap0.le
    have hGapWeighted := mul_le_mul_of_nonneg_right hGap hl.le
    nlinarith only [hWeighted, hGapWeighted, hLogm, mul_pos hA hl]
  obtain ⟨m₁, hAfter⟩ := eventually_atTop.1 hClaim
  refine ⟨m₁, ?_⟩
  intro m hm
  exact hAfter m hm

/-- The least ceiling choice subject to the rate-independent block cutoff. -/
noncomputable def constDeltaLength (m₁ : ℕ) (η ε : ℝ) : ℕ :=
  max m₁ ⌈log2 (40 / (ε * Real.log 2)) / η⌉₊

/-- The ceiling choice meets both constraints and gives a polynomial alphabet
with the stated exponent `r/η`. -/
theorem constDeltaLength_and_alphabet_bounds {m₁ : ℕ} {r η ε : ℝ}
    (hr : 0 ≤ r) (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let m := constDeltaLength m₁ η ε
    let C := (m₁ : ℝ) + log2 (40 / Real.log 2) / η + 1
    m₁ ≤ m ∧ log2 (40 / (ε * Real.log 2)) ≤ η * (m : ℝ) ∧
      (m : ℝ) ≤ log2 (1 / ε) / η + C ∧
      (2 : ℝ) ^ constDeltaDimension r m ≤ (2 : ℝ) ^ (r * C + 2) * ε ^ (-(r / η)) := by
  intro m C
  let L := log2 (40 / (ε * Real.log 2)) / η
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hl1 : l ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hInv0 : 0 ≤ log2 (1 / ε) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa only [one_mul] using hε1))) hl.le
  have h40 : 0 ≤ log2 (40 / l) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hl).mpr (by linarith only [hl1]))) hl.le
  have hLog : log2 (40 / (ε * l)) = log2 (1 / ε) + log2 (40 / l) := by
    have hProd : 40 / (ε * l) = (1 / ε) * (40 / l) := by field_simp [hε.ne', hl.ne'] <;> ring
    rw [hProd]
    unfold log2
    rw [Real.log_mul (one_div_pos.mpr hε).ne' (div_pos (by norm_num) hl).ne', add_div]
  have hL : L = log2 (1 / ε) / η + log2 (40 / l) / η := by
    change log2 (40 / (ε * l)) / η = _
    rw [hLog, add_div]
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hCeilHi : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL0
  have hSize : (m : ℝ) ≤ log2 (1 / ε) / η + C := by
    have hM : (m : ℝ) = max (m₁ : ℝ) (⌈L⌉₊ : ℝ) := Nat.cast_max _ _
    rw [hM]
    apply max_le
    · have h := div_nonneg hInv0 hη.le
      have h' := div_nonneg h40 hη.le
      dsimp only [C, l] at *
      linarith only [h, h', Nat.cast_nonneg (α := ℝ) m₁]
    · dsimp only [C, l] at *
      linarith only [hCeilHi, hL, Nat.cast_nonneg (α := ℝ) m₁]
  refine ⟨le_max_left _ _, ?_, hSize, ?_⟩
  · have hCast : (⌈L⌉₊ : ℝ) ≤ m := by exact_mod_cast (le_max_right m₁ ⌈L⌉₊)
    have h := (div_le_iff₀ hη).mp ((Nat.le_ceil L).trans hCast)
    simpa only [mul_comm η] using h
  · have hExp : (constDeltaDimension r m : ℝ) ≤ r * C + 2 + (r / η) * log2 (1 / ε) := by
      have h := mul_le_mul_of_nonneg_left hSize hr
      have h2 := (constDeltaDimension_bounds hr m).2
      have hEq : r * (log2 (1 / ε) / η + C) = r * C + (r / η) * log2 (1 / ε) := by ring
      linarith only [h, h2, hEq]
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp).trans_eq ?_
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hε]
    congr 1
    unfold log2
    rw [one_div, Real.log_inv]
    field_simp [hl.ne', hη.ne']
    <;> ring

/-- Select one rational tilt and one binary inner map for each allowed
constant-distance block length, with a rate-independent cutoff. -/
theorem constDelta_select_inner {δ r δin : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hr0 : 0 < r) (hr1 : r < 1)
    (hη : 0 < r - rCrit δ) (hκ : 0 < RGV δin - r)
    (hd0 : 0 < δin) (hd1 : δin < 1 / 2) :
    ∃ m₁ : ℕ, ∀ {m : ℕ}, m₁ ≤ m → ∀ {ε : ℝ}, 0 < ε →
      log2 (40 / (ε * Real.log 2)) ≤ (r - rCrit δ) * (m : ℝ) →
      let k := constDeltaDimension r m
      let Q := (2 : ℝ) ^ k
      ∃ (s : ℚ) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
        G = constDeltaGreedyMatrix k m s ⌈δin * (m : ℝ)⌉₊ ∧
        0 < m ∧ 0 < k ∧ 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ (s : ℝ) ≤ 1 - 2 * δ ∧
        Bdelta δ (s : ℝ) ≤ -RGV δ + ε / 8 ∧
        (∃ bits numerator : ℕ, numerator < 2 ^ bits ∧ s = (numerator : ℚ) / (2 : ℚ) ^ bits ∧
          (bits : ℝ) < log2 (1 / constDeltaTiltScale δ ε) + 3) ∧
        let U := UParam m (s : ℝ)
        let W := (Q * U)⁻¹
        16 ≤ Q * U ∧ U < 5 / 12 ∧ W ≤ (2 : ℝ) ^ (-(r - rCrit δ) * (m : ℝ)) ∧
        W ≤ ε * Real.log 2 / 40 ∧ EsVal G (s : ℝ) < 2 * W ∧
        ∀ a : Fin k → ZMod 2, a ≠ 0 →
          δin * (m : ℝ) ≤ (hammingWt (innerEncode G a) : ℝ) ∧
          (hammingWt (innerEncode G a) : ℝ) ≤ (1 - δin) * (m : ℝ) := by
  obtain ⟨m₁, hUniform⟩ := constDelta_exists_uniform_inner_margins hδ0 hδ1 hr0 hr1 hη hκ
  refine ⟨m₁, ?_⟩
  intro m hm₁ ε hε hLen k Q
  obtain ⟨s, hsL, hsU, hTilt, hPrecision⟩ := constDelta_exists_rational_tilt hδ0 hδ1 hε
  obtain ⟨hm, hk, _, hQU, hU, hBad⟩ := hUniform hm₁ hsL.le hsU.le
  have hs0 : 0 < (s : ℝ) := by linarith only [hsL, hδ1]
  have hs1 : (s : ℝ) < 1 := by linarith only [hsU, hδ0]
  let G := constDeltaGreedyMatrix k m s ⌈δin * (m : ℝ)⌉₊
  obtain ⟨hEs, hWeight⟩ := constDeltaGreedyMatrix_spec hs0 hd0 hd1 hBad
  have hMass := constDelta_inverseMass_le (m := m) hδ0 hδ1 hr0.le hs0.le hsU.le
  exact ⟨s, G, rfl, hm, hk, hs0, hs1, hsU.le, hTilt, hPrecision, hQU, hU, hMass,
    hMass.trans (constDelta_massBudget hε hLen), hEs, hWeight⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``constDeltaDimension, ``constDeltaDimension_bounds, ``constDeltaDimension_eventually_le_length,
      ``constDelta_exists_rational_tilt,
      ``constDelta_inverseMass_le, ``constDelta_massBudget, ``constDelta_tilt_precision_length,
      ``constDelta_tilt_precision_of_length,
      ``constDelta_exists_uniform_inner_margins,
      ``constDelta_genus_scales, ``constDelta_exists_uniform_outer_margins,
      ``constDeltaLength, ``constDeltaLength_and_alphabet_bounds, ``constDelta_select_inner] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
