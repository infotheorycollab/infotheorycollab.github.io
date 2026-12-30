import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.KrawBand
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.Binom

/-!
# Lemma 3 (truncated Krawtchouk short-pair estimate): asymptotics

From the finite inequality `kraw_finite` we derive, for `q = z/(1+z) < w < 1/2` and
`h(τ(w)) < R` (`τ(w) = 1/2 - √(w(1-w))`): for every `ε > 0` and all large `n`, every list of
`M ≥ e^{nR}` binary words of length `n` satisfies
`∑_{a ≠ b, d_H ≤ n w} z^{d_H} ≥ M e^{n (R - d₀ w - ln 2 + h(w) - ε)}`, `d₀ = -ln z`.
-/

open scoped BigOperators
open Filter Topology

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-- `τ(w) = 1/2 - √(w(1-w))`. -/
noncomputable def tauB (w : ℝ) : ℝ := 1 / 2 - √(w * (1 - w))

/-- The exponent `Ψ(s)` of the Cauchy estimate. -/
noncomputable def PsiK (r w z s : ℝ) : ℝ :=
  2 * Real.log (1 + r) + w * Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z)) - Real.binEntropy s -
    2 * s * Real.log r

lemma PsiK_continuous (r w z : ℝ) : Continuous (fun s => PsiK r w z s) := by
  unfold PsiK; fun_prop

/-- Eventually `a ln(n+1) + b ≤ c n` for `c > 0`. -/
lemma eventually_log_le (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, a * Real.log ((n : ℝ) + 1) + b ≤ c * n := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hx
  have h3 := (h2.const_mul a).add (tendsto_const_div_atTop_nhds_zero_nat b)
  rw [mul_zero, zero_add] at h3
  have h4 : Tendsto (fun n : ℕ => (a * Real.log ((n : ℝ) + 1) + b) / n) atTop (𝓝 0) := by
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, pow_one, one_mul]
    rw [show (n : ℝ) + 1 + -1 = n by ring, add_div, mul_div_assoc]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h4.eventually (gt_mem_nhds hc))
  refine ⟨max N 1, fun n hn => ?_⟩
  have h := hN n (le_trans (le_max_left _ _) hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [div_lt_iff₀ hn0] at h
  linarith

lemma two_mul_exp_le {X Y : ℝ} (h : Real.log 2 + X ≤ Y) : 2 * Real.exp X ≤ Real.exp Y := by
  calc 2 * Real.exp X = Real.exp (Real.log 2 + X) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := Real.exp_le_exp.mpr h

lemma lin_shift {j m L x : ℝ} (h0 : 0 ≤ j - m) (h1 : j - m ≤ L) : j * x ≤ m * x + L * |x| := by
  have : (j - m) * x ≤ (j - m) * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) h0
  have : (j - m) * |x| ≤ L * |x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg x)
  nlinarith

lemma band_real {n L J j : ℕ} {s : ℝ} (hJ1 : (n : ℝ) * s < J + 1) (hJ2 : (J : ℝ) ≤ n * s)
    (h : 0 < cR L ((j : ℝ) - J)) : 0 ≤ (j : ℝ) - n * s ∧ (j : ℝ) - n * s ≤ L := by
  obtain ⟨hb1, hb2⟩ := band_of_pos h
  have h1 : ((J + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hb1
  have h2 : (j : ℝ) ≤ ((J + L : ℕ) : ℝ) := by exact_mod_cast hb2
  push_cast at h1 h2
  constructor <;> linarith

lemma gam_eq_zero {L J : ℕ} {lb : ℝ} {j : ℕ} (h : ¬ 0 < cR L ((j : ℝ) - J)) :
    gam L J lb j = 0 := by
  unfold gam; rw [max_eq_right (not_lt.mp h), zero_mul]

lemma G0_le {n L J : ℕ} {s lb : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlb : 2 * lb = Real.log s - Real.log (1 - s))
    (hJ1 : (n : ℝ) * s < J + 1) (hJ2 : (J : ℝ) ≤ n * s) :
    ∑ j ∈ Finset.range (n + 1), gam L J lb j * n.choose j ≤
      ((n : ℝ) + 1) * (((L : ℝ) + 1) ^ 2 *
        Real.exp (-(n * s * lb) + L * |lb| - n * Real.log (1 - s))) := by
  have hb : ∀ j ∈ Finset.range (n + 1), gam L J lb j * n.choose j ≤
      ((L : ℝ) + 1) ^ 2 * Real.exp (-(n * s * lb) + L * |lb| - n * Real.log (1 - s)) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hpos : 0 < cR L ((j : ℝ) - J)
    · obtain ⟨h0, h1⟩ := band_real hJ1 hJ2 hpos
      have hc := log_choose_le hjn hs0 hs1
      have hcpos : (0 : ℝ) < n.choose j := Nat.cast_pos.mpr (Nat.choose_pos hjn)
      have hC : (n.choose j : ℝ) ≤ Real.exp (-((j : ℝ) * Real.log s) - ((n : ℝ) - j) *
          Real.log (1 - s)) := by
        rw [← Real.exp_log hcpos]; exact Real.exp_le_exp.mpr hc
      have hsh := lin_shift (x := -lb) h0 h1
      rw [abs_neg] at hsh
      calc gam L J lb j * n.choose j
          ≤ (((L : ℝ) + 1) ^ 2 * Real.exp (j * lb)) * Real.exp (-((j : ℝ) * Real.log s) -
              ((n : ℝ) - j) * Real.log (1 - s)) :=
            mul_le_mul (gam_le L J lb j) hC (Nat.cast_nonneg _) (by positivity)
        _ = ((L : ℝ) + 1) ^ 2 * Real.exp (j * (-lb) - n * Real.log (1 - s)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            linear_combination (j : ℝ) * hlb
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    · rw [gam_eq_zero hpos, zero_mul]; positivity
  calc ∑ j ∈ Finset.range (n + 1), gam L J lb j * n.choose j
      ≤ ∑ _j ∈ Finset.range (n + 1),
          ((L : ℝ) + 1) ^ 2 * Real.exp (-(n * s * lb) + L * |lb| - n * Real.log (1 - s)) :=
        Finset.sum_le_sum hb
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

lemma Gam_le {n L J : ℕ} {s lb r : ℝ} (hr0 : 0 < r)
    (hJ1 : (n : ℝ) * s < J + 1) (hJ2 : (J : ℝ) ≤ n * s) :
    ∑ j ∈ Finset.range (n + 1), gam L J lb j * r⁻¹ ^ j ≤
      ((n : ℝ) + 1) * (((L : ℝ) + 1) ^ 2 *
        Real.exp (n * s * (lb - Real.log r) + L * |lb - Real.log r|)) := by
  have hb : ∀ j ∈ Finset.range (n + 1), gam L J lb j * r⁻¹ ^ j ≤
      ((L : ℝ) + 1) ^ 2 * Real.exp (n * s * (lb - Real.log r) + L * |lb - Real.log r|) := by
    intro j _
    by_cases hpos : 0 < cR L ((j : ℝ) - J)
    · obtain ⟨h0, h1⟩ := band_real hJ1 hJ2 hpos
      have hri : r⁻¹ ^ j = Real.exp (j * -Real.log r) := by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hr0]
      have hsh := lin_shift (x := lb - Real.log r) h0 h1
      calc gam L J lb j * r⁻¹ ^ j
          ≤ (((L : ℝ) + 1) ^ 2 * Real.exp (j * lb)) * r⁻¹ ^ j :=
            mul_le_mul_of_nonneg_right (gam_le L J lb j) (pow_nonneg (inv_nonneg.mpr hr0.le) _)
        _ = ((L : ℝ) + 1) ^ 2 * Real.exp (j * (lb - Real.log r)) := by
            rw [hri, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsh) (by positivity)
    · rw [gam_eq_zero hpos, zero_mul]; positivity
  calc ∑ j ∈ Finset.range (n + 1), gam L J lb j * r⁻¹ ^ j
      ≤ ∑ _j ∈ Finset.range (n + 1), ((L : ℝ) + 1) ^ 2 *
          Real.exp (n * s * (lb - Real.log r) + L * |lb - Real.log r|) := Finset.sum_le_sum hb
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

lemma gam_J1 (L J : ℕ) (lb : ℝ) :
    gam L J lb (J + 1) = L * Real.exp (((J + 1 : ℕ) : ℝ) * lb) := by
  unfold gam cR
  rw [show (((J + 1 : ℕ) : ℝ) - J) = 1 by push_cast; ring]
  rw [max_eq_left (by have := (Nat.cast_nonneg (α := ℝ) L); nlinarith)]
  ring

lemma P_ge {n L J : ℕ} {s lb : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlb : 2 * lb = Real.log s - Real.log (1 - s)) (hn : 1 ≤ n) (hJn : J + 1 ≤ n)
    (hJ1 : (n : ℝ) * s < J + 1) (hJ2 : (J : ℝ) ≤ n * s) :
    Real.exp (-(n * Real.log (1 - s)) - 1 / (s * (1 - s)) - Real.log ((n : ℝ) + 1)) * (L : ℝ) ^ 2
      ≤ (n.choose (J + 1) : ℝ) * gam L J lb (J + 1) ^ 2 := by
  have h := log_choose_ge (by omega : 0 < n) hJn hs0 hs1
  have hcpos : (0 : ℝ) < n.choose (J + 1) := Nat.cast_pos.mpr (Nat.choose_pos hJn)
  have hC := (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hcpos)
  have ha : 0 < s * (1 - s) := mul_pos hs0 (by linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hj : ((J + 1 : ℕ) : ℝ) = J + 1 := by push_cast; ring
  have hsq : ((((J + 1 : ℕ) : ℝ)) - n * s) ^ 2 / (n * (s * (1 - s))) ≤ 1 / (s * (1 - s)) := by
    rw [div_le_div_iff₀ (mul_pos (by linarith) ha) ha]
    have h1 : ((((J + 1 : ℕ) : ℝ)) - n * s) ^ 2 ≤ 1 := by rw [hj]; nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 ha.le
    have h3 := mul_le_mul_of_nonneg_right hn' ha.le
    nlinarith
  have hexp : gam L J lb (J + 1) ^ 2 = (L : ℝ) ^ 2 * Real.exp (((J + 1 : ℕ) : ℝ) * (2 * lb)) := by
    rw [gam_J1, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [hexp]
  calc Real.exp (-(n * Real.log (1 - s)) - 1 / (s * (1 - s)) - Real.log ((n : ℝ) + 1)) *
        (L : ℝ) ^ 2
      ≤ Real.exp (-((((J + 1 : ℕ) : ℝ)) * Real.log s) - ((n : ℝ) - ((J + 1 : ℕ) : ℝ)) *
          Real.log (1 - s) - ((((J + 1 : ℕ) : ℝ)) - n * s) ^ 2 / (n * (s * (1 - s))) -
          Real.log ((n : ℝ) + 1)) * Real.exp (((J + 1 : ℕ) : ℝ) * (2 * lb)) * (L : ℝ) ^ 2 := by
        rw [← Real.exp_add]
        gcongr
        rw [hlb]
        linarith
    _ ≤ (n.choose (J + 1) : ℝ) * Real.exp (((J + 1 : ℕ) : ℝ) * (2 * lb)) * (L : ℝ) ^ 2 := by
        gcongr
    _ = (n.choose (J + 1) : ℝ) * ((L : ℝ) ^ 2 * Real.exp (((J + 1 : ℕ) : ℝ) * (2 * lb))) := by
        ring

/-! ## Parameters of the Cauchy circle -/

lemma circle_facts {w t r : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) (ht : t = √(w * (1 - w)))
    (hr : r = (1 - 2 * w) / (1 + 2 * t)) :
    0 < t ∧ t < 1 / 2 ∧ t ^ 2 = w * (1 - w) ∧ 0 < r ∧ r < 1 ∧
      (1 + r) ^ 2 * (1 + 2 * t) = 4 * (1 - w) ∧ (1 - r) ^ 2 * (1 + 2 * t) = 4 * w ∧
      r ^ 2 * (1 + 2 * t) = 1 - 2 * t := by
  have hw1 : 0 < w * (1 - w) := by nlinarith
  have ht2 : t ^ 2 = w * (1 - w) := by rw [ht]; exact Real.sq_sqrt hw1.le
  have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr hw1
  have ht1 : t < 1 / 2 := by nlinarith
  have hd : 0 < 1 + 2 * t := by linarith
  have hr' : r * (1 + 2 * t) = 1 - 2 * w := by rw [hr]; exact div_mul_cancel₀ _ hd.ne'
  have hp : (1 + r) * (1 + 2 * t) = 2 + 2 * t - 2 * w := by linear_combination hr'
  have hm : (1 - r) * (1 + 2 * t) = 2 * t + 2 * w := by linear_combination -hr'
  have cancel : ∀ a b : ℝ, (a - b) * (1 + 2 * t) = 0 → a = b := fun a b h => by
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by linarith) hd
  have hr1 : r < 1 := by rw [hr]; exact (div_lt_one hd).mpr (by linarith)
  refine ⟨ht0, ht1, ht2, hr0, hr1, ?_, ?_, ?_⟩
  · exact cancel _ _ (by linear_combination ((1 + r) * (1 + 2 * t) + (2 + 2 * t - 2 * w)) * hp +
      4 * ht2)
  · exact cancel _ _ (by linear_combination ((1 - r) * (1 + 2 * t) + (2 * t + 2 * w)) * hm +
      4 * ht2)
  · exact cancel _ _ (by linear_combination (r * (1 + 2 * t) + (1 - 2 * w)) * hr' + 4 * ht2)

/-- `Ψ(τ(w)) = d₀ w + ln 2 - h(w)` at the Cauchy radius `r = (1 - 2w)/(1 + 2√(w(1-w)))`. -/
lemma PsiK_tau {z w : ℝ} (hz0 : 0 < z) (hw0 : 0 < w) (hw : w < 1 / 2) :
    PsiK ((1 - 2 * w) / (1 + 2 * √(w * (1 - w)))) w z (tauB w) =
      -Real.log z * w + Real.log 2 - Real.binEntropy w := by
  obtain ⟨ht0, ht1, _, hr0, hr1, e1, e2, e3⟩ := circle_facts hw0 hw rfl rfl
  set t := √(w * (1 - w))
  set r := (1 - 2 * w) / (1 + 2 * t)
  have hd : 0 < 1 + 2 * t := by linarith
  have h1w : 0 < 1 - w := by linarith
  have hlog := fun (a b : ℝ) (ha : 0 < a) (hb : 0 < b) => Real.log_mul ha.ne' hb.ne'
  have h1r : 0 < (1 + r) ^ 2 := pow_pos (by linarith) 2
  have h1r' : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
  have L1 : Real.log ((1 + r) ^ 2) = Real.log 4 + Real.log (1 - w) - Real.log (1 + 2 * t) := by
    have := congrArg Real.log e1
    rw [hlog _ _ h1r hd, hlog _ _ (by norm_num) h1w] at this; linarith
  have L2 : Real.log ((1 - r) ^ 2) = Real.log 4 + Real.log w - Real.log (1 + 2 * t) := by
    have := congrArg Real.log e2
    rw [hlog _ _ h1r' hd, hlog _ _ (by norm_num) hw0] at this; linarith
  have L3 : Real.log (r ^ 2) = Real.log (1 - 2 * t) - Real.log (1 + 2 * t) := by
    have := congrArg Real.log e3
    rw [hlog _ _ (pow_pos hr0 2) hd] at this; linarith
  have hτ : tauB w = 1 / 2 - t := rfl
  have Lτ : Real.log (1 / 2 - t) = Real.log (1 - 2 * t) - Real.log 2 := by
    rw [show 1 / 2 - t = (1 - 2 * t) / 2 by ring, Real.log_div (by linarith) (by norm_num)]
  have L1τ : Real.log (1 - (1 / 2 - t)) = Real.log (1 + 2 * t) - Real.log 2 := by
    rw [show 1 - (1 / 2 - t) = (1 + 2 * t) / 2 by ring, Real.log_div (by linarith) (by norm_num)]
  have L4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have Lr2 : 2 * Real.log (1 + r) = Real.log ((1 + r) ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  have Lr : 2 * Real.log r = Real.log (r ^ 2) := by rw [Real.log_pow]; push_cast; ring
  have Lρ : Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z)) =
      Real.log ((1 - r) ^ 2) - Real.log ((1 + r) ^ 2) - Real.log z := by
    rw [Real.log_div h1r'.ne' (mul_pos h1r hz0).ne', Real.log_mul h1r.ne' hz0.ne']; ring
  unfold PsiK
  rw [hτ, Lr2, Lρ, L1, L2]
  have : 2 * (1 / 2 - t) * Real.log r = (1 / 2 - t) * (2 * Real.log r) := by ring
  rw [this, Lr, L3, binEntropy_eq', binEntropy_eq', Lτ, L1τ, L4]
  ring

/-! ## Lemma 3 -/

set_option maxHeartbeats 1600000 in
/-- **Lemma 3** (truncated Krawtchouk short-pair estimate), Lean form: for
`z/(1+z) < w < 1/2` and `h(τ(w)) < R`, for every `ε > 0` and all large `n`, every list of
`M ≥ e^{nR}` words satisfies `∑_{a ≠ b, d_H ≤ n w} z^{d_H} ≥ M e^{n(R - d₀ w - ln 2 + h(w) - ε)}`. -/
theorem kraw_lemma {z w R ε : ℝ} (hz0 : 0 < z) (hqw : z / (1 + z) < w) (hw : w < 1 / 2)
    (hR : Real.binEntropy (tauB w) < R) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (M : ℕ) (C : Fin M → Fin n → Bool), Real.exp (n * R) ≤ M →
      M * Real.exp (n * (R - (-Real.log z) * w - Real.log 2 + Real.binEntropy w - ε)) ≤
        ∑ a, ∑ b ∈ Finset.univ.erase a,
          (if (hamD (C a) (C b) : ℝ) ≤ n * w then z ^ hamD (C a) (C b) else 0) := by
  have hq0 : 0 < z / (1 + z) := by positivity
  have hw0 : 0 < w := lt_trans hq0 hqw
  obtain ⟨ht0, ht1, ht2, hr0, hr1, e1, e2, _⟩ := circle_facts hw0 hw rfl rfl
  set t := √(w * (1 - w)) with htdef
  set r := (1 - 2 * w) / (1 + 2 * t) with hrdef
  have hd : 0 < 1 + 2 * t := by linarith
  have hcw : w * (1 + r) ^ 2 ≤ (1 - w) * (1 - r) ^ 2 := by
    refine le_of_eq ?_
    have h : (w * (1 + r) ^ 2 - (1 - w) * (1 - r) ^ 2) * (1 + 2 * t) = 0 := by
      linear_combination w * e1 - (1 - w) * e2
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  have hzw : z * (1 - w) ≤ w := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + z)] at hqw; linarith
  have hρ : z * (1 + r) ^ 2 ≤ (1 - r) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hd
    calc z * (1 + r) ^ 2 * (1 + 2 * t) = 4 * (z * (1 - w)) := by rw [mul_assoc, e1]; ring
      _ ≤ 4 * w := by linarith
      _ = (1 - r) ^ 2 * (1 + 2 * t) := e2.symm
  set Ψs := PsiK r w z
  have hΨτ : Ψs (tauB w) = -Real.log z * w + Real.log 2 - Real.binEntropy w :=
    PsiK_tau hz0 hw0 hw
  -- choice of `s`
  have hτdef : tauB w = 1 / 2 - t := rfl
  have hτ0 : 0 < tauB w := by rw [hτdef]; linarith
  have hτ1 : tauB w < 1 / 2 := by rw [hτdef]; linarith
  have hev : ∀ᶠ s in 𝓝[>] (tauB w), Real.binEntropy s < R ∧ Ψs s < Ψs (tauB w) + ε / 2 ∧
      s < 1 / 2 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h1 := (Real.binEntropy_continuous.continuousAt (x := tauB w)).eventually (gt_mem_nhds hR)
    have h2 := ((PsiK_continuous r w z).continuousAt (x := tauB w)).eventually
      (gt_mem_nhds (show Ψs (tauB w) < Ψs (tauB w) + ε / 2 by linarith))
    have h3 := gt_mem_nhds hτ1
    filter_upwards [h1, h2, h3] with s a b c using ⟨a, b, c⟩
  obtain ⟨s, ⟨hsR, hsΨ, hs12⟩, hsτ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hsτ' : tauB w < s := hsτ
  have hs0 : 0 < s := lt_trans hτ0 hsτ'
  have hs1 : s < 1 := by linarith
  have h1s : 0 < 1 - s := by linarith
  set lb := (Real.log s - Real.log (1 - s)) / 2 with hlbdef
  have hlb : 2 * lb = Real.log s - Real.log (1 - s) := by rw [hlbdef]; ring
  have hee : Real.exp lb * Real.exp lb = s / (1 - s) := by
    rw [← Real.exp_add, show lb + lb = Real.log s - Real.log (1 - s) by rw [hlbdef]; ring,
      Real.exp_sub, Real.exp_log hs0, Real.exp_log h1s]
  have hbal : (1 - s) * Real.exp lb = s * Real.exp (-lb) := by
    rw [Real.exp_neg, eq_comm, ← div_eq_mul_inv, div_eq_iff (Real.exp_pos lb).ne', mul_assoc,
      hee, mul_comm]
    exact (div_mul_cancel₀ s h1s.ne').symm
  have hem : Real.exp (-lb) ^ 2 = (1 - s) / s := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * -lb = Real.log (1 - s) - Real.log s by rw [hlbdef]; ring, Real.exp_sub,
      Real.exp_log h1s, Real.exp_log hs0]
  set σ := s * Real.exp (-lb) with hσdef
  have hσ0 : 0 < σ := mul_pos hs0 (Real.exp_pos _)
  have hσ2 : σ ^ 2 = s * (1 - s) := by
    rw [hσdef, mul_pow, hem]
    calc s ^ 2 * ((1 - s) / s) = s * (1 - s) * (s / s) := by ring
      _ = s * (1 - s) := by rw [div_self hs0.ne', mul_one]
  have hσw : 1 / 2 - w < σ := by
    have hlt : (1 / 2 - w) ^ 2 < σ ^ 2 := by
      rw [hσ2]
      have : (1 / 2 - w) ^ 2 = 1 / 4 - t ^ 2 := by rw [ht2]; ring
      rw [this]
      have hst : 1 / 2 - s < t := by rw [hτdef] at hsτ'; linarith
      have h0s : 0 ≤ 1 / 2 - s := by linarith
      have hsq : (1 / 2 - s) ^ 2 < t ^ 2 := pow_lt_pow_left₀ hst h0s (by norm_num)
      have hss : s * (1 - s) = 1 / 4 - (1 / 2 - s) ^ 2 := by ring
      rw [hss]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hσ0.le hlt
  set δ := (σ - (1 / 2 - w)) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set L : ℕ := ⌈(σ + 1) / δ⌉₊ with hLdef
  have hLδ : σ + 1 ≤ L * δ := by
    have := Nat.le_ceil ((σ + 1) / δ)
    rwa [div_le_iff₀ hδ] at this
  have hL1 : (1 : ℝ) ≤ L := by
    have h0 : (0 : ℝ) < L := lt_of_lt_of_le (div_pos (by linarith) hδ) (Nat.le_ceil _)
    have hLpos : 0 < L := by exact_mod_cast h0
    exact Nat.one_le_cast.mpr hLpos
  have hg : s * Real.exp (-lb) + 1 ≤ L * (s * Real.exp (-lb) - (1 / 2 - w) - δ) := by
    have : s * Real.exp (-lb) - (1 / 2 - w) - δ = δ := by rw [← hσdef, hδdef]; ring
    rw [this, ← hσdef]; exact hLδ
  -- constants
  have hh : Real.binEntropy s = -(s * Real.log s) - (1 - s) * Real.log (1 - s) := binEntropy_eq' s
  have hRs : 0 < R - Real.binEntropy s := by linarith
  have hgap : 0 < Ψs (tauB w) + ε - Ψs s := by linarith
  obtain ⟨N3, hN3⟩ := eventually_log_le 4 (Real.log 2 + 4 * Real.log ((L : ℝ) + 1) +
    2 * L * |lb| - Real.log δ - 2 * Real.log L + 1 / (s * (1 - s))) hRs
  obtain ⟨N4, hN4⟩ := eventually_log_le 4 (Real.log 2 + 4 * Real.log ((L : ℝ) + 1) +
    2 * L * |lb - Real.log r| - Real.log δ - 2 * Real.log L + 1 / (s * (1 - s))) hgap
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, (L : ℝ) * Real.exp lb * ((L : ℝ) + 1) ^ 2 / 2 ≤ N1 :=
    ⟨_, Nat.le_ceil _⟩
  refine ⟨max (max N1 2) (max N3 N4), fun n hn M C hM => ?_⟩
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN4 : N4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hnn : (L : ℝ) * Real.exp lb * ((L : ℝ) + 1) ^ 2 / 2 ≤ n :=
    hN1.trans (by exact_mod_cast hnN1)
  set J : ℕ := ⌊(n : ℝ) * s⌋₊ with hJdef
  have hJ1 : (n : ℝ) * s < J + 1 := Nat.lt_floor_add_one _
  have hJ2 : (J : ℝ) ≤ n * s := Nat.floor_le (mul_nonneg hn0.le hs0.le)
  have hJn : J + 1 ≤ n := by
    have hns : (n : ℝ) * s ≤ n * (1 / 2) := mul_le_mul_of_nonneg_left hs12.le hn0.le
    have : (J : ℝ) + 1 ≤ n := by linarith
    exact_mod_cast this
  have fin := kraw_finite (L := L) (J := J) hs0 hbal hJ1 hJ2 hg hnn hδ.le hw0.le hr0 hr1 hz0
    hcw hρ hJn C
  have hG0 := G0_le (L := L) hs0 hs1 hlb hJ1 hJ2
  have hΓ := Gam_le (L := L) (lb := lb) hr0 hJ1 hJ2
  have hPc := P_ge (L := L) hs0 hs1 hlb hn1 hJn hJ1 hJ2
  set A := ∑ a, ∑ b ∈ Finset.univ.erase a,
    (if (hamD (C a) (C b) : ℝ) ≤ n * w then z ^ hamD (C a) (C b) else 0)
  set G0 := ∑ j ∈ Finset.range (n + 1), gam L J lb j * n.choose j
  set Γ := ∑ j ∈ Finset.range (n + 1), gam L J lb j * r⁻¹ ^ j
  set Pc := (n.choose (J + 1) : ℝ) * gam L J lb (J + 1) ^ 2 with hPcdef
  set D := n * w * Γ ^ 2 * (1 + r) ^ (2 * n) *
    Real.exp (n * w * Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z))) with hDdef
  have hG00 : 0 ≤ G0 := Finset.sum_nonneg fun j _ => mul_nonneg (gam_nonneg _ _ _ _)
    (Nat.cast_nonneg _)
  have hγ1 : 0 < gam L J lb (J + 1) := by
    rw [gam_J1]; exact mul_pos (by linarith) (Real.exp_pos _)
  have hΓ0 : 0 < Γ := by
    have hmem : J + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun j => gam L J lb j * r⁻¹ ^ j)
      (fun j _ => mul_nonneg (gam_nonneg _ _ _ _) (pow_nonneg (inv_nonneg.mpr hr0.le) _)) hmem
    exact lt_of_lt_of_le (mul_pos hγ1 (pow_pos (inv_pos.mpr hr0) _)) this
  have hD0 : 0 < D := by
    rw [hDdef]
    exact mul_pos (mul_pos (mul_pos (mul_pos hn0 hw0) (pow_pos hΓ0 2)) (pow_pos (by linarith) _))
      (Real.exp_pos _)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hPc0 : 0 ≤ Pc := le_trans (by positivity) hPc
  have hlogn : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hn0 (by linarith)
  -- lower bound on `P = δ n Pc`
  have hPlow : Real.exp (Real.log δ + 2 * Real.log L - n * Real.log (1 - s) - 1 / (s * (1 - s)) -
      Real.log ((n : ℝ) + 1)) ≤ δ * n * Pc := by
    have e : Real.exp (Real.log δ + 2 * Real.log L - n * Real.log (1 - s) - 1 / (s * (1 - s)) -
        Real.log ((n : ℝ) + 1)) = δ * (Real.exp (-(n * Real.log (1 - s)) - 1 / (s * (1 - s)) -
        Real.log ((n : ℝ) + 1)) * (L : ℝ) ^ 2) := by
      rw [show Real.log δ + 2 * Real.log L - n * Real.log (1 - s) - 1 / (s * (1 - s)) -
        Real.log ((n : ℝ) + 1) = Real.log δ + (-(n * Real.log (1 - s)) - 1 / (s * (1 - s)) -
        Real.log ((n : ℝ) + 1)) + (2 : ℕ) * Real.log L by push_cast; ring,
        Real.exp_add, Real.exp_add, Real.exp_log hδ, Real.exp_nat_mul,
        Real.exp_log (by linarith : (0 : ℝ) < L)]
      ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hPc hδ.le
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ n by linarith) (mul_nonneg hδ.le hPc0)
    linarith
  have hP0 : 0 ≤ δ * n * Pc := le_trans (Real.exp_pos _).le hPlow
  have hexpG : ∀ (X : ℝ), (((n : ℝ) + 1) * (((L : ℝ) + 1) ^ 2 * Real.exp X)) ^ 2 * n =
      Real.exp (Real.log n + 2 * Real.log ((n : ℝ) + 1) + 4 * Real.log ((L : ℝ) + 1) +
        2 * X) := by
    intro X
    rw [show Real.log n + 2 * Real.log ((n : ℝ) + 1) + 4 * Real.log ((L : ℝ) + 1) + 2 * X =
      Real.log n + (2 : ℕ) * Real.log ((n : ℝ) + 1) + (4 : ℕ) * Real.log ((L : ℝ) + 1) +
        (2 : ℕ) * X by norm_num,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hn0, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      Real.exp_log (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
    ring
  have hQ : n * w * G0 ^ 2 ≤ Real.exp (Real.log n + 2 * Real.log ((n : ℝ) + 1) +
      4 * Real.log ((L : ℝ) + 1) +
      2 * (-(n * s * lb) + L * |lb| - n * Real.log (1 - s))) := by
    rw [← hexpG]
    have h1 : G0 ^ 2 ≤ (((n : ℝ) + 1) * (((L : ℝ) + 1) ^ 2 *
        Real.exp (-(n * s * lb) + L * |lb| - n * Real.log (1 - s)))) ^ 2 :=
      pow_le_pow_left₀ hG00 hG0 2
    have hw1 : w ≤ 1 := by linarith
    calc (n : ℝ) * w * G0 ^ 2 ≤ n * G0 ^ 2 := by
          have := mul_le_mul_of_nonneg_left hw1 (mul_nonneg hn0.le (sq_nonneg G0))
          linarith
      _ ≤ n * (((n : ℝ) + 1) * (((L : ℝ) + 1) ^ 2 *
          Real.exp (-(n * s * lb) + L * |lb| - n * Real.log (1 - s)))) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hn0.le
      _ = _ := by ring
  have hDup : D ≤ Real.exp (Real.log n + 2 * Real.log ((n : ℝ) + 1) +
      4 * Real.log ((L : ℝ) + 1) + 2 * (n * s * (lb - Real.log r) + L * |lb - Real.log r|)) *
      Real.exp (2 * n * Real.log (1 + r)) *
      Real.exp (n * w * Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z))) := by
    have hΓ2 : Γ ^ 2 ≤ (((n : ℝ) + 1) * (((L : ℝ) + 1) ^ 2 *
        Real.exp (n * s * (lb - Real.log r) + L * |lb - Real.log r|))) ^ 2 :=
      pow_le_pow_left₀ hΓ0.le hΓ 2
    have hpw : (1 + r) ^ (2 * n) = Real.exp (2 * n * Real.log (1 + r)) := by
      rw [show 2 * (n : ℝ) * Real.log (1 + r) = ((2 * n : ℕ) : ℝ) * Real.log (1 + r) by
        norm_num, Real.exp_nat_mul, Real.exp_log (by linarith : (0 : ℝ) < 1 + r)]
    rw [← hexpG, ← hpw, hDdef]
    have hw1 : w ≤ 1 := by linarith
    have h2 : n * w * Γ ^ 2 ≤ (((n : ℝ) + 1) * (((L : ℝ) + 1) ^ 2 *
        Real.exp (n * s * (lb - Real.log r) + L * |lb - Real.log r|))) ^ 2 * n := by
      calc (n : ℝ) * w * Γ ^ 2 ≤ n * Γ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hw1 (mul_nonneg hn0.le (sq_nonneg Γ))
            linarith
        _ ≤ n * (((n : ℝ) + 1) * (((L : ℝ) + 1) ^ 2 *
            Real.exp (n * s * (lb - Real.log r) + L * |lb - Real.log r|))) ^ 2 :=
            mul_le_mul_of_nonneg_left hΓ2 hn0.le
        _ = _ := by ring
    have h0 : 0 ≤ (1 + r) ^ (2 * n) := by positivity
    have := mul_le_mul_of_nonneg_right h2 h0
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  -- the two exponent comparisons
  have key1 : -(2 * (n * s * lb)) - n * Real.log (1 - s) = n * Real.binEntropy s := by
    rw [hh]; linear_combination (-(n : ℝ) * s) * hlb
  have hc1 := hN3 n hnN3
  have hc2 := hN4 n hnN4
  have hΨs : Ψs s = 2 * Real.log (1 + r) + w * Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z)) -
      Real.binEntropy s - 2 * s * Real.log r := rfl
  have hn' : (n : ℝ) * Ψs s = 2 * n * Real.log (1 + r) +
      n * w * Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z)) + 2 * (n * s * lb) +
      n * Real.log (1 - s) - 2 * (n * s * Real.log r) := by
    rw [hΨs]; linear_combination key1
  have hτv : (n : ℝ) * Ψs (tauB w) = n * (-Real.log z * w + Real.log 2 - Real.binEntropy w) := by
    rw [hΨτ]
  have hM' : Real.exp (n * R) ≤ M := hM
  -- (i) `2 Q ≤ P M`
  have hi : 2 * (n * w * G0 ^ 2) ≤ δ * n * Pc * M := by
    calc 2 * (n * w * G0 ^ 2) ≤ 2 * Real.exp (Real.log n + 2 * Real.log ((n : ℝ) + 1) +
          4 * Real.log ((L : ℝ) + 1) +
          2 * (-(n * s * lb) + L * |lb| - n * Real.log (1 - s))) := by linarith
      _ ≤ Real.exp ((Real.log δ + 2 * Real.log L - n * Real.log (1 - s) - 1 / (s * (1 - s)) -
          Real.log ((n : ℝ) + 1)) + n * R) := by
          refine two_mul_exp_le ?_
          linarith
      _ = Real.exp (Real.log δ + 2 * Real.log L - n * Real.log (1 - s) - 1 / (s * (1 - s)) -
          Real.log ((n : ℝ) + 1)) * Real.exp (n * R) := Real.exp_add _ _
      _ ≤ δ * n * Pc * M := mul_le_mul hPlow hM' (Real.exp_pos _).le hP0
  -- (ii) `2 D T ≤ P M`
  have hii : 2 * D * Real.exp (n * (R - (-Real.log z) * w - Real.log 2 + Real.binEntropy w - ε))
      ≤ δ * n * Pc * M := by
    calc 2 * D * Real.exp (n * (R - (-Real.log z) * w - Real.log 2 + Real.binEntropy w - ε))
        ≤ 2 * (Real.exp (Real.log n + 2 * Real.log ((n : ℝ) + 1) +
          4 * Real.log ((L : ℝ) + 1) + 2 * (n * s * (lb - Real.log r) + L * |lb - Real.log r|)) *
          Real.exp (2 * n * Real.log (1 + r)) *
          Real.exp (n * w * Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z)))) *
          Real.exp (n * (R - (-Real.log z) * w - Real.log 2 + Real.binEntropy w - ε)) := by
          gcongr
      _ = 2 * Real.exp ((Real.log n + 2 * Real.log ((n : ℝ) + 1) +
          4 * Real.log ((L : ℝ) + 1) + 2 * (n * s * (lb - Real.log r) + L * |lb - Real.log r|)) +
          2 * n * Real.log (1 + r) + n * w * Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z)) +
          n * (R - (-Real.log z) * w - Real.log 2 + Real.binEntropy w - ε)) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp ((Real.log δ + 2 * Real.log L - n * Real.log (1 - s) - 1 / (s * (1 - s)) -
          Real.log ((n : ℝ) + 1)) + n * R) := by
          refine two_mul_exp_le ?_
          linarith
      _ = Real.exp (Real.log δ + 2 * Real.log L - n * Real.log (1 - s) - 1 / (s * (1 - s)) -
          Real.log ((n : ℝ) + 1)) * Real.exp (n * R) := Real.exp_add _ _
      _ ≤ δ * n * Pc * M := mul_le_mul hPlow hM' (Real.exp_pos _).le hP0
  -- conclude
  have fin' : δ * n * Pc * (M : ℝ) ^ 2 ≤ M * (n * w * G0 ^ 2) + D * A := by
    have : (M : ℝ) * (n * w) * G0 ^ 2 = M * (n * w * G0 ^ 2) := by ring
    linarith
  have h1 : M * (n * w * G0 ^ 2) ≤ δ * n * Pc * M ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hi hM0
    linarith
  have h2 : 2 * D * Real.exp (n * (R - (-Real.log z) * w - Real.log 2 + Real.binEntropy w - ε)) *
      M ≤ 2 * (D * A) := by
    have := mul_le_mul_of_nonneg_right hii hM0
    linarith
  have h3 : D * (Real.exp (n * (R - (-Real.log z) * w - Real.log 2 + Real.binEntropy w - ε)) * M)
      ≤ D * A := by linarith
  have := le_of_mul_le_mul_left h3 hD0
  linarith

end InfoTheory.PaperProofs.CqChannelLowRateReliability
