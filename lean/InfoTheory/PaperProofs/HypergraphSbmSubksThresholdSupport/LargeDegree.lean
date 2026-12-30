import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.GaussianLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Large-degree limits along a constant Kesten--Stigum ratio, and the resulting criteria. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {q d : ℕ}

theorem mul_log_expansion {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(1 + x) * Real.log (1 + x) - x - x ^ 2 / 2| ≤ 4 * |x| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  set r := Real.log (1 + x) - x + x ^ 2 / 2 with hr
  have h1 : |r| ≤ 2 * |x| ^ 3 := by
    have e : (0 + (-x) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) + (-x) ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) +
        Real.log (1 + x)) = r := by rw [hr]; push_cast; ring
    rw [e] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |x| ^ 3 := by positivity
    norm_num
    nlinarith
  have h2 : (1 + x) * Real.log (1 + x) - x - x ^ 2 / 2 = -(x ^ 3 / 2) + (1 + x) * r := by
    rw [hr]; ring
  have h3 : |1 + x| ≤ 3 / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]; linarith
  rw [h2]
  calc _ ≤ |-(x ^ 3 / 2)| + |(1 + x) * r| := abs_add_le _ _
    _ = |x| ^ 3 / 2 + |1 + x| * |r| := by rw [abs_neg, abs_div, abs_pow, abs_mul, abs_two]
    _ ≤ |x| ^ 3 / 2 + 3 / 2 * (2 * |x| ^ 3) := by gcongr
    _ ≤ _ := by have : 0 ≤ |x| ^ 3 := by positivity
                linarith

theorem mul_log_limit (α : ℝ) :
    Tendsto (fun s : ℝ => s ^ 2 * ((1 + α / s) * Real.log (1 + α / s) - α / s)) atTop
      (𝓝 (α ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun s : ℝ => 4 * |α| ^ 3 / s) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * |α|)] with s hs h2
  have h3 : |α / s| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; linarith
  have h := mul_log_expansion h3
  have e : s ^ 2 * ((1 + α / s) * Real.log (1 + α / s) - α / s) - α ^ 2 / 2 =
      s ^ 2 * ((1 + α / s) * Real.log (1 + α / s) - α / s - (α / s) ^ 2 / 2) := by
    field_simp
  rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos hs]
  field_simp

/-- The limiting likelihood rate at Kesten--Stigum ratio `K₀`. -/
noncomputable def limitRate (d q : ℕ) (K₀ : ℝ) : ℝ :=
  K₀ * ((q : ℝ) ^ (d - 1) - 1) / (2 * d * ((d - 1 : ℕ) : ℝ))

theorem meanDegree_withinDegree (hq : 0 < q) (d : ℕ) (b s : ℝ) :
    meanDegree d q (withinDegree d q b s) b = b + s := by
  have hp := (monoFrac_mem hq d).1
  unfold meanDegree withinDegree
  field_simp
  ring

/-- The Kesten--Stigum ratio `K = (d - 1) s² / c`. -/
noncomputable def ksRatio (d q : ℕ) (a b : ℝ) : ℝ :=
  ((d - 1 : ℕ) : ℝ) * (monoFrac q d * (a - b)) ^ 2 / meanDegree d q a b

theorem ksRatio_withinDegree (hq : 0 < q) (d : ℕ) (b s : ℝ) :
    ksRatio d q (withinDegree d q b s) b = ((d - 1 : ℕ) : ℝ) * s ^ 2 / (b + s) := by
  have hp := (monoFrac_mem hq d).1
  unfold ksRatio
  rw [meanDegree_withinDegree hq]
  unfold withinDegree
  congr 3
  field_simp
  ring

theorem ksRatio_ksBackground (hq : 0 < q) (hd : 2 ≤ d) {K₀ s : ℝ} (hK : 0 < K₀) (hs : 0 < s) :
    ksRatio d q (withinDegree d q (ksBackground d K₀ s) s) (ksBackground d K₀ s) = K₀ := by
  have hk : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  rw [ksRatio_withinDegree hq]
  unfold ksBackground
  rw [sub_add_cancel]
  field_simp

/-- The likelihood rate agrees with the earlier parametrization by signal and background degree. -/
theorem likelihoodRate_eq_edgeLikelihood (hq : 0 < q) (d : ℕ) (b s : ℝ) :
    likelihoodRate d q (withinDegree d q b s) b =
      edgeLikelihood d ((q : ℝ) ^ (d - 1))⁻¹ s b := by
  unfold likelihoodRate edgeLikelihood
  rw [meanDegree_withinDegree hq]
  rfl

/-- **Large-degree limit of `L`.** -/
theorem likelihoodRate_tendsto (hq : 2 ≤ q) (hd : 2 ≤ d) {K₀ : ℝ} (hK : 0 < K₀) :
    Tendsto (fun s => likelihoodRate d q (withinDegree d q (ksBackground d K₀ s) s)
      (ksBackground d K₀ s)) atTop (𝓝 (limitRate d q K₀)) := by
  have hk : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hp := (monoFrac_mem (by omega : 0 < q) d).1
  set k : ℝ := ((d - 1 : ℕ) : ℝ) with hkdef
  set Q : ℝ := (q : ℝ) ^ (d - 1) with hQ
  have hQ0 : 0 < Q := by positivity
  have hpQ : monoFrac q d = Q⁻¹ := rfl
  have h := (((mul_log_limit (K₀ * (Q - 1) / k)).const_mul Q⁻¹).add
    ((mul_log_limit (-(K₀ / k))).const_mul (1 - Q⁻¹))).const_mul (k / K₀ / d)
  have hval : k / K₀ / d * (Q⁻¹ * ((K₀ * (Q - 1) / k) ^ 2 / 2) + (1 - Q⁻¹) *
      ((-(K₀ / k)) ^ 2 / 2)) = limitRate d q K₀ := by
    unfold limitRate
    rw [← hQ, ← hkdef]
    field_simp
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hc : ksBackground d K₀ s + s = k * s ^ 2 / K₀ := by unfold ksBackground; ring
  have hc0 : 0 < k * s ^ 2 / K₀ := by positivity
  unfold likelihoodRate
  rw [meanDegree_withinDegree (by omega), hc, hpQ]
  have ea : withinDegree d q (ksBackground d K₀ s) s / (k * s ^ 2 / K₀) =
      1 + K₀ * (Q - 1) / k / s := by
    unfold withinDegree ksBackground
    rw [hpQ, ← hkdef]; field_simp; ring
  have eb : ksBackground d K₀ s / (k * s ^ 2 / K₀) = 1 + -(K₀ / k) / s := by
    unfold ksBackground
    rw [← hkdef]; field_simp; ring
  have ea' : withinDegree d q (ksBackground d K₀ s) s =
      (1 + K₀ * (Q - 1) / k / s) * (k * s ^ 2 / K₀) := by rw [← ea]; field_simp
  have eb' : ksBackground d K₀ s = (1 + -(K₀ / k) / s) * (k * s ^ 2 / K₀) := by
    rw [← eb]; field_simp
  rw [ea, eb, ea', eb']
  generalize Real.log _ = A
  generalize Real.log _ = B
  field_simp
  ring

/-- **Large-degree criterion.** Weak recovery at Kesten--Stigum ratio `K₀` for all large `s`. -/
theorem weakRecovery_large_degree (hq : 2 ≤ q) (hd : 2 ≤ d) {K₀ : ℝ} (hK : 0 < K₀)
    (h : Real.log q < limitRate d q K₀ + gaussianEntropy q (gaussianSnr d q K₀)) :
    ∀ᶠ s in atTop, WeakRecovery d q (withinDegree d q (ksBackground d K₀ s) s)
      (ksBackground d K₀ s) := by
  have hlim := (likelihoodRate_tendsto hq hd hK).add (localEntropy_tendsto_gaussian hq hd hK)
  have hp := (monoFrac_mem (by omega : 0 < q) d).1
  filter_upwards [hlim.eventually_const_lt h, eventually_gt_atTop 0,
    (ksBackground_tendsto hd hK).eventually_gt_atTop 0] with s h1 hs hb
  refine weakRecovery_of_localEntropy hq hd hb ?_ h1
  unfold withinDegree
  have : 0 < s / monoFrac q d := by positivity
  linarith

/-- The likelihood rate alone suffices, since conditional entropy is nonnegative. -/
theorem weakRecovery_of_likelihoodRate (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (h : Real.log q < likelihoodRate d q a b) : WeakRecovery d q a b := by
  refine weakRecovery_of_entropy hq hd ha hb ?_
  have hE := entropyRate_bounds hq hd ha.le hb.le (q := q) (d := d)
  have h0 : 0 ≤ liminf (entropyRate d q a b) atTop :=
    le_liminf_of_forall_eps (hE.mono fun _ h => h.2) fun ε hε => hE.mono fun _ h => by linarith [h.1]
  linarith

/-- **Component-entropy thresholds at large degree.** Recovery below the Kesten--Stigum bound
down to every ratio `K₀` above `2 d (d - 1) log q / (q^{d-1} - 1)`. -/
theorem weakRecovery_of_limitRate (hq : 2 ≤ q) (hd : 2 ≤ d) {K₀ : ℝ}
    (h : 2 * d * ((d - 1 : ℕ) : ℝ) * Real.log q / ((q : ℝ) ^ (d - 1) - 1) < K₀) :
    ∀ᶠ s in atTop, WeakRecovery d q (withinDegree d q (ksBackground d K₀ s) s)
      (ksBackground d K₀ s) := by
  have hk : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hQ : 0 < (q : ℝ) ^ (d - 1) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hlog : 0 < Real.log q := Real.log_pos hq1
  have hK : 0 < K₀ := lt_trans (by positivity) h
  have h1 : Real.log q < limitRate d q K₀ := by
    rw [div_lt_iff₀ hQ] at h
    unfold limitRate
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hp := (monoFrac_mem (by omega : 0 < q) d).1
  filter_upwards [(likelihoodRate_tendsto hq hd hK).eventually_const_lt h1, eventually_gt_atTop 0,
    (ksBackground_tendsto hd hK).eventually_gt_atTop 0] with s h2 hs hb
  refine weakRecovery_of_likelihoodRate hq hd ?_ hb h2
  unfold withinDegree
  positivity

theorem log_le_tangent {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    Real.log x ≤ Real.log m + (x - m) / m := by
  have := Real.log_le_sub_one_of_pos (div_pos hx hm)
  rw [Real.log_div hx.ne' hm.ne'] at this
  have e : x / m - 1 = (x - m) / m := by field_simp
  linarith

theorem log_three_bounds : 1.0974 < Real.log 3 ∧ Real.log 3 < 1.11 := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  constructor
  · have : Real.log ((2 : ℝ) ^ 19) < Real.log ((3 : ℝ) ^ 12) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  · have : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith

theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

theorem log_five_lt : Real.log 5 < 1.62 := by
  have h2' := Real.log_two_lt_d9
  have : Real.log ((5 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this; linarith

/-- The minimal community counts of the large-degree likelihood criterion for `d = 3, …, 7`. -/
theorem limitRate_thresholds :
    (∀ q : ℕ, 5 ≤ q → Real.log q < limitRate 3 q 1) ∧
    (∀ q : ℕ, 4 ≤ q → Real.log q < limitRate 4 q 1) ∧
    (∀ q : ℕ, 3 ≤ q → Real.log q < limitRate 5 q 1) ∧
    (∀ q : ℕ, 3 ≤ q → Real.log q < limitRate 6 q 1) ∧
    (∀ q : ℕ, 2 ≤ q → Real.log q < limitRate 7 q 1) ∧
    limitRate 3 4 1 < Real.log 4 ∧ limitRate 4 3 1 < Real.log 3 ∧
    limitRate 5 2 1 < Real.log 2 ∧ limitRate 6 2 1 < Real.log 2 := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  obtain ⟨h3, h3'⟩ := log_three_bounds
  have h4 := log_four_eq
  have h5 := log_five_lt
  unfold limitRate
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
    ?_, ?_, ?_, ?_⟩
  · have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
    have := log_le_tangent (m := 5) (by norm_num) (show (0 : ℝ) < q by linarith)
    norm_num
    nlinarith
  · have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
    have := log_le_tangent (m := 4) (by norm_num) (show (0 : ℝ) < q by linarith)
    have h7 : (16 : ℝ) ≤ (q : ℝ) ^ 2 := by
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq' 2
    have h6 : (16 : ℝ) * q ≤ (q : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ q)
      calc _ ≤ _ := this
        _ = _ := by ring
    norm_num
    linarith
  · have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have := log_le_tangent (m := 3) (by norm_num) (show (0 : ℝ) < q by linarith)
    have h7 : (27 : ℝ) ≤ (q : ℝ) ^ 3 := by
      calc (27 : ℝ) = 3 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq' 3
    have h6 : (27 : ℝ) * q ≤ (q : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ q)
      calc _ ≤ _ := this
        _ = _ := by ring
    norm_num
    linarith
  · have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have := log_le_tangent (m := 3) (by norm_num) (show (0 : ℝ) < q by linarith)
    have h7 : (81 : ℝ) ≤ (q : ℝ) ^ 4 := by
      calc (81 : ℝ) = 3 ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq' 4
    have h6 : (81 : ℝ) * q ≤ (q : ℝ) ^ 5 := by
      have := mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ q)
      calc _ ≤ _ := this
        _ = _ := by ring
    norm_num
    linarith
  · have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have := log_le_tangent (m := 2) (by norm_num) (show (0 : ℝ) < q by linarith)
    have h8 : (16 : ℝ) * q ^ 2 ≤ (q : ℝ) ^ 6 := by
      have h9 : (16 : ℝ) ≤ (q : ℝ) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq' 4
      calc _ ≤ (q : ℝ) ^ 4 * q ^ 2 := mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
        _ = _ := by ring
    have h10 := sq_nonneg ((q : ℝ) - 2)
    norm_num
    nlinarith
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith

/-- Finite-degree certificate form: any finite box of the Poisson expectation suffices. -/
theorem weakRecovery_of_poisson_box (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (u : Finset (Fin q → ℕ))
    (h : Real.log q < likelihoodRate d q a b + ∑ τ ∈ u,
      (∏ r : Fin q, poissonWeight (monoFrac q d * if r.val = 0 then a else b) (τ r)) *
        softmaxEntropy (fun r => (τ r : ℝ) * Real.log (a / b))) :
    WeakRecovery d q a b := by
  refine weakRecovery_of_localEntropy hq hd hb hab (h.trans_le (add_le_add le_rfl ?_))
  have ha : 0 ≤ a := hb.le.trans hab
  have hp : 0 ≤ monoFrac q d := (monoFrac_mem (by omega : 0 < q) d).1.le
  unfold localEntropy
  refine Summable.sum_le_tsum _ (fun τ _ => mul_nonneg (Finset.prod_nonneg fun r _ => ?_)
    (softmaxEntropy_nonneg _)) ?_
  · unfold poissonWeight
    have : 0 ≤ monoFrac q d * if r.val = 0 then a else b :=
      mul_nonneg hp (by split_ifs <;> [exact ha; exact hb.le])
    positivity
  · exact localEntropy_summable ha hb.le

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
