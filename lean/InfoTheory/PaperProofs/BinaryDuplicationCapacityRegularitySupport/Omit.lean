import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Exact
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Near
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Zero
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Above the threshold

The dual bound is strictly loose and the optimal input omits infinitely many run lengths.
-/

open scoped BigOperators ENNReal NNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

variable {p : ℝ}

/-! ### The capacity beats `-log(2p)/(1-p)` above the threshold -/

theorem cap_gt_log (h0 : 0 < p) (h1 : p < 1 / 2) {κ : ℝ} (h : Real.exp (-κ) < Psi p) :
    -Real.log (2 * p) / (1 - p) < cap κ p := by
  have h1' : p < 1 := by linarith
  have hΨ : 0 < Psi p := (Real.exp_pos _).trans h
  set κ' := -Real.log (Psi p) with hκ'
  have hκ : κ' < κ := by
    have := Real.log_lt_log (Real.exp_pos _) h
    rw [Real.log_exp] at this; linarith
  have hexp : Real.exp κ' * Psi p = 1 := by
    rw [hκ', Real.exp_neg, Real.exp_log hΨ, inv_mul_cancel₀ hΨ.ne']
  have hQ : HasSum (Qd (bfun p) (Real.exp κ') (2 * p)) 1 := by
    have h2 := (Zf_summable h0 h1' (by linarith : 0 ≤ 2 * p) (by linarith)).hasSum.mul_left
      (Real.exp κ')
    have h3 : (fun s => Real.exp κ' * (Real.exp (bfun p (s + 1)) * (2 * p) ^ (s + 1))) =
        Qd (bfun p) (Real.exp κ') (2 * p) := by funext s; unfold Qd; ring
    rw [h3] at h2
    have h4 : Real.exp κ' * ∑' s, Real.exp (bfun p (s + 1)) * (2 * p) ^ (s + 1) = 1 := hexp
    rwa [h4] at h2
  obtain ⟨hc, P, hP, -⟩ := exact_capacity h0 h1' (by linarith) (by linarith) hQ le_rfl
  have hr : rate κ' p P = cap κ' p := hP
  have hm := mean_pos P
  have : rate κ p P = rate κ' p P + (κ - κ') / meanRunLen P := by unfold rate; ring
  have h5 := rate_le_cap h0 h1' κ P
  have h6 : 0 < (κ - κ') / meanRunLen P := div_pos (by linarith) hm
  rw [← hc, ← hr]; linarith

/-! ### Triangular uniqueness -/

lemma tri_inj (h1 : p < 1) {a b : ℕ → ℝ}
    (h : ∀ s, ∑ r ∈ range (s + 1), a r * W p r s = ∑ r ∈ range (s + 1), b r * W p r s) : a = b := by
  funext r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have h2 := h r
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi)]] at h2
    have h3 : W p r r ≠ 0 := by
      rw [W_eq le_rfl]; simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one,
        one_mul]
      exact pow_ne_zero _ (by linarith)
    exact mul_right_cancel₀ h3 (add_left_cancel h2)

lemma rowdiv_nonneg (h0 : 0 < p) (h1 : p < 1) {κ ρ : ℝ} (hρ0 : 0 < ρ)
    (hQ : HasSum (Qd (bfun p) (Real.exp κ) ρ) 1) (r : ℕ) :
    D (W p r) (Qd (bfun p) (Real.exp κ) ρ) =
      ENNReal.ofReal (-Real.log ρ / (1 - p) * ((r + 1 : ℕ) : ℝ) - κ) ∧
      0 ≤ -Real.log ρ / (1 - p) * ((r + 1 : ℕ) : ℝ) - κ := by
  obtain ⟨μ, H⟩ := dualData h0 h1
  exact H.row_div h0 h1 hρ0 hQ r

/-- The dual upper bound, for every `p`. -/
theorem dual_upper (h0 : 0 < p) (h1 : p < 1) {κ ρ : ℝ} (hρ0 : 0 < ρ)
    (hQ : HasSum (Qd (bfun p) (Real.exp κ) ρ) 1) : cap κ p ≤ -Real.log ρ / (1 - p) :=
  cap_le_of_dual h0 h1 (fun s => by unfold Qd; positivity)
    (fun r => (rowdiv_nonneg h0 h1 hρ0 hQ r).2) fun r => (rowdiv_nonneg h0 h1 hρ0 hQ r).1.le

/-- **Strict looseness above the threshold.** -/
theorem strict_loose (h0 : 0 < p) (h1 : p < 1) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ0 : 0 < ρ)
    (hQ : HasSum (Qd (bfun p) (Real.exp κ) ρ) 1) (h2 : ρ < 2 * p) :
    cap κ p < -Real.log ρ / (1 - p) := by
  refine lt_of_le_of_ne (dual_upper h0 h1 hρ0 hQ) fun heq => ?_
  obtain ⟨P, hP⟩ := exists_opt h0 h1 (cap_pos h0 h1 hκ)
  have hQ0 : ∀ s, 0 ≤ Qd (bfun p) (Real.exp κ) ρ s := fun s => by unfold Qd; positivity
  have g := golden h0 h1 P hQ0
  have l := avgD_le P (kap_le h0 h1 κ) (fun r => by
    rw [heq]; exact (rowdiv_nonneg h0 h1 hρ0 hQ r).1.le)
  have hi := hP.info_eq
  have hfin := info_ne_top h0 h1 P
  have hval : ENNReal.ofReal (cap κ p * meanRunLen P - κ) = info p P := by
    rw [← hi, add_sub_cancel_right, ENNReal.ofReal_toReal hfin]
  rw [g, hval] at l
  have hD : D (out p P) (Qd (bfun p) (Real.exp κ) ρ) = 0 := by
    have := (ENNReal.add_le_add_iff_left hfin).1 (l.trans (add_zero _).ge)
    exact le_antisymm this zero_le
  have ho := eq_of_D_eq_zero (out_nonneg h0 h1 P) hQ0 hD
  obtain ⟨μ, H⟩ := dualData h0 h1
  have hB : P.pmf = Bin p μ (Real.exp κ) ρ := tri_inj h1 fun s => by
    rw [H.Bin_out h1]; exact congrFun ho s
  obtain ⟨r, hr⟩ := Bin_neg h0 h1 H (Real.exp_pos κ) hρ0 h2
  rw [← hB] at hr
  exact absurd hr (not_lt.2 (P.nonneg r))

/-! ### Identity theorem -/

/-- A power series of linear growth vanishing on `(p,1)` is zero. -/
lemma series_zero (h0 : 0 < p) (h1 : p < 1) {χ : ℕ → ℝ} {C : ℝ} (hC : ∀ s, |χ s| ≤ C * ((s : ℝ) + 1))
    (h : ∀ w, p < w → w < 1 → HasSum (fun s => χ s * w ^ s) 0) : χ = 0 := by
  set P := FormalMultilinearSeries.ofScalars ℝ χ with hP
  have hrad : 1 ≤ P.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    apply P.le_radius_of_summable_norm
    rcases r.coe_nonneg.eq_or_lt with hr0 | hr0
    · rw [← hr0]
      exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
        rw [zero_pow (by simpa using hn), mul_zero]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_succ_pow_mul_geom 1 hr0 hr1).mul_left C)
    rw [hP, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
  have hB : HasFPowerSeriesOnBall P.sum P 0 1 :=
    (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have hsum : ∀ w : ℝ, P.sum w = ∑' s, χ s * w ^ s := by
    intro w
    rw [hP]
    exact (FormalMultilinearSeries.ofScalars_sum_eq (c := χ) w).trans
      (tsum_congr fun s => smul_eq_mul _ _)
  have hball : Metric.eball (0 : ℝ) 1 = Metric.ball 0 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
  have hU : IsPreconnected (Metric.eball (0 : ℝ) 1) := by
    rw [hball]; exact (convex_ball _ _).isPreconnected
  have hmid : (p + 1) / 2 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [hball, Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]; linarith
  have hev : P.sum =ᶠ[𝓝 ((p + 1) / 2)] 0 := by
    filter_upwards [Ioo_mem_nhds (by linarith : p < (p + 1) / 2) (by linarith : (p + 1) / 2 < 1)]
      with w hw
    rw [hsum, (h w hw.1 hw.2).tsum_eq]; rfl
  have hz := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hB.analyticOnNhd hU hmid hev
  have hev0 : P.sum =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ) (zero_lt_one : (0 : ℝ≥0∞) < 1)] with w hw
    exact hz hw
  have := (hB.hasFPowerSeriesAt.congr hev0).eq_zero
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).1 this

/-- If the row averages of `φ` (of linear growth) vanish from some row on, then `φ` itself vanishes
from some index on. -/
lemma kernel_eventually (h0 : 0 < p) (h1 : p < 1) {φ : ℕ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s, |φ s| ≤ C * ((s : ℝ) + 1)) (R : ℕ)
    (h : ∀ r, R ≤ r → HasSum (fun s => W p r s * φ s) 0) : ∃ N, ∀ s, N ≤ s → φ s = 0 := by
  have hq : 0 < 1 - p := by linarith
  -- positive and negative parts
  have hsum : ∀ {f : ℕ → ℝ}, (∀ s, 0 ≤ f s) → (∀ s, f s ≤ C * ((s : ℝ) + 1)) → ∀ r,
      HasSum (fun s => W p r s * f s) (∑' s, W p r s * f s) ∧
      0 ≤ ∑' s, W p r s * f s ∧ ∑' s, W p r s * f s ≤ C * (((r + 1 : ℕ) : ℝ) / (1 - p)) := by
    intro f hf hfC r
    have hm := (W_mean h0 h1 r).mul_left C
    have hle : ∀ s, W p r s * f s ≤ C * (W p r s * ((s + 1 : ℕ) : ℝ)) := fun s => by
      have := mul_le_mul_of_nonneg_left (hfC s) (W_nonneg h0 h1 r s)
      push_cast; linarith
    have hs : Summable fun s => W p r s * f s :=
      Summable.of_nonneg_of_le (fun s => mul_nonneg (W_nonneg h0 h1 r s) (hf s)) hle hm.summable
    exact ⟨hs.hasSum, tsum_nonneg fun s => mul_nonneg (W_nonneg h0 h1 r s) (hf s),
      hasSum_le hle hs.hasSum hm⟩
  -- generating function in the run length
  have hgen : ∀ {z : ℝ}, 0 ≤ z → z < 1 → ∀ s, HasSum (fun r => z ^ r * W p r s)
      ((1 - p) * (p + (1 - p) * z) ^ s) := by
    intro z hz0 hz1 s
    have e : (1 - p) * (p + (1 - p) * z) ^ s = ∑ r ∈ range (s + 1), z ^ r * W p r s := by
      rw [add_comm p, add_pow, mul_sum]
      refine sum_congr rfl fun r hr => ?_
      rw [W_eq (by simpa [Nat.lt_succ_iff] using hr), mul_pow]; ring
    rw [e]
    apply hasSum_sum_of_ne_finset_zero
    intro r hr; rw [W_zero (by simpa using hr), mul_zero]
  have hswap : ∀ {f : ℕ → ℝ}, (∀ s, 0 ≤ f s) → (∀ s, f s ≤ C * ((s : ℝ) + 1)) → ∀ {z : ℝ},
      0 < z → z < 1 → ∃ m, HasSum (fun r => z ^ r * ∑' s, W p r s * f s) m ∧
        HasSum (fun s => (1 - p) * (p + (1 - p) * z) ^ s * f s) m := by
    intro f hf hfC z hz0 hz1
    have hA : Summable fun r : ℕ => z ^ r * ∑' s, W p r s * f s := by
      refine Summable.of_nonneg_of_le (fun r => mul_nonneg (by positivity) (hsum hf hfC r).2.1)
        (fun r => ?_) ((summable_succ_pow_mul_geom 1 hz0 hz1).mul_left (C / (1 - p)))
      have := mul_le_mul_of_nonneg_left (hsum hf hfC r).2.2 (by positivity : 0 ≤ z ^ r)
      refine this.trans (le_of_eq ?_)
      push_cast; ring
    refine ⟨_, hA.hasSum, tonelli (G := fun r s => z ^ r * (W p r s * f s))
      (fun r s => mul_nonneg (by positivity) (mul_nonneg (W_nonneg h0 h1 r s) (hf s)))
      (fun r => (hsum hf hfC r).1.mul_left _) (fun s => ?_) hA.hasSum⟩
    refine ((hgen hz0.le hz1 s).mul_right (f s)).congr_fun fun r => by ring
  set f1 : ℕ → ℝ := fun s => max (φ s) 0 with hf1
  set f2 : ℕ → ℝ := fun s => max (-φ s) 0 with hf2
  have hf12 : ∀ s, f1 s - f2 s = φ s := fun s => by
    simp only [hf1, hf2]; rcases le_total (φ s) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have b1 : ∀ s, f1 s ≤ C * ((s : ℝ) + 1) := fun s =>
    max_le ((le_abs_self _).trans (hC s)) (by positivity)
  have b2 : ∀ s, f2 s ≤ C * ((s : ℝ) + 1) := fun s =>
    max_le ((neg_le_abs _).trans (hC s)) (by positivity)
  have n1 : ∀ s, 0 ≤ f1 s := fun s => le_max_right _ _
  have n2 : ∀ s, 0 ≤ f2 s := fun s => le_max_right _ _
  set V : ℕ → ℝ := fun r => (∑' s, W p r s * f1 s) - ∑' s, W p r s * f2 s with hV
  have hVz : ∀ r, R ≤ r → V r = 0 := by
    intro r hr
    have h2 := (hsum n1 b1 r).1.sub (hsum n2 b2 r).1
    have h3 : HasSum (fun s => W p r s * φ s) (V r) := by
      refine h2.congr_fun fun s => ?_
      rw [← hf12 s]; ring
    exact h3.unique (h r hr)
  set Po : Polynomial ℝ := ∑ r ∈ range R, Polynomial.C (V r / (1 - p)) *
    (Polynomial.C (1 - p)⁻¹ * (Polynomial.X - Polynomial.C p)) ^ r with hPo
  have hseries : ∀ w, p < w → w < 1 → HasSum (fun s => φ s * w ^ s) (Po.eval w) := by
    intro w hw0 hw1
    set z := (w - p) / (1 - p) with hz
    have hz0 : 0 < z := div_pos (by linarith) hq
    have hz1 : z < 1 := by rw [hz, div_lt_one hq]; linarith
    have hw : p + (1 - p) * z = w := by rw [hz]; field_simp; ring
    obtain ⟨m1, a1, a2⟩ := hswap n1 b1 hz0 hz1
    obtain ⟨m2, c1, c2⟩ := hswap n2 b2 hz0 hz1
    rw [hw] at a2 c2
    have hm : m1 - m2 = ∑ r ∈ range R, z ^ r * V r := by
      have h2 := a1.sub c1
      have h3 : HasSum (fun r => z ^ r * V r) (∑ r ∈ range R, z ^ r * V r) :=
        hasSum_sum_of_ne_finset_zero fun r hr => by rw [hVz r (by simpa using hr), mul_zero]
      exact (h2.congr_fun fun r => by simp only [hV]; ring).unique h3
    have h4 := (a2.sub c2).mul_left (1 - p)⁻¹
    have e : (1 - p)⁻¹ * (m1 - m2) = Po.eval w := by
      rw [hm, hPo, Polynomial.eval_finsetSum, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X]
      rw [hz]; ring
    rw [e] at h4
    refine h4.congr_fun fun s => ?_
    rw [← hf12 s]; field_simp
  have hcoef : ∃ K, ∀ s, |Po.coeff s| ≤ K := by
    refine ⟨∑ s ∈ range (Po.natDegree + 1), |Po.coeff s|, fun s => ?_⟩
    by_cases hs : s ≤ Po.natDegree
    · exact single_le_sum (f := fun s => |Po.coeff s|) (fun _ _ => abs_nonneg _)
        (by simpa [Nat.lt_succ_iff] using hs)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
      exact sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨K, hK⟩ := hcoef
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hzero := series_zero h0 h1 (χ := fun s => φ s - Po.coeff s) (C := C + K) (fun s => by
      have h3 := hC s
      have h4 := hK s
      have h5 : 0 ≤ K * (s : ℝ) := by positivity
      have h6 : |φ s - Po.coeff s| ≤ |φ s| + |Po.coeff s| := by
        rw [sub_eq_add_neg, ← abs_neg (Po.coeff s)]; exact abs_add_le _ _
      linarith) (fun w hw0 hw1 => by
    have h2 : HasSum (fun s => Po.coeff s * w ^ s) (Po.eval w) := by
      rw [Polynomial.eval_eq_sum_range]
      apply hasSum_sum_of_ne_finset_zero
      intro s hs
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hs; omega), zero_mul]
    have h3 := (hseries w hw0 hw1).sub h2
    rw [sub_self] at h3
    exact h3.congr_fun fun s => by ring)
  refine ⟨Po.natDegree + 1, fun s hs => ?_⟩
  have h2 := congrFun hzero s
  simp only [Pi.zero_apply, sub_eq_zero] at h2
  rw [h2, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-! ### A sign-alternating polynomial vanishes -/

lemma poly_alternate {G : Polynomial ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h1 : ∀ k : ℕ, 0 ≤ e (2 * k) + G.eval ((2 * k : ℕ) : ℝ))
    (h2 : ∀ k : ℕ, e (2 * k + 1) + G.eval ((2 * k + 1 : ℕ) : ℝ) ≤ 0) : G = 0 := by
  have t1 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
  have t2 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
  have e1 := he.comp t1
  have e2 := he.comp t2
  have r1 : Tendsto (fun k : ℕ => ((2 * k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp t1
  have r2 : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp t2
  by_cases hd : 0 < G.degree
  · exfalso
    rcases le_total 0 G.leadingCoeff with hl | hl
    · have h3 := (G.tendsto_atTop_of_leadingCoeff_nonneg hd hl).comp r2
      have h4 := tendsto_atTop_add_left_of_le' atTop (-1)
        ((e2.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono fun _ h => h.le) h3
      obtain ⟨k, hk⟩ := (h4.eventually (eventually_gt_atTop 0)).exists
      exact absurd (h2 k) (not_le.2 hk)
    · have h3 := (G.tendsto_atBot_of_leadingCoeff_nonpos hd hl).comp r1
      have h4 := tendsto_atBot_add_left_of_ge' atTop 1
        ((e1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => h.le) h3
      obtain ⟨k, hk⟩ := (h4.eventually (eventually_lt_atBot 0)).exists
      exact absurd (h1 k) (not_le.2 hk)
  · have hG := Polynomial.eq_C_of_degree_le_zero (not_lt.1 hd)
    rw [hG] at h1 h2 ⊢
    simp only [Polynomial.eval_C] at h1 h2
    have l1 := ge_of_tendsto' (e1.add_const (G.coeff 0)) h1
    have l2 := le_of_tendsto' (e2.add_const (G.coeff 0)) h2
    have : G.coeff 0 = 0 := by linarith
    rw [this, Polynomial.C_0]

/-! ### Infinite omission -/

/-- **Infinite omission above the threshold.** -/
theorem infinite_omission (h0 : 0 < p) (h1 : p < 1) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hQ : HasSum (Qd (bfun p) (Real.exp κ) ρ) 1) (h2 : ρ < 2 * p)
    {P : PosIntDist} (hP : IsOpt κ p P) : {r | P.pmf r = 0}.Infinite := by
  intro hfin
  have hq : 0 < 1 - p := by linarith
  set c := cap κ p with hc
  have hc0 : 0 < c := cap_pos h0 h1 hκ
  set ρc := Real.exp (-(1 - p) * c) with hρc
  have hρc0 : 0 < ρc := Real.exp_pos _
  have hρcl : Real.log ρc = -(1 - p) * c := Real.log_exp _
  have hρc1 : ρc < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hρc2 : ρc < 2 * p := by
    rcases le_or_gt (1 / 2) p with h | h
    · linarith
    · have h3 : Real.exp (-κ) < Psi p := by
        by_contra hle
        exact absurd ((root_ge_iff h0 h hρ0 hρ1 hQ).2 (not_lt.1 hle)) (not_le.2 h2)
      have h4 := cap_gt_log h0 h h3
      rw [div_lt_iff₀ hq] at h4
      rw [← Real.log_lt_log_iff hρc0 (by linarith), hρcl]; linarith
  -- cofinite support
  obtain ⟨R, hR⟩ : ∃ R, ∀ r, R ≤ r → P.pmf r ≠ 0 := by
    obtain ⟨M, hM⟩ := hfin.bddAbove
    exact ⟨M + 1, fun r hr h => by have := hM h; omega⟩
  set Q := out p P with hQdef
  set M := Real.exp κ with hM
  set Q' := Qd (bfun p) M ρc with hQ'
  have hP0 : 0 < P.pmf 0 := lt_of_lt_of_le (Real.exp_pos _) (opt_one_ge h0 h1 hP)
  have hQlow : ∀ s, P.pmf 0 * (1 - p) * p ^ s ≤ Q s := fun s => by
    have := le_out h0 h1 P 0 s
    rwa [W_eq (Nat.zero_le s), Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one,
      Nat.sub_zero, ← mul_assoc] at this
  have hQpos : ∀ s, 0 < Q s := fun s => lt_of_lt_of_le (by positivity) (hQlow s)
  have hQsum := out_hasSum_one h0 h1 P
  have hQle : ∀ s, Q s ≤ 1 := fun s => le_hasSum hQsum s fun _ _ => out_nonneg h0 h1 P _
  have hQ'pos : ∀ s, 0 < Q' s := fun s => by simp only [hQ', Qd]; positivity
  have hlogQ' : ∀ s, Real.log (Q' s) = κ + bfun p (s + 1) + ((s + 1 : ℕ) : ℝ) * Real.log ρc := by
    intro s
    simp only [hQ', Qd]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), hM, Real.log_exp, Real.log_exp, Real.log_pow]
  set φ : ℕ → ℝ := fun s => Real.log (Q' s) - Real.log (Q s) with hφ
  -- rows in the support
  have hrow : ∀ r, R ≤ r → HasSum (fun s => W p r s * φ s) 0 := by
    intro r hr
    have hD := kkt_eq h0 h1 hP (hR r hr)
    have hfinD : D (W p r) Q ≠ ⊤ := by rw [hQdef, hD]; exact ENNReal.ofReal_ne_top
    have h3 := klt_hasSum (W_nonneg h0 h1 r) hQpos hfinD
    rw [hQdef, hD, ENNReal.toReal_ofReal (kap_le h0 h1 κ r)] at h3
    obtain ⟨h, a1, a2⟩ := bfun_row h0 h1 r
    have h4 := ((((h3.add (W_hasSum h0 h1 r)).sub hQsum).sub a1).add a2).add
      (((W_hasSum h0 h1 r).mul_right κ).add ((W_mean h0 h1 r).mul_right (Real.log ρc)))
    have e : c * ((r + 1 : ℕ) : ℝ) - κ + 1 - 1 - h + h +
        (1 * κ + ((r + 1 : ℕ) : ℝ) / (1 - p) * Real.log ρc) = 0 := by
      rw [hρcl]; field_simp; ring
    rw [← hc, e] at h4
    refine h4.congr_fun fun s => ?_
    simp only [hφ]
    rw [hlogQ']
    unfold klt
    rcases (W_nonneg h0 h1 r s).eq_or_lt with hw | hw
    · rw [← hw]; simp
    · rw [Real.log_div hw.ne' (hQpos s).ne']; ring
  -- linear growth
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ s, |φ s| ≤ C * ((s : ℝ) + 1) := by
    obtain ⟨μ, H⟩ := dualData h0 h1
    set X := 2 * Real.pi * Real.exp 1 * (p / (1 - p) ^ 2 + 1 / 12) with hX
    have hX0 : 0 ≤ X := by positivity
    set A := -Real.log (P.pmf 0 * (1 - p)) with hA
    set B := -Real.log p with hB
    have hB0 : 0 < B := by have := Real.log_neg h0 h1; linarith
    refine ⟨|κ| + X + |Real.log ρc| + |A| + B, by positivity, fun s => ?_⟩
    have hs := Nat.cast_nonneg (α := ℝ) s
    have k1 : -(X * ((s : ℝ) + 1)) ≤ bfun p (s + 1) := by
      refine le_trans ?_ (H.lower h0 h1 s)
      have h5 : 0 < 2 * Real.pi * Real.exp 1 * (((s + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 + 1 / 12) := by
        positivity
      have h6 := Real.log_le_sub_one_of_pos h5
      have h7 : 2 * Real.pi * Real.exp 1 * (((s + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 + 1 / 12) ≤
          X * ((s : ℝ) + 1) := by
        have e : X * ((s : ℝ) + 1) - 2 * Real.pi * Real.exp 1 *
            (((s + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 + 1 / 12) =
            2 * Real.pi * Real.exp 1 * (1 / 12) * s := by rw [hX]; push_cast; ring
        have : 0 ≤ 2 * Real.pi * Real.exp 1 * (1 / 12) * (s : ℝ) := by positivity
        linarith
      have h8 : 0 ≤ X * ((s : ℝ) + 1) := by positivity
      linarith
    have k2 : bfun p (s + 1) ≤ 0 := H.nonpos _
    have k3 : Real.log (Q s) ≤ 0 := Real.log_nonpos (hQpos s).le (hQle s)
    have k4 : -(|A| + s * B) ≤ Real.log (Q s) := by
      have := Real.log_le_log (by positivity) (hQlow s)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
      have h5 := le_abs_self A
      rw [hB]; linarith
    have k5 : |((s + 1 : ℕ) : ℝ) * Real.log ρc| = ((s : ℝ) + 1) * |Real.log ρc| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; push_cast; rfl
    have k6 := abs_le.1 k5.le
    have k7 := abs_le.1 (le_refl |κ|)
    have k8 : 0 ≤ |κ| * s := by positivity
    have k9 : 0 ≤ |A| * s := by positivity
    simp only [hφ]
    rw [hlogQ', abs_le]
    constructor <;> nlinarith [k6.1, k6.2, k7.1, k7.2, abs_nonneg A, abs_nonneg κ,
      mul_nonneg hX0 (by positivity : 0 ≤ (s : ℝ) + 1)]
  obtain ⟨N, hN⟩ := kernel_eventually h0 h1 hC0 hC R hrow
  set Δ : ℕ → ℝ := fun s => Q s - Q' s with hΔ
  have hΔN : ∀ s, N ≤ s → Δ s = 0 := by
    intro s hs
    have h3 := hN s hs
    simp only [hφ, sub_eq_zero] at h3
    have h4 : Q s = Q' s := (Real.log_injOn_pos (hQ'pos s) (hQpos s) h3).symm
    exact sub_eq_zero.2 h4
  -- the inverse transform
  obtain ⟨μ, H⟩ := dualData h0 h1
  haveI := H.prob
  set δ : ℕ → ℝ := fun r => (∑ s ∈ range N, Δ s * ((r.choose s : ℝ) * (-p) ^ (r - s))) /
    (1 - p) ^ (r + 1) with hδ
  have hδW : ∀ s, ∑ r ∈ range (s + 1), δ r * W p r s = Δ s := by
    intro s
    have e1 : ∑ r ∈ range (s + 1), δ r * W p r s = ∑ k ∈ range N, Δ k *
        ∑ r ∈ range (s + 1), (r.choose k : ℝ) * (-p) ^ (r - k) * ((s.choose r : ℝ) * p ^ (s - r)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      rw [W_eq (by simpa [Nat.lt_succ_iff] using hr)]
      simp only [hδ]
      rw [sum_div, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      field_simp
    have e2 : ∀ k, ∑ r ∈ range (s + 1), (r.choose k : ℝ) * (-p) ^ (r - k) *
        ((s.choose r : ℝ) * p ^ (s - r)) = if k = s then 1 else 0 := by
      intro k
      rcases le_or_gt k s with hks | hks
      · have e3 : ∑ r ∈ range (s + 1), (r.choose k : ℝ) * (-p) ^ (r - k) *
            ((s.choose r : ℝ) * p ^ (s - r)) = ∑ j ∈ range (s - k + 1),
            (s.choose k : ℝ) * ((-p) ^ j * p ^ (s - k - j) * ((s - k).choose j : ℝ)) := by
          rw [show s + 1 = k + (s - k + 1) by omega, sum_range_add, sum_eq_zero, zero_add]
          · refine sum_congr rfl fun j hj => ?_
            have := Nat.choose_mul (n := s) (k := k + j) (s := k) (by omega)
            rw [Nat.add_sub_cancel_left] at this ⊢
            have h5 : ((s.choose (k + j) : ℕ) : ℝ) * ((k + j).choose k : ℕ) =
                (s.choose k : ℕ) * ((s - k).choose j : ℕ) := by exact_mod_cast this
            rw [show s - (k + j) = s - k - j by omega]
            linear_combination ((-p) ^ j * p ^ (s - k - j)) * h5
          · intro r hr
            rw [Nat.choose_eq_zero_of_lt (mem_range.1 hr)]; simp
        rw [e3, ← mul_sum, ← add_pow, neg_add_cancel]
        rcases hks.eq_or_lt with rfl | hlt
        · simp
        · rw [zero_pow (by omega), mul_zero, if_neg (by omega)]
      · rw [if_neg (by omega)]
        refine sum_eq_zero fun r hr => ?_
        rw [Nat.choose_eq_zero_of_lt (by have := mem_range.1 hr; omega)]; simp
    rw [e1]
    simp_rw [e2]
    by_cases hs : s < N
    · rw [sum_eq_single s (fun k _ hk => by simp [hk]) (fun h => absurd (mem_range.2 hs) h)]; simp
    · rw [sum_eq_zero fun k hk => by rw [if_neg (by have := mem_range.1 hk; omega), mul_zero],
        hΔN s (by omega)]
  have hPeq : P.pmf = fun r => Bin p μ M ρc r + δ r := tri_inj h1 fun s => by
    simp_rw [add_mul]
    rw [sum_add_distrib, H.Bin_out h1, hδW]
    simp only [hΔ]; rw [add_sub_cancel]; rfl
  -- the scaled sequence
  set e : ℕ → ℝ := fun r => ∫ x, M * (ρc * x * (1 - ρc / p * x) ^ r) ∂μ with he
  have hetend : Tendsto e atTop (𝓝 0) := by
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < x → |1 - ρc / p * x| < 1 := by
      intro x hx hx0
      have a1 : 0 < ρc / p * x := by positivity
      have a2 : ρc / p < 2 := by rw [div_lt_iff₀ h0]; exact hρc2
      have a3 : ρc / p * x ≤ ρc / p := mul_le_of_le_one_right (by positivity) hx.2
      rw [abs_lt]; constructor <;> linarith
    have h3 := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun r x => M * (ρc * x * (1 - ρc / p * x) ^ r)) (f := fun _ => 0) (fun _ => M * ρc)
      (fun r => (by fun_prop : Continuous fun x : ℝ =>
        M * (ρc * x * (1 - ρc / p * x) ^ r)).aestronglyMeasurable) (integrable_const _)
      (fun r => by
        filter_upwards [H.supp] with x hx
        have a1 : |1 - ρc / p * x| ≤ 1 := by
          rcases hx.1.eq_or_lt with h | h
          · rw [← h]; simp
          · exact (hpt x hx h).le
        have a2 : |(1 - ρc / p * x) ^ r| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) a1
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos κ),
          abs_of_nonneg (mul_nonneg hρc0.le hx.1)]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos κ).le
        calc ρc * x * |(1 - ρc / p * x) ^ r| ≤ ρc * 1 * 1 := by
              apply mul_le_mul _ a2 (abs_nonneg _) (by linarith)
              exact mul_le_mul_of_nonneg_left hx.2 hρc0.le
          _ = ρc := by ring)
      (by
        filter_upwards [H.supp] with x hx
        rcases hx.1.eq_or_lt with h | h
        · rw [← h]; simp
        · have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hpt x hx h)).const_mul (M * (ρc * x))
          rw [mul_zero] at this
          exact this.congr fun r => by ring)
    simpa using h3
  set G : Polynomial ℝ := ∑ s ∈ range N, Polynomial.C (Δ s * ((-p) ^ s)⁻¹ / (s.factorial : ℝ)) *
    descPochhammer ℝ s with hG
  have hGe : ∀ r : ℕ, G.eval (r : ℝ) = ∑ s ∈ range N, Δ s * ((-p) ^ s)⁻¹ * (r.choose s : ℝ) := by
    intro r
    rw [hG, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun s _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    have : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
    push_cast; field_simp
  have hnp : (-p) ≠ 0 := by linarith [h0]
  have hscaled : ∀ r : ℕ, (1 - p) ^ (r + 1) * P.pmf r = (-p) ^ r * (e r + G.eval (r : ℝ)) := by
    intro r
    rw [hPeq, hGe]
    simp only [he, hδ]
    rw [mul_add, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ hq.ne')]
    congr 1
    · unfold Bin
      rw [← mul_assoc, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have a1 : (-p) ^ r * (1 - ρc / p * x) ^ r = (ρc * x - p) ^ r := by
        rw [← mul_pow]; congr 1; field_simp; ring
      simp only [div_pow]
      rw [← a1, pow_succ]; field_simp
    · rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rcases le_or_gt s r with hs | hs
      · have : (-p) ^ r = (-p) ^ (r - s) * (-p) ^ s := by rw [← pow_add]; congr 1; omega
        have h5 : (-p) ^ s ≠ 0 := pow_ne_zero _ hnp
        rw [this]; field_simp
      · rw [Nat.choose_eq_zero_of_lt hs]; simp
  have hG0 : G = 0 := by
    apply poly_alternate hetend
    · intro k
      have h3 := hscaled (2 * k)
      have h4 : 0 ≤ (1 - p) ^ (2 * k + 1) * P.pmf (2 * k) := mul_nonneg (by positivity) (P.nonneg _)
      rw [h3, Even.neg_pow ⟨k, by ring⟩] at h4
      exact nonneg_of_mul_nonneg_right h4 (by positivity)
    · intro k
      have h3 := hscaled (2 * k + 1)
      have h4 : 0 ≤ (1 - p) ^ (2 * k + 1 + 1) * P.pmf (2 * k + 1) :=
        mul_nonneg (by positivity) (P.nonneg _)
      rw [h3, Odd.neg_pow ⟨k, rfl⟩] at h4
      have h5 : 0 < p ^ (2 * k + 1) := by positivity
      by_contra h6
      push_neg at h6
      have := mul_pos h5 h6
      linarith
  have hΔ0 : ∀ s, Δ s = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      by_cases hs : s < N
      · have h3 := hGe s
        rw [hG0, Polynomial.eval_zero, sum_eq_single s] at h3
        · rw [Nat.choose_self, Nat.cast_one, mul_one] at h3
          exact (mul_eq_zero.1 h3.symm).resolve_right (inv_ne_zero (pow_ne_zero _ hnp))
        · intro k _ hk
          rcases lt_or_gt_of_ne hk with h | h
          · rw [ih k h]; simp
          · rw [Nat.choose_eq_zero_of_lt h]; simp
        · intro h; exact absurd (mem_range.2 hs) h
      · exact hΔN s (by omega)
  have hQQ : HasSum Q' 1 := by
    have : Q = Q' := funext fun s => sub_eq_zero.1 (hΔ0 s)
    rw [← this]; exact hQsum
  have hroot := (exists_unique_root h0 h1 κ).unique ⟨⟨hρc0, hρc1⟩, hQQ⟩ ⟨⟨hρ0, hρ1⟩, hQ⟩
  have h3 := strict_loose h0 h1 hκ hρ0 hQ h2
  rw [← hroot, hρcl] at h3
  have : -(-(1 - p) * c) / (1 - p) = c := by field_simp
  rw [this] at h3
  exact lt_irrefl _ h3

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
