import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AdaptiveRegimes
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorTVIntegral
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingMaximum

/-! Theorem 5(1): Critical TV-floor scaling at `δ = 1 - a`:
  - Leading scaling (eq. 14): `log M* ~ (√2 D h / √χ) √(n / log n)`
  - Refined equation (eq. 15): with `y = (log M*) / D`,
    `h² n / (χ y²) - (log y - 5 log log y + 2 log (h √a / (c √(2 π)))) → 0`. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

/-- Reference leading scale `u₀(n) = (√2 h / √χ) √(n / log n)`. -/
def floorCritU0 (h χ : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt 2 * h / Real.sqrt χ) * Real.sqrt ((n : ℝ) / Real.log n)

private lemma tendsto_floorCritU0 {h χ : ℝ} (hh : 0 < h) (hχ : 0 < χ) :
    Tendsto (fun n => floorCritU0 h χ n) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h1.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) hn0
  have hinv : Tendsto (fun n : ℕ => (n : ℝ) / Real.log n) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp h2).congr (fun n => by simp [inv_div])
  exact (Real.tendsto_sqrt_atTop.comp hinv).const_mul_atTop (by positivity)

/-- For any `h > 0, χ > 0` and any `K : ℝ`, eventually there exists a unique `u > exp 5`
solving `floorCritF h χ n u = K`, and `u / floorCritU0 h χ n → 1`. -/
private lemma floorCritF_solve {h χ : ℝ} (hh : 0 < h) (hχ : 0 < χ) (K : ℝ) :
    ∃ u : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, Real.exp 5 < u n ∧ floorCritF h χ n (u n) = K) ∧
      Tendsto (fun n => u n / floorCritU0 h χ n) atTop (𝓝 1) := by
  have hlog_tend : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_div : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    exact h0.comp hlog_tend
  have hu0_tend := tendsto_floorCritU0 hh hχ
  have hbracket : ∀ θ : ℝ, 0 < θ → θ < 1 / 2 →
      ∀ᶠ n : ℕ in atTop,
        Real.exp 5 < (1 - θ) * floorCritU0 h χ n ∧
        floorCritF h χ n ((1 + θ) * floorCritU0 h χ n) < K ∧
        K < floorCritF h χ n ((1 - θ) * floorCritU0 h χ n) := by
    intro θ hθ0 hθ1
    have h1m : 0 < 1 - θ := by linarith
    have h1p : 0 < 1 + θ := by linarith
    have hcoeff_lo : 0 < 1 / (2 * (1 - θ) ^ 2) - 1 / 2 := by
      rw [sub_pos, div_lt_div_iff₀ two_pos (by positivity)]; nlinarith
    have hcoeff_hi : 0 < 1 / 2 - 1 / (2 * (1 + θ) ^ 2) := by
      rw [sub_pos, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    have hratio_fn : ∀ α : ℝ, 0 < α →
        Tendsto (fun n : ℕ => floorCritF h χ n (α * floorCritU0 h χ n) / Real.log n)
          atTop (𝓝 (1 / (2 * α ^ 2) - 1 / 2)) := by
      intro α hα
      let Cα := α * Real.sqrt 2 * h / Real.sqrt χ
      have hCα : 0 < Cα := by unfold Cα; positivity
      have hterm1 : ∀ᶠ n : ℕ in atTop,
          h ^ 2 * (n : ℝ) / (χ * (α * floorCritU0 h χ n) ^ 2) / Real.log n = 1 / (2 * α ^ 2) := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        unfold floorCritU0
        rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt hχ.le, Real.sq_sqrt (div_nonneg hn0.le hlog0.le)]
        field_simp [hh.ne', hχ.ne', hα.ne', hn0.ne', hlog0.ne']
      have hterm2 : Tendsto (fun n : ℕ => Real.log (α * floorCritU0 h χ n) / Real.log n) atTop (𝓝 (1 / 2)) := by
        have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - (1 / 2) * (Real.log (Real.log n) / Real.log n) +
            Real.log Cα / Real.log n) atTop (𝓝 (1 / 2 - 1 / 2 * 0 + 0)) := by
          refine (tendsto_const_nhds.sub (hloglog_div.const_mul (1 / 2))).add ?_
          exact tendsto_const_nhds.div_atTop hlog_tend
        rw [mul_zero, sub_zero, add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have heq : α * floorCritU0 h χ n = Cα * Real.sqrt ((n : ℝ) / Real.log n) := by
          unfold floorCritU0 Cα; ring
        rw [heq, Real.log_mul hCα.ne' (Real.sqrt_pos.mpr (div_pos hn0 hlog0)).ne',
          Real.log_sqrt (div_nonneg hn0.le hlog0.le), Real.log_div hn0.ne' hlog0.ne']
        field_simp [hlog0.ne']; ring
      have hterm3 : Tendsto (fun n : ℕ => 5 * Real.log (Real.log (α * floorCritU0 h χ n)) / Real.log n) atTop (𝓝 0) := by
        have hupper : ∀ᶠ n : ℕ in atTop,
            0 ≤ 5 * Real.log (Real.log (α * floorCritU0 h χ n)) / Real.log n ∧
            5 * Real.log (Real.log (α * floorCritU0 h χ n)) / Real.log n ≤
              5 * (Real.log (Real.log n) / Real.log n) := by
          filter_upwards [hterm2.eventually (eventually_lt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
            hterm2.eventually (eventually_gt_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
            hlog_tend.eventually (eventually_gt_atTop (4 : ℝ))] with n hlt hgt hlog4
          have hlog0 : 0 < Real.log n := by linarith
          have h1 : 1 < Real.log (α * floorCritU0 h χ n) := by
            have := (lt_div_iff₀ hlog0).mp hgt; linarith
          have h2 : Real.log (α * floorCritU0 h χ n) ≤ Real.log n :=
            le_of_lt ((div_lt_one hlog0).mp hlt)
          constructor
          · exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg h1.le)) hlog0.le
          · rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) h2) hlog0.le) (by norm_num)
        refine squeeze_zero' (hupper.mono fun _ hn => hn.1) (hupper.mono fun _ hn => hn.2) ?_
        simpa using hloglog_div.const_mul 5
      have hcomb := ((tendsto_const_nhds (x := 1 / (2 * α ^ 2))).sub hterm2).add hterm3
      rw [add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hterm1] with n hn
      unfold floorCritF
      rw [add_div, sub_div, hn]
    have hlo_div := hratio_fn (1 - θ) h1m
    have hhi_div := hratio_fn (1 + θ) h1p
    filter_upwards [hu0_tend.eventually (eventually_gt_atTop (Real.exp 5 / (1 - θ))),
      hlo_div.eventually (eventually_gt_nhds (by linarith : (1 / (2 * (1 - θ) ^ 2) - 1 / 2) / 2 < 1 / (2 * (1 - θ) ^ 2) - 1 / 2)),
      hhi_div.eventually (eventually_lt_nhds (by linarith : 1 / (2 * (1 + θ) ^ 2) - 1 / 2 < (1 / (2 * (1 + θ) ^ 2) - 1 / 2) / 2)),
      hlog_tend.eventually (eventually_gt_atTop (max (2 * (|K| + 1) / (1 / (2 * (1 - θ) ^ 2) - 1 / 2))
        (2 * (|K| + 1) / (1 / 2 - 1 / (2 * (1 + θ) ^ 2)))))]
      with n hu0_big hlo_n hhi_n hlog_big
    have hlog0 : 0 < Real.log n := lt_of_le_of_lt (by positivity) (lt_of_le_of_lt (le_max_left _ _) hlog_big)
    refine ⟨by have := (div_lt_iff₀ h1m).mp hu0_big; linarith, ?_, ?_⟩
    · have h1 : floorCritF h χ n ((1 + θ) * floorCritU0 h χ n) <
          ((1 / (2 * (1 + θ) ^ 2) - 1 / 2) / 2) * Real.log n := (div_lt_iff₀ hlog0).mp hhi_n
      have h2 : 2 * (|K| + 1) / (1 / 2 - 1 / (2 * (1 + θ) ^ 2)) < Real.log n :=
        lt_of_le_of_lt (le_max_right _ _) hlog_big
      have h3 := (div_lt_iff₀ hcoeff_hi).mp h2
      linarith [neg_abs_le K]
    · have h1 : ((1 / (2 * (1 - θ) ^ 2) - 1 / 2) / 2) * Real.log n <
          floorCritF h χ n ((1 - θ) * floorCritU0 h χ n) := (lt_div_iff₀ hlog0).mp hlo_n
      have h2 : 2 * (|K| + 1) / (1 / (2 * (1 - θ) ^ 2) - 1 / 2) < Real.log n :=
        lt_of_le_of_lt (le_max_left _ _) hlog_big
      have h3 := (div_lt_iff₀ hcoeff_lo).mp h2
      linarith [le_abs_self K]
  let P (n : ℕ) (x : ℝ) : Prop := Real.exp 5 < x ∧ floorCritF h χ n x = K
  have hex : ∀ᶠ n : ℕ in atTop, ∃ x, P n x := by
    filter_upwards [hbracket (1 / 4) (by norm_num) (by norm_num)] with n ⟨hexp, hhi, hlo⟩
    have hle : (1 - (1 / 4 : ℝ)) * floorCritU0 h χ n ≤ (1 + (1 / 4 : ℝ)) * floorCritU0 h χ n := by
      have hu0_pos : 0 < floorCritU0 h χ n := by linarith [Real.exp_pos 5]
      linarith
    have hcont : ContinuousOn (floorCritF h χ n) (Set.Icc ((1 - (1 / 4 : ℝ)) * floorCritU0 h χ n)
        ((1 + (1 / 4 : ℝ)) * floorCritU0 h χ n)) := fun x hx =>
      (hasDerivAt_floorCritF hχ (hexp.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨x, hxIcc, hxK⟩ := intermediate_value_Icc' hle hcont ⟨hhi.le, hlo.le⟩
    exact ⟨x, hexp.trans_le hxIcc.1, hxK⟩
  let u (n : ℕ) : ℝ := if h : ∃ x, P n x then Classical.choose h else Real.exp 6
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [hex] with n hn
    simp only [u, dif_pos hn]
    exact Classical.choose_spec hn
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let θ := min (ε / 2) (1 / 4)
    have hθ0 : 0 < θ := lt_min (half_pos hε) (by norm_num)
    have hθ1 : θ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hex.and (hbracket θ hθ0 hθ1))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hPn, hexp, hhi, hlo⟩ := hN n hn
    have hu_spec : Real.exp 5 < u n ∧ floorCritF h χ n (u n) = K := by
      simp only [u, dite_eq_left hPn]; exact Classical.choose_spec hPn
    have hu0_pos : 0 < floorCritU0 h χ n := by
      have : 0 < 1 - θ := by linarith
      nlinarith [Real.exp_pos 5]
    have hanti := floorCritF_strictAnti (h := h) (n := n) hχ
    have hu_gt : (1 - θ) * floorCritU0 h χ n < u n := by
      by_contra hle; push Not at hle
      have h1 : floorCritF h χ n ((1 - θ) * floorCritU0 h χ n) ≤ floorCritF h χ n (u n) :=
        hanti.antitoneOn (Set.mem_Ioi.mpr hu_spec.1) (Set.mem_Ioi.mpr hexp) hle
      linarith [hu_spec.2]
    have hu_lt : u n < (1 + θ) * floorCritU0 h χ n := by
      by_contra hge; push Not at hge
      have h1 : floorCritF h χ n (u n) ≤ floorCritF h χ n ((1 + θ) * floorCritU0 h χ n) :=
        hanti.antitoneOn (Set.mem_Ioi.mpr (by nlinarith [hexp, hu0_pos, hθ0])) (Set.mem_Ioi.mpr hu_spec.1) hge
      linarith [hu_spec.2]
    rw [Real.dist_eq, abs_lt]
    have hdiv1 : 1 - θ < u n / floorCritU0 h χ n := (lt_div_iff₀ hu0_pos).mpr hu_gt
    have hdiv2 : u n / floorCritU0 h χ n < 1 + θ := (div_lt_iff₀ hu0_pos).mpr hu_lt
    have hθe : θ < ε := (min_le_left _ _).trans_lt (by linarith)
    constructor <;> linarith

/-- Perturbation bound: if `u n / floorCritU0 h χ n → 1` and `|y n - u n| ≤ C * √(u n)` eventually,
then `floorCritF h χ n (y n) - floorCritF h χ n (u n) → 0`. -/
private lemma floorCritF_perturb {h χ C : ℝ} (hh : 0 < h) (hχ : 0 < χ) (hC : 0 ≤ C)
    {u y : ℕ → ℝ} (hu : Tendsto (fun n => u n / floorCritU0 h χ n) atTop (𝓝 1))
    (hdiff : ∀ᶠ n : ℕ in atTop, |y n - u n| ≤ C * Real.sqrt (u n)) :
    Tendsto (fun n => floorCritF h χ n (y n) - floorCritF h χ n (u n)) atTop (𝓝 0) := by
  have hlog_tend : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu0_tend := tendsto_floorCritU0 hh hχ
  have hlog_div_sqrt_u0 : Tendsto (fun n : ℕ => Real.log n / Real.sqrt (floorCritU0 h χ n)) atTop (𝓝 0) := by
    have hbound : ∀ᶠ n : ℕ in atTop,
        0 ≤ Real.log n / Real.sqrt (floorCritU0 h χ n) ∧
        Real.log n / Real.sqrt (floorCritU0 h χ n) ≤
          (1 / Real.sqrt (Real.sqrt 2 * h / Real.sqrt χ)) *
            ((Real.log n) ^ (5 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hu0_pos : 0 < floorCritU0 h χ n := by unfold floorCritU0; positivity
      constructor
      · positivity
      · apply le_of_eq
        unfold floorCritU0
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) / Real.log n),
          Real.sqrt_eq_rpow (((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul (div_nonneg hn0.le hlog0.le),
          show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
          Real.div_rpow hn0.le hlog0.le]
        have h54 : Real.log n * (Real.log n) ^ (1 / 4 : ℝ) = (Real.log n) ^ (5 / 4 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (Real.log n)]
          rw [← Real.rpow_add hlog0]; norm_num
        rw [← h54]
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.sqrt 2 * h / Real.sqrt χ)).ne',
          (Real.rpow_pos_of_pos hn0 _).ne', (Real.rpow_pos_of_pos hlog0 _).ne']
    have hlim0 : Tendsto (fun n : ℕ => (Real.log n) ^ (5 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
      have h2 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 4)).continuousAt.tendsto.comp h1
      rw [Real.zero_rpow (by norm_num)] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      dsimp only [Function.comp_apply]
      rw [Real.div_rpow hlog0.le (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le]
      norm_num
    refine squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) ?_
    simpa using hlim0.const_mul (1 / Real.sqrt (Real.sqrt 2 * h / Real.sqrt χ))
  have hbound : ∀ᶠ n : ℕ in atTop,
      |floorCritF h χ n (y n) - floorCritF h χ n (u n)| ≤
        (68 * Real.sqrt 2 * C) * (Real.log n / Real.sqrt (floorCritU0 h χ n)) := by
    filter_upwards [hu.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hu.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)),
      hu0_tend.eventually (eventually_gt_atTop (max (4 * Real.exp 5) (32 * C ^ 2 + 4))),
      hlog_tend.eventually (eventually_ge_atTop (1 : ℝ)), hdiff, eventually_ge_atTop 2]
      with n hulo huhi hu0_big hlog1 hdn hn2
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hu0_pos : 0 < floorCritU0 h χ n := by
      have := lt_of_le_of_lt (le_max_left _ _) hu0_big
      linarith [Real.exp_pos 5]
    have hu_lo : floorCritU0 h χ n / 2 < u n := by have := (lt_div_iff₀ hu0_pos).mp hulo; linarith
    have hu_hi : u n < 2 * floorCritU0 h χ n := by have := (div_lt_iff₀ hu0_pos).mp huhi; linarith
    have hsqrt_small : C * Real.sqrt (u n) ≤ floorCritU0 h χ n / 4 := by
      have h1 : 32 * C ^ 2 ≤ floorCritU0 h χ n := by
        have := lt_of_le_of_lt (le_max_right _ _) hu0_big; linarith
      have h2 : (C * Real.sqrt (u n)) ^ 2 ≤ (floorCritU0 h χ n / 4) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith [hu_hi, h1, hu0_pos, sq_nonneg C]
      nlinarith [sq_nonneg (floorCritU0 h χ n / 4 - C * Real.sqrt (u n)), h2,
        mul_nonneg hC (Real.sqrt_nonneg (u n)), hu0_pos]
    have hmin_lo : floorCritU0 h χ n / 4 ≤ min (y n) (u n) :=
      le_min (by linarith [(abs_le.mp hdn).1]) (by linarith)
    have hexp_lo : Real.exp 5 < min (y n) (u n) := by
      have := lt_of_le_of_lt (le_max_left _ _) hu0_big; linarith
    have hderiv_bound (ξ : ℝ) (hξ : min (y n) (u n) ≤ ξ) :
        |-(2 * h ^ 2 * (n : ℝ) / (χ * ξ ^ 3)) - (1 - 5 / Real.log ξ) / ξ| ≤
        (68 * Real.log n) / floorCritU0 h χ n := by
      have hξ_lo : floorCritU0 h χ n / 4 ≤ ξ := hmin_lo.trans hξ
      have hξ_pos : 0 < ξ := by linarith
      have hlog5 : 5 < Real.log ξ := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) (hexp_lo.trans_le hξ)
      have h1 : |-(2 * h ^ 2 * (n : ℝ) / (χ * ξ ^ 3))| ≤ 64 * Real.log n / floorCritU0 h χ n := by
        rw [abs_neg, abs_of_pos (by positivity)]
        have hu0_sq : h ^ 2 * (n : ℝ) / (χ * (floorCritU0 h χ n) ^ 2) = Real.log n / 2 := by
          unfold floorCritU0
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt hχ.le, Real.sq_sqrt (div_nonneg hn0.le (by linarith))]
          field_simp [hh.ne', hχ.ne', hn0.ne', (by linarith : (0 : ℝ) < Real.log n).ne']
        have hξ3 : (floorCritU0 h χ n / 4) ^ 3 ≤ ξ ^ 3 := pow_le_pow_left₀ (by positivity) hξ_lo 3
        calc
          2 * h ^ 2 * (n : ℝ) / (χ * ξ ^ 3)
              ≤ 2 * h ^ 2 * (n : ℝ) / (χ * (floorCritU0 h χ n / 4) ^ 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hξ3 hχ.le)
          _ = 128 * (h ^ 2 * (n : ℝ) / (χ * (floorCritU0 h χ n) ^ 2)) / floorCritU0 h χ n := by
            field_simp [hχ.ne', hu0_pos.ne']; ring
          _ = 64 * Real.log n / floorCritU0 h χ n := by rw [hu0_sq]; ring
      have h2 : |(1 - 5 / Real.log ξ) / ξ| ≤ 4 * Real.log n / floorCritU0 h χ n := by
        have hpos1 : 0 < 1 - 5 / Real.log ξ := by rw [sub_pos, div_lt_one (by linarith)]; exact hlog5
        have hle1 : 1 - 5 / Real.log ξ ≤ 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 5) (by linarith : 0 < Real.log ξ)]
        rw [abs_div, abs_of_pos hpos1, abs_of_pos hξ_pos]
        calc
          (1 - 5 / Real.log ξ) / ξ ≤ 1 / (floorCritU0 h χ n / 4) :=
            div_le_div₀ zero_le_one hle1 (by positivity) hξ_lo
          _ = 4 / floorCritU0 h χ n := by ring
          _ ≤ 4 * Real.log n / floorCritU0 h χ n :=
            div_le_div_of_nonneg_right (by linarith) hu0_pos.le
      have htri := (abs_sub _ _).trans (add_le_add h1 h2)
      linarith [show 64 * Real.log n / floorCritU0 h χ n + 4 * Real.log n / floorCritU0 h χ n =
        68 * Real.log n / floorCritU0 h χ n by ring]
    -- Apply MVT on `y n` vs `u n`
    have hmvt : |floorCritF h χ n (y n) - floorCritF h χ n (u n)| ≤
        ((68 * Real.log n) / floorCritU0 h χ n) * |y n - u n| := by
      rcases eq_or_ne (y n) (u n) with heq | hne
      · simp [heq]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (floorCritF h χ n)
          (fun x => -(2 * h ^ 2 * (n : ℝ) / (χ * x ^ 3)) - (1 - 5 / Real.log x) / x) hlt
          (fun x hx => (hasDerivAt_floorCritF hχ (hexp_lo.trans_le (le_trans (min_le_left _ _) hx.1))).continuousAt.continuousWithinAt)
          (fun x hx => hasDerivAt_floorCritF hχ (hexp_lo.trans (lt_of_le_of_lt (min_le_left _ _) hx.1)))
        have heq_s : floorCritF h χ n (u n) - floorCritF h χ n (y n) =
            (-(2 * h ^ 2 * (n : ℝ) / (χ * ξ ^ 3)) - (1 - 5 / Real.log ξ) / ξ) * (u n - y n) := by
          have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl; linarith
        rw [abs_sub_comm (floorCritF h χ n (y n)), heq_s, abs_mul, abs_sub_comm (u n)]
        exact mul_le_mul_of_nonneg_right (hderiv_bound ξ ((min_le_left _ _).trans hξ.1.le)) (abs_nonneg _)
      · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (floorCritF h χ n)
          (fun x => -(2 * h ^ 2 * (n : ℝ) / (χ * x ^ 3)) - (1 - 5 / Real.log x) / x) hgt
          (fun x hx => (hasDerivAt_floorCritF hχ (hexp_lo.trans_le (le_trans (min_le_right _ _) hx.1))).continuousAt.continuousWithinAt)
          (fun x hx => hasDerivAt_floorCritF hχ (hexp_lo.trans (lt_of_le_of_lt (min_le_right _ _) hx.1)))
        have heq_s : floorCritF h χ n (y n) - floorCritF h χ n (u n) =
            (-(2 * h ^ 2 * (n : ℝ) / (χ * ξ ^ 3)) - (1 - 5 / Real.log ξ) / ξ) * (y n - u n) := by
          have := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hsl; linarith
        rw [heq_s, abs_mul]
        exact mul_le_mul_of_nonneg_right (hderiv_bound ξ ((min_le_right _ _).trans hξ.1.le)) (abs_nonneg _)
    have hsqrt_u : Real.sqrt (u n) ≤ Real.sqrt 2 * Real.sqrt (floorCritU0 h χ n) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt hu_hi.le
    calc
      |floorCritF h χ n (y n) - floorCritF h χ n (u n)|
          ≤ ((68 * Real.log n) / floorCritU0 h χ n) * (C * Real.sqrt (u n)) :=
        hmvt.trans (mul_le_mul_of_nonneg_left hdn (by positivity))
      _ ≤ ((68 * Real.log n) / floorCritU0 h χ n) * (C * (Real.sqrt 2 * Real.sqrt (floorCritU0 h χ n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_u hC) (by positivity)
      _ = (68 * Real.sqrt 2 * C) * (Real.log n / Real.sqrt (floorCritU0 h χ n)) := by
        have hsq : Real.sqrt (floorCritU0 h χ n) * Real.sqrt (floorCritU0 h χ n) = floorCritU0 h χ n :=
          Real.mul_self_sqrt hu0_pos.le
        field_simp [hu0_pos.ne', (Real.sqrt_pos.mpr hu0_pos).ne']
        nlinarith [hsq]
  have hlim0 : Tendsto (fun n => |floorCritF h χ n (y n) - floorCritF h χ n (u n)|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound
      (by simpa using hlog_div_sqrt_u0.const_mul (68 * Real.sqrt 2 * C))
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hlim0

/-- Strict monotonicity of `x ↦ floorTVH (x √χ / √n) (floorSelf b W x)` on `(exp 2, ∞)`. -/
private lemma floorTV_floorSelf_strictMono {b W χ : ℝ} {n : ℕ} (hW : 0 < W) (hχ : 0 < χ) (hn : 0 < n) :
    StrictMonoOn (fun x => floorTVH (x * Real.sqrt χ / Real.sqrt n) (floorSelf b W x))
      (Set.Ioi (Real.exp 2)) := by
  intro x hx y hy hxy
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx0 : 0 < x := (Real.exp_pos 2).trans hx
  have hy0 : 0 < y := (Real.exp_pos 2).trans hy
  have hsx : 0 < x * Real.sqrt χ / Real.sqrt n := by positivity
  have hsy : 0 < y * Real.sqrt χ / Real.sqrt n := by positivity
  have hs_lt : x * Real.sqrt χ / Real.sqrt n < y * Real.sqrt χ / Real.sqrt n :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy (Real.sqrt_pos.mpr hχ)) (Real.sqrt_pos.mpr hn0)
  -- `x ↦ log x / √x` is strictly decreasing on `(exp 2, ∞)`
  have hanti_log : StrictAntiOn (fun u => Real.log u / Real.sqrt u) (Set.Ioi (Real.exp 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi (Real.exp 2))
    · intro u hu
      have hu0 : 0 < u := (Real.exp_pos 2).trans hu
      exact ((Real.continuousAt_log hu0.ne').div (Real.continuous_sqrt.continuousAt) (Real.sqrt_pos.mpr hu0).ne').continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      have hu0 : 0 < u := (Real.exp_pos 2).trans hu
      have hlog2 : 2 < Real.log u := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hu
      have hd1 : HasDerivAt (fun x => Real.log x) u⁻¹ u := Real.hasDerivAt_log hu0.ne'
      have hd2 : HasDerivAt (fun x => Real.sqrt x) (1 / (2 * Real.sqrt u)) u := by
        simpa [one_div] using Real.hasDerivAt_sqrt hu0.ne'
      have hd := hd1.div hd2 (Real.sqrt_pos.mpr hu0).ne'
      change deriv ((fun x => Real.log x) / (fun x => Real.sqrt x)) u < 0
      rw [hd.deriv]
      have hnum : u⁻¹ * Real.sqrt u - Real.log u * (1 / (2 * Real.sqrt u)) =
          (2 - Real.log u) / (2 * Real.sqrt u) := by
        field_simp [hu0.ne', (Real.sqrt_pos.mpr hu0).ne']
        rw [Real.sq_sqrt hu0.le]; ring
      rw [hnum]
      exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by positivity))
        (pow_pos (Real.sqrt_pos.mpr hu0) 2)
  have hlog_lt : Real.log y / Real.sqrt y < Real.log x / Real.sqrt x := hanti_log hx hy hxy
  have hmono_cdf : Monotone stdNormalCDF := monotone_of_deriv_nonneg
    (fun u => (hasDerivAt_stdNormalCDF u).differentiableAt)
    (fun u => by rw [(hasDerivAt_stdNormalCDF u).deriv]; exact (stdNormalPDF_pos u).le)
  have hr_le : floorSelf b W y ≤ floorSelf b W x := by
    unfold floorSelf
    apply hmono_cdf
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg W)
    linarith [show Real.log y / (2 * Real.sqrt y) = (Real.log y / Real.sqrt y) / 2 by ring,
      show Real.log x / (2 * Real.sqrt x) = (Real.log x / Real.sqrt x) / 2 by ring]
  have hry_pos : 0 < floorSelf b W y := (multiTesting_range _).1
  have hrx_pos : 0 < floorSelf b W x := (multiTesting_range _).1
  have hry_lt1 : floorSelf b W y < 1 := (multiTesting_range _).2
  have h1 : floorTVH (x * Real.sqrt χ / Real.sqrt n) (floorSelf b W x) ≤
      floorTVH (x * Real.sqrt χ / Real.sqrt n) (floorSelf b W y) := by
    rcases eq_or_lt_of_le hr_le with heq | hlt
    · rw [heq]
    · exact (floorTVH_strictAnti_r hsx (Set.mem_Ioi.mpr hry_pos) (Set.mem_Ioi.mpr hrx_pos) hlt).le
  have h2 : floorTVH (x * Real.sqrt χ / Real.sqrt n) (floorSelf b W y) <
      floorTVH (y * Real.sqrt χ / Real.sqrt n) (floorSelf b W y) :=
    floorTVH_strictMono hry_pos hry_lt1 (Set.mem_Ici.mpr hsx.le) (Set.mem_Ici.mpr hsy.le) hs_lt
  exact h1.trans_lt h2

set_option maxHeartbeats 1600000 in
/-- Exact critical-ratio limit: along a solution `u n` of `floorCritF h χ n (u n) = K`,
`(floorTVH s_n r_n - (1 - r_n)) / (r_n - a) → (h √a / (c √(2 π))) * exp (-K / 2)`. -/
private lemma floorTV_crit_ratio_tendsto {b W χ K : ℝ} (hW : 0 < W) (hχ : 0 < χ)
    {u : ℕ → ℝ}
    (hsol : ∀ᶠ n : ℕ in atTop, Real.exp 5 < u n ∧
      floorCritF (-Real.log (stdNormalCDF (b / Real.sqrt W))) χ n (u n) = K)
    (hu0 : Tendsto (fun n => u n / floorCritU0 (-Real.log (stdNormalCDF (b / Real.sqrt W))) χ n) atTop (𝓝 1)) :
    let a := stdNormalCDF (b / Real.sqrt W)
    let h := -Real.log a
    let c := stdNormalPDF (b / Real.sqrt W) / (2 * Real.sqrt W)
    Tendsto (fun n : ℕ =>
      (floorTVH (u n * Real.sqrt χ / Real.sqrt n) (floorSelf b W (u n)) - (1 - floorSelf b W (u n))) /
        (floorSelf b W (u n) - a))
      atTop (𝓝 ((h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))) * Real.exp (-K / 2))) := by
  intro a h c
  have ha0 : 0 < a := (multiTesting_range _).1
  have ha1 : a < 1 := (multiTesting_range _).2
  have hh : 0 < h := neg_pos.mpr (Real.log_neg ha0 ha1)
  have hc0 : 0 < c := div_pos (stdNormalPDF_pos _) (by positivity)
  have hu0_tend := tendsto_floorCritU0 hh hχ
  have hu_tend : Tendsto u atTop atTop := by
    have hmul := Tendsto.pos_mul_atTop zero_lt_one hu0 hu0_tend
    refine hmul.congr' ?_
    filter_upwards [hu0_tend.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  -- `s n = u n * √χ / √n → 0`, and `h² / s n² = log (u n) - 5 log log (u n) + K`
  let s (n : ℕ) := u n * Real.sqrt χ / Real.sqrt n
  let r (n : ℕ) := floorSelf b W (u n)
  let hr (n : ℕ) := -Real.log (r n)
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    have hlog_tend : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => (u n / floorCritU0 h χ n) * (Real.sqrt 2 * h / Real.sqrt (Real.log n)))
        atTop (𝓝 (1 * 0)) :=
      hu0.mul (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog_tend))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    unfold s floorCritU0
    rw [Real.sqrt_div hn0.le]
    field_simp [hh.ne', hχ.ne', (Real.sqrt_pos.mpr hχ).ne', (Real.sqrt_pos.mpr hn0).ne',
      (Real.sqrt_pos.mpr hlog0).ne']
  -- `(r n - a) / (c * log (u n) / √(u n)) → 1`
  have hr_asymp : Tendsto (fun n => (r n - a) / (c * Real.log (u n) / Real.sqrt (u n))) atTop (𝓝 1) := by
    have hlog_div_sqrt : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _; rw [Real.sqrt_eq_rpow]
    have hrem : Tendsto (fun n => |r n - a - c * Real.log (u n) / Real.sqrt (u n)| /
        (c * Real.log (u n) / Real.sqrt (u n))) atTop (𝓝 0) := by
      have hle : ∀ᶠ n : ℕ in atTop,
          0 ≤ |r n - a - c * Real.log (u n) / Real.sqrt (u n)| / (c * Real.log (u n) / Real.sqrt (u n)) ∧
          |r n - a - c * Real.log (u n) / Real.sqrt (u n)| / (c * Real.log (u n) / Real.sqrt (u n)) ≤
            (1 / (4 * W * c)) * (Real.log (u n) / Real.sqrt (u n)) := by
        filter_upwards [hu_tend.eventually (eventually_gt_atTop (Real.exp 1))] with n hn
        have hu1 : 1 ≤ u n := le_of_lt ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hn)
        have hu0' : 0 < u n := zero_lt_one.trans_le hu1
        have hlog1 : 1 < Real.log (u n) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hn
        have hself : |r n - a - c * Real.log (u n) / Real.sqrt (u n)| ≤ (Real.log (u n)) ^ 2 / (4 * W * u n) := by
          have h0 := floorSelf_expand (b := b) hW hu1
          rwa [show floorSelf b W (u n) - (stdNormalCDF (b / Real.sqrt W) +
            stdNormalPDF (b / Real.sqrt W) / (2 * Real.sqrt W) * (Real.log (u n) / Real.sqrt (u n))) =
            r n - a - c * Real.log (u n) / Real.sqrt (u n) by unfold r a c; ring] at h0
        constructor
        · positivity
        · calc
            |r n - a - c * Real.log (u n) / Real.sqrt (u n)| / (c * Real.log (u n) / Real.sqrt (u n))
                ≤ ((Real.log (u n)) ^ 2 / (4 * W * u n)) / (c * Real.log (u n) / Real.sqrt (u n)) :=
              div_le_div_of_nonneg_right hself (by positivity)
            _ = (1 / (4 * W * c)) * (Real.log (u n) / Real.sqrt (u n)) := by
              have hsq : Real.sqrt (u n) * Real.sqrt (u n) = u n := Real.mul_self_sqrt hu0'.le
              field_simp [hW.ne', hc0.ne', hu0'.ne', (by linarith : 0 < Real.log (u n)).ne',
                (Real.sqrt_pos.mpr hu0').ne']
              nlinarith [hsq]
      exact squeeze_zero' (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
        (by simpa using (hlog_div_sqrt.comp hu_tend).const_mul (1 / (4 * W * c)))
    have hsub : Tendsto (fun n => (r n - a) / (c * Real.log (u n) / Real.sqrt (u n)) - 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine hrem.congr' ?_
      filter_upwards [hu_tend.eventually (eventually_gt_atTop (Real.exp 1))] with n hn
      have hu0' : 0 < u n := (Real.exp_pos 1).trans hn
      have hlog0 : 0 < Real.log (u n) := by
        have : 1 < Real.log (u n) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hn
        linarith
      have hden_pos : 0 < c * Real.log (u n) / Real.sqrt (u n) := by positivity
      dsimp only [Function.comp_apply]
      rw [show |r n - a - c * Real.log (u n) / Real.sqrt (u n)| / (c * Real.log (u n) / Real.sqrt (u n)) =
        |(r n - a - c * Real.log (u n) / Real.sqrt (u n)) / (c * Real.log (u n) / Real.sqrt (u n))| by
        rw [abs_div, abs_of_pos hden_pos], sub_div, div_self hden_pos.ne']
    simpa using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hr_tend : Tendsto r atTop (𝓝 a) := by
    have hlog_div_sqrt : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _; rw [Real.sqrt_eq_rpow]
    have hmul := hr_asymp.mul ((hlog_div_sqrt.comp hu_tend).const_mul c)
    rw [mul_zero, one_mul] at hmul
    have hsub : Tendsto (fun n => r n - a) atTop (𝓝 0) := by
      refine hmul.congr' ?_
      filter_upwards [hu_tend.eventually (eventually_gt_atTop (Real.exp 1))] with n hn
      have hu0' : 0 < u n := (Real.exp_pos 1).trans hn
      have hlog0 : 0 < Real.log (u n) := by
        have : 1 < Real.log (u n) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hn
        linarith
      have hden : c * Real.log (u n) / Real.sqrt (u n) ≠ 0 := (by positivity : 0 < c * Real.log (u n) / Real.sqrt (u n)).ne'
      dsimp only [Function.comp_apply]
      have heq : c * (Real.log (u n) / Real.sqrt (u n)) = c * Real.log (u n) / Real.sqrt (u n) := by ring
      rw [heq, div_mul_cancel₀ _ hden]
    simpa using hsub.add (tendsto_const_nhds (x := a))
  have hhr_tend : Tendsto hr atTop (𝓝 h) :=
    ((Real.continuousAt_log ha0.ne').tendsto.comp hr_tend).neg
  -- `(hr n² - h²) / (2 * s n²) → 0` because `|hr n - h| = O(log u / √u)` and `1 / s n² = O(log u)`
  have hexp_shift : Tendsto (fun n => (hr n ^ 2 - h ^ 2) / (2 * s n ^ 2)) atTop (𝓝 0) := by
    have hlog2_sqrt : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / Real.sqrt x) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
      have h2 := h1.mul h1
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [div_mul_div_comm, ← sq, ← Real.rpow_add hx0, Real.sqrt_eq_rpow]
      norm_num
    have hbound : ∀ᶠ n : ℕ in atTop,
        |(hr n ^ 2 - h ^ 2) / (2 * s n ^ 2)| ≤
          (4 * c / (a * h)) * ((Real.log (u n)) ^ 2 / Real.sqrt (u n)) := by
      filter_upwards [hsol, hr_asymp.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)),
        hu_tend.eventually (eventually_gt_atTop (Real.exp (max 5 (2 * |K| + 1)))),
        eventually_ge_atTop 2] with n ⟨hexp5, hK⟩ hras hu_big hn2
      have hu1 : 1 ≤ u n := le_of_lt ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 5)).trans hexp5)
      have hu0' : 0 < u n := zero_lt_one.trans_le hu1
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hs_pos : 0 < s n := by unfold s; positivity
      have hra : a ≤ r n := by
        unfold r floorSelf a
        have hmono : Monotone stdNormalCDF := monotone_of_deriv_nonneg
          (fun x => (hasDerivAt_stdNormalCDF x).differentiableAt)
          (fun x => by rw [(hasDerivAt_stdNormalCDF x).deriv]; exact (stdNormalPDF_pos x).le)
        exact hmono (div_le_div_of_nonneg_right
          (by linarith [div_nonneg (Real.log_nonneg hu1) (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (u n))])
          (Real.sqrt_nonneg W))
      have hr1 : r n < 1 := (multiTesting_range _).2
      have hhr_pos : 0 < hr n := neg_pos.mpr (Real.log_neg (ha0.trans_le hra) hr1)
      have hhr_le_h : hr n ≤ h := neg_le_neg (Real.log_le_log ha0 hra)
      have hhr_diff : h - hr n ≤ (r n - a) / a := by
        have h1 : Real.log (r n) - Real.log a = Real.log (r n / a) := (Real.log_div (ha0.trans_le hra).ne' ha0.ne').symm
        have h2 := Real.log_le_sub_one_of_pos (div_pos (ha0.trans_le hra) ha0)
        have h3 : r n / a - 1 = (r n - a) / a := by field_simp [ha0.ne']
        unfold hr h; linarith
      have hr_sub_le : r n - a ≤ 2 * c * Real.log (u n) / Real.sqrt (u n) := by
        have hlog0 : 0 < Real.log (u n) := by
          have : 5 < Real.log (u n) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) hexp5
          linarith
        have h := (div_lt_iff₀ (by positivity : 0 < c * Real.log (u n) / Real.sqrt (u n))).mp hras
        linarith [show 2 * (c * Real.log (u n) / Real.sqrt (u n)) = 2 * c * Real.log (u n) / Real.sqrt (u n) by ring]
      have hlog_u_big : 2 * |K| + 1 < Real.log (u n) := by
        have h1 : max 5 (2 * |K| + 1) < Real.log (u n) := by
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hu_big
        exact lt_of_le_of_lt (le_max_right _ _) h1
      have hlog0 : 0 < Real.log (u n) := by linarith [abs_nonneg K, hlog_u_big]
      have hinv_s2 : h ^ 2 / s n ^ 2 ≤ 2 * Real.log (u n) := by
        have heq : h ^ 2 / s n ^ 2 = h ^ 2 * (n : ℝ) / (χ * (u n) ^ 2) := by
          unfold s; rw [div_pow, mul_pow, Real.sq_sqrt hχ.le, Real.sq_sqrt hn0.le]
          field_simp [hχ.ne', hu0'.ne', hn0.ne']
        rw [heq]
        unfold floorCritF at hK
        have hloglog_nn : 0 ≤ Real.log (Real.log (u n)) := by
          have : 1 ≤ Real.log (u n) := by linarith [abs_nonneg K, hlog_u_big]
          exact Real.log_nonneg this
        linarith [le_abs_self K, hlog_u_big, hloglog_nn, hK]
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s n ^ 2), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hhr_pos.le hhr_le_h 2))]
      have hdiff_sq : h ^ 2 - hr n ^ 2 ≤ 2 * h * ((r n - a) / a) := by
        have h1 : h ^ 2 - hr n ^ 2 = (h + hr n) * (h - hr n) := by ring
        rw [h1]
        have h2 : h + hr n ≤ 2 * h := by linarith
        have h3 : 0 ≤ h - hr n := sub_nonneg.mpr hhr_le_h
        exact (mul_le_mul h2 hhr_diff h3 (by positivity))
      calc
        (h ^ 2 - hr n ^ 2) / (2 * s n ^ 2)
            ≤ (2 * h * ((r n - a) / a)) / (2 * s n ^ 2) :=
          div_le_div_of_nonneg_right hdiff_sq (by positivity)
        _ = (1 / (a * h)) * (r n - a) * (h ^ 2 / s n ^ 2) := by field_simp [ha0.ne', hh.ne', hs_pos.ne']
        _ ≤ (1 / (a * h)) * (2 * c * Real.log (u n) / Real.sqrt (u n)) * (2 * Real.log (u n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_sub_le (by positivity)) hinv_s2
            (by positivity) (by positivity)
        _ = (4 * c / (a * h)) * ((Real.log (u n)) ^ 2 / Real.sqrt (u n)) := by ring
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound
      (by simpa using (hlog2_sqrt.comp hu_tend).const_mul (4 * c / (a * h))))
  -- Leading ratio `(√(r n) * s n³ / (hr n² √(2 π)) * exp(-hr n² / (2 s n²))) / (c * log(u n) / √(u n)) → L`
  let L := (h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))) * Real.exp (-K / 2)
  have hlead_tend : Tendsto (fun n =>
      (Real.sqrt (r n) * s n ^ 3 / ((hr n) ^ 2 * Real.sqrt (2 * Real.pi)) *
        Real.exp (-((hr n) ^ 2) / (2 * s n ^ 2))) /
      (c * Real.log (u n) / Real.sqrt (u n))) atTop (𝓝 L) := by
    -- Express `h² / s n² = log(u n) - 5 log log(u n) + K`, so
    -- `exp(-h² / (2 s n²)) = u n^(-1/2) * (log(u n))^(5/2) * exp(-K/2)`
    -- and `(h² / s n²) / log(u n) → 1`, so `s n³ / (h³ / (log(u n))^(3/2)) → 1`.
    have hs2_ratio : Tendsto (fun n => (h ^ 2 / s n ^ 2) / Real.log (u n)) atTop (𝓝 1) := by
      have hloglog_div : Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
        exact h0.comp Real.tendsto_log_atTop
      have h1 : Tendsto (fun n => 1 - 5 * (Real.log (Real.log (u n)) / Real.log (u n)) + K / Real.log (u n))
          atTop (𝓝 (1 - 5 * 0 + 0)) :=
        (tendsto_const_nhds.sub ((hloglog_div.comp hu_tend).const_mul 5)).add
          (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hu_tend))
      rw [mul_zero, sub_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hsol, eventually_ge_atTop 2] with n ⟨hexp5, hK⟩ hn2
      have hu0' : 0 < u n := (Real.exp_pos 5).trans hexp5
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog0 : 0 < Real.log (u n) := by
        have : 5 < Real.log (u n) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) hexp5
        linarith
      have heq : h ^ 2 / s n ^ 2 = Real.log (u n) - 5 * Real.log (Real.log (u n)) + K := by
        unfold s floorCritF at *
        rw [div_pow, mul_pow, Real.sq_sqrt hχ.le, Real.sq_sqrt hn0.le]
        have : h ^ 2 / (u n ^ 2 * χ / (n : ℝ)) = h ^ 2 * (n : ℝ) / (χ * u n ^ 2) := by
          field_simp [hχ.ne', hu0'.ne', hn0.ne']
        linarith
      rw [heq]
      field_simp [hlog0.ne']
    have hs3_tend : Tendsto (fun n => (s n ^ 3 * (Real.log (u n)) ^ (3 / 2 : ℝ)) / h ^ 3) atTop (𝓝 1) := by
      have hinv := hs2_ratio.inv₀ one_ne_zero
      rw [inv_one] at hinv
      have hpow := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousAt.tendsto.comp hinv
      rw [Real.one_rpow] at hpow
      refine hpow.congr' ?_
      filter_upwards [hsol, eventually_ge_atTop 2] with n ⟨hexp5, _⟩ hn2
      have hu0' : 0 < u n := (Real.exp_pos 5).trans hexp5
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hs_pos : 0 < s n := by unfold s; positivity
      have hlog0 : 0 < Real.log (u n) := by
        have : 5 < Real.log (u n) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) hexp5
        linarith
      dsimp only [Function.comp_apply]
      have heq : ((h ^ 2 / s n ^ 2) / Real.log (u n))⁻¹ = (s n / h) ^ 2 * Real.log (u n) := by
        field_simp [hh.ne', hs_pos.ne', hlog0.ne']
      rw [heq, Real.mul_rpow (by positivity) hlog0.le,
        ← Real.rpow_natCast (s n / h) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = 3 by norm_num, Real.rpow_ofNat, div_pow]
      ring
    have hpre_tend : Tendsto (fun n => (Real.sqrt (r n) / (hr n) ^ 2) * (h ^ 3 / (c * Real.sqrt (2 * Real.pi))) *
        Real.exp (-((hr n ^ 2 - h ^ 2) / (2 * s n ^ 2))) *
        ((s n ^ 3 * (Real.log (u n)) ^ (3 / 2 : ℝ)) / h ^ 3) * Real.exp (-K / 2))
        atTop (𝓝 ((Real.sqrt a / h ^ 2) * (h ^ 3 / (c * Real.sqrt (2 * Real.pi))) *
          Real.exp (-0) * 1 * Real.exp (-K / 2))) := by
      refine ((((Real.continuous_sqrt.continuousAt.tendsto.comp hr_tend).div
        (hhr_tend.pow 2) (pow_ne_zero 2 hh.ne')).mul_const _).mul
        ((Real.continuous_exp.continuousAt.tendsto.comp hexp_shift.neg))).mul hs3_tend |>.mul_const _
    have hL_eq : (Real.sqrt a / h ^ 2) * (h ^ 3 / (c * Real.sqrt (2 * Real.pi))) *
        Real.exp (-0) * 1 * Real.exp (-K / 2) = L := by
      rw [neg_zero, Real.exp_zero]; unfold L; field_simp [hh.ne', hc0.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
    rw [hL_eq] at hpre_tend
    refine hpre_tend.congr' ?_
    filter_upwards [hsol, eventually_ge_atTop 2] with n ⟨hexp5, hK⟩ hn2
    have hu0' : 0 < u n := (Real.exp_pos 5).trans hexp5
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hs_pos : 0 < s n := by unfold s; positivity
    have hlog0 : 0 < Real.log (u n) := by
      have : 5 < Real.log (u n) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) hexp5
      linarith
    have hexp_h : Real.exp (-(h ^ 2) / (2 * s n ^ 2)) =
        (Real.log (u n)) ^ (5 / 2 : ℝ) / Real.sqrt (u n) * Real.exp (-K / 2) := by
      have heq : -(h ^ 2) / (2 * s n ^ 2) =
          (5 / 2 : ℝ) * Real.log (Real.log (u n)) - (1 / 2 : ℝ) * Real.log (u n) + (-K / 2) := by
        unfold s floorCritF at *
        rw [div_pow, mul_pow, Real.sq_sqrt hχ.le, Real.sq_sqrt hn0.le]
        have h1 : -(h ^ 2) / (2 * (u n ^ 2 * χ / (n : ℝ))) = -(h ^ 2 * (n : ℝ) / (χ * u n ^ 2)) / 2 := by
          field_simp [hχ.ne', hu0'.ne', hn0.ne']
        linarith
      rw [heq, Real.exp_add, Real.exp_sub, mul_comm (5 / 2 : ℝ), Real.exp_mul, Real.exp_log hlog0,
        mul_comm (1 / 2 : ℝ), Real.exp_mul, Real.exp_log hu0', ← Real.sqrt_eq_rpow]
    have hexp_split : Real.exp (-((hr n) ^ 2) / (2 * s n ^ 2)) =
        Real.exp (-((hr n ^ 2 - h ^ 2) / (2 * s n ^ 2))) * Real.exp (-(h ^ 2) / (2 * s n ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlog_pow : (Real.log (u n)) ^ (5 / 2 : ℝ) = (Real.log (u n)) ^ (3 / 2 : ℝ) * Real.log (u n) := by
      conv_rhs => arg 2; rw [← Real.rpow_one (Real.log (u n))]
      rw [← Real.rpow_add hlog0]; norm_num
    rw [hexp_split, hexp_h, hlog_pow]
    field_simp [hh.ne', hc0.ne', (Real.sqrt_pos.mpr hu0').ne', hlog0.ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  -- Squeeze `(floorTVH s_n r_n - (1 - r_n)) / (r_n - a)` using `floorTV_excess_bounds`
  have hfactor_tend : Tendsto (fun n =>
      (floorTVH (s n) (r n) - (1 - r n)) /
        (Real.sqrt (r n) * s n ^ 3 / ((hr n) ^ 2 * Real.sqrt (2 * Real.pi)) *
          Real.exp (-((hr n) ^ 2) / (2 * s n ^ 2)))) atTop (𝓝 1) := by
    let err (n : ℕ) := (s n) ^ 4 / (hr n) ^ 2 + 54 * (s n) ^ 2 / (hr n) ^ 2 + 96 * (s n) ^ 2 / (hr n) ^ 3
    have herr_tend : Tendsto err atTop (𝓝 0) := by
      unfold err
      have h1 : Tendsto (fun n => (s n) ^ 4 / (hr n) ^ 2) atTop (𝓝 (0 ^ 4 / h ^ 2)) :=
        (hs_tend.pow 4).div (hhr_tend.pow 2) (pow_ne_zero 2 hh.ne')
      have h2 : Tendsto (fun n => 54 * (s n) ^ 2 / (hr n) ^ 2) atTop (𝓝 (54 * 0 ^ 2 / h ^ 2)) :=
        ((hs_tend.pow 2).const_mul 54).div (hhr_tend.pow 2) (pow_ne_zero 2 hh.ne')
      have h3 : Tendsto (fun n => 96 * (s n) ^ 2 / (hr n) ^ 3) atTop (𝓝 (96 * 0 ^ 2 / h ^ 3)) :=
        ((hs_tend.pow 2).const_mul 96).div (hhr_tend.pow 3) (pow_ne_zero 3 hh.ne')
      simpa using (h1.add h2).add h3
    have hlo_t : Tendsto (fun n => (1 - err n) * Real.exp (-(s n ^ 2 / 8))) atTop (𝓝 1) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub herr_tend).mul
        (Real.continuous_exp.continuousAt.tendsto.comp (((hs_tend.pow 2).div_const 8).neg))
      simpa using h1
    have hhi_t : Tendsto (fun n => 1 + err n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add herr_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [hsol, hs_tend.eventually (eventually_lt_nhds (Real.sqrt_pos.mpr (half_pos hh))),
        hhr_tend.eventually (eventually_gt_nhds (half_lt_self hh)), eventually_ge_atTop 2]
        with n ⟨hexp5, _⟩ hs_sm hhr_big hn2
      have hs_pos : 0 < s n := by unfold s; have := (Real.exp_pos 5).trans hexp5; positivity
      have hr0 : 0 < r n := (multiTesting_range _).1
      have hr1 : r n < 1 := (multiTesting_range _).2
      have hs2_le : s n ^ 2 ≤ hr n := by
        have h1 : s n ^ 2 ≤ h / 2 := by
          have := pow_le_pow_left₀ hs_pos.le hs_sm.le 2
          rwa [Real.sq_sqrt (half_pos hh).le] at this
        linarith
      have hbd := (floorTV_excess_bounds hs_pos hr0 hr1 hs2_le).1
      have hlead_pos : 0 < Real.sqrt (r n) * s n ^ 3 / ((hr n) ^ 2 * Real.sqrt (2 * Real.pi)) *
          Real.exp (-((hr n) ^ 2) / (2 * s n ^ 2)) := by
        have : 0 < hr n := by linarith
        positivity
      rw [le_div_iff₀ hlead_pos]
      unfold err hr at *
      linarith [hbd]
    · filter_upwards [hsol, hs_tend.eventually (eventually_lt_nhds (Real.sqrt_pos.mpr (half_pos hh))),
        hhr_tend.eventually (eventually_gt_nhds (half_lt_self hh)), eventually_ge_atTop 2]
        with n ⟨hexp5, _⟩ hs_sm hhr_big hn2
      have hs_pos : 0 < s n := by unfold s; have := (Real.exp_pos 5).trans hexp5; positivity
      have hr0 : 0 < r n := (multiTesting_range _).1
      have hr1 : r n < 1 := (multiTesting_range _).2
      have hs2_le : s n ^ 2 ≤ hr n := by
        have h1 : s n ^ 2 ≤ h / 2 := by
          have := pow_le_pow_left₀ hs_pos.le hs_sm.le 2
          rwa [Real.sq_sqrt (half_pos hh).le] at this
        linarith
      have hbd := (floorTV_excess_bounds hs_pos hr0 hr1 hs2_le).2
      have hlead_pos : 0 < Real.sqrt (r n) * s n ^ 3 / ((hr n) ^ 2 * Real.sqrt (2 * Real.pi)) *
          Real.exp (-((hr n) ^ 2) / (2 * s n ^ 2)) := by
        have : 0 < hr n := by linarith
        positivity
      rw [div_le_iff₀ hlead_pos, mul_comm]
      exact hbd
  -- Multiply the 3 limits: `hfactor_tend * hlead_tend / hr_asymp → 1 * L / 1 = L`
  have hfinal := (hfactor_tend.mul hlead_tend).div hr_asymp one_ne_zero
  rw [one_mul, div_one] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [hsol, hr_asymp.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 2] with n ⟨hexp5, _⟩ hras hn2
  have hu0' : 0 < u n := (Real.exp_pos 5).trans hexp5
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s n := by unfold s; positivity
  have hlog0 : 0 < Real.log (u n) := by
    have : 5 < Real.log (u n) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) hexp5
    linarith
  have hr0 : 0 < r n := (multiTesting_range _).1
  have hr1 : r n < 1 := (multiTesting_range _).2
  have hhr0 : 0 < hr n := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hlead_pos : 0 < Real.sqrt (r n) * s n ^ 3 / ((hr n) ^ 2 * Real.sqrt (2 * Real.pi)) *
      Real.exp (-((hr n) ^ 2) / (2 * s n ^ 2)) := by positivity
  have hden_pos : 0 < c * Real.log (u n) / Real.sqrt (u n) := by positivity
  have hra_pos : 0 < r n - a := (div_pos_iff_of_pos_right hden_pos).mp hras
  dsimp only [Pi.mul_apply, Pi.div_apply]
  change (floorTVH (s n) (r n) - (1 - r n)) /
      (Real.sqrt (r n) * s n ^ 3 / (hr n ^ 2 * Real.sqrt (2 * Real.pi)) * Real.exp (-hr n ^ 2 / (2 * s n ^ 2))) *
      (Real.sqrt (r n) * s n ^ 3 / (hr n ^ 2 * Real.sqrt (2 * Real.pi)) * Real.exp (-hr n ^ 2 / (2 * s n ^ 2)) /
        (c * Real.log (u n) / Real.sqrt (u n))) /
      ((r n - a) / (c * Real.log (u n) / Real.sqrt (u n))) =
    (floorTVH (s n) (r n) - (1 - r n)) / (r n - a)
  field_simp [hlead_pos.ne', hden_pos.ne', hra_pos.ne']

set_option maxHeartbeats 1600000 in
/-- **Theorem 5(1) (Critical TV-floor scaling)**: At the exact TV detection floor `δ = 1 - a`:
1. The keyless message maximum `M*` is eventually attained;
2. With `y = (log M*) / D`,
   `h² n / (χ y²) - (log y - 5 log log y + 2 log (h √a / (c √(2 π)))) → 0` (eq. 15);
3. `log M* / ((√2 D h / √χ) √(n / log n)) → 1` (eq. 14). -/
theorem keyless_tv_floor.{u, v} {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hDE : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hVb : 0 < binaryVariance B) (hVw : 0 < binaryVariance W)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    let b := Real.sqrt (binaryVariance B) * gaussQinv (1 - ε)
    let a := stdNormalCDF (b / Real.sqrt (binaryVariance W))
    let h := -Real.log a
    let c := stdNormalPDF (b / Real.sqrt (binaryVariance W)) / (2 * Real.sqrt (binaryVariance W))
    let δ := 1 - a
    let Mstar (n : ℕ) := sSup {M | KeylessMeasure B W ε n
      (fun R => finiteTV R.pmf (iidDist (dmcRow W false) n).pmf ≤ δ) M}
    (∀ᶠ n : ℕ in atTop,
      IsGreatest {M | KeylessMeasure B W ε n
        (fun R => finiteTV R.pmf (iidDist (dmcRow W false) n).pmf ≤ δ) M} (Mstar n)) ∧
    Tendsto (fun n : ℕ =>
      let y := Real.log ((Mstar n : ℕ) : ℝ) / D
      h ^ 2 * (n : ℝ) / (χ * y ^ 2) -
        (Real.log y - 5 * Real.log (Real.log y) + 2 * Real.log (h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi)))))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      Real.log ((Mstar n : ℕ) : ℝ) /
        ((Real.sqrt 2 * D * h / Real.sqrt χ) * Real.sqrt ((n : ℝ) / Real.log n)))
      atTop (𝓝 1) := by
  intro D χ b a h c δ Mstar
  have hχ : 0 < χ := chi_pos_of_ne (dmcRow W true) (dmcRow W false) hw hne
  have ha0 : 0 < a := (multiTesting_range _).1
  have ha1 : a < 1 := (multiTesting_range _).2
  have hh : 0 < h := neg_pos.mpr (Real.log_neg ha0 ha1)
  have hc0 : 0 < c := div_pos (stdNormalPDF_pos _) (by positivity)
  have hδ0 : 0 < δ := sub_pos.mpr ha1
  have hδ1 : δ < 1 := by unfold δ; linarith
  have hD' : 0 < D := hD
  let C₀ := 2 * Real.log (h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi)))
  let cover := fun (n : ℕ) (R : ProbDist (Fin n → Z)) =>
    finiteTV R.pmf (iidDist (dmcRow W false) n).pmf ≤ δ
  -- Attainment for all `n`
  have hattain : ∀ n : ℕ, IsGreatest {M | KeylessMeasure B W ε n (cover n) M} (Mstar n) := fun n => by
    apply floor_maximum B W hε.le hε'
    change finiteTV (iidDist (dmcRow W false) n).pmf (iidDist (dmcRow W false) n).pmf ≤ δ
    simpa [finiteTV] using hδ0.le
  -- Shrinking-shift TV achievability with `Bcap = 8 * h^2`
  obtain ⟨s₀, hs₀, Cach, hCach, Lach, hLach, Wach, Nach, hWach, hNach, hach⟩ :=
    keyless_adaptive_tv_shrinking B W hb hw hne hD hDE hVb hVw hε hε' (by positivity : 0 < 8 * h ^ 2)
  -- Converse setup: `keyedTV_thirdOrder` + `floor_inverse` + `floor_tv`
  let s_key := 2 * gaussQinv ((1 - δ) / 2)
  have hg : 0 < s_key / Real.sqrt χ := div_pos (multiShell_tv_threshold hδ0 hδ1).1 (Real.sqrt_pos.mpr hχ)
  obtain ⟨Lkey, hLkey, hkey⟩ := keyedTV_thirdOrder petrov_berryEsseen_finite.{u} petrov_berryEsseen_finite.{v}
    B W hb hw hne hD hε hε' hδ0 hδ1
  obtain ⟨Ainv, hAinv, hinv⟩ := floor_inverse hD hVb hg cover
    ⟨Lkey, hLkey, hkey.mono fun n hn => ⟨hn.1, hn.2.1⟩⟩
  obtain ⟨Cconv, hCconv, hconv⟩ := floor_tv B W hb hw hD hDE hVb hVw hχ hε hε' hAinv 0
  obtain ⟨Xconv, hXconv⟩ := eventually_atTop.mp (hconv.and (eventually_ge_atTop (Real.exp 5)))
  have hu0_tend := tendsto_floorCritU0 hh hχ
  -- Helper: `|binaryRate D V ε x - D * x| ≤ (|b| + 1) * √x` for `x ≥ 1`
  have hrate_sqrt (x : ℝ) (hx : 1 ≤ x) : |binaryRate D (binaryVariance B) ε x - D * x| ≤ (|b| + 1) * Real.sqrt x := by
    rw [binaryRate, ite_eq_left hVb]
    have heq : D * x + Real.sqrt (binaryVariance B) * gaussQinv (1 - ε) * Real.sqrt x + 1 / 2 * Real.log x - D * x =
        b * Real.sqrt x + 1 / 2 * Real.log x := by unfold b; ring
    rw [heq]
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
      rw [Real.log_sqrt hx0.le] at h1; linarith
    have h1 : |b * Real.sqrt x| = |b| * Real.sqrt x := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : |1 / 2 * Real.log x| ≤ Real.sqrt x := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (Real.log_nonneg hx)]
      linarith
    have htri := (abs_add_le _ _).trans (add_le_add (le_of_eq h1) h2)
    linarith [show (|b| + 1) * Real.sqrt x = |b| * Real.sqrt x + Real.sqrt x by ring]
  -- **Key bracket lemma**: for any `η > 0`, eventually
  -- `u_lo n - C_p √(u_lo n) ≤ y n ≤ u_hi n + C_p √(u_hi n)`
  -- where `u_lo` solves `F_n = C₀ + η` and `u_hi` solves `F_n = C₀ - η`.
  let C_p := (|b| + 1 + Lach + D + 1) / D
  have hCp : 0 < C_p := by unfold C_p; positivity
  let y (n : ℕ) := Real.log ((Mstar n : ℕ) : ℝ) / D
  have hlower_K : ∀ η : ℝ, 0 < η →
      ∃ u : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, Real.exp 5 < u n ∧ floorCritF h χ n (u n) = C₀ + η) ∧
        Tendsto (fun n => u n / floorCritU0 h χ n) atTop (𝓝 1) ∧
        (∀ᶠ n : ℕ in atTop, u n - C_p * Real.sqrt (u n) ≤ y n) := by
    intro η hη
    obtain ⟨u, hu_sol, hu_lim⟩ := floorCritF_solve hh hχ (C₀ + η)
    refine ⟨u, hu_sol, hu_lim, ?_⟩
    have hrat : Tendsto (fun n : ℕ =>
        (floorTVH (u n * Real.sqrt χ / Real.sqrt n) (floorSelf b (binaryVariance W) (u n)) -
          (1 - floorSelf b (binaryVariance W) (u n))) /
          (floorSelf b (binaryVariance W) (u n) - a))
        atTop (𝓝 ((h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))) * Real.exp (-(C₀ + η) / 2))) :=
      floorTV_crit_ratio_tendsto hVw hχ hu_sol hu_lim
    have hlim_val : (h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))) * Real.exp (-(C₀ + η) / 2) =
        Real.exp (-η / 2) := by
      unfold C₀
      rw [show -(2 * Real.log (h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))) + η) / 2 =
        -Real.log (h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))) + (-η / 2) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [(by positivity : 0 < h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))).ne']
    rw [hlim_val] at hrat
    have hexp_lt1 : Real.exp (-η / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let γ := (1 - Real.exp (-η / 2)) / 2
    have hγ : 0 < γ := half_pos (sub_pos.mpr hexp_lt1)
    have hu_tend : Tendsto u atTop atTop := by
      have hmul := Tendsto.pos_mul_atTop zero_lt_one hu_lim hu0_tend
      refine hmul.congr' ?_
      filter_upwards [hu0_tend.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
      exact div_mul_cancel₀ _ hn.ne'
    have hlog_sqrt_tend : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
      refine (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow]
    -- `s_n = u_n √χ / √n → 0`, `r_n - a ≥ (c/2) log u_n / √u_n`, and `Cach / √w_n ≪ γ (r_n - a)`
    filter_upwards [hu_sol, hrat.eventually (eventually_lt_nhds (by unfold γ; linarith : Real.exp (-η / 2) < 1 - γ)),
      hu_tend.eventually (eventually_gt_atTop (max (Real.exp (max (4 * Cach / (γ * c) + 2) (2 * |C₀ + η| + 6)))
        (2 * (Wach : ℝ) + 4))),
      (hlog_sqrt_tend.comp hu_tend).eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 2 * binaryVariance W * c)),
      hu_lim.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_ge_atTop (max Nach 2),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (max (8 * h ^ 2 / s₀ ^ 2 + 1) (8 * h ^ 2 / χ + 1)))]
      with n ⟨hexp5, hK⟩ hrat_n hu_big hlog_sqrt_n hu_lt2 hn hlogn_big
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hu_gt1 : 1 ≤ u n := le_of_lt ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 5)).trans hexp5)
    have hu_pos : 0 < u n := zero_lt_one.trans_le hu_gt1
    let w := ⌊u n⌋₊
    have hw_le_u : (w : ℝ) ≤ u n := Nat.floor_le hu_pos.le
    have hu_lt_w1 : u n < (w : ℝ) + 1 := Nat.lt_floor_add_one (u n)
    have hw_ge_Wach : Wach ≤ w := by
      have h1 : 2 * (Wach : ℝ) + 4 < u n := lt_of_le_of_lt (le_max_right _ _) hu_big
      exact_mod_cast (show (Wach : ℝ) ≤ (w : ℝ) by linarith)
    have hw1 : 1 ≤ w := hWach.trans hw_ge_Wach
    have hw_gt_e2 : Real.exp 2 < (w : ℝ) := by
      have h1 : Real.exp 5 < u n := hexp5
      have h2 : Real.exp 2 + 1 < Real.exp 5 := by
        have h3 : 2 + 1 ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
        have h4 : Real.exp 2 * Real.exp 3 = Real.exp 5 := by rw [← Real.exp_add]; norm_num
        have h5 : (4 : ℝ) ≤ Real.exp 3 := by have := Real.add_one_le_exp (3 : ℝ); linarith
        nlinarith [Real.exp_pos 2]
      linarith
    let s_u := u n * Real.sqrt χ / Real.sqrt n
    let s_w := (w : ℝ) * Real.sqrt χ / Real.sqrt n
    have hsw_le_su : s_w ≤ s_u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw_le_u (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hlogn0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hsu2_lt : s_u ^ 2 < 8 * h ^ 2 / Real.log n := by
      have hu0_pos : 0 < floorCritU0 h χ n := by unfold floorCritU0; positivity
      have h1 : u n < 2 * floorCritU0 h χ n := (div_lt_iff₀ hu0_pos).mp hu_lt2
      have hsq : u n ^ 2 < (2 * floorCritU0 h χ n) ^ 2 := pow_lt_pow_left₀ h1 hu_pos.le two_ne_zero
      unfold s_u floorCritU0 at *
      rw [div_pow, mul_pow, Real.sq_sqrt hχ.le, Real.sq_sqrt hn0.le]
      rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt hχ.le, Real.sq_sqrt (div_nonneg hn0.le hlogn0.le)] at hsq
      rw [div_lt_div_iff₀ hn0 hlogn0]
      have hm := mul_lt_mul_of_pos_right hsq (mul_pos hχ hlogn0)
      have heq : 2 ^ 2 * (2 * h ^ 2 / χ * ((n : ℝ) / Real.log n)) * (χ * Real.log n) = 8 * h ^ 2 * (n : ℝ) := by
        field_simp [hχ.ne', hlogn0.ne']; ring
      linarith
    have hlogn_gt : max (8 * h ^ 2 / s₀ ^ 2 + 1) (8 * h ^ 2 / χ + 1) < Real.log n := hlogn_big
    have hsu_le_s0 : s_u ≤ s₀ := by
      have h3 : 8 * h ^ 2 / Real.log n < s₀ ^ 2 := by
        rw [div_lt_iff₀ hlogn0]
        have hlt : 8 * h ^ 2 / s₀ ^ 2 < Real.log n := by
          have := lt_of_le_of_lt (le_max_left _ _) hlogn_gt; linarith
        have := (div_lt_iff₀ (pow_pos hs₀ 2)).mp hlt
        linarith
      nlinarith [sq_nonneg (s₀ - s_u), hs₀, show 0 ≤ s_u by unfold s_u; positivity]
    have hsw_log : s_w ^ 2 * Real.log w ≤ 8 * h ^ 2 := by
      have hu_le_n : u n ≤ (n : ℝ) := by
        have h1 : u n ^ 2 < 8 * h ^ 2 / χ * ((n : ℝ) / Real.log n) := by
          have := hsu2_lt
          unfold s_u at this
          rw [div_pow, mul_pow, Real.sq_sqrt hχ.le, Real.sq_sqrt hn0.le, div_lt_div_iff₀ hn0 hlogn0] at this
          have h2 : (u n ^ 2 * χ) * Real.log n < 8 * h ^ 2 * (n : ℝ) := this
          rw [show 8 * h ^ 2 / χ * ((n : ℝ) / Real.log n) = (8 * h ^ 2 * (n : ℝ)) / (χ * Real.log n) by ring,
            lt_div_iff₀ (mul_pos hχ hlogn0)]
          linarith
        have h2 : 8 * h ^ 2 / χ < Real.log n := by
          have := lt_of_le_of_lt (le_max_right _ _) hlogn_gt; linarith
        have h3 : 8 * h ^ 2 / χ * ((n : ℝ) / Real.log n) < (n : ℝ) := by
          rw [show 8 * h ^ 2 / χ * ((n : ℝ) / Real.log n) = (8 * h ^ 2 / χ) / Real.log n * (n : ℝ) by ring]
          have hlt1 : (8 * h ^ 2 / χ) / Real.log n < 1 := (div_lt_one hlogn0).mpr h2
          nlinarith [hn0]
        have hn1' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
        nlinarith [sq_nonneg ((n : ℝ) - u n), h1, h3, hu_pos]
      have hlogw_le : Real.log w ≤ Real.log n := Real.log_le_log (Nat.cast_pos.mpr hw1) (hw_le_u.trans hu_le_n)
      have hsw2_le : s_w ^ 2 ≤ s_u ^ 2 := pow_le_pow_left₀ (by unfold s_w; positivity) hsw_le_su 2
      have hlogw_nn : 0 ≤ Real.log w := Real.log_nonneg (Nat.one_le_cast.mpr hw1)
      calc
        s_w ^ 2 * Real.log w ≤ s_u ^ 2 * Real.log n := mul_le_mul hsw2_le hlogw_le hlogw_nn (sq_nonneg _)
        _ ≤ (8 * h ^ 2 / Real.log n) * Real.log n := mul_le_mul_of_nonneg_right hsu2_lt.le hlogn0.le
        _ = 8 * h ^ 2 := div_mul_cancel₀ _ hlogn0.ne'
    -- Verify `floorTVH s_w (floorSelf b W w) + Cach / √w ≤ δ = 1 - a`
    have hH_ach : floorTVH s_w (floorSelf b (binaryVariance W) w) + Cach / Real.sqrt w ≤ δ := by
      have hmono_w : floorTVH s_w (floorSelf b (binaryVariance W) w) ≤
          floorTVH s_u (floorSelf b (binaryVariance W) (u n)) := by
        rcases eq_or_lt_of_le hw_le_u with heq | hlt
        · simp only [s_w, s_u, heq, le_rfl]
        · exact (floorTV_floorSelf_strictMono hVw hχ hn1
            (Set.mem_Ioi.mpr hw_gt_e2) (Set.mem_Ioi.mpr (hw_gt_e2.trans hlt)) hlt).le
      have hru_gt_a : a < floorSelf b (binaryVariance W) (u n) := by
        unfold floorSelf a
        have hlt : b / Real.sqrt (binaryVariance W) <
            (b + Real.log (u n) / (2 * Real.sqrt (u n))) / Real.sqrt (binaryVariance W) := by
          apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr hVw)
          have hlog0 : 0 < Real.log (u n) := by
            have : 5 < Real.log (u n) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) hexp5
            linarith
          linarith [div_pos hlog0 (by positivity : (0 : ℝ) < 2 * Real.sqrt (u n))]
        have hsm : StrictMono stdNormalCDF := strictMono_of_deriv_pos fun z => by
          rw [(hasDerivAt_stdNormalCDF z).deriv]; exact stdNormalPDF_pos z
        exact hsm hlt
      have hsub_u : floorTVH s_u (floorSelf b (binaryVariance W) (u n)) - (1 - floorSelf b (binaryVariance W) (u n)) ≤
          (1 - γ) * (floorSelf b (binaryVariance W) (u n) - a) :=
        le_of_lt ((div_lt_iff₀ (sub_pos.mpr hru_gt_a)).mp hrat_n)
      have hself_u := floorSelf_expand (b := b) hVw hu_gt1
      have hlogu_big : 4 * Cach / (γ * c) + 2 < Real.log (u n) := by
        have h1 : Real.exp (max (4 * Cach / (γ * c) + 2) (2 * |C₀ + η| + 6)) < u n :=
          lt_of_le_of_lt (le_max_left _ _) hu_big
        have h2 : max (4 * Cach / (γ * c) + 2) (2 * |C₀ + η| + 6) < Real.log (u n) := by
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
        exact lt_of_le_of_lt (le_max_left _ _) h2
      have hlog_div_u : Real.log (u n) / Real.sqrt (u n) ≤ 2 * binaryVariance W * c := le_of_lt hlog_sqrt_n
      have hrem_le : (Real.log (u n)) ^ 2 / (4 * binaryVariance W * u n) ≤
          (c / 2) * (Real.log (u n) / Real.sqrt (u n)) := by
        have heq : (Real.log (u n)) ^ 2 / (4 * binaryVariance W * u n) =
            (Real.log (u n) / Real.sqrt (u n)) * (Real.log (u n) / Real.sqrt (u n)) / (4 * binaryVariance W) := by
          field_simp [hVw.ne', hu_pos.ne', (Real.sqrt_pos.mpr hu_pos).ne']
          rw [Real.sq_sqrt hu_pos.le]
        rw [heq]
        have h1 : (Real.log (u n) / Real.sqrt (u n)) * (Real.log (u n) / Real.sqrt (u n)) ≤
            (2 * binaryVariance W * c) * (Real.log (u n) / Real.sqrt (u n)) :=
          mul_le_mul_of_nonneg_right hlog_div_u (div_nonneg (Real.log_nonneg hu_gt1) (Real.sqrt_nonneg _))
        calc
          (Real.log (u n) / Real.sqrt (u n)) * (Real.log (u n) / Real.sqrt (u n)) / (4 * binaryVariance W)
              ≤ (2 * binaryVariance W * c) * (Real.log (u n) / Real.sqrt (u n)) / (4 * binaryVariance W) :=
            div_le_div_of_nonneg_right h1 (by positivity)
          _ = (c / 2) * (Real.log (u n) / Real.sqrt (u n)) := by field_simp [hVw.ne']; ring
      have hru_lb : (c / 2) * (Real.log (u n) / Real.sqrt (u n)) ≤ floorSelf b (binaryVariance W) (u n) - a := by
        have hlo := (abs_le.mp hself_u).1
        change -(Real.log (u n) ^ 2 / (4 * binaryVariance W * u n)) ≤
          floorSelf b (binaryVariance W) (u n) - (a + c * (Real.log (u n) / Real.sqrt (u n))) at hlo
        linarith only [hlo, hrem_le]
      have hsqrt_w_ge : Real.sqrt (u n) / 2 ≤ Real.sqrt w := by
        have hu_gt2 : (2 : ℝ) < u n := by
          have : 5 + 1 ≤ Real.exp 5 := by have := Real.add_one_le_exp (5 : ℝ); linarith
          linarith only [this, hexp5]
        have hw_ge_u4 : u n / 4 ≤ (w : ℝ) := by linarith only [hu_lt_w1, hu_gt2]
        have hsq := Real.sqrt_le_sqrt hw_ge_u4
        rw [Real.sqrt_div hu_pos.le, show Real.sqrt 4 = 2 by norm_num] at hsq
        exact hsq
      have hCach_le : Cach / Real.sqrt w ≤ γ * (floorSelf b (binaryVariance W) (u n) - a) := by
        have h1 : Cach / Real.sqrt w ≤ 2 * Cach / Real.sqrt (u n) := by
          have hdiv := div_le_div_of_nonneg_left hCach.le (by positivity : 0 < Real.sqrt (u n) / 2) hsqrt_w_ge
          rwa [div_div_eq_mul_div, mul_comm Cach 2] at hdiv
        have h2 : 4 * Cach ≤ γ * c * Real.log (u n) := by
          have hlt : 4 * Cach / (γ * c) < Real.log (u n) := by linarith only [hlogu_big]
          have hmul := (div_lt_iff₀ (mul_pos hγ hc0)).mp hlt
          linarith only [hmul, show Real.log (u n) * (γ * c) = γ * c * Real.log (u n) by ring]
        have h3 : 2 * Cach / Real.sqrt (u n) ≤ γ * ((c / 2) * (Real.log (u n) / Real.sqrt (u n))) := by
          have hdiv := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (u n))
          have hl : 4 * Cach / (2 * Real.sqrt (u n)) = 2 * Cach / Real.sqrt (u n) := by ring
          have hr : γ * c * Real.log (u n) / (2 * Real.sqrt (u n)) =
              γ * ((c / 2) * (Real.log (u n) / Real.sqrt (u n))) := by ring
          linarith only [hdiv, hl, hr]
        exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left hru_lb hγ.le))
      have hring : (1 - floorSelf b (binaryVariance W) (u n)) +
          (1 - γ) * (floorSelf b (binaryVariance W) (u n) - a) +
          γ * (floorSelf b (binaryVariance W) (u n) - a) = δ := by unfold δ; ring
      linarith only [hmono_w, hsub_u, hCach_le, hring]
    -- Apply `hach` to get a keyless code at weight `w`
    obtain ⟨m, hm_log, hm_code⟩ := hach ((le_max_left _ _).trans hn) hw_ge_Wach (hsw_le_su.trans hsu_le_s0) hsw_log
    change |Real.log m - binaryRate D (binaryVariance B) ε w| ≤ Lach at hm_log
    have hm_cov : KeylessMeasure B W ε n (cover n) m := by
      obtain ⟨hmp, enc, dec, herr, hcov⟩ := hm_code
      exact ⟨hmp, enc, dec, herr, hcov.trans hH_ach⟩
    have hm_le_sup : Real.log m ≤ Real.log ((Mstar n : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hm_code.1) (Nat.cast_le.mpr ((hattain n).2 hm_cov))
    have hrate_w := hrate_sqrt (w : ℝ) (Nat.one_le_cast.mpr hw1)
    have hsqrt_w_le : Real.sqrt w ≤ Real.sqrt (u n) := Real.sqrt_le_sqrt hw_le_u
    have hsqrt_u_ge1 : 1 ≤ Real.sqrt (u n) := by simpa using Real.sqrt_le_sqrt hu_gt1
    have hDy : D * (u n - C_p * Real.sqrt (u n)) ≤ Real.log ((Mstar n : ℕ) : ℝ) := by
      have hDw : D * (u n - 1) ≤ D * (w : ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hu_lt_w1]) hD'.le
      have hbw : (|b| + 1) * Real.sqrt w ≤ (|b| + 1) * Real.sqrt (u n) :=
        mul_le_mul_of_nonneg_left hsqrt_w_le (by positivity)
      have hDCp : D * C_p = |b| + 1 + Lach + D + 1 := by unfold C_p; field_simp [hD'.ne']
      have h1 : D + Lach ≤ (D + Lach + 1) * Real.sqrt (u n) := by nlinarith [hsqrt_u_ge1, hD', hLach]
      have h2 : D * (u n - C_p * Real.sqrt (u n)) = D * u n - (|b| + 1 + Lach + D + 1) * Real.sqrt (u n) := by
        calc D * (u n - C_p * Real.sqrt (u n)) = D * u n - (D * C_p) * Real.sqrt (u n) := by ring
          _ = D * u n - (|b| + 1 + Lach + D + 1) * Real.sqrt (u n) := by rw [hDCp]
      have h3 : D * (u n - 1) = D * u n - D := by ring
      have h4 : (|b| + 1 + Lach + D + 1) * Real.sqrt (u n) =
          (|b| + 1) * Real.sqrt (u n) + (D + Lach + 1) * Real.sqrt (u n) := by ring
      linarith only [hm_le_sup, (abs_le.mp hm_log).1, (abs_le.mp hrate_w).1, hDw, hbw, h1, h2, h3, h4]
    have hDy_eq : Real.log ((Mstar n : ℕ) : ℝ) = D * y n := by unfold y; field_simp [hD'.ne']
    rw [hDy_eq] at hDy
    exact le_of_mul_le_mul_left hDy hD'
  -- **Upper bracket**: for any `η > 0`, eventually `y n ≤ u_hi n + C_p √(u_hi n)`
  have hupper_K : ∀ η : ℝ, 0 < η →
      ∃ u : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, Real.exp 5 < u n ∧ floorCritF h χ n (u n) = C₀ - η) ∧
        Tendsto (fun n => u n / floorCritU0 h χ n) atTop (𝓝 1) ∧
        (∀ᶠ n : ℕ in atTop, y n ≤ u n + C_p * Real.sqrt (u n)) := by
    intro η hη
    obtain ⟨u, hu_sol, hu_lim⟩ := floorCritF_solve hh hχ (C₀ - η)
    refine ⟨u, hu_sol, hu_lim, ?_⟩
    have hrat : Tendsto (fun n : ℕ =>
        (floorTVH (u n * Real.sqrt χ / Real.sqrt n) (floorSelf b (binaryVariance W) (u n)) -
          (1 - floorSelf b (binaryVariance W) (u n))) /
          (floorSelf b (binaryVariance W) (u n) - a))
        atTop (𝓝 ((h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))) * Real.exp (-(C₀ - η) / 2))) :=
      floorTV_crit_ratio_tendsto hVw hχ hu_sol hu_lim
    have hlim_val : (h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))) * Real.exp (-(C₀ - η) / 2) =
        Real.exp (η / 2) := by
      unfold C₀
      rw [show -(2 * Real.log (h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))) - η) / 2 =
        -Real.log (h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))) + (η / 2) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [(by positivity : 0 < h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi))).ne']
    rw [hlim_val] at hrat
    have hexp_gt1 : 1 < Real.exp (η / 2) := Real.one_lt_exp_iff.mpr (half_pos hη)
    let γ := (Real.exp (η / 2) - 1) / 2
    have hγ : 0 < γ := half_pos (sub_pos.mpr hexp_gt1)
    have hu_tend : Tendsto u atTop atTop := by
      have hmul := Tendsto.pos_mul_atTop zero_lt_one hu_lim hu0_tend
      refine hmul.congr' ?_
      filter_upwards [hu0_tend.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
      exact div_mul_cancel₀ _ hn.ne'
    have hlog_sqrt_tend : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
      refine (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow]
    have hlog_over_sqrtu : Tendsto (fun n : ℕ => Real.sqrt (Real.log n) / Real.sqrt (u n)) atTop (𝓝 0) := by
      -- `Real.log n / u n → 0` since `u n / u₀ n → 1` and `u₀ n = const * √(n / log n)`
      have hratio_sq : Tendsto (fun n : ℕ => Real.log n / floorCritU0 h χ n) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (3 / 2 : ℝ) / Real.sqrt x) atTop (𝓝 0) := by
          have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
          have hpow := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousAt.tendsto.comp hlo
          rw [Real.zero_rpow (by norm_num)] at hpow
          refine hpow.congr' ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          have hx0 : 0 < x := zero_lt_one.trans_le hx
          dsimp only [Function.comp_apply]
          rw [Real.div_rpow (Real.log_nonneg hx) (Real.rpow_nonneg hx0.le _),
            ← Real.rpow_mul hx0.le, show (1 / 3 : ℝ) * (3 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (Real.sqrt χ / (Real.sqrt 2 * h))
        rw [mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        unfold floorCritU0
        dsimp only [Function.comp_apply]
        rw [Real.sqrt_div hn0.le, show (Real.log n) ^ (3 / 2 : ℝ) = Real.log n * Real.sqrt (Real.log n) by
          rw [Real.sqrt_eq_rpow]; conv_rhs => arg 1; rw [← Real.rpow_one (Real.log n)]
          rw [← Real.rpow_add hlog0]; norm_num]
        field_simp [hh.ne', (Real.sqrt_pos.mpr hχ).ne', (Real.sqrt_pos.mpr hn0).ne',
          (Real.sqrt_pos.mpr hlog0).ne', (Real.sqrt_pos.mpr two_pos).ne']
      have hdiv := hratio_sq.div hu_lim one_ne_zero
      rw [zero_div] at hdiv
      have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
      rw [Real.sqrt_zero] at hsq
      refine hsq.congr' ?_
      filter_upwards [eventually_ge_atTop 2, hu_tend.eventually (eventually_gt_atTop (0 : ℝ)),
        hu0_tend.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hu0' hu0_pos
      have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      dsimp only [Function.comp_apply, Pi.div_apply]
      rw [div_div_div_cancel_right₀ hu0_pos.ne', Real.sqrt_div hlog0.le]
    filter_upwards [hu_sol, hrat.eventually (eventually_gt_nhds (by unfold γ; linarith : 1 + γ < Real.exp (η / 2))),
      hu_tend.eventually (eventually_gt_atTop (max (Real.exp (2 * Cconv / (γ * c) + 2))
        (max (max Xconv ((|binaryRate D (binaryVariance B) ε Xconv| + 1) / D))
          ((Ainv * Real.sqrt χ + 2) ^ 2)))),
      (hlog_sqrt_tend.comp hu_tend).eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 2 * binaryVariance W * c)),
      hu_lim.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hlog_over_sqrtu.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (4 * Real.sqrt 2))),
      hinv, eventually_ge_atTop 2]
      with n ⟨hexp5, hK⟩ hrat_n hu_big hlog_sqrt_n hu_gt_half hlog_sqrtu hinv_n hn2
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlogn0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hu_gt1 : 1 ≤ u n := le_of_lt ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 5)).trans hexp5)
    have hu_pos : 0 < u n := zero_lt_one.trans_le hu_gt1
    by_contra hlt_y
    push Not at hlt_y
    -- From `y n > u n + C_p √(u n)`, `Mstar n` has `log(Mstar n) = binaryRate D V ε x` with `x > u n ≥ Xconv`
    have hlogM_gt : D * (u n + C_p * Real.sqrt (u n)) < Real.log ((Mstar n : ℕ) : ℝ) := by
      have hDy_eq : Real.log ((Mstar n : ℕ) : ℝ) = D * y n := by unfold y; field_simp [hD'.ne']
      rw [hDy_eq]
      exact mul_lt_mul_of_pos_left hlt_y hD'
    have hsup_big : binaryRate D (binaryVariance B) ε Xconv ≤ Real.log ((Mstar n : ℕ) : ℝ) := by
      have h1 : (|binaryRate D (binaryVariance B) ε Xconv| + 1) / D < u n :=
        lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hu_big
      have h2 := (div_lt_iff₀ hD').mp h1
      have h3 : 0 ≤ D * (C_p * Real.sqrt (u n)) := by positivity
      linarith only [hlogM_gt, h2, h3, le_abs_self (binaryRate D (binaryVariance B) ε Xconv),
        show D * (u n + C_p * Real.sqrt (u n)) = D * u n + D * (C_p * Real.sqrt (u n)) by ring,
        show u n * D = D * u n by ring]
    have hXconv1 : 1 ≤ Xconv :=
      le_of_lt ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 5)).trans_le (hXconv Xconv le_rfl).2)
    obtain ⟨x, hxX, hxm⟩ := binaryRate_exists_ge hD hXconv1 hsup_big
    obtain ⟨hconv_x, hx_exp5⟩ := hXconv x hxX
    have hx1 : 1 ≤ x := le_of_lt ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 5)).trans_le hx_exp5)
    obtain ⟨hx_inv, hxn⟩ := hinv_n (Mstar n) (hattain n).1 x hx1 hxm
    change Real.log ((Mstar n : ℕ) : ℝ) = binaryRate D (binaryVariance B) ε x at hxm
    -- Prove `u n < x`
    have hu_lt_x : u n < x := by
      by_contra hx_le
      push Not at hx_le
      have hrate_x := hrate_sqrt x hx1
      have hsq_le : Real.sqrt x ≤ Real.sqrt (u n) := Real.sqrt_le_sqrt hx_le
      have hDCp : D * C_p = |b| + 1 + Lach + D + 1 := by unfold C_p; field_simp [hD'.ne']
      have h1 : D * x ≤ D * u n := mul_le_mul_of_nonneg_left hx_le hD'.le
      have h2 : (|b| + 1) * Real.sqrt x ≤ (|b| + 1) * Real.sqrt (u n) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have h3 : 0 ≤ (Lach + D + 1) * Real.sqrt (u n) := by positivity
      have h4 : D * (u n + C_p * Real.sqrt (u n)) =
          D * u n + (|b| + 1) * Real.sqrt (u n) + (Lach + D + 1) * Real.sqrt (u n) := by
        calc D * (u n + C_p * Real.sqrt (u n)) = D * u n + (D * C_p) * Real.sqrt (u n) := by ring
          _ = D * u n + (|b| + 1 + Lach + D + 1) * Real.sqrt (u n) := by rw [hDCp]
          _ = _ := by ring
      linarith only [hlogM_gt, hxm, (abs_le.mp hrate_x).2, h1, h2, h3, h4]
    -- Evaluate `floor_tv` at `x` with `t = floorTVThresh s_x r_x`
    let s_u := u n * Real.sqrt χ / Real.sqrt n
    let s_x := x * Real.sqrt χ / Real.sqrt n
    let r_u := floorSelf b (binaryVariance W) (u n)
    let r_x := floorSelf b (binaryVariance W) x
    have hsx_pos : 0 < s_x := by unfold s_x; have : 0 < x := zero_lt_one.trans_le hx1; positivity
    have hsu_pos : 0 < s_u := by unfold s_u; positivity
    have hsu_le_sx : s_u ≤ s_x :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu_lt_x.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hrx_ge_a : a ≤ r_x := by
      unfold r_x floorSelf a
      have hmono : Monotone stdNormalCDF := monotone_of_deriv_nonneg
        (fun z => (hasDerivAt_stdNormalCDF z).differentiableAt)
        (fun z => by rw [(hasDerivAt_stdNormalCDF z).deriv]; exact (stdNormalPDF_pos z).le)
      exact hmono (div_le_div_of_nonneg_right
        (by linarith [div_nonneg (Real.log_nonneg hx1) (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt x)])
        (Real.sqrt_nonneg _))
    have hrx_lt1 : r_x < 1 := (multiTesting_range _).2
    have ht_lo : (0 : ℝ) ≤ floorTVThresh s_x r_x := by
      unfold floorTVThresh
      have hlogr : Real.log r_x ≤ 0 := Real.log_nonpos (ha0.trans_le hrx_ge_a).le hrx_lt1.le
      have hdiv : 0 ≤ -Real.log r_x / s_x := div_nonneg (neg_nonneg.mpr hlogr) hsx_pos.le
      linarith [show s_x / 2 - Real.log r_x / s_x = s_x / 2 + (-Real.log r_x / s_x) by ring]
    have ht_hi : floorTVThresh s_x r_x ≤ Real.sqrt x := by
      unfold floorTVThresh
      have hsx_le : s_x ≤ Ainv * Real.sqrt χ := by
        unfold s_x; rw [div_le_iff₀ (Real.sqrt_pos.mpr hn0)]
        have := mul_le_mul_of_nonneg_right hx_inv (Real.sqrt_nonneg χ)
        linarith only [this, show Ainv * Real.sqrt n * Real.sqrt χ = Ainv * Real.sqrt χ * Real.sqrt n by ring]
      have hsu_ge : h / (Real.sqrt 2 * Real.sqrt (Real.log n)) ≤ s_u := by
        have hu0_pos : 0 < floorCritU0 h χ n := by unfold floorCritU0; positivity
        have h1 : floorCritU0 h χ n / 2 < u n := by
          have := (lt_div_iff₀ hu0_pos).mp hu_gt_half; linarith
        have h2 : floorCritU0 h χ n / 2 * Real.sqrt χ / Real.sqrt n =
            h / (Real.sqrt 2 * Real.sqrt (Real.log n)) := by
          unfold floorCritU0
          rw [Real.sqrt_div hn0.le]
          field_simp [(Real.sqrt_pos.mpr hχ).ne', (Real.sqrt_pos.mpr hn0).ne',
            (Real.sqrt_pos.mpr hlogn0).ne', (Real.sqrt_pos.mpr two_pos).ne']
          rw [Real.sq_sqrt two_pos.le]
        rw [← h2]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hneg_log_le : -Real.log r_x ≤ h := neg_le_neg (Real.log_le_log ha0 hrx_ge_a)
      have hdiv_le : -Real.log r_x / s_x ≤ Real.sqrt 2 * Real.sqrt (Real.log n) := by
        have h1 : -Real.log r_x / s_x ≤ h / (h / (Real.sqrt 2 * Real.sqrt (Real.log n))) :=
          div_le_div₀ hh.le hneg_log_le (by positivity) (hsu_ge.trans hsu_le_sx)
        have h2 : h / (h / (Real.sqrt 2 * Real.sqrt (Real.log n))) = Real.sqrt 2 * Real.sqrt (Real.log n) := by
          field_simp [hh.ne']
        linarith only [h1, h2]
      have hA_half : Ainv * Real.sqrt χ / 2 ≤ Real.sqrt (u n) / 2 := by
        have h1 : (Ainv * Real.sqrt χ + 2) ^ 2 < u n :=
          lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hu_big
        have h2 := Real.sqrt_le_sqrt h1.le
        rw [Real.sqrt_sq (by positivity : 0 ≤ Ainv * Real.sqrt χ + 2)] at h2
        linarith only [h2]
      have hlog_half : Real.sqrt 2 * Real.sqrt (Real.log n) ≤ Real.sqrt (u n) / 2 := by
        have h1 := (div_lt_iff₀ (Real.sqrt_pos.mpr hu_pos)).mp hlog_sqrtu
        have h2 := mul_le_mul_of_nonneg_left h1.le (Real.sqrt_nonneg 2)
        have h3 : Real.sqrt 2 * (1 / (4 * Real.sqrt 2) * Real.sqrt (u n)) = Real.sqrt (u n) / 4 := by
          field_simp [(Real.sqrt_pos.mpr two_pos).ne']
        linarith only [h2, h3, Real.sqrt_nonneg (u n)]
      have hsq_ux : Real.sqrt (u n) ≤ Real.sqrt x := Real.sqrt_le_sqrt hu_lt_x.le
      linarith only [hsx_le, hdiv_le, hA_half, hlog_half, hsq_ux,
        show s_x / 2 - Real.log r_x / s_x = s_x / 2 + (-Real.log r_x / s_x) by ring]
    have htv_x := hconv_x (hattain n).1 hx_inv hxn hxm (floorTVThresh s_x r_x) ht_lo ht_hi
    have hHx_le : floorTVH s_x r_x ≤ δ + Cconv / Real.sqrt x := by
      have htv_eq : floorTVH s_x r_x = stdNormalCDF (floorTVThresh s_x r_x) - r_x * stdNormalCDF (floorTVThresh s_x r_x - s_x) := by
        simp [floorTVH, hsx_pos.ne']
      rw [htv_eq]; exact htv_x
    -- On the other hand, `floorTVH s_u r_u > δ + Cconv / √(u n) ≥ δ + Cconv / √x` and `floorTVH s_x r_x > floorTVH s_u r_u`
    have hHu_lt_Hx : floorTVH s_u r_u < floorTVH s_x r_x := by
      have hu_gt_e2 : Real.exp 2 < u n :=
        (Real.exp_lt_exp.mpr (by norm_num : (2 : ℝ) < 5)).trans hexp5
      exact floorTV_floorSelf_strictMono hVw hχ hn1
        (Set.mem_Ioi.mpr hu_gt_e2) (Set.mem_Ioi.mpr (hu_gt_e2.trans hu_lt_x)) hu_lt_x
    have hru_gt_a : a < r_u := by
      unfold r_u floorSelf a
      have hlt : b / Real.sqrt (binaryVariance W) <
          (b + Real.log (u n) / (2 * Real.sqrt (u n))) / Real.sqrt (binaryVariance W) := by
        apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr hVw)
        have hlog0 : 0 < Real.log (u n) := by
          have : 5 < Real.log (u n) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) hexp5
          linarith
        linarith [div_pos hlog0 (by positivity : (0 : ℝ) < 2 * Real.sqrt (u n))]
      have hsm : StrictMono stdNormalCDF := strictMono_of_deriv_pos fun z => by
        rw [(hasDerivAt_stdNormalCDF z).deriv]; exact stdNormalPDF_pos z
      exact hsm hlt
    have hsub_u : (1 + γ) * (r_u - a) < floorTVH s_u r_u - (1 - r_u) :=
      (lt_div_iff₀ (sub_pos.mpr hru_gt_a)).mp hrat_n
    have hself_u := floorSelf_expand (b := b) hVw hu_gt1
    have hrem_le : (Real.log (u n)) ^ 2 / (4 * binaryVariance W * u n) ≤
        (c / 2) * (Real.log (u n) / Real.sqrt (u n)) := by
      have heq : (Real.log (u n)) ^ 2 / (4 * binaryVariance W * u n) =
          (Real.log (u n) / Real.sqrt (u n)) * (Real.log (u n) / Real.sqrt (u n)) / (4 * binaryVariance W) := by
        field_simp [hVw.ne', hu_pos.ne', (Real.sqrt_pos.mpr hu_pos).ne']
        rw [Real.sq_sqrt hu_pos.le]
      rw [heq]
      have h1 : (Real.log (u n) / Real.sqrt (u n)) * (Real.log (u n) / Real.sqrt (u n)) ≤
          (2 * binaryVariance W * c) * (Real.log (u n) / Real.sqrt (u n)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hlog_sqrt_n) (div_nonneg (Real.log_nonneg hu_gt1) (Real.sqrt_nonneg _))
      calc
        (Real.log (u n) / Real.sqrt (u n)) * (Real.log (u n) / Real.sqrt (u n)) / (4 * binaryVariance W)
            ≤ (2 * binaryVariance W * c) * (Real.log (u n) / Real.sqrt (u n)) / (4 * binaryVariance W) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        _ = (c / 2) * (Real.log (u n) / Real.sqrt (u n)) := by field_simp [hVw.ne']; ring
    have hru_lb : (c / 2) * (Real.log (u n) / Real.sqrt (u n)) ≤ r_u - a := by
      have hlo := (abs_le.mp hself_u).1
      change -(Real.log (u n) ^ 2 / (4 * binaryVariance W * u n)) ≤
        r_u - (a + c * (Real.log (u n) / Real.sqrt (u n))) at hlo
      linarith only [hlo, hrem_le]
    have hCconv_le : Cconv / Real.sqrt x ≤ γ * (r_u - a) := by
      have h1 : Cconv / Real.sqrt x ≤ Cconv / Real.sqrt (u n) :=
        div_le_div_of_nonneg_left hCconv.le (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_le_sqrt hu_lt_x.le)
      have hlogu_big : 2 * Cconv / (γ * c) + 2 < Real.log (u n) := by
        have hlt : Real.exp (2 * Cconv / (γ * c) + 2) < u n := lt_of_le_of_lt (le_max_left _ _) hu_big
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt
      have h2 : 2 * Cconv ≤ γ * c * Real.log (u n) := by
        have hmul := (div_lt_iff₀ (mul_pos hγ hc0)).mp (by linarith only [hlogu_big] : 2 * Cconv / (γ * c) < Real.log (u n))
        linarith only [hmul, show Real.log (u n) * (γ * c) = γ * c * Real.log (u n) by ring]
      have h3 : Cconv / Real.sqrt (u n) ≤ γ * ((c / 2) * (Real.log (u n) / Real.sqrt (u n))) := by
        have hdiv := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (u n))
        have hl : 2 * Cconv / (2 * Real.sqrt (u n)) = Cconv / Real.sqrt (u n) := by ring
        have hr : γ * c * Real.log (u n) / (2 * Real.sqrt (u n)) =
            γ * ((c / 2) * (Real.log (u n) / Real.sqrt (u n))) := by ring
        linarith only [hdiv, hl, hr]
      exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left hru_lb hγ.le))
    have hring : (1 - r_u) + (1 + γ) * (r_u - a) = δ + γ * (r_u - a) := by unfold δ; ring
    linarith only [hHx_le, hHu_lt_Hx, hsub_u, hCconv_le, hring]
  -- **Combine brackets to prove (1) attainment, (2) eq. 15, (3) eq. 14**
  refine ⟨Eventually.of_forall hattain, ?_, ?_⟩
  · -- Eq. (15): `floorCritF h χ n (y n) - C₀ → 0`
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    obtain ⟨u_lo, hlo_sol, hlo_lim, hlo_y⟩ := hlower_K (ε' / 2) (half_pos hε')
    obtain ⟨u_hi, hhi_sol, hhi_lim, hhi_y⟩ := hupper_K (ε' / 2) (half_pos hε')
    have hpert_lo := floorCritF_perturb hh hχ hCp.le hlo_lim (y := fun n => u_lo n - C_p * Real.sqrt (u_lo n))
      (by filter_upwards [hlo_sol] with n ⟨hexp5, _⟩
          have hu0 : 0 < u_lo n := (Real.exp_pos 5).trans hexp5
          rw [show u_lo n - C_p * Real.sqrt (u_lo n) - u_lo n = -(C_p * Real.sqrt (u_lo n)) by ring,
            abs_neg, abs_of_nonneg (by positivity)])
    have hpert_hi := floorCritF_perturb hh hχ hCp.le hhi_lim (y := fun n => u_hi n + C_p * Real.sqrt (u_hi n))
      (by filter_upwards [hhi_sol] with n ⟨hexp5, _⟩
          have hu0 : 0 < u_hi n := (Real.exp_pos 5).trans hexp5
          rw [show u_hi n + C_p * Real.sqrt (u_hi n) - u_hi n = C_p * Real.sqrt (u_hi n) by ring,
            abs_of_nonneg (by positivity)])
    have hlo_tend : Tendsto u_lo atTop atTop := by
      have hmul := Tendsto.pos_mul_atTop zero_lt_one hlo_lim hu0_tend
      refine hmul.congr' ?_
      filter_upwards [hu0_tend.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
      exact div_mul_cancel₀ _ hn.ne'
    have hfilt : ∀ᶠ n : ℕ in atTop,
        dist (floorCritF h χ n (y n) - C₀) 0 < ε' := by
      filter_upwards [hlo_sol, hhi_sol, hlo_y, hhi_y,
        hpert_lo.eventually (Metric.ball_mem_nhds 0 (half_pos hε')),
        hpert_hi.eventually (Metric.ball_mem_nhds 0 (half_pos hε')),
        hlo_tend.eventually (eventually_gt_atTop ((C_p + Real.exp 5) ^ 2 + 1)),
        eventually_ge_atTop 1]
        with n ⟨hlo_e5, hlo_K⟩ ⟨hhi_e5, hhi_K⟩ hly hhy hplo hphi hlo_big hn1
      have hlo_m_gt : Real.exp 5 < u_lo n - C_p * Real.sqrt (u_lo n) := by
        have hsq : C_p + Real.exp 5 < Real.sqrt (u_lo n) := by
          have h1 := Real.sqrt_lt_sqrt (by positivity) hlo_big
          have h2 : C_p + Real.exp 5 < Real.sqrt ((C_p + Real.exp 5) ^ 2 + 1) := by
            have := Real.sqrt_lt_sqrt (by positivity) (show (C_p + Real.exp 5) ^ 2 < (C_p + Real.exp 5) ^ 2 + 1 by linarith)
            rwa [Real.sqrt_sq (by positivity)] at this
          linarith only [h1, h2]
        have hsq1 : 1 ≤ Real.sqrt (u_lo n) := by
          have : 1 ≤ u_lo n := le_of_lt ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 5)).trans hlo_e5)
          simpa using Real.sqrt_le_sqrt this
        have hmul : (C_p + Real.exp 5) * Real.sqrt (u_lo n) < u_lo n := by
          have h0 : 0 < u_lo n := (Real.exp_pos 5).trans hlo_e5
          have h := mul_lt_mul_of_pos_right hsq (Real.sqrt_pos.mpr h0)
          rwa [Real.mul_self_sqrt h0.le] at h
        nlinarith [Real.exp_pos 5, hsq1, hmul]
      have hanti := floorCritF_strictAnti (h := h) (n := n) hχ
      have hF_le : floorCritF h χ n (y n) ≤ floorCritF h χ n (u_lo n - C_p * Real.sqrt (u_lo n)) := by
        rcases eq_or_lt_of_le hly with heq | hlt
        · rw [heq]
        · exact (hanti (Set.mem_Ioi.mpr hlo_m_gt) (Set.mem_Ioi.mpr (hlo_m_gt.trans hlt)) hlt).le
      have hF_ge : floorCritF h χ n (u_hi n + C_p * Real.sqrt (u_hi n)) ≤ floorCritF h χ n (y n) := by
        rcases eq_or_lt_of_le hhy with heq | hlt
        · rw [heq]
        · exact (hanti (Set.mem_Ioi.mpr (hlo_m_gt.trans_le hly))
            (Set.mem_Ioi.mpr ((hlo_m_gt.trans_le hly).trans hlt)) hlt).le
      rw [Real.dist_eq, sub_zero, hlo_K] at hplo
      rw [Real.dist_eq, sub_zero, hhi_K] at hphi
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith only [hF_le, hF_ge, (abs_lt.mp hplo).1, (abs_lt.mp hplo).2,
        (abs_lt.mp hphi).1, (abs_lt.mp hphi).2]
    obtain ⟨N, hN⟩ := eventually_atTop.mp hfilt
    refine ⟨N, fun n hn => ?_⟩
    have hdist := hN n hn
    have heq : h ^ 2 * (n : ℝ) / (χ * (y n) ^ 2) -
        (Real.log (y n) - 5 * Real.log (Real.log (y n)) +
          2 * Real.log (h * Real.sqrt a / (c * Real.sqrt (2 * Real.pi)))) =
        floorCritF h χ n (y n) - C₀ := by
      unfold floorCritF C₀; ring
    simpa only [y, heq] using hdist
  · -- Eq. (14): `log M* / ((√2 D h / √χ) √(n / log n)) → 1`, i.e., `y n / floorCritU0 h χ n → 1`
    obtain ⟨u_lo, hlo_sol, hlo_lim, hlo_y⟩ := hlower_K 1 zero_lt_one
    obtain ⟨u_hi, hhi_sol, hhi_lim, hhi_y⟩ := hupper_K 1 zero_lt_one
    have hdiv_sqrt : ∀ (u : ℕ → ℝ), Tendsto (fun n => u n / floorCritU0 h χ n) atTop (𝓝 1) →
        Tendsto (fun n => Real.sqrt (u n) / floorCritU0 h χ n) atTop (𝓝 0) := by
      intro u hu_lim
      have h1 : Tendsto (fun n => Real.sqrt (u n / floorCritU0 h χ n) / Real.sqrt (floorCritU0 h χ n))
          atTop (𝓝 0) :=
        (Real.continuous_sqrt.continuousAt.tendsto.comp hu_lim).div_atTop
          (Real.tendsto_sqrt_atTop.comp hu0_tend)
      refine h1.congr' ?_
      filter_upwards [hu_lim.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)),
        hu0_tend.eventually (eventually_gt_atTop (0 : ℝ))] with n hpos hu0_pos
      have hu_pos : 0 < u n := (div_pos_iff_of_pos_right hu0_pos).mp hpos
      rw [Real.sqrt_div hu_pos.le, div_div, Real.mul_self_sqrt hu0_pos.le]
    have hlo_ratio : Tendsto (fun n => (u_lo n - C_p * Real.sqrt (u_lo n)) / floorCritU0 h χ n) atTop (𝓝 1) := by
      have h1 := hlo_lim.sub ((hdiv_sqrt u_lo hlo_lim).const_mul C_p)
      rw [mul_zero, sub_zero] at h1
      refine h1.congr fun n => ?_; ring
    have hhi_ratio : Tendsto (fun n => (u_hi n + C_p * Real.sqrt (u_hi n)) / floorCritU0 h χ n) atTop (𝓝 1) := by
      have h1 := hhi_lim.add ((hdiv_sqrt u_hi hhi_lim).const_mul C_p)
      rw [mul_zero, add_zero] at h1
      refine h1.congr fun n => ?_; ring
    have hy_ratio : Tendsto (fun n => y n / floorCritU0 h χ n) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_ratio hhi_ratio ?_ ?_
      · filter_upwards [hlo_y, hu0_tend.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hu0_pos
        exact div_le_div_of_nonneg_right hn hu0_pos.le
      · filter_upwards [hhi_y, hu0_tend.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hu0_pos
        exact div_le_div_of_nonneg_right hn hu0_pos.le
    refine hy_ratio.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    unfold y floorCritU0
    field_simp [hD'.ne', hh.ne', (Real.sqrt_pos.mpr hχ).ne',
      (Real.sqrt_pos.mpr (div_pos hn0 hlog0)).ne', (Real.sqrt_pos.mpr two_pos).ne']

end

run_cmd do
  for result in #[``floorCritU0, ``keyless_tv_floor] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
