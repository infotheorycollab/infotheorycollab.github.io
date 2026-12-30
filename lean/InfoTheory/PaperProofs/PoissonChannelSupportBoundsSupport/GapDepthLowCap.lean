/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.EntireGapSecondDeriv
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthFull

/-!
# Theorem 7 (Part 3 Completion): Unconditional Low-Intensity Cap and Global Gap-Depth Bound

Discharges the low-intensity atom cap (`hlow_count`) and local window cap (`hloc`) in
`theorem7_part3_global_gap_depth_bound` using `EntireGapSecondDeriv` (`G(0) = 1`, polynomial-in-`B`
growth `‖G(z)‖ ≤ M exp(‖z‖ - z.re)`, real-axis Rolle bridge) and
`jensen_exp_norm_sub_re_divisor_bound`, completing Handover item 10 for Theorem 7 (`thm:gap-depth`).
-/

open scoped BigOperators Topology Classical Real
open Filter Real Set Metric MeasureTheory MeromorphicOn
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

set_option maxHeartbeats 600000 in
/-- **Low-Intensity Atom Cap via `entireGapSecondDeriv` and Jensen's Formula:**
    For every `lam₀ ≥ 0`, there exists `C_low > 0` such that for every `A ≥ 1`, every
    `opt : ShamaiOptimizer lam₀ A`, and every `U ∈ (0, A + lam₀]`:
    the number of support atoms of `opt` (in total intensity `u = pts i + lam₀`) in `[0, U]`
    is at most `(e / 2) * U + C_low * log (1 + A + lam₀)`. -/
theorem low_intensity_atom_count_le {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ C_low : ℝ, 0 < C_low ∧ ∀ {A U : ℝ} (hA : 1 ≤ A) (hU0 : 0 < U) (hUB : U ≤ A + lam₀)
      (opt : ShamaiOptimizer lam₀ A),
      let S_all : Finset ℝ := Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)
      ((S_all.filter (fun u => u ≤ U)).card : ℝ) ≤
        (Real.exp 1 / 2) * U + C_low * Real.log (1 + (A + lam₀)) := by
  obtain ⟨C_lam, hClam_pos, hClam_bd⟩ := entireGapSecondDeriv_poly_growth hlam
  -- Choose `C_low` large enough to absorb `log(1 + C_lam * e * (1 + B) * (1 + 3 e B + e^2 B^2))` + constant `3`
  -- since `1 + A + lam₀ ≥ 2`, `log(1 + A + lam₀) ≥ log 2 > 1/2`!
  set C_low : ℝ := (Real.log (1 + C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2)) + 4) / Real.log 2 + 10
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc1_nn : 0 ≤ Real.log (1 + C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2)) :=
    Real.log_nonneg (by linarith [show 0 < C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2) by positivity])
  have hClow_pos : 0 < C_low := by
    dsimp [C_low]
    have hdiv : 0 ≤ (Real.log (1 + C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2)) + 4) / Real.log 2 :=
      div_nonneg (by linarith) hlog2.le
    linarith
  refine ⟨C_low, hClow_pos, fun {A U} hA hU0 hUB opt => ?_⟩
  intro S_all
  have hA_pos : 0 < A := by linarith
  set B : ℝ := A + lam₀
  have hB_ge1 : 1 ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  set S_le : Finset ℝ := S_all.filter (fun u => u ≤ U)
  set S_pos : Finset ℝ := S_le.filter (fun u => 0 < u)
  -- At most 1 atom has `u ≤ 0` (namely `u = 0` when `lam₀ = 0`):
  have hcard_le : S_le.card ≤ S_pos.card + 1 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := S_le) (p := fun u => 0 < u)
    have hnonpos : (S_le.filter (fun u => ¬ 0 < u)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      have hx1 : x ∈ S_all := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hy1 : y ∈ S_all := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hy1
      have hxn : 0 ≤ opt.pts ix + lam₀ := add_nonneg (opt.pts_mem ix).1 hlam
      have hyn : 0 ≤ opt.pts iy + lam₀ := add_nonneg (opt.pts_mem iy).1 hlam
      have hx0 : ¬ 0 < opt.pts ix + lam₀ := (Finset.mem_filter.mp hx).2
      have hy0 : ¬ 0 < opt.pts iy + lam₀ := (Finset.mem_filter.mp hy).2
      linarith
    dsimp [S_pos] at *; omega
  by_cases hSpos_le2 : S_pos.card ≤ 2
  · -- Then `S_le.card ≤ 3 ≤ C_low * log(1 + B)`!
    have hlogB : Real.log 2 ≤ Real.log (1 + B) := Real.log_le_log (by norm_num) (by linarith)
    have h3_le : (3 : ℝ) ≤ C_low * Real.log (1 + B) := by
      have h1 : (4 : ℝ) / Real.log 2 ≤ C_low := by
        dsimp [C_low]
        rw [add_div]
        have : 0 ≤ Real.log (1 + C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2)) / Real.log 2 :=
          div_nonneg hc1_nn hlog2.le
        linarith
      have h2 := mul_le_mul h1 hlogB hlog2.le hClow_pos.le
      rw [div_mul_cancel₀ _ hlog2.ne'] at h2
      linarith
    have hcard_cast : (S_le.card : ℝ) ≤ 3 := by exact_mod_cast (show S_le.card ≤ 3 by omega)
    have hpos_eU : 0 ≤ (Real.exp 1 / 2) * U := by positivity
    linarith
  · push Not at hSpos_le2
    have hne : S_pos.Nonempty := Finset.card_pos.mp (by omega)
    set a : ℝ := S_pos.min' hne
    have ha_mem : a ∈ S_pos := Finset.min'_mem S_pos hne
    have ha_pos : 0 < a := (Finset.mem_filter.mp ha_mem).2
    have ha_le_U : a ≤ U := (Finset.mem_filter.mp (Finset.mem_filter.mp ha_mem).1).2
    have ha_ge_lam : lam₀ ≤ a := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha_mem).1).1
      linarith [(opt.pts_mem i).1]
    -- Every `u ∈ S_pos` lies in `[a, U]`, so `S_pos ⊆ S_ab`:
    have hSpos_sub : S_pos ⊆ S_all.filter (fun u => a ≤ u ∧ u ≤ U) := fun u hu => by
      have hu1 := Finset.mem_filter.mp hu
      have hu2 := Finset.mem_filter.mp hu1.1
      exact Finset.mem_filter.mpr ⟨hu2.1, Finset.min'_le S_pos u hu, hu2.2⟩
    obtain ⟨Z, hZ_mem, hZ_zero, hZ_card⟩ :=
      rolle_zeros_of_shamaiOptimizer hlam hA_pos ha_pos ha_le_U ha_ge_lam hUB opt
    -- Apply `jensen_exp_norm_sub_re_divisor_bound` to `G = entireGapSecondDeriv opt` on `closedBall 0 U`!
    set G : ℂ → ℂ := entireGapSecondDeriv opt
    have hG_diff : Differentiable ℂ G := (entireGapSecondDeriv_differentiable_and_growth hlam hA_pos opt).1
    have hG_an : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) (Real.exp 1 * U)) := fun z _ =>
      hG_diff.analyticAt z
    have hG0 : G 0 = 1 := entireGapSecondDeriv_zero opt
    set M : ℝ := (1 + C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2)) * (1 + B) ^ 4
    have hM_ge1 : 1 ≤ M := by
      have h1 : 1 ≤ 1 + C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2) := by
        linarith [show 0 < C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2) by positivity]
      have h2 : 1 ≤ (1 + B) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    have hbound : ∀ z ∈ sphere (0 : ℂ) (Real.exp 1 * U), ‖G z‖ ≤ M * Real.exp (‖z‖ - z.re) := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have h1 := hClam_bd hA opt z
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have hz_le : ‖z‖ ≤ Real.exp 1 * (1 + B) := by rw [hz]; nlinarith [Real.exp_pos 1]
      have h1B : 1 ≤ 1 + B := by linarith
      have hquad : 1 + 3 * ‖z‖ + ‖z‖ ^ 2 ≤ (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2) * (1 + B) ^ 2 := by
        have hsq : ‖z‖ ^ 2 ≤ Real.exp 1 ^ 2 * (1 + B) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg z) hz_le 2
          rwa [mul_pow] at this
        have hlin : 3 * ‖z‖ ≤ 3 * Real.exp 1 * (1 + B) ^ 2 := by
          have : 1 + B ≤ (1 + B) ^ 2 := by nlinarith
          nlinarith [Real.exp_pos 1]
        have h1sq : 1 ≤ (1 + B) ^ 2 := by nlinarith
        nlinarith
      have hprod : C_lam * (1 + B) * ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2) ≤
          C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2) * (1 + B) ^ 4 := by
        have ha : C_lam * (1 + B) * ‖z‖ ≤ C_lam * Real.exp 1 * (1 + B) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hz_le (show 0 ≤ C_lam * (1 + B) by positivity)
          linarith [show C_lam * (1 + B) * (Real.exp 1 * (1 + B)) = C_lam * Real.exp 1 * (1 + B) ^ 2 by ring]
        have hb := mul_le_mul ha hquad (by positivity) (by positivity)
        linarith [show C_lam * Real.exp 1 * (1 + B) ^ 2 * ((1 + 3 * Real.exp 1 + Real.exp 1 ^ 2) * (1 + B) ^ 2) =
          C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2) * (1 + B) ^ 4 by ring]
      have h14 : 1 ≤ (1 + B) ^ 4 := one_le_pow₀ (by linarith)
      dsimp [M]; linarith
    have hjensen := jensen_exp_norm_sub_re_divisor_bound hU0 hM_ge1 hG_an hG0 hbound
    -- Relate `Z.card` to `∑ᶠ u, (divisor G (closedBall 0 U) u : ℝ)`:
    set R := Real.exp 1 * U
    have hUR : U < R := by
      have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      dsimp [R]; nlinarith
    have hZ_div : ∀ z ∈ Z, (1 : ℝ) ≤ (divisor G (closedBall (0 : ℂ) U) (z : ℂ) : ℝ) := by
      intro z hz
      have hz_mem : (z : ℂ) ∈ closedBall (0 : ℂ) U := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_trans ha_pos (hZ_mem z hz).1)]
        exact (hZ_mem z hz).2.le
      have h1 := divisor_ge_one_of_zero hU0 hUR hG_an
        (by simp only [Complex.ofReal_zero]; rw [hG0]; exact one_ne_zero) hz_mem (hZ_zero z hz)
      exact_mod_cast h1
    have hfin_supp : (Function.support (fun u : ℂ => (divisor G (closedBall (0 : ℂ) U) u : ℝ))).Finite := by
      refine ((divisor G (closedBall (0 : ℂ) U)).finiteSupport (isCompact_closedBall _ _)).subset fun u hu => ?_
      simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hu ⊢
      exact hu
    have hdiv_nn : ∀ u : ℂ, 0 ≤ (divisor G (closedBall (0 : ℂ) U) u : ℝ) := fun u => by
      have h := AnalyticOnNhd.divisor_nonneg (hG_an.mono (closedBall_subset_closedBall hUR.le)) u
      exact_mod_cast h
    have hZ_le_fin : (Z.card : ℝ) ≤ ∑ᶠ u : ℂ, (divisor G (closedBall (0 : ℂ) U) u : ℝ) := by
      let ZC : Finset ℂ := Z.image (fun z : ℝ => (z : ℂ))
      have hZC_card : ZC.card = Z.card :=
        Finset.card_image_of_injective Z Complex.ofReal_injective
      calc (Z.card : ℝ) = (ZC.card : ℝ) := by rw [hZC_card]
        _ = ∑ _u ∈ ZC, (1 : ℝ) := by simp
        _ ≤ ∑ u ∈ ZC, (divisor G (closedBall (0 : ℂ) U) u : ℝ) := by
            refine Finset.sum_le_sum fun u hu => ?_
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
            exact hZ_div z hz
        _ ≤ ∑ᶠ u : ℂ, (divisor G (closedBall (0 : ℂ) U) u : ℝ) := by
            rw [finsum_eq_sum _ hfin_supp]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun u hu => hfin_supp.mem_toFinset.mpr (by
                obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
                have := hZ_div z hz
                simp only [Function.mem_support, ne_eq]; linarith))
              (fun u _ _ => hdiv_nn u)
    have hSpos_card_le : S_pos.card ≤ (Finset.image (fun i => opt.pts i + lam₀) Finset.univ |>.filter (fun u => a ≤ u ∧ u ≤ U)).card :=
      Finset.card_le_card hSpos_sub
    have h2S_le : 2 * (S_le.card : ℝ) - 6 ≤ Real.exp 1 * U + Real.log M := by
      have h3 : (2 * S_le.card : ℝ) ≤ (Z.card : ℝ) + 6 := by
        exact_mod_cast (show 2 * S_le.card ≤ Z.card + 6 by omega)
      linarith only [h3, hZ_le_fin, hjensen]
    -- Finally bound `Real.log M / 2 + 3 ≤ C_low * Real.log (1 + B)`:
    have hlogM : Real.log M =
        Real.log (1 + C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2)) + 4 * Real.log (1 + B) := by
      dsimp [M]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
    have hlogB_ge : Real.log 2 ≤ Real.log (1 + B) := Real.log_le_log (by norm_num) (by linarith)
    have hlogB_pos : 0 < Real.log (1 + B) := lt_of_lt_of_le hlog2 hlogB_ge
    have htail_le : Real.log M / 2 + 3 ≤ C_low * Real.log (1 + B) := by
      rw [hlogM]
      set c1 := Real.log (1 + C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2))
      have hc1_nn : 0 ≤ c1 := Real.log_nonneg (by linarith [show 0 < C_lam * Real.exp 1 * (1 + 3 * Real.exp 1 + Real.exp 1 ^ 2) by positivity])
      have h1 : (c1 + 4) ≤ ((c1 + 4) / Real.log 2) * Real.log (1 + B) := by
        have hmul := mul_le_mul_of_nonneg_left hlogB_ge (div_nonneg (show 0 ≤ c1 + 4 by linarith) hlog2.le)
        rw [div_mul_cancel₀ _ hlog2.ne'] at hmul; exact hmul
      have hC_eq : C_low * Real.log (1 + B) = ((c1 + 4) / Real.log 2) * Real.log (1 + B) + 10 * Real.log (1 + B) := by
        dsimp [C_low, c1]; ring
      linarith only [h1, hC_eq, hc1_nn, hlogB_pos]
    linarith only [h2S_le, htail_le]

/-- **Theorem 7 (Part 3 — Unconditional Global Gap-Depth Support Bound, eq. (52)):**
    Discharges both `hloc` and `hlow_count` in `theorem7_part3_global_gap_depth_bound` using
    `theorem7_part2_local_atom_count_optimizer` and `low_intensity_atom_count_le`. -/
theorem theorem7_part3_complete {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ (K C_low : ℝ), 1 ≤ K ∧ 0 < C_low ∧
      ∀ {A Λ_A Λ' : ℝ} (hA : 1 ≤ A) (opt : ShamaiOptimizer lam₀ A)
        (hS1 : 1 ≤ rootCoord (A + lam₀) - rootCoord lam₀)
        (hΛ'2 : 2 ≤ Λ') (hΛ'_ge : Λ_A + Real.log (K * (1 + (A + lam₀)) ^ 4) ≤ Λ')
        (hΛ'_le : Λ' ≤ (A + lam₀) / 4)
        (hgap : ∀ s : ℝ, rootCoord lam₀ + 1 / 2 ≤ s → s ≤ rootCoord (A + lam₀) - 1 / 2 →
          ∃ t : ℝ, |t - s| ≤ 1 / 2 ∧
            complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ) ≠ 0 ∧
            Real.log (1 / ‖complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ)‖) ≤ Λ_A),
        (opt.k : ℝ) ≤ (Λ' + 1) * (rootCoord (A + lam₀) / (4 * Real.sqrt Λ' / Real.exp 1 - 1) + 2) +
          Real.exp 1 * Λ' + C_low * Real.log (1 + (A + lam₀)) := by
  obtain ⟨K, hK1, hloc_all⟩ := theorem7_part2_local_atom_count_optimizer hlam
  obtain ⟨C_low0, hClow0_pos, hlow_all⟩ := low_intensity_atom_count_le hlam
  -- Add `10` to `C_low0` to absorb the constant `+ 3` in `U = (2(1-1/e)√Λ' + 3/2)^2 / 4 ≤ 2(1-1/e)^2 Λ' + 2`!
  refine ⟨K, C_low0 + 10, hK1, by linarith, fun {A Λ_A Λ'} hA opt hS1 hΛ'2 hΛ'_ge hΛ'_le hgap => ?_⟩
  refine theorem7_part3_global_gap_depth_bound hlam hA hK1 (by linarith) opt hS1 hΛ'2 hΛ'_ge hΛ'_le
    (fun {ζ₀ r R} hr hrR hRζ hζR hne => by
      have hlogpos : 0 < Real.log (R / r) := Real.log_pos (by rw [one_lt_div hr]; exact hrR)
      rw [le_div_iff₀ hlogpos]
      have h := (hloc_all hA opt).2.2 hr hrR hRζ hζR hne
      dsimp only at h ⊢
      linarith only [h]) hgap ?_
  intro S_atoms s_start r
  set B : ℝ := A + lam₀
  have hB_ge1 : 1 ≤ B := by dsimp [B]; linarith
  have hlogB : Real.log 2 ≤ Real.log (1 + B) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  by_cases hcase : 2 * Real.sqrt Λ' + 1 ≤ rootCoord lam₀ + 1 / 2
  · -- Then `s_start = rootCoord lam₀ + 1/2`, so `s_start - r + 1/2 < rootCoord lam₀`, so filter is empty!
    have hs_eq : s_start = rootCoord lam₀ + 1 / 2 := max_eq_right hcase
    have hr_gt1 : 1 < r := (gapDepth_window_params hΛ'2).1
    have hempty : S_atoms.filter (fun x => x < s_start - r + 1 / 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hge : rootCoord lam₀ ≤ rootCoord (opt.pts i + lam₀) := by
        unfold rootCoord; gcongr; linarith [(opt.pts_mem i).1]
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hlogB_pos : 0 < Real.log (1 + (A + lam₀)) := by dsimp [B] at hlogB; linarith
    nlinarith [Real.exp_pos 1, hClow0_pos, hlogB_pos]
  · push Not at hcase
    have hs_eq : s_start = 2 * Real.sqrt Λ' + 1 := max_eq_left hcase.le
    set x_cut : ℝ := s_start - r + 1 / 2
    have hx_cut_pos : 0 < x_cut := by
      dsimp [x_cut]; rw [hs_eq]; dsimp [r]
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hdiv : 2 * Real.sqrt Λ' / Real.exp 1 ≤ Real.sqrt Λ' := by
        rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith [Real.sqrt_nonneg Λ']
      linarith [Real.sqrt_nonneg Λ']
    set U : ℝ := min (x_cut ^ 2 / 4) B
    have hU_pos : 0 < U := lt_min (by positivity) (by linarith)
    have hU_le_B : U ≤ B := min_le_right _ _
    have hcard_map : (S_atoms.filter (fun x => x < x_cut)).card ≤
        ((Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)).filter (fun u => u ≤ U)).card := by
      -- Map `u ↦ rootCoord u` is injective on `u ≥ 0` and maps `{u ≤ U}` onto `{x ≤ rootCoord U}`!
      -- Actually every atom with `rootCoord u < x_cut` has `u < x_cut^2 / 4` and `u ≤ B`, hence `u ≤ U`!
      have hsub : S_atoms.filter (fun x => x < x_cut) ⊆
          ((Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)).filter (fun u => u ≤ U)).image rootCoord := by
        intro x hx
        have hx1 := Finset.mem_filter.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1.1
        refine Finset.mem_image.mpr ⟨opt.pts i + lam₀, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩, rfl⟩
        refine le_min ?_ (by dsimp [B]; linarith [(opt.pts_mem i).2])
        have hx1_lt : 2 * Real.sqrt (opt.pts i + lam₀) < x_cut := hx1.2
        have hsq : (2 * Real.sqrt (opt.pts i + lam₀)) ^ 2 ≤ x_cut ^ 2 :=
          pow_le_pow_left₀ (by positivity) hx1_lt.le 2
        rw [mul_pow, Real.sq_sqrt (add_nonneg (opt.pts_mem i).1 hlam)] at hsq
        linarith
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hlow := hlow_all hA hU_pos hU_le_B opt
    have hU_le_cut : U ≤ x_cut ^ 2 / 4 := min_le_left _ _
    -- Bound `(e / 2) * (x_cut^2 / 4) ≤ e * Λ' + 4`!
    -- `x_cut = 2(1 - 1/e) √Λ' + 3/2`, so `x_cut^2 / 4 ≤ 2(1 - 1/e)^2 Λ' + 2 * (3/4)^2 ≤ 2 Λ' + 2`!
    -- Wait: `(e / 2) * (2 (1 - 1/e)^2 Λ' + 9/8) = e (1 - 1/e)^2 Λ' + 9e/16 < e Λ' + 2`!
    have hx_cut_sq : x_cut ^ 2 / 4 ≤ 2 * (1 - (Real.exp 1)⁻¹) ^ 2 * Λ' + 2 := by
      have h1 : x_cut / 2 = (1 - (Real.exp 1)⁻¹) * Real.sqrt Λ' + 3 / 4 := by
        dsimp [x_cut]; rw [hs_eq]; dsimp [r]; ring
      have h2 : x_cut ^ 2 / 4 = (x_cut / 2) ^ 2 := by ring
      rw [h2, h1]
      have h3 : ((1 - (Real.exp 1)⁻¹) * Real.sqrt Λ' + 3 / 4) ^ 2 ≤
          2 * ((1 - (Real.exp 1)⁻¹) * Real.sqrt Λ') ^ 2 + 2 * (3 / 4 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((1 - (Real.exp 1)⁻¹) * Real.sqrt Λ' - 3 / 4)]
      rw [mul_pow, Real.sq_sqrt (by linarith)] at h3
      linarith
    have h1me_le1 : (1 - (Real.exp 1)⁻¹) ^ 2 ≤ 1 := by
      have hinv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
      have hinv_lt1 : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr one_pos)
      nlinarith
    have heU_le : (Real.exp 1 / 2) * U ≤ Real.exp 1 * Λ' + Real.exp 1 := by
      calc (Real.exp 1 / 2) * U
          ≤ (Real.exp 1 / 2) * (2 * (1 - (Real.exp 1)⁻¹) ^ 2 * Λ' + 2) :=
            mul_le_mul_of_nonneg_left (hU_le_cut.trans hx_cut_sq) (by positivity)
        _ = Real.exp 1 * (1 - (Real.exp 1)⁻¹) ^ 2 * Λ' + Real.exp 1 := by ring
        _ ≤ Real.exp 1 * 1 * Λ' + Real.exp 1 := by
            have hmul : Real.exp 1 * ((1 - (Real.exp 1)⁻¹) ^ 2 * Λ') ≤ Real.exp 1 * (1 * Λ') :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1me_le1 (by linarith)) (Real.exp_pos 1).le
            linarith only [hmul]
        _ = Real.exp 1 * Λ' + Real.exp 1 := by ring
    have he_le : Real.exp 1 ≤ 10 * Real.log (1 + B) := by
      have he := Real.exp_one_lt_d9
      linarith
    have hcard_cast : ((S_atoms.filter (fun x => x < x_cut)).card : ℝ) ≤
        (((Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)).filter (fun u => u ≤ U)).card : ℝ) := by
      exact_mod_cast hcard_map
    linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
