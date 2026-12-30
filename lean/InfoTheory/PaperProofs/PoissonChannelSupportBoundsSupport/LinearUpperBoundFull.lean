/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.EntireGapSecondDeriv
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBoundParseval

/-!
# Theorem 6 (Complete): Improved Linear Upper Bound `N(λ₀, A) ≤ (173/250) A + O_{λ₀}(√A)`

Closes Handover Item **12** (`thm:0692-upper`, eq. (42) of
`paper/poisson-channel-support-bounds/main.tex`) by combining:
1. `lowerSegment_atom_count_le`: completely unconditional lower-segment count
   `n_lo ≤ κ * (37 / 100) * B + C_lo * √B` on `[λ₀, (37/100) B]`, proved by feeding
   `entireGapSecondDeriv opt` (`EntireGapSecondDeriv.lean`) into `displacedDisk_zero_count_bound`
   (`LinearUpperBoundParseval.lean`).
2. `theorem6_linear_upper_full`: combines `lowerSegment_atom_count_le` with
   `upperDisk_atom_count_bound` (for the peak-anchored analytic KKT function `F_B` on
   `closedBall (-1) ((49/50) √B)`) via `theorem5_linear_upper_bound_assembly` (`LinearUpperBound.lean`)
   to obtain `opt.k ≤ (173 / 250) * A + C * √A`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset Complex Metric
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- **Theorem 6 (Unconditional Lower-Segment Count on `[λ₀, (37/100) B]`):**
    Fix `λ₀ ≥ 0`. There exists `C_lo > 0` such that for all `A ≥ 1` and every
    `opt : ShamaiOptimizer lam₀ A`, the number of distinct support points in
    `[λ₀, (37/100)(A + λ₀)]` satisfies
    `n_lo ≤ kappaConst * ((1 - 63/100) * (A + λ₀)) + C_lo * √(A + λ₀)`. -/
theorem lowerSegment_atom_count_le {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ C_lo : ℝ, 0 < C_lo ∧
      ∀ {A : ℝ} (hA : 1 ≤ A) (opt : ShamaiOptimizer lam₀ A),
        let B := A + lam₀
        let L₀ := (1 - 63 / 100 : ℝ) * B
        (((Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)).filter (fun u => u ≤ L₀)).card : ℝ) ≤
          kappaConst * L₀ + C_lo * Real.sqrt B := by
  obtain ⟨C_lam, hClam_pos, hgrowth⟩ := entireGapSecondDeriv_poly_growth hlam
  -- On `sphere ((12/5) L₀) ((14/5) L₀)`, `‖z‖ ≤ (26/5) L₀ ≤ 2 B`, so
  -- `log ‖G z‖ ≤ ‖z‖ - z.re + log(1 + C_lam * (1 + B) * (2 B) * (1 + 6 B + 4 B^2)) ≤ ‖z‖ - z.re + M_0 * √B`!
  set M_0 : ℝ := Real.log (1 + 44 * C_lam) + 10
  have hM0_pos : 0 < M_0 := by
    dsimp only [M_0]
    have : 0 ≤ Real.log (1 + 44 * C_lam) := Real.log_nonneg (by linarith)
    linarith
  set C_lo : ℝ := M_0 / (2 * Real.log (8 / 5)) + 4
  refine ⟨C_lo, by have : 0 < Real.log (8 / 5 : ℝ) := Real.log_pos (by norm_num); positivity, fun {A} hA opt => ?_⟩
  intro B L₀
  have hA_pos : 0 < A := by linarith
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hL0_pos : 0 < L₀ := by dsimp [L₀]; positivity
  set S_lo := (Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)).filter (fun u => u ≤ L₀)
  set S_pos := S_lo.filter (fun u => 0 < u)
  have hSlo_le : S_lo.card ≤ S_pos.card + 1 := by
    have hsub : S_lo ⊆ insert (0 : ℝ) S_pos := by
      intro u hu
      by_cases hu0 : 0 < u
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu, hu0⟩)
      · have hu_nn : 0 ≤ u := by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
          linarith [(opt.pts_mem i).1]
        have : u = 0 := le_antisymm (not_lt.mp hu0) hu_nn
        rw [this]; exact Finset.mem_insert_self _ _
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  by_cases hcard : S_pos.card < 2
  · have h1 : (S_lo.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : S_lo.card ≤ 2)
    have hrt : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB1
    have hκ_nn : 0 ≤ kappaConst := by
      unfold kappaConst kappaSeries
      have hlog85 : 0 < Real.log (8 / 5 : ℝ) := Real.log_pos (by norm_num)
      exact div_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun k => by unfold kappaCoeff; positivity)) hlog85.le
    have hClo_ge2 : 2 ≤ C_lo := by
      dsimp only [C_lo]; have : 0 < Real.log (8 / 5 : ℝ) := Real.log_pos (by norm_num); linarith [div_nonneg hM0_pos.le (by positivity : (0 : ℝ) ≤ 2 * Real.log (8 / 5))]
    nlinarith
  · have hSpos_ge2 : 2 ≤ S_pos.card := Nat.le_of_not_lt hcard
    have hSpos_ne : S_pos.Nonempty := Finset.card_pos.mp (by omega)
    set a : ℝ := S_pos.min' hSpos_ne
    have ha_mem : a ∈ S_pos := Finset.min'_mem S_pos hSpos_ne
    have ha_pos : 0 < a := (Finset.mem_filter.mp ha_mem).2
    have ha_le_L0 : a ≤ L₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha_mem).1).2
    have hlam_le_a : lam₀ ≤ a := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha_mem).1).1
      linarith [(opt.pts_mem i).1]
    have hL0_le_B : L₀ ≤ B := by dsimp [L₀]; linarith
    obtain ⟨Z, hZ_sub, hZ_zero, hZ_card⟩ :=
      rolle_zeros_of_shamaiOptimizer hlam hA_pos ha_pos ha_le_L0 hlam_le_a hL0_le_B opt
    have hSpos_le_Sa : S_pos.card ≤
        ((Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)).filter (fun u => a ≤ u ∧ u ≤ L₀)).card := by
      refine Finset.card_le_card fun u hu => ?_
      have h1 := Finset.mem_filter.mp hu
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨h2.1, Finset.min'_le S_pos u hu, h2.2⟩
    -- Apply `displacedDisk_zero_count_bound` to `entireGapSecondDeriv opt` with `M = M_0 * √B`:
    have hG_ana : AnalyticOnNhd ℂ (entireGapSecondDeriv opt) (closedBall (((12 / 5 : ℝ) * L₀ : ℝ) : ℂ) ((14 / 5 : ℝ) * L₀)) :=
      ((entireGapSecondDeriv_differentiable_and_growth hlam hA_pos opt).1).differentiableOn.analyticOnNhd isOpen_univ |>.mono (subset_univ _)
    have hG_bd : ∀ z ∈ sphere (((12 / 5 : ℝ) * L₀ : ℝ) : ℂ) ((14 / 5 : ℝ) * L₀),
        Real.log ‖entireGapSecondDeriv opt z‖ ≤ ‖z‖ - z.re + M_0 * Real.sqrt B := by
      intro z hz
      have hz_norm : ‖z‖ ≤ 2 * B := by
        have h1 : ‖z - (((12 / 5 : ℝ) * L₀ : ℝ) : ℂ)‖ = (14 / 5 : ℝ) * L₀ := mem_sphere_iff_norm.mp hz
        have h2 : ‖z‖ ≤ ‖z - (((12 / 5 : ℝ) * L₀ : ℝ) : ℂ)‖ + ‖(((12 / 5 : ℝ) * L₀ : ℝ) : ℂ)‖ := by
          calc ‖z‖ = ‖(z - (((12 / 5 : ℝ) * L₀ : ℝ) : ℂ)) + (((12 / 5 : ℝ) * L₀ : ℝ) : ℂ)‖ := by ring_nf
            _ ≤ ‖z - (((12 / 5 : ℝ) * L₀ : ℝ) : ℂ)‖ + ‖(((12 / 5 : ℝ) * L₀ : ℝ) : ℂ)‖ := norm_add_le _ _
        rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
        dsimp only [L₀] at h2; linarith
      have hg := hgrowth hA opt z
      have hpoly : 1 + C_lam * (1 + B) * ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2) ≤ (1 + 44 * C_lam) * B ^ (4 : ℕ) := by
        have h1B : 1 + B ≤ 2 * B := by linarith
        have hquad : 1 + 3 * ‖z‖ + ‖z‖ ^ 2 ≤ 11 * B ^ (2 : ℕ) := by
          have : ‖z‖ ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
          nlinarith
        have hB4 : (1 : ℝ) ≤ B ^ (4 : ℕ) := one_le_pow₀ hB1
        have hprod : (1 + B) * ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2) ≤ (2 * B) * (2 * B) * (11 * B ^ (2 : ℕ)) := by
          gcongr
        calc 1 + C_lam * (1 + B) * ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2)
            ≤ B ^ (4 : ℕ) + C_lam * ((2 * B) * (2 * B) * (11 * B ^ (2 : ℕ))) := by
              rw [mul_assoc C_lam]; nlinarith
          _ = (1 + 44 * C_lam) * B ^ (4 : ℕ) := by ring
      have hlog_poly : Real.log ((1 + 44 * C_lam) * B ^ (4 : ℕ)) ≤ M_0 * Real.sqrt B := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have hlogB : Real.log B ≤ 2 * Real.sqrt B := by
          have h1 : Real.log B = 2 * Real.log (Real.sqrt B) := by rw [Real.log_sqrt hB_pos.le]; ring
          have h2 : Real.log (Real.sqrt B) ≤ Real.sqrt B := by linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hB_pos)]
          linarith
        have hrt1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB1
        have hlogC_nn : 0 ≤ Real.log (1 + 44 * C_lam) := Real.log_nonneg (by linarith)
        dsimp only [M_0]; push_cast; nlinarith
      by_cases h0 : ‖entireGapSecondDeriv opt z‖ = 0
      · rw [h0, Real.log_zero]
        have h1 : 0 ≤ ‖z‖ - z.re := sub_nonneg.mpr (Complex.re_le_norm z)
        have h2 : 0 ≤ M_0 * Real.sqrt B := by positivity
        linarith
      · have hpos : 0 < ‖entireGapSecondDeriv opt z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hle := hg.trans (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le)
        have hlog := Real.log_le_log hpos hle
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
        linarith
    have hZ_Ioc : ∀ x ∈ Z, x ∈ Ioc 0 L₀ := fun x hx =>
      ⟨lt_trans ha_pos (hZ_sub x hx).1, (hZ_sub x hx).2.le⟩
    have hdisp := displacedDisk_zero_count_bound hL0_pos hG_ana (entireGapSecondDeriv_zero opt) hG_bd hZ_Ioc hZ_zero
    have hlog85 : 0 < Real.log (8 / 5 : ℝ) := Real.log_pos (by norm_num)
    have hcard_r : 2 * (S_lo.card : ℝ) - 6 ≤ (Z.card : ℝ) := by
      have : 2 * S_lo.card ≤ Z.card + 6 := by omega
      have hcast : (2 * S_lo.card : ℝ) ≤ (Z.card + 6 : ℝ) := by exact_mod_cast this
      push_cast at hcast ⊢; linarith
    have hkappa_eq : (26 / 35 : ℝ) * L₀ * kappaSeries (36 / 49) / (2 * Real.log (8 / 5)) = kappaConst * L₀ := by
      unfold kappaConst; field_simp [hlog85.ne']; ring
    have hrt1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB1
    have hstep : (2 * (S_lo.card : ℝ) - 6) * Real.log (8 / 5) ≤ (26 / 35 : ℝ) * L₀ * kappaSeries (36 / 49) + M_0 * Real.sqrt B :=
      (mul_le_mul_of_nonneg_right hcard_r hlog85.le).trans hdisp
    have hdiv : (S_lo.card : ℝ) - 3 ≤ ((26 / 35 : ℝ) * L₀ * kappaSeries (36 / 49) + M_0 * Real.sqrt B) / (2 * Real.log (8 / 5)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [add_div, hkappa_eq] at hdiv
    dsimp only [C_lo]
    rw [add_mul, div_mul_eq_mul_div]
    linarith

/-- **Theorem 6 (Complete — Improved Linear Upper Bound `(173/250) A + O_{λ₀}(√A)`, eq. (42)):**
    Fix `λ₀ ≥ 0`. Given a uniform growth constant `C_F ≥ 0` and peak-anchored analytic KKT
    functions `F_B` on `closedBall (-1) ((49/50) √B)` satisfying the conditions of
    `upperDisk_atom_count_bound` for `A ≥ A₀`, every `opt : ShamaiOptimizer lam₀ A` satisfies
    `opt.k ≤ (173 / 250) * A + C * √A` for an explicit constant `C` depending only on `λ₀, C_F`. -/
theorem theorem6_linear_upper_full {lam₀ C_F A₀ : ℝ}
    (hlam : 0 ≤ lam₀) (hCF : 0 ≤ C_F) (hA₀ : 1 ≤ A₀)
    (hupper : ∀ {A : ℝ} (hA : A₀ ≤ A) (opt : ShamaiOptimizer lam₀ A),
      let B := A + lam₀
      ∃ F_B : ℂ → ℂ,
        AnalyticOnNhd ℂ F_B (closedBall (-1 : ℂ) ((49 / 50 : ℝ) * Real.sqrt B)) ∧
        (1 / 4 : ℝ) ≤ ‖F_B (-1 : ℂ)‖ ∧
        (∀ t ∈ Ioo (0 : ℝ) ((63 / 100 : ℝ) * Real.sqrt B), (F_B (t : ℂ)).im = 0 ∧ (F_B (t : ℂ)).re ≤ 0) ∧
        (∀ x ∈ sphere (-1 : ℂ) ((49 / 50 : ℝ) * Real.sqrt B),
          Real.log ‖F_B x‖ ≤ ‖(B : ℂ) - x * (Real.sqrt B : ℂ)‖ - ((B : ℂ) - x * (Real.sqrt B : ℂ)).re + C_F * Real.sqrt B) ∧
        (∀ i : Fin opt.k, (1 - 63 / 100 : ℝ) * B ≤ opt.pts i + lam₀ →
          F_B (((B - (opt.pts i + lam₀)) / Real.sqrt B : ℝ) : ℂ) = 0)) :
    ∃ (C A₁ : ℝ), 0 < C ∧ A₀ ≤ A₁ ∧
      ∀ {A : ℝ} (hA : A₁ ≤ A) (opt : ShamaiOptimizer lam₀ A),
        (((Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)).card : ℝ)) ≤
          (173 / 250 : ℝ) * A + C * Real.sqrt A := by
  obtain ⟨C_lo, hClo_pos, hlo_all⟩ := lowerSegment_atom_count_le hlam
  -- Upper-segment logarithmic denominator `log(r √B / (1 + d √B)) ≥ log(r / d) - 2 / (d √B)` for large `B`:
  set r : ℝ := 49 / 50
  set d : ℝ := 63 / 100
  have hlog_rd : 0 < Real.log (r / d) := Real.log_pos (by dsimp [r, d]; norm_num)
  have hJ_nn : 0 ≤ upperDiskJ (49 / 50) := by
    unfold upperDiskJ; exact tsum_nonneg fun k => mul_nonneg (halfBinomSq_nonneg (k + 1)) (by positivity)
  set C_hi : ℝ := (C_F + 1 + Real.log 4) / Real.log (r / d) + 10 * (upperDiskJ (49 / 50) / Real.log (r / d) ^ 2 + 1)
  have hChi_pos : 0 < C_hi := by dsimp only [C_hi]; positivity
  set A₁ : ℝ := max A₀ (max 100 ((4 / (d * Real.log (r / d))) ^ (2 : ℕ)))
  set C_tot : ℝ := (173 / 250 : ℝ) * lam₀ + (C_hi + C_lo) * (1 + Real.sqrt lam₀) + 1
  refine ⟨C_tot, A₁, by positivity, le_max_left _ _, fun {A} hA opt => ?_⟩
  have hA_A0 : A₀ ≤ A := (le_max_left _ _).trans hA
  have hA100 : 100 ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
  have hA1 : 1 ≤ A := by linarith
  set B := A + lam₀
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  set S_all := Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)
  set S_lo := S_all.filter (fun u => u ≤ (1 - 63 / 100 : ℝ) * B)
  set S_hi_u := S_all.filter (fun u => ¬ u ≤ (1 - 63 / 100 : ℝ) * B)
  have hcard_split : S_all.card = S_hi_u.card + S_lo.card := by
    dsimp only [S_hi_u, S_lo]
    have := Finset.card_filter_add_card_filter_not (s := S_all) (p := fun u => u ≤ (1 - 63 / 100 : ℝ) * B)
    omega
  -- Lower-segment bound:
  have hlo := hlo_all hA1 opt
  -- Upper-segment bound via `upperDisk_atom_count_bound`:
  obtain ⟨F_B, hF_ana, hF_anc, hF_real, hF_bd, hF_zero⟩ := hupper hA_A0 opt
  set S_hi := S_hi_u.image (fun u => (B - u) / Real.sqrt B)
  have hShi_card : S_hi.card = S_hi_u.card := by
    refine Finset.card_image_of_injOn fun u₁ _ u₂ _ h => ?_
    have hne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
    have h1 := (div_left_inj' hne).mp h
    linarith
  have hShi_sub : ∀ t ∈ S_hi, t ∈ Icc (0 : ℝ) ((63 / 100 : ℝ) * Real.sqrt B) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    have hu1 := Finset.mem_filter.mp hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1.1
    have hu_le_B : opt.pts i + lam₀ ≤ B := by dsimp [B]; linarith [(opt.pts_mem i).2]
    have hu_gt : (1 - 63 / 100 : ℝ) * B < opt.pts i + lam₀ := not_le.mp hu1.2
    constructor
    · exact div_nonneg (by linarith) (Real.sqrt_nonneg B)
    · rw [div_le_iff₀ (Real.sqrt_pos.mpr hB_pos), mul_assoc, Real.mul_self_sqrt hB_pos.le]; linarith
  have hShi_zero : ∀ t ∈ S_hi, F_B (t : ℂ) = 0 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    have hu1 := Finset.mem_filter.mp hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1.1
    exact hF_zero i (not_le.mp hu1.2).le
  have hup_raw := upperDisk_atom_count_bound hB1 hCF hF_ana hF_anc hF_real hF_bd hShi_sub hShi_zero
  -- Convert `hup_raw` to `(S_hi.card : ℝ) ≤ (upperDiskJ (49/50) / (2 log(r/d))) * B + C_hi * √B`:
  have hhi : (S_hi_u.card : ℝ) ≤
      (upperDiskJ (49 / 50) / (2 * Real.log ((49 / 50 : ℝ) / (63 / 100)))) * B + C_hi * Real.sqrt B := by
    rw [← hShi_card]
    -- `log(r √B / (1 + d √B)) = log(r / d) - log(1 + 1/(d √B)) ≥ log(r / d) - 1/(d √B) ≥ (1/2) log(r / d)`!
    have hrtB_ge : 4 / (d * Real.log (r / d)) ≤ Real.sqrt B := by
      have h1 : (4 / (d * Real.log (r / d))) ^ (2 : ℕ) ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans hA
      have h2 := Real.sqrt_le_sqrt (h1.trans (show A ≤ B by dsimp [B]; linarith))
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hlog_diff : Real.log (r / d) - 1 / (d * Real.sqrt B) ≤ Real.log (r * Real.sqrt B / (1 + d * Real.sqrt B)) := by
      have hEq : r * Real.sqrt B / (1 + d * Real.sqrt B) = (r / d) / (1 + 1 / (d * Real.sqrt B)) := by
        have hne1 : d ≠ 0 := by dsimp [d]; norm_num
        have hne2 : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
        field_simp; ring
      conv_rhs => rw [hEq, Real.log_div (by positivity) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (d * Real.sqrt B) by positivity)]
    have h1d_le : 1 / (d * Real.sqrt B) ≤ Real.log (r / d) / 4 := by
      rw [div_le_iff₀ (by positivity)] at hrtB_ge
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hlog_lb : Real.log (r / d) / 2 ≤ Real.log (r * Real.sqrt B / (1 + d * Real.sqrt B)) := by linarith
    have hlog_pos : 0 < Real.log (r * Real.sqrt B / (1 + d * Real.sqrt B)) := by linarith
    -- From `hup_raw`: `2 S_hi - 2 ≤ (B * J + (C_F + 1 + log 4) √B) / L_B` where `L_B ≥ L_0 - 1/(d √B) ≥ L_0 / 2`:
    -- Note `1 / L_B - 1 / L_0 = (L_0 - L_B) / (L_B * L_0) ≤ (1/(d √B)) / (L_0^2 / 2) = 2 / (d L_0^2 √B) ≤ 4 / (L_0^2 √B)`!
    set L_B := Real.log (r * Real.sqrt B / (1 + d * Real.sqrt B))
    have hinv_diff : 1 / L_B ≤ 1 / Real.log (r / d) + 4 / (Real.log (r / d) ^ 2 * Real.sqrt B) := by
      have h1 : Real.log (r / d) - L_B ≤ 1 / (d * Real.sqrt B) := by linarith
      have h2 : (Real.log (r / d) - L_B) / (L_B * Real.log (r / d)) ≤ (1 / (d * Real.sqrt B)) / ((Real.log (r / d) / 2) * Real.log (r / d)) :=
        div_le_div₀ (by positivity) h1 (by positivity) (mul_le_mul_of_nonneg_right hlog_lb hlog_rd.le)
      have h3 : 1 / L_B - 1 / Real.log (r / d) = (Real.log (r / d) - L_B) / (L_B * Real.log (r / d)) := by
        field_simp [hlog_pos.ne', hlog_rd.ne']
      have h4 : (1 / (d * Real.sqrt B)) / ((Real.log (r / d) / 2) * Real.log (r / d)) ≤ 4 / (Real.log (r / d) ^ 2 * Real.sqrt B) := by
        have hEq : (1 / (d * Real.sqrt B)) / ((Real.log (r / d) / 2) * Real.log (r / d)) =
            (2 / d) / (Real.log (r / d) ^ 2 * Real.sqrt B) := by
          have hne1 : d ≠ 0 := by dsimp [d]; norm_num
          have hne2 : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          field_simp
        rw [hEq]; apply div_le_div_of_nonneg_right _ (by positivity); dsimp [d]; norm_num
      linarith
    have hdiv_raw : 2 * (S_hi.card : ℝ) - 2 ≤ (B * upperDiskJ (49 / 50) + (C_F + 1 + Real.log 4) * Real.sqrt B) * (1 / L_B) := by
      rw [mul_one_div, le_div_iff₀ hlog_pos]; exact hup_raw
    have hrtB_ge1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB1
    have hB_div_rt : B / Real.sqrt B = Real.sqrt B := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hB_pos).ne', Real.mul_self_sqrt hB_pos.le]
    have hterm_J : B * upperDiskJ (49 / 50) * (1 / L_B) ≤
        (upperDiskJ (49 / 50) / Real.log (r / d)) * B + 4 * (upperDiskJ (49 / 50) / Real.log (r / d) ^ 2 * Real.sqrt B) := by
      have h1 := mul_le_mul_of_nonneg_left hinv_diff (mul_nonneg hB_pos.le hJ_nn)
      refine h1.trans_eq ?_
      rw [mul_add]
      have ha : B * upperDiskJ (49 / 50) * (1 / Real.log (r / d)) = (upperDiskJ (49 / 50) / Real.log (r / d)) * B := by ring
      have hb : B * upperDiskJ (49 / 50) * (4 / (Real.log (r / d) ^ 2 * Real.sqrt B)) =
          4 * (upperDiskJ (49 / 50) / Real.log (r / d) ^ 2 * Real.sqrt B) := by
        have hne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
        have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
        field_simp; rw [hsq]; ring
      rw [ha, hb]
    have hterm_C : (C_F + 1 + Real.log 4) * Real.sqrt B * (1 / L_B) ≤
        2 * ((C_F + 1 + Real.log 4) / Real.log (r / d) * Real.sqrt B) := by
      have hinv2 : 1 / L_B ≤ 2 / Real.log (r / d) := by
        rw [div_le_div_iff₀ hlog_pos hlog_rd]; linarith
      have hnn : 0 ≤ (C_F + 1 + Real.log 4) * Real.sqrt B := by positivity
      calc (C_F + 1 + Real.log 4) * Real.sqrt B * (1 / L_B)
          ≤ (C_F + 1 + Real.log 4) * Real.sqrt B * (2 / Real.log (r / d)) := mul_le_mul_of_nonneg_left hinv2 hnn
        _ = 2 * ((C_F + 1 + Real.log 4) / Real.log (r / d) * Real.sqrt B) := by ring
    change (S_hi.card : ℝ) ≤ (upperDiskJ (49 / 50) / (2 * Real.log (r / d))) * B + C_hi * Real.sqrt B
    have hChi_exp : C_hi * Real.sqrt B =
        ((C_F + 1 + Real.log 4) / Real.log (r / d) * Real.sqrt B) +
        10 * (upperDiskJ (49 / 50) / Real.log (r / d) ^ 2 * Real.sqrt B) + 10 * Real.sqrt B := by
      dsimp only [C_hi]; ring
    rw [hChi_exp]
    rw [add_mul] at hdiv_raw
    have hdiv_eq : upperDiskJ (49 / 50) / (2 * Real.log (r / d)) * B = (1 / 2 : ℝ) * ((upperDiskJ (49 / 50) / Real.log (r / d)) * B) := by ring
    have hJ_term_nn : 0 ≤ upperDiskJ (49 / 50) / Real.log (r / d) ^ 2 * Real.sqrt B := by positivity
    linarith [Real.sqrt_nonneg B, hrtB_ge1]
  -- Assemble via `theorem5_linear_upper_bound_assembly`!
  have hass := theorem5_linear_upper_bound_assembly hlam hA1 hChi_pos.le hClo_pos.le hhi hlo
  rw [← hcard_split] at hass
  dsimp only [C_tot]
  linarith [Real.sqrt_nonneg A]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
