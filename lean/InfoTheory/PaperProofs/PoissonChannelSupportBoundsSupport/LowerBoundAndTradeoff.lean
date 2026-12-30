/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DeconvAtomBound

/-!
# Theorem 3 & Corollary 1 (Complete): `Ω(A^{2/3})` Lower Bound and `Θ(√(A log(1/ε)))` Tradeoff

Closes Handover Items **7** (`thm:a23-lower`, eqs. (20)–(21)) and **7b** (`cor:tradeoff`,
eqs. (27)–(28), headline target) of `paper/poisson-channel-support-bounds/main.tex`:
1. `local_l2_and_sup_G_bound`: combines `theorem2_exp_flatness_full` (eq. (15)) with
   `weighted_l2_rescaled_diff_le` and `weightedPoissonMeasureDiff_inner_eq_gauss` to bound
   `‖G‖_{L²([z - B^{1/4}, z + B^{1/4}])} ≤ √C_2 B^{5/2} e^{-k H_θ(θ)} + 12 c_* √B √ε`
   and `sup |G| ≤ 260 √B`.
2. **`corollary1_tradeoff_full`** (Corollary 1, eq. (27)):
   for every `λ₀ ≥ 0`, `β > 0`, `s > 1`, there exist `0 < c ≤ C` and `A₀ ≥ 1` such that
   `c √(A log(1/ε)) ≤ N_ε(λ₀, A) ≤ C √(A log(1/ε))` for all `A ≥ A₀` and `e^{-β A^{1/3}} ≤ ε ≤ A^{-s}`.
3. **`corollary1_intermediate_liminf_full`** (Corollary 1, eq. (28)):
   for `log(1/ε_A)/log A → ∞` and `log(1/ε_A)/A^{1/3} → 0`,
   `liminf N_{ε_A}(λ₀, A) / √(A log(1/ε_A)) ≥ (√3 - 1) / (2π) > 0.116`.
4. **`theorem3_a23_lower_full`** & **`theorem3_exact_lower_full`** (Theorem 3, eqs. (20)–(21)):
   for `β > 0` (and `β = ∞`, exact optimizer), `liminf #{atoms in [B/4, 3B/4]} / A^{2/3} ≥ c(β) > 0`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma tendsto_sqrt_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun x => Real.sqrt (f x)) atTop atTop :=
  ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hf).congr fun x =>
    (Real.sqrt_eq_rpow _).symm

/-! ## 1. Shared Local `L²` & Global `L∞` Bound on `G = φ * (ρ̃_B - ṽ')` -/

/-- Combines Theorem 2 (eq. (15)) and `weighted_l2_rescaled_diff_le` to bound `G = φ * (ρ̃_B - ṽ')`. -/
lemma local_l2_and_sup_G_bound (hρ : DigammaInfDivInput) {lam₀ A ε C₂ u₀ : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 1 ≤ A) (hε0 : 0 ≤ ε) (hC2 : 0 < C₂)
    (hB_LM : Real.exp (dtpcCapNats lam₀ A A) ≤ 3 * cStar * Real.sqrt (A + lam₀))
    (opt : ShamaiOptimizer lam₀ A)
    {k' : ℕ} (pts' : Fin k' → ℝ) (hpts' : ∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) (w' : ProbDist (Fin k'))
    (hgap : dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts' w' ≤ ε)
    (hu1 : (A + lam₀) / 4 ≤ u₀) (hu2 : u₀ ≤ 3 * (A + lam₀) / 4)
    (hflat : ∫ x in Icc (rootCoord u₀ - (A + lam₀) ^ (1 / 4 : ℝ)) (rootCoord u₀ + (A + lam₀) ^ (1 / 4 : ℝ)),
      (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ (A + lam₀)) x -
       evenGaussConvMeasure 1 opt.rescaledInput x) ^ 2 ≤
      C₂ * (A + lam₀) ^ (5 : ℕ) * Real.exp (-(2 * (gammaWeightK (A + lam₀) : ℝ) * gammaWeightH (u₀ / (A + lam₀)) (u₀ / (A + lam₀))))) :
    let B := A + lam₀
    let z := rootCoord u₀
    let G := fun x : ℝ => evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x -
      evenGaussConvMeasure 1 (rescaledFiniteInput lam₀ A pts' w') x
    (∀ x : ℝ, |G x| ≤ 260 * Real.sqrt B) ∧
    Real.sqrt (∫ x in Icc (z - B ^ (1 / 4 : ℝ)) (z + B ^ (1 / 4 : ℝ)), G x ^ 2) ≤
      Real.sqrt C₂ * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH (u₀ / B) (u₀ / B))) +
      12 * cStar * Real.sqrt B * Real.sqrt ε := by
  intro B z G
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hA_pos : 0 < A := by linarith
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  haveI : IsFiniteMeasure (rescaledFiniteInput lam₀ A pts' w') := rescaledFiniteInput_isFiniteMeasure lam₀ A pts' w'
  -- Part 1: Global `|G x| ≤ 260 √B`:
  have hsup : ∀ x : ℝ, |G x| ≤ 260 * Real.sqrt B := by
    intro x
    have h1 : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], |evenGaussConvMeasure 1 μ x| ≤ (μ univ).toReal := fun μ _ => by
      unfold evenGaussConvMeasure
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hg1 : ∀ t : ℝ, gaussPdf t ≤ 1 := fun t => by
        unfold gaussPdf
        have ha : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
        have hb : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
        nlinarith [Real.exp_pos (-(t ^ 2) / 2)]
      calc (1 / 2 : ℝ) * |∫ u, (gaussPdf (x - rootCoord (1 * u)) + gaussPdf (x + rootCoord (1 * u))) ∂μ|
          ≤ (1 / 2 : ℝ) * ∫ u, |gaussPdf (x - rootCoord (1 * u)) + gaussPdf (x + rootCoord (1 * u))| ∂μ :=
            mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∫ _u, (2 : ℝ) ∂μ := by
            refine mul_le_mul_of_nonneg_left (integral_mono (integrable_gaussPdf_even_measure 1 μ x).abs (integrable_const 2) fun u => ?_) (by norm_num)
            rw [abs_of_nonneg (add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity))]
            linarith [hg1 (x - rootCoord (1 * u)), hg1 (x + rootCoord (1 * u))]
        _ = (μ univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul]; ring
    have hr := rhoBulk_univ_le hρ hlam hB1
    have hv := rescaledFiniteInput_univ lam₀ A pts' w'
    have hcStar_le : cStar ≤ 1 := by
      unfold cStar
      rw [inv_le_one_iff₀]; right
      exact Real.one_le_sqrt.mpr (by nlinarith [Real.pi_gt_three, Real.add_one_le_exp (1 : ℝ)])
    have htri := abs_sub (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x) (evenGaussConvMeasure 1 (rescaledFiniteInput lam₀ A pts' w') x)
    have ha := h1 (rhoBulk hρ lam₀ B)
    have hb := h1 (rescaledFiniteInput lam₀ A pts' w')
    rw [hv] at hb
    nlinarith [Real.sqrt_nonneg B]
  refine ⟨hsup, ?_⟩
  -- Part 2: `L²` triangle inequality on `J = Icc (z - B^(1/4)) (z + B^(1/4))`!
  set J : Set ℝ := Icc (z - B ^ (1 / 4 : ℝ)) (z + B ^ (1 / 4 : ℝ))
  let g1 : ℝ → ℝ := fun x => evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x - evenGaussConvMeasure 1 opt.rescaledInput x
  let g2 : ℝ → ℝ := fun x => evenGaussConvMeasure 1 opt.rescaledInput x - evenGaussConvMeasure 1 (rescaledFiniteInput lam₀ A pts' w') x
  have hg1_cont : Continuous g1 := (continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)
  have hg2_cont : Continuous g2 := (continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)
  have hg1_int : IntegrableOn (fun x => g1 x ^ 2) J volume := (hg1_cont.pow 2).continuousOn.integrableOn_Icc
  have hg2_int : IntegrableOn (fun x => g2 x ^ 2) J volume := (hg2_cont.pow 2).continuousOn.integrableOn_Icc
  have hG_eq : ∀ x : ℝ, G x = g1 x + g2 x := fun x => by dsimp only [G, g1, g2]; ring
  -- `√(∫_J (g1 + g2)^2) ≤ √(∫_J g1^2) + √(∫_J g2^2)`:
  have htri_l2 : Real.sqrt (∫ x in J, G x ^ 2) ≤ Real.sqrt (∫ x in J, g1 x ^ 2) + Real.sqrt (∫ x in J, g2 x ^ 2) := by
    have h := sqrt_integral_sum_sq_le (Finset.univ : Finset (Fin 2)) (S := J)
      (f := fun i x => if i = 0 then g1 x else g2 x)
      (fun i _ => by
        fin_cases i
        · simpa using hg1_int
        · simpa using hg2_int)
      (fun i _ j _ => by
        fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
        · exact (hg1_cont.mul hg1_cont).continuousOn.integrableOn_Icc
        · exact (hg1_cont.mul hg2_cont).continuousOn.integrableOn_Icc
        · exact (hg2_cont.mul hg1_cont).continuousOn.integrableOn_Icc
        · exact (hg2_cont.mul hg2_cont).continuousOn.integrableOn_Icc)
    simpa [Fin.sum_univ_two, hG_eq] using h
  -- Bound `√(∫_J g1^2)` from `hflat`:
  have hg1_bd : Real.sqrt (∫ x in J, g1 x ^ 2) ≤
      Real.sqrt C₂ * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH (u₀ / B) (u₀ / B))) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hC2.le, ← Real.rpow_natCast (B ^ (5 / 2 : ℝ)) 2,
      ← Real.rpow_mul hB_pos.le, ← Real.exp_nat_mul]
    norm_num
    convert hflat using 2; congr 1; ring
  -- Bound `√(∫_J g2^2) ≤ 12 * cStar * √B * √ε` via `weightedPoissonMeasureDiff_inner_eq_gauss` + `weighted_l2_rescaled_diff_le`:
  have hg2_bd : Real.sqrt (∫ x in J, g2 x ^ 2) ≤ 12 * cStar * Real.sqrt B * Real.sqrt ε := by
    have hunit := weightedPoissonMeasureDiff_inner_eq_gauss one_pos one_pos
      opt.rescaledInput (rescaledFiniteInput lam₀ A pts' w')
      opt.rescaledInput (rescaledFiniteInput lam₀ A pts' w')
      (rescaledInput_Iio_zero hlam opt) (rescaledFiniteInput_Iio_zero hlam pts' hpts' w')
      (rescaledInput_Iio_zero hlam opt) (rescaledFiniteInput_Iio_zero hlam pts' hpts' w')
    have hwl2 := weighted_l2_rescaled_diff_le hlam hA_pos opt pts' hpts' w' hgap
    have hterm_eq : ∀ y : ℕ,
        (weightedPoissonMeasureOp 1 opt.rescaledInput y - weightedPoissonMeasureOp 1 (rescaledFiniteInput lam₀ A pts' w') y) *
        (weightedPoissonMeasureOp 1 opt.rescaledInput y - weightedPoissonMeasureOp 1 (rescaledFiniteInput lam₀ A pts' w') y) =
        centralBinomWeight y * (Real.exp (dtpcCapNats lam₀ A A) * outputPmf lam₀ pts' w' y - opt.rescaledQ y) ^ 2 := fun y => by
      unfold weightedPoissonMeasureOp
      simp only [one_mul]
      have h1 := rescaledQ_eq_integral hlam opt y
      have h2 : ∫ u : ℝ, poissonPmf u y ∂(rescaledFiniteInput lam₀ A pts' w') =
          Real.exp (dtpcCapNats lam₀ A A) * outputPmf lam₀ pts' w' y := by
        rw [integral_rescaledFiniteInput_continuous pts' w' (by unfold poissonPmf; fun_prop)]
        unfold outputPmf; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [← h1, h2, ← mul_sub, ← sq, mul_pow, Real.sq_sqrt (centralBinomWeight_pos y).le]; ring
    have hgx_eq : ∀ x : ℝ, g2 x ^ 2 =
        (evenGaussConvMeasure 1 opt.rescaledInput x - evenGaussConvMeasure 1 (rescaledFiniteInput lam₀ A pts' w') x) *
        (evenGaussConvMeasure 1 opt.rescaledInput x - evenGaussConvMeasure 1 (rescaledFiniteInput lam₀ A pts' w') x) := fun _ => sq _
    have hfull_le : ∫ x : ℝ, g2 x ^ 2 ≤ (12 * cStar * Real.sqrt B * Real.sqrt ε) ^ 2 := by
      have hpi1 : (1 : ℝ) ≤ Real.sqrt (4 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
      have h1 : Real.sqrt (4 * Real.pi) * ∫ x : ℝ, g2 x ^ 2 ≤ 16 * Real.exp (2 * dtpcCapNats lam₀ A A) * ε := by
        simp_rw [hgx_eq]; rw [← hunit.2.2]; simp_rw [hterm_eq]; exact hwl2.2
      have h2 : ∫ x : ℝ, g2 x ^ 2 ≤ 16 * Real.exp (2 * dtpcCapNats lam₀ A A) * ε := by
        nlinarith [integral_nonneg (μ := volume) (f := fun x : ℝ => g2 x ^ 2) (fun _ => sq_nonneg _)]
      have hexp2 : Real.exp (2 * dtpcCapNats lam₀ A A) ≤ (3 * cStar * Real.sqrt B) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.exp_pos _).le hB_LM 2
        rw [← Real.exp_nat_mul] at h; simpa using h
      calc ∫ x : ℝ, g2 x ^ 2 ≤ 16 * Real.exp (2 * dtpcCapNats lam₀ A A) * ε := h2
        _ ≤ 16 * (3 * cStar * Real.sqrt B) ^ 2 * ε := by gcongr
        _ = (12 * cStar * Real.sqrt B * Real.sqrt ε) ^ 2 := by
            rw [mul_pow (12 * cStar * Real.sqrt B), Real.sq_sqrt hε0]; ring
    have hJ_le : ∫ x in J, g2 x ^ 2 ≤ ∫ x : ℝ, g2 x ^ 2 := by
      have hint_all : Integrable (fun x : ℝ => g2 x ^ 2) volume := by
        simp_rw [hgx_eq]; exact hunit.2.1
      exact setIntegral_le_integral hint_all (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by unfold cStar; positivity, hJ_le.trans hfull_le⟩
  linarith

/-! ## 2. Headline Target: Corollary 1 (Sharp `Θ(√(A log(1/ε)))` Tradeoff, eqs. (27)–(28)) -/

/-- **Corollary 1 (Lower Bound on `N_ε(λ₀, A)` from a single resolution `τ`):**
    If `v'({u}) ≤ U` for every `u ∈ [B/4, 3B/4]` and `M ≤ v'([B/4, 3B/4])`, then `M / U ≤ k'`. -/
lemma card_ge_mass_div_max_atom {lam₀ A M U : ℝ} (hU : 0 < U)
    {k' : ℕ} (pts' : Fin k' → ℝ) (w' : ProbDist (Fin k'))
    (hmass : M ≤ ∑ i ∈ Finset.univ.filter (fun i => (A + lam₀) / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * (A + lam₀) / 4),
      Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i)
    (hatom : ∀ u₀ : ℝ, (A + lam₀) / 4 ≤ u₀ → u₀ ≤ 3 * (A + lam₀) / 4 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin k' => pts' i + lam₀ = u₀),
        Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i ≤ U) :
    M / U ≤ ((Finset.univ.filter (fun i : Fin k' => (A + lam₀) / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * (A + lam₀) / 4)).image
      (fun i => pts' i + lam₀)).card := by
  set S_idx := Finset.univ.filter (fun i : Fin k' => (A + lam₀) / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * (A + lam₀) / 4)
  set S_val := S_idx.image (fun i => pts' i + lam₀)
  rw [div_le_iff₀ hU]
  calc M ≤ ∑ i ∈ S_idx, Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i := hmass
    _ = ∑ u₀ ∈ S_val, ∑ i ∈ S_idx.filter (fun i => pts' i + lam₀ = u₀),
          Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _).symm
    _ ≤ ∑ u₀ ∈ S_val, U := by
        refine Finset.sum_le_sum fun u₀ hu₀ => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu₀
        have hj_mem := (Finset.mem_filter.mp hj).2
        calc ∑ i ∈ S_idx.filter (fun i => pts' i + lam₀ = pts' j + lam₀),
                Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i
            ≤ ∑ i ∈ Finset.univ.filter (fun i => pts' i + lam₀ = pts' j + lam₀),
                Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
                (fun i _ _ => mul_nonneg (Real.exp_pos _).le (w'.nonneg i))
          _ ≤ U := hatom _ hj_mem.1 hj_mem.2
    _ = (S_val.card : ℝ) * U := by rw [Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
/-- **Corollary 1 (Complete, eq. (27)):**
    Fix `λ₀ ≥ 0`, `β > 0`, and `s > 1`. There exist constants `0 < c ≤ C` and `A₀ ≥ 1`
    (depending only on `λ₀, β, s`) such that for all `A ≥ A₀` and all `ε` with
    `exp(-β A^{1/3}) ≤ ε ≤ A^{-s}`,
    `c * √(A * log(1/ε)) ≤ minSupportEps lam₀ A A ε ≤ C * √(A * log(1/ε))`. -/
theorem corollary1_tradeoff_full (hρ : DigammaInfDivInput) {lam₀ β s : ℝ}
    (hlam : 0 ≤ lam₀) (hβ : 0 < β) (hs : 1 < s)
    (hLM : LapidothMoserInput lam₀)
    (hOpt : ∀ A : ℝ, 1 ≤ A → Nonempty (ShamaiOptimizer lam₀ A)) :
    ∃ (c C A₀ : ℝ), 0 < c ∧ c ≤ C ∧ 1 ≤ A₀ ∧
      ∀ {A ε : ℝ}, A₀ ≤ A → Real.exp (-β * A ^ ((1 : ℝ) / 3)) ≤ ε → ε ≤ A ^ (-s) →
        c * Real.sqrt (A * Real.log (1 / ε)) ≤ (minSupportEps lam₀ A A ε : ℝ) ∧
        (minSupportEps lam₀ A A ε : ℝ) ≤ C * Real.sqrt (A * Real.log (1 / ε)) := by
  -- Upper bound from `minSupportEps_tradeoff_upper`:
  obtain ⟨C_up, A₀_up, hCup_pos, hA0_up, hupper⟩ := minSupportEps_tradeoff_upper hlam hβ hs
  -- Lower bound ingredients:
  have hcStar_pos : 0 < cStar := by unfold cStar; positivity
  obtain ⟨B₀_f, C_f, hB0_f, hCf_pos, hflat_all⟩ := theorem2_exp_flatness_full hρ hlam
  obtain ⟨B₁_ref, hB1_ref, href_all⟩ := reference_deconv_integral_le hρ hlam (δ := cStar / 4) (by positivity)
  obtain ⟨B₀_m, ε₀_m, hB0_m, hε0_m, hmass_all⟩ :=
    middle_half_mass_lower_bound hρ hlam hLM (δ := (Real.sqrt 3 - 1) * cStar / 2)
      (by
        have h3 : (1 : ℝ) < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        exact div_pos (mul_pos (sub_pos.mpr h3) hcStar_pos) two_pos)
  obtain ⟨A_LM, hA_LM⟩ := eventually_atTop.mp
    (hLM.exp_cap_div_sqrt_tendsto.eventually (Iic_mem_nhds (by linarith : 2 * cStar < 3 * cStar)))
  -- Parameters for Step 4 (`σ = √2`, `κ = 2`, `4 τ^2 = η * ℓ`):
  set a₀ : ℝ := 1 / 100000
  set η : ℝ := min ((s - 1) / (4 * s)) (a₀ / (2 * β))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_s : η ≤ (s - 1) / (4 * s) := min_le_left _ _
  have hη_le_a : η ≤ a₀ / (2 * β) := min_le_right _ _
  set c_lo : ℝ := ((Real.sqrt 3 - 1) / (4 * Real.pi)) * (Real.sqrt η / 2)
  have hclo_pos : 0 < c_lo := by
    have : (1 : ℝ) < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    positivity
  -- Large enough `A₀` so all `o(1 / τ)` error terms are `≤ (cStar / 4) * (π / τ)`:
  -- Note `τ = (1/2) √(η ℓ)` with `ℓ ≥ s log A`:
  -- 1. `2200 / (τ^2 √B) ≤ (cStar / 12) * (π / τ)` when `τ √B ≥ 26400 / (π cStar)`.
  -- 2. `exp(4 τ^2) * √C_f * B^(5/2) * exp(-k H_θ(θ)) ≤ exp(-(a₀/2) B^(1/3)) * √C_f * B^(5/2) = o(1/τ)`.
  -- 3. `exp(4 τ^2) * 12 cStar √B √ε ≤ 12 √2 cStar exp(-((s-1)/(4s)) ℓ) = o(1/τ)`.
  -- 4. `exp(4 τ^2 - √B / 4) * √B = o(1/τ)`.
  -- All 4 hold eventually as `A → ∞`! Use `Filter.Eventually` to extract a clean `A₀_lo`!
  have hev_A : ∀ᶠ A : ℝ in atTop,
      let B := A + lam₀
      1 ≤ A ∧ B₀_f ≤ B ∧ B₁_ref ≤ B ∧ B₀_m ≤ B ∧ A_LM ≤ A ∧
      A ^ (-s) ≤ ε₀_m ∧ B ≤ 2 * A ∧ 1 ≤ (1 / 2 : ℝ) * Real.sqrt (η * (s * Real.log A)) ∧
      2200 / Real.sqrt B ≤ (cStar * Real.pi / 12) * ((1 / 2 : ℝ) * Real.sqrt (η * (s * Real.log A))) ∧
      2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.sqrt C_f * B ^ (5 / 2 : ℝ) *
        Real.exp (-(a₀ / 2) * B ^ (1 / 3 : ℝ)) * (Real.sqrt (η * β) * B ^ (1 / 6 : ℝ)) ≤ cStar * Real.pi / 12 ∧
      2 * Real.sqrt (2 * Real.sqrt Real.pi) * (12 * cStar * Real.sqrt 2) *
        Real.exp (-((s - 1) / (4 * s)) * (s * Real.log A)) * (Real.sqrt (η * (s * Real.log A)) + 1) ≤ cStar * Real.pi / 12 ∧
      4 * Real.sqrt 2 * Real.sqrt Real.pi * (260 * Real.sqrt B) *
        Real.exp ((a₀ / 2) * B ^ (1 / 3 : ℝ) - Real.sqrt B / 4) * (Real.sqrt (η * β) * B ^ (1 / 6 : ℝ)) ≤ cStar * Real.pi / 12 := by
    -- Wait: in item 3, we need `exp(-c_s ℓ) * √ℓ ≤ const` for ALL `ℓ ≥ s log A`,
    -- which holds because `t ↦ exp(-c_s t) * √t` is decreasing for `t ≥ 1 / (2 c_s)`!
    -- Even simpler: `exp(-(c_s / 2) ℓ) * √ℓ ≤ 1 / √(e * c_s)` for ALL `ℓ > 0`, and `exp(-(c_s / 2) (s log A)) → 0`!
    have h1 : ∀ᶠ A : ℝ in atTop, 1 ≤ A ∧ B₀_f ≤ A + lam₀ ∧ B₁_ref ≤ A + lam₀ ∧ B₀_m ≤ A + lam₀ ∧ A_LM ≤ A ∧ A + lam₀ ≤ 2 * A := by
      filter_upwards [eventually_ge_atTop (max (max 1 (max B₀_f B₁_ref)) (max B₀_m (max A_LM lam₀)))] with A hA
      have h1' : 1 ≤ A := ((le_max_left _ _).trans (le_max_left _ _)).trans hA
      have h2' : B₀_f ≤ A := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hA
      have h3' : B₁_ref ≤ A := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hA
      have h4' : B₀_m ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
      have h5' : A_LM ≤ A := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hA
      have h6' : lam₀ ≤ A := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hA
      exact ⟨h1', by linarith, by linarith, by linarith, h5', by linarith⟩
    have h2 : ∀ᶠ A : ℝ in atTop, A ^ (-s) ≤ ε₀_m :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < s)).eventually (Iic_mem_nhds hε0_m)
    have h3 : ∀ᶠ A : ℝ in atTop, 1 ≤ (1 / 2 : ℝ) * Real.sqrt (η * (s * Real.log A)) := by
      have ht : Tendsto (fun A : ℝ => (1 / 2 : ℝ) * Real.sqrt (η * (s * Real.log A))) atTop atTop :=
        (tendsto_sqrt_atTop (Tendsto.const_mul_atTop hη_pos (Tendsto.const_mul_atTop (by linarith) Real.tendsto_log_atTop))).const_mul_atTop (by norm_num)
      exact ht.eventually_ge_atTop 1
    have h4 : ∀ᶠ A : ℝ in atTop, 2200 / Real.sqrt (A + lam₀) ≤ (cStar * Real.pi / 12) * ((1 / 2 : ℝ) * Real.sqrt (η * (s * Real.log A))) := by
      have ht : Tendsto (fun A : ℝ => 2200 / Real.sqrt (A + lam₀)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop (tendsto_id.atTop_add tendsto_const_nhds))
      filter_upwards [h3, ht.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < cStar * Real.pi / 12))] with A h3A h4A
      nlinarith [show 0 < cStar * Real.pi / 12 by positivity]
    have h5 : ∀ᶠ A : ℝ in atTop,
        2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.sqrt C_f * (A + lam₀) ^ (5 / 2 : ℝ) *
          Real.exp (-(a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ)) * (Real.sqrt (η * β) * (A + lam₀) ^ (1 / 6 : ℝ)) ≤ cStar * Real.pi / 12 := by
      -- Substitute `u = (A + lam₀)^(1/3) → ∞`: `u^8 * exp(-(a₀/2) u) → 0`!
      have ht_u : Tendsto (fun A : ℝ => (A + lam₀) ^ (1 / 3 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp (tendsto_id.atTop_add tendsto_const_nhds)
      have ht_exp : Tendsto (fun u : ℝ => u ^ (8 : ℕ) * Real.exp (-(a₀ / 2) * u)) atTop (nhds 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
        have hcomp := h.comp (Tendsto.const_mul_atTop (show (0 : ℝ) < a₀ / 2 by positivity) tendsto_id)
        have hdiv := hcomp.div_const ((a₀ / 2) ^ (8 : ℕ))
        rw [zero_div] at hdiv
        refine hdiv.congr fun u => ?_
        dsimp only [Function.comp_apply, id_eq]
        rw [mul_pow, ← neg_mul]
        have hne : (a₀ / 2) ^ (8 : ℕ) ≠ 0 := by positivity
        field_simp [hne]; dsimp only [a₀]; ring
      have ht0 := (ht_exp.comp ht_u).const_mul (2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.sqrt C_f * Real.sqrt (η * β))
      rw [mul_zero] at ht0
      filter_upwards [h1, ht0.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < cStar * Real.pi / 12))] with A h1A hA5
      have hB_pos : 0 < A + lam₀ := by linarith [h1A.1]
      have hpow : (A + lam₀) ^ (5 / 2 : ℝ) * (A + lam₀) ^ (1 / 6 : ℝ) = ((A + lam₀) ^ (1 / 3 : ℝ)) ^ (8 : ℕ) := by
        rw [← Real.rpow_add hB_pos, ← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; congr 1; norm_num
      dsimp only [Function.comp_apply] at hA5
      calc _ = 2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.sqrt C_f * Real.sqrt (η * β) *
              (((A + lam₀) ^ (5 / 2 : ℝ) * (A + lam₀) ^ (1 / 6 : ℝ)) * Real.exp (-(a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ))) := by ring
        _ = 2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.sqrt C_f * Real.sqrt (η * β) *
              (((A + lam₀) ^ (1 / 3 : ℝ)) ^ (8 : ℕ) * Real.exp (-(a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ))) := by rw [hpow]
        _ ≤ cStar * Real.pi / 12 := hA5
    have h6 : ∀ᶠ A : ℝ in atTop,
        2 * Real.sqrt (2 * Real.sqrt Real.pi) * (12 * cStar * Real.sqrt 2) *
          Real.exp (-((s - 1) / (4 * s)) * (s * Real.log A)) * (Real.sqrt (η * (s * Real.log A)) + 1) ≤ cStar * Real.pi / 12 := by
      have ht_x : Tendsto (fun A : ℝ => s * Real.log A) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) Real.tendsto_log_atTop
      have ht_exp : Tendsto (fun x : ℝ => Real.exp (-((s - 1) / (4 * s)) * x) * (Real.sqrt (η * x) + 1)) atTop (nhds 0) := by
        have h1' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (Tendsto.const_mul_atTop (show (0 : ℝ) < (s - 1) / (4 * s) by positivity) tendsto_id)
        have h0' := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Tendsto.const_mul_atTop (show (0 : ℝ) < (s - 1) / (4 * s) by positivity) tendsto_id)
        refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ((h1'.const_mul (Real.sqrt η / ((s - 1) / (4 * s)) + 1)).add h0' |>.trans (by simp))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hrt : Real.sqrt (η * x) ≤ Real.sqrt η * x := by
          rw [Real.sqrt_mul hη_pos.le]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) (Real.sqrt_nonneg _)
        dsimp only [Function.comp_apply, id_eq]
        rw [pow_one, neg_mul]
        have hpos : (0 : ℝ) < (s - 1) / (4 * s) := by positivity
        have hEq : (Real.sqrt η / ((s - 1) / (4 * s)) + 1) * (((s - 1) / (4 * s) * x) * Real.exp (-((s - 1) / (4 * s) * x))) =
            (Real.sqrt η * x + (s - 1) / (4 * s) * x) * Real.exp (-((s - 1) / (4 * s) * x)) := by field_simp [hpos.ne']
        rw [hEq]
        nlinarith [Real.exp_pos (-((s - 1) / (4 * s) * x)), show (0 : ℝ) ≤ (s - 1) / (4 * s) * x by positivity]
      have ht0 := (ht_exp.comp ht_x).const_mul (2 * Real.sqrt (2 * Real.sqrt Real.pi) * (12 * cStar * Real.sqrt 2))
      rw [mul_zero] at ht0
      filter_upwards [ht0.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < cStar * Real.pi / 12))] with A hA6
      dsimp only [Function.comp_apply] at hA6; linarith
    have h7 : ∀ᶠ A : ℝ in atTop,
        4 * Real.sqrt 2 * Real.sqrt Real.pi * (260 * Real.sqrt (A + lam₀)) *
          Real.exp ((a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ) - Real.sqrt (A + lam₀) / 4) *
          (Real.sqrt (η * β) * (A + lam₀) ^ (1 / 6 : ℝ)) ≤ cStar * Real.pi / 12 := by
      have ht_u : Tendsto (fun A : ℝ => Real.sqrt (A + lam₀)) atTop atTop :=
        tendsto_sqrt_atTop (tendsto_id.atTop_add tendsto_const_nhds)
      have ht_exp : Tendsto (fun u : ℝ => u ^ (2 : ℕ) * Real.exp (-(1 / 8 : ℝ) * u)) atTop (nhds 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 8 by norm_num) tendsto_id)
        have hdiv := h.div_const ((1 / 8 : ℝ) ^ (2 : ℕ))
        rw [zero_div] at hdiv
        refine hdiv.congr fun u => by dsimp only [Function.comp_apply, id_eq]; rw [mul_pow, ← neg_mul]; field_simp
      have ht0 := (ht_exp.comp ht_u).const_mul (4 * Real.sqrt 2 * Real.sqrt Real.pi * 260 * Real.sqrt (η * β))
      rw [mul_zero] at ht0
      filter_upwards [h1, ht0.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < cStar * Real.pi / 12))] with A h1A hA7
      have hB1 : 1 ≤ A + lam₀ := by linarith [h1A.1]
      have hB_pos : 0 < A + lam₀ := by linarith
      have hB13_le : (a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ) ≤ Real.sqrt (A + lam₀) / 8 := by
        have h1' : (A + lam₀) ^ (1 / 3 : ℝ) ≤ Real.sqrt (A + lam₀) := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
        dsimp only [a₀]; linarith [Real.sqrt_nonneg (A + lam₀)]
      have hB16_le : (A + lam₀) ^ (1 / 6 : ℝ) ≤ Real.sqrt (A + lam₀) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      dsimp only [Function.comp_apply] at hA7
      calc _ ≤ 4 * Real.sqrt 2 * Real.sqrt Real.pi * 260 * Real.sqrt (η * β) *
              ((Real.sqrt (A + lam₀) * Real.sqrt (A + lam₀)) * Real.exp (-(1 / 8 : ℝ) * Real.sqrt (A + lam₀))) := by
            have hexp : Real.exp ((a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ) - Real.sqrt (A + lam₀) / 4) ≤
                Real.exp (-(1 / 8 : ℝ) * Real.sqrt (A + lam₀)) := Real.exp_le_exp.mpr (by linarith)
            have hprod : Real.sqrt (A + lam₀) * (A + lam₀) ^ (1 / 6 : ℝ) ≤ Real.sqrt (A + lam₀) * Real.sqrt (A + lam₀) :=
              mul_le_mul_of_nonneg_left hB16_le (Real.sqrt_nonneg _)
            have hnn : 0 ≤ 4 * Real.sqrt 2 * Real.sqrt Real.pi * 260 * Real.sqrt (η * β) := by positivity
            calc _ = 4 * Real.sqrt 2 * Real.sqrt Real.pi * 260 * Real.sqrt (η * β) *
                    ((Real.sqrt (A + lam₀) * (A + lam₀) ^ (1 / 6 : ℝ)) * Real.exp ((a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ) - Real.sqrt (A + lam₀) / 4)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hprod hexp (Real.exp_pos _).le (by positivity)) hnn
        _ = 4 * Real.sqrt 2 * Real.sqrt Real.pi * 260 * Real.sqrt (η * β) *
              (Real.sqrt (A + lam₀) ^ (2 : ℕ) * Real.exp (-(1 / 8 : ℝ) * Real.sqrt (A + lam₀))) := by rw [sq]
        _ ≤ cStar * Real.pi / 12 := hA7
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with A h1A h2A h3A h4A h5A h6A h7A
    exact ⟨h1A.1, h1A.2.1, h1A.2.2.1, h1A.2.2.2.1, h1A.2.2.2.2.1, h2A, h1A.2.2.2.2.2, h3A, h4A, h5A, h6A, h7A⟩
  obtain ⟨A₀_lo, hA₀_lo⟩ := eventually_atTop.mp hev_A
  set A₀ : ℝ := max (max A₀_up A₀_lo) (max 1 (Real.exp (2 / ((s - 1) / (4 * s) * s))))
  refine ⟨c_lo, max C_up c_lo, A₀, hclo_pos, le_max_right _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro A ε hA hε_lo hε_hi
  have hA_up : A₀_up ≤ A := ((le_max_left _ _).trans (le_max_left _ _)).trans hA
  have hA_lo : A₀_lo ≤ A := ((le_max_right _ _).trans (le_max_left _ _)).trans hA
  have hup := hupper A ε hA_up hε_lo hε_hi
  refine ⟨?_, hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  -- Lower bound:
  obtain ⟨hA1, hB_f, hB_ref, hB_m, hA_LM', hε_m, hB_2A, hτ_ge1, h4A, h5A, h6A, h7A⟩ := hA₀_lo A hA_lo
  set B := A + lam₀
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hA_pos : 0 < A := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  set ℓ := Real.log (1 / ε)
  have hℓ_lo : s * Real.log A ≤ ℓ := by
    dsimp only [ℓ]; rw [one_div, Real.log_inv]
    have hlog := Real.log_le_log hε_pos hε_hi
    rw [Real.log_rpow hA_pos] at hlog; linarith
  have hℓ_hi : ℓ ≤ β * A ^ ((1 : ℝ) / 3) := by
    dsimp only [ℓ]; rw [one_div, Real.log_inv]
    have hlog := Real.log_le_log (Real.exp_pos _) hε_lo
    rw [Real.log_exp] at hlog; linarith
  have hℓ_pos : 0 < ℓ := by
    have : 2 / ((s - 1) / (4 * s) * s) ≤ Real.log A :=
      (Real.le_log_iff_exp_le hA_pos).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hA)
    have hpos : 0 < (s - 1) / (4 * s) * s := by positivity
    have hlogA_pos : 0 < Real.log A := lt_of_lt_of_le (by positivity) this
    nlinarith
  set τ : ℝ := (1 / 2 : ℝ) * Real.sqrt (η * ℓ)
  have hτ_ge_base : (1 / 2 : ℝ) * Real.sqrt (η * (s * Real.log A)) ≤ τ :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hℓ_lo hη_pos.le)) (by norm_num)
  have hτ_ge1' : 1 ≤ τ := hτ_ge1.trans hτ_ge_base
  have hτ_pos : 0 < τ := by linarith
  have h4τ2 : 4 * τ ^ 2 = η * ℓ := by
    dsimp only [τ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h4τ2_le_B : 4 * τ ^ 2 ≤ (a₀ / 2) * B ^ (1 / 3 : ℝ) := by
    rw [h4τ2]
    have hAB : A ^ (1 / 3 : ℝ) ≤ B ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hA_pos.le (by dsimp [B]; linarith) (by norm_num)
    calc η * ℓ ≤ (a₀ / (2 * β)) * (β * A ^ (1 / 3 : ℝ)) := mul_le_mul hη_le_a hℓ_hi hℓ_pos.le (by positivity)
      _ = (a₀ / 2) * A ^ (1 / 3 : ℝ) := by field_simp [hβ.ne']
      _ ≤ (a₀ / 2) * B ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hAB (by positivity)
  have hτ_ub : τ ≤ Real.sqrt (η * β) * B ^ (1 / 6 : ℝ) := by
    have hAB : A ^ (1 / 3 : ℝ) ≤ B ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hA_pos.le (by dsimp [B]; linarith) (by norm_num)
    have h1 : η * ℓ ≤ (η * β) * B ^ (1 / 3 : ℝ) :=
      calc η * ℓ ≤ η * (β * A ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hℓ_hi hη_pos.le
        _ ≤ η * (β * B ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAB hβ.le) hη_pos.le
        _ = (η * β) * B ^ (1 / 3 : ℝ) := by ring
    have h2 : Real.sqrt (η * ℓ) ≤ Real.sqrt (η * β) * B ^ (1 / 6 : ℝ) := by
      have hrt := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (mul_nonneg hη_pos.le hβ.le), Real.sqrt_eq_rpow (B ^ (1 / 3 : ℝ)), ← Real.rpow_mul hB_pos.le] at hrt
      norm_num at hrt; exact hrt
    dsimp only [τ]; linarith [Real.sqrt_nonneg (η * ℓ)]
  -- Pick any optimal `ShamaiOptimizer lam₀ A`, and apply `minSupportEps` characterization!
  obtain ⟨opt⟩ := hOpt A hA1
  have hLM_bd : Real.exp (dtpcCapNats lam₀ A A) ≤ 3 * cStar * Real.sqrt B := by
    have h := hA_LM A hA_LM'
    rwa [div_le_iff₀ (Real.sqrt_pos.mpr hB_pos)] at h
  -- Show every feasible `(k', pts', w')` with gap `≤ ε` has `c_lo * √(A * ℓ) ≤ k'`:
  have hlb_any : ∀ (k' : ℕ) (pts' : Fin k' → ℝ) (w' : ProbDist (Fin k')),
      (∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) →
      dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts' w' ≤ ε →
      c_lo * Real.sqrt (A * ℓ) ≤ (k' : ℝ) := by
    intro k' pts' w' hpts' hgap
    have hmass := hmass_all hA1 hB_m hε_pos.le (hε_hi.trans hε_m) opt pts' hpts' w' hgap
    obtain ⟨hflat_opt, _⟩ := hflat_all (A := A) hA1 hB_f opt
    -- Uniform atom mass bound `v'({u₀}) ≤ 2 * cStar * π / τ` for all `u₀ ∈ [B/4, 3B/4]`:
    have hatom : ∀ u₀ : ℝ, B / 4 ≤ u₀ → u₀ ≤ 3 * B / 4 →
        ∑ i ∈ Finset.univ.filter (fun i : Fin k' => pts' i + lam₀ = u₀),
          Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i ≤ 2 * cStar * (Real.pi / τ) := by
      intro u₀ hu1 hu2
      set θ := u₀ / B
      have hθ1 : (1 / 4 : ℝ) ≤ θ := (le_div_iff₀ hB_pos).mpr (by linarith)
      have hθ2 : θ ≤ 3 / 4 := (div_le_iff₀ hB_pos).mpr (by linarith)
      have hz_eq : rootCoord u₀ = 2 * Real.sqrt (θ * B) := by
        unfold rootCoord; dsimp only [θ]; rw [div_mul_cancel₀ u₀ hB_pos.ne']
      have hz1 : Real.sqrt B ≤ rootCoord u₀ := by
        rw [hz_eq, Real.sqrt_mul (by linarith)]
        have : (1 / 2 : ℝ) ≤ Real.sqrt θ := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
        nlinarith [Real.sqrt_nonneg B]
      have hz2 : rootCoord u₀ ≤ Real.sqrt (3 * B) := by
        rw [hz_eq]
        have : 4 * (θ * B) ≤ 3 * B := by dsimp only [θ]; rw [div_mul_cancel₀ _ hB_pos.ne']; linarith
        have hrt := Real.sqrt_le_sqrt this
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at hrt
        exact hrt
      have hflat_u := (hflat_opt hθ1 hθ2).2.2
      rw [← hz_eq] at hflat_u
      obtain ⟨hG_sup, hG_loc⟩ := local_l2_and_sup_G_bound hρ hlam hA1 hε_pos.le hCf_pos hLM_bd opt pts' hpts' w' hgap hu1 hu2 hflat_u
      have hσ : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hσ_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hκ_eq : Real.sqrt 2 ^ 2 / (Real.sqrt 2 ^ 2 - 1) = 2 := by rw [hσ_sq]; norm_num
      have hdeconv := deconv_atom_mass_bound hρ hlam hA_pos hτ_pos hσ (Real.rpow_nonneg hB_pos.le (1 / 4 : ℝ))
        (by positivity) (by unfold cStar; positivity) pts' w' hG_sup hG_loc
      have href := href_all hB_ref hz1 hz2 hτ_pos hσ
      have hl2 := (l2_deconvKernel_le hτ_pos hσ).2
      have htail := tail_l1_deconvKernel_le hτ_pos hσ (Real.rpow_nonneg hB_pos.le (1 / 4 : ℝ))
      rw [hσ_sq, show (2 : ℝ) - 1 = 1 by norm_num] at hl2 htail
      simp only [Real.sqrt_one, div_one] at hl2 htail
      -- Bound each of the 4 error terms by `(cStar * π / 12) / τ`:
      have he1 : 2200 / (τ ^ 2 * Real.sqrt B) ≤ (cStar * Real.pi / 12) / τ := by
        rw [div_le_div_iff₀ (by positivity) hτ_pos]
        have hmul := mul_le_mul_of_nonneg_left h4A (Real.sqrt_nonneg B)
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hB_pos).ne'] at hmul
        have h1 : 2200 ≤ (cStar * Real.pi / 12) * (τ * Real.sqrt B) := by
          have h2 := mul_le_mul_of_nonneg_left hτ_ge_base (show 0 ≤ cStar * Real.pi / 12 by positivity)
          have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg B)
          linarith only [hmul, h3]
        calc 2200 * τ ≤ ((cStar * Real.pi / 12) * (τ * Real.sqrt B)) * τ := mul_le_mul_of_nonneg_right h1 hτ_pos.le
          _ = (cStar * Real.pi / 12) * (τ ^ 2 * Real.sqrt B) := by ring
      have hkH_ge : a₀ * B ^ (1 / 3 : ℝ) ≤ (gammaWeightK B : ℝ) * gammaWeightH θ θ := by
        have hH := gammaWeightH_diag_gt_00125 hθ1 hθ2
        have hk_ge : (9 / 10000 : ℝ) * B ^ (1 / 3 : ℝ) ≤ (gammaWeightK B : ℝ) := by
          have h1 := Nat.sub_one_lt_floor ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ))
          have hB24 : (10 : ℝ) ^ 24 ≤ B := hB0_f.trans hB_f
          have hB13 : (10 : ℝ) ^ 8 ≤ B ^ (1 / 3 : ℝ) := by
            have ha := Real.rpow_le_rpow (by positivity) hB24 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
            rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at ha; norm_num at ha ⊢; exact ha
          unfold gammaWeightK; linarith only [h1, hB13]
        dsimp only [a₀]; nlinarith only [hH, hk_ge, Real.rpow_pos_of_pos hB_pos (1 / 3 : ℝ)]
      have hK_l2_rt : Real.sqrt (∫ t : ℝ, (deconvKernel τ (Real.sqrt 2) t) ^ 2) ≤
          Real.sqrt (2 * Real.sqrt Real.pi) * Real.exp (4 * τ ^ 2) := by
        have h1 : Real.sqrt (∫ t : ℝ, (deconvKernel τ (Real.sqrt 2) t) ^ 2) ≤
            Real.sqrt (2 * Real.sqrt Real.pi * Real.exp (4 * 2 * τ ^ 2)) :=
          Real.sqrt_le_sqrt hl2
        rw [Real.sqrt_mul (by positivity),
          show Real.exp (4 * 2 * τ ^ 2) = Real.exp (4 * τ ^ 2) ^ (2 : ℕ) by rw [← Real.exp_nat_mul]; congr 1; ring,
          Real.sqrt_sq (Real.exp_pos _).le] at h1
        exact h1
      have he2 : 2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.exp (4 * τ ^ 2) *
          (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ))) ≤
          (cStar * Real.pi / 12) / τ := by
        rw [le_div_iff₀ hτ_pos]
        have hexp : Real.exp (4 * τ ^ 2) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) ≤
            Real.exp (-(a₀ / 2) * B ^ (1 / 3 : ℝ)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
        calc 2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.exp (4 * τ ^ 2) *
              (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ))) * τ
            = 2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.sqrt C_f * B ^ (5 / 2 : ℝ) *
              (Real.exp (4 * τ ^ 2) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ))) * τ := by ring
          _ ≤ 2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.sqrt C_f * B ^ (5 / 2 : ℝ) *
              Real.exp (-(a₀ / 2) * B ^ (1 / 3 : ℝ)) * (Real.sqrt (η * β) * B ^ (1 / 6 : ℝ)) := by gcongr
          _ ≤ cStar * Real.pi / 12 := h5A
      have he3 : 2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.exp (4 * τ ^ 2) *
          (12 * cStar * Real.sqrt B * Real.sqrt ε) ≤ (cStar * Real.pi / 12) / τ := by
        rw [le_div_iff₀ hτ_pos]
        have hB_exp : Real.sqrt B ≤ Real.sqrt 2 * Real.exp (ℓ / (2 * s)) := by
          have h1 : B ≤ 2 * Real.exp (ℓ / s) := by
            have hA_le : A ≤ Real.exp (ℓ / s) := by
              rw [← Real.log_le_iff_le_exp hA_pos, le_div_iff₀ (by linarith)]; linarith
            linarith
          have hrt := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (Real.exp (ℓ / s)), ← Real.exp_mul] at hrt
          exact hrt.trans_eq (by congr 2; ring)
        have hε_exp : Real.sqrt ε = Real.exp (-ℓ / 2) := by
          calc Real.sqrt ε = ε ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow ε
            _ = (Real.exp (Real.log ε)) ^ (1 / 2 : ℝ) := by rw [Real.exp_log hε_pos]
            _ = Real.exp (Real.log ε * (1 / 2 : ℝ)) := (Real.exp_mul _ _).symm
            _ = Real.exp (-ℓ / 2) := by
                dsimp only [ℓ]; rw [Real.log_div one_ne_zero hε_pos.ne', Real.log_one]; congr 1; ring
        have hcomb : Real.exp (4 * τ ^ 2) * (Real.sqrt B * Real.sqrt ε) ≤
            Real.sqrt 2 * Real.exp (-((s - 1) / (4 * s)) * ℓ) := by
          rw [h4τ2, hε_exp]
          calc Real.exp (η * ℓ) * (Real.sqrt B * Real.exp (-ℓ / 2))
              ≤ Real.exp (η * ℓ) * (Real.sqrt 2 * Real.exp (ℓ / (2 * s)) * Real.exp (-ℓ / 2)) := by gcongr
            _ = Real.sqrt 2 * Real.exp (η * ℓ + ℓ / (2 * s) + -ℓ / 2) := by
                rw [mul_assoc (Real.sqrt 2), ← Real.exp_add, ← mul_assoc, mul_comm (Real.exp (η * ℓ)),
                  mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ Real.sqrt 2 * Real.exp (-((s - 1) / (4 * s)) * ℓ) := by
                gcongr
                have h1 : η * ℓ ≤ ((s - 1) / (4 * s)) * ℓ := mul_le_mul_of_nonneg_right hη_le_s hℓ_pos.le
                have h2 : ℓ / (2 * s) + -ℓ / 2 = -(2 * (((s - 1) / (4 * s)) * ℓ)) := by
                  field_simp [show s ≠ 0 by linarith]; ring
                linarith only [h1, h2]
        -- Monotonicity of `x ↦ exp(-c_s x) * (√(η x) + 1)` for `x ≥ 2 / c_s`:
        have hmono : Real.exp (-((s - 1) / (4 * s)) * ℓ) * (Real.sqrt (η * ℓ) + 1) ≤
            Real.exp (-((s - 1) / (4 * s)) * (s * Real.log A)) * (Real.sqrt (η * (s * Real.log A)) + 1) := by
          set c_s := (s - 1) / (4 * s)
          have hcs_pos : 0 < c_s := by dsimp only [c_s]; positivity
          have hx0 : 2 / c_s ≤ s * Real.log A := by
            have h1 : 2 / (c_s * s) ≤ Real.log A :=
              (Real.le_log_iff_exp_le hA_pos).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hA)
            rw [div_le_iff₀ (by positivity)] at h1
            rw [div_le_iff₀ hcs_pos]; linarith
          -- `f(x) = exp(-c_s x) * (√(η x) + 1)` has `f'(x) ≤ 0` for `x ≥ 2 / c_s`!
          have hanti : AntitoneOn (fun x : ℝ => Real.exp (-c_s * x) * (Real.sqrt (η * x) + 1)) (Ici (2 / c_s)) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
            · exact ((by fun_prop : Continuous _).mul ((Real.continuous_sqrt.comp (by fun_prop)).add continuous_const)).continuousOn
            · intro x hx
              rw [interior_Ici] at hx
              have hx_pos : 0 < x := lt_trans (div_pos two_pos hcs_pos) hx
              have h1 : HasDerivAt (fun t : ℝ => Real.exp (-c_s * t)) (-c_s * Real.exp (-c_s * x)) x := by
                simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-c_s)).exp
              have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (η * t) + 1) (η / (2 * Real.sqrt (η * x))) x := by
                have ha := ((hasDerivAt_id' x).const_mul η).sqrt (by positivity)
                simpa [mul_one, div_eq_mul_inv, mul_comm] using ha.add_const (1 : ℝ)
              exact (h1.mul h2).differentiableAt.differentiableWithinAt
            · intro x hx
              rw [interior_Ici] at hx
              have hx_pos : 0 < x := lt_trans (div_pos two_pos hcs_pos) hx
              have h1 : HasDerivAt (fun t : ℝ => Real.exp (-c_s * t)) (-c_s * Real.exp (-c_s * x)) x := by
                simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-c_s)).exp
              have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (η * t) + 1) (η / (2 * Real.sqrt (η * x))) x := by
                have ha := ((hasDerivAt_id' x).const_mul η).sqrt (by positivity)
                simpa [mul_one, div_eq_mul_inv, mul_comm] using ha.add_const (1 : ℝ)
              have h12 : HasDerivAt (fun t : ℝ => Real.exp (-c_s * t) * (Real.sqrt (η * t) + 1))
                  (-c_s * Real.exp (-c_s * x) * (Real.sqrt (η * x) + 1) +
                    Real.exp (-c_s * x) * (η / (2 * Real.sqrt (η * x)))) x := h1.mul h2
              rw [h12.deriv]
              have hcsx : 2 ≤ c_s * x := by
                have hx' : 2 / c_s < x := hx
                rw [div_lt_iff₀ hcs_pos] at hx'; linarith only [hx']
              have hrt_eq : η / (2 * Real.sqrt (η * x)) = Real.sqrt (η * x) / (2 * x) := by
                have hne : Real.sqrt (η * x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
                have hsq : Real.sqrt (η * x) ^ 2 = η * x := Real.sq_sqrt (by positivity)
                field_simp; linarith only [hsq]
              rw [hrt_eq]
              have hle : Real.sqrt (η * x) / (2 * x) ≤ c_s * (Real.sqrt (η * x) + 1) := by
                rw [div_le_iff₀ (by positivity)]
                nlinarith only [hcsx, Real.sqrt_nonneg (η * x), hx_pos, hcs_pos]
              nlinarith only [hle, Real.exp_pos (-c_s * x)]
          exact hanti hx0 (hx0.trans hℓ_lo) hℓ_lo
        have hτ_le_p1 : τ ≤ Real.sqrt (η * ℓ) + 1 := by dsimp only [τ]; linarith [Real.sqrt_nonneg (η * ℓ)]
        calc 2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.exp (4 * τ ^ 2) * (12 * cStar * Real.sqrt B * Real.sqrt ε) * τ
            = 2 * Real.sqrt (2 * Real.sqrt Real.pi) * (12 * cStar) * (Real.exp (4 * τ ^ 2) * (Real.sqrt B * Real.sqrt ε)) * τ := by ring
          _ ≤ 2 * Real.sqrt (2 * Real.sqrt Real.pi) * (12 * cStar) *
              (Real.sqrt 2 * Real.exp (-((s - 1) / (4 * s)) * ℓ)) * (Real.sqrt (η * ℓ) + 1) := by gcongr
          _ = 2 * Real.sqrt (2 * Real.sqrt Real.pi) * (12 * cStar * Real.sqrt 2) *
              (Real.exp (-((s - 1) / (4 * s)) * ℓ) * (Real.sqrt (η * ℓ) + 1)) := by ring
          _ ≤ 2 * Real.sqrt (2 * Real.sqrt Real.pi) * (12 * cStar * Real.sqrt 2) *
              (Real.exp (-((s - 1) / (4 * s)) * (s * Real.log A)) * (Real.sqrt (η * (s * Real.log A)) + 1)) := by gcongr
          _ ≤ cStar * Real.pi / 12 := by linarith
      have he4 : 2 * (∫ t in {t : ℝ | B ^ (1 / 4 : ℝ) ≤ |t|}, |deconvKernel τ (Real.sqrt 2) t|) * (260 * Real.sqrt B) ≤
          (cStar * Real.pi / 12) / τ := by
        rw [le_div_iff₀ hτ_pos]
        have hB12 : (B ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt B := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, Real.sqrt_eq_rpow]; norm_num
        rw [hB12] at htail
        calc 2 * (∫ t in {t : ℝ | B ^ (1 / 4 : ℝ) ≤ |t|}, |deconvKernel τ (Real.sqrt 2) t|) * (260 * Real.sqrt B) * τ
            ≤ 2 * (2 * Real.sqrt 2 * Real.sqrt Real.pi * Real.exp (2 * 2 * τ ^ 2 - Real.sqrt B / (4 * 1))) *
              (260 * Real.sqrt B) * τ := by gcongr
          _ ≤ 4 * Real.sqrt 2 * Real.sqrt Real.pi * (260 * Real.sqrt B) *
              Real.exp ((a₀ / 2) * B ^ (1 / 3 : ℝ) - Real.sqrt B / 4) * (Real.sqrt (η * β) * B ^ (1 / 6 : ℝ)) := by
              have h1 : 2 * 2 * τ ^ 2 - Real.sqrt B / (4 * 1) ≤ (a₀ / 2) * B ^ (1 / 3 : ℝ) - Real.sqrt B / 4 := by linarith
              have hexp := Real.exp_le_exp.mpr h1
              calc _ = 4 * Real.sqrt 2 * Real.sqrt Real.pi * (260 * Real.sqrt B) *
                      Real.exp (2 * 2 * τ ^ 2 - Real.sqrt B / (4 * 1)) * τ := by ring
                _ ≤ _ := by gcongr
          _ ≤ cStar * Real.pi / 12 := h7A
      have hloc_split : 2 * Real.sqrt (∫ t : ℝ, (deconvKernel τ (Real.sqrt 2) t) ^ 2) *
          (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) +
            12 * cStar * Real.sqrt B * Real.sqrt ε) ≤ (cStar * Real.pi / 6) / τ := by
        have h1 : 2 * Real.sqrt (∫ t : ℝ, (deconvKernel τ (Real.sqrt 2) t) ^ 2) ≤
            2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.exp (4 * τ ^ 2) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1
          (show 0 ≤ Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) +
            12 * cStar * Real.sqrt B * Real.sqrt ε by positivity)
        calc 2 * Real.sqrt (∫ t : ℝ, (deconvKernel τ (Real.sqrt 2) t) ^ 2) *
              (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) +
                12 * cStar * Real.sqrt B * Real.sqrt ε)
            ≤ 2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.exp (4 * τ ^ 2) *
              (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) +
                12 * cStar * Real.sqrt B * Real.sqrt ε) := h2
          _ = 2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.exp (4 * τ ^ 2) *
                (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ))) +
              2 * Real.sqrt (2 * Real.sqrt Real.pi) * Real.exp (4 * τ ^ 2) *
                (12 * cStar * Real.sqrt B * Real.sqrt ε) := mul_add _ _ _
          _ ≤ (cStar * Real.pi / 12) / τ + (cStar * Real.pi / 12) / τ := add_le_add he2 he3
          _ = (cStar * Real.pi / 6) / τ := by ring
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin k' => pts' i + lam₀ = u₀), Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i
          ≤ (cStar + cStar / 4) * (Real.pi / τ) + 2200 / (τ ^ 2 * Real.sqrt B) +
            (cStar * Real.pi / 6) / τ + (cStar * Real.pi / 12) / τ := by linarith
        _ ≤ (cStar + cStar / 4) * (Real.pi / τ) + (cStar * Real.pi / 12) / τ +
            (cStar * Real.pi / 6) / τ + (cStar * Real.pi / 12) / τ := by linarith
        _ ≤ 2 * cStar * (Real.pi / τ) := by
            have : (cStar * Real.pi / 12) / τ + (cStar * Real.pi / 6) / τ + (cStar * Real.pi / 12) / τ =
                (cStar / 3) * (Real.pi / τ) := by ring
            have hpos : 0 ≤ cStar * (Real.pi / τ) := by positivity
            linarith
    have hcard_ge := card_ge_mass_div_max_atom (show 0 < 2 * cStar * (Real.pi / τ) by positivity) pts' w' hmass hatom
    have hcard_le_k : ((Finset.univ.filter (fun i : Fin k' => B / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * B / 4)).image
        (fun i => pts' i + lam₀)).card ≤ k' :=
      (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by simp)
    have hcard_cast : (((Finset.univ.filter (fun i : Fin k' => B / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * B / 4)).image
        (fun i => pts' i + lam₀)).card : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hcard_le_k
    have hrtA_le_B : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt (by dsimp [B]; linarith)
    have hdiv_eq : (((Real.sqrt 3 - 1) * cStar - (Real.sqrt 3 - 1) * cStar / 2) * Real.sqrt B) / (2 * cStar * (Real.pi / τ)) =
        ((Real.sqrt 3 - 1) / (4 * Real.pi)) * (τ * Real.sqrt B) := by
      field_simp [hcStar_pos.ne', Real.pi_pos.ne', hτ_pos.ne']; ring
    have hτA : c_lo * Real.sqrt (A * ℓ) ≤ ((Real.sqrt 3 - 1) / (4 * Real.pi)) * (τ * Real.sqrt B) := by
      dsimp only [c_lo, τ]
      rw [Real.sqrt_mul hη_pos.le, Real.sqrt_mul hA_pos.le]
      have h31 : 0 ≤ Real.sqrt 3 - 1 := by
        have : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      calc (Real.sqrt 3 - 1) / (4 * Real.pi) * (Real.sqrt η / 2) * (Real.sqrt A * Real.sqrt ℓ)
          = (Real.sqrt 3 - 1) / (4 * Real.pi) * (1 / 2 * (Real.sqrt η * Real.sqrt ℓ) * Real.sqrt A) := by ring
        _ ≤ (Real.sqrt 3 - 1) / (4 * Real.pi) * (1 / 2 * (Real.sqrt η * Real.sqrt ℓ) * Real.sqrt B) := by gcongr
    linarith
  -- Transfer `hlb_any` to `minSupportEps lam₀ A A ε`:
  set S_eps : Set ℕ := { k : ℕ | ∃ (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
    (∀ i, 0 ≤ pts i ∧ pts i ≤ A) ∧
    (∑ i : Fin k, w.pmf i * pts i) ≤ A ∧
    dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts w ≤ ε }
  have hne : S_eps.Nonempty := by
    obtain ⟨k', pts', w', hpts', _, hgap, _⟩ :=
      proposition1_eps_capacity_support_bound hlam hA_pos hA_pos.le le_rfl hε_pos
        (by
          have : A ^ (-s) ≤ 1 / 2 := by
            have h1 : Real.log 2 ≤ s * Real.log A := by
              have h2 : 2 / ((s - 1) / (4 * s) * s) ≤ Real.log A :=
                (Real.le_log_iff_exp_le hA_pos).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hA)
              have h3 : (s - 1) / (4 * s) * s ≤ s / 4 := by
                have : (s - 1) / (4 * s) * s = (s - 1) / 4 := by field_simp [show s ≠ 0 by linarith]
                linarith
              have h4 : 8 / s ≤ 2 / ((s - 1) / (4 * s) * s) := by
                rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
              have h5 : 8 ≤ s * Real.log A := by
                have : 8 / s ≤ Real.log A := h4.trans h2
                rw [div_le_iff₀ (by linarith)] at this; linarith
              linarith [Real.log_two_lt_d9]
            have h2 := Real.exp_le_exp.mpr (show -s * Real.log A ≤ -Real.log 2 by linarith)
            rw [Real.exp_neg, Real.exp_log (by norm_num), ← one_div,
              show Real.exp (-s * Real.log A) = A ^ (-s) by rw [Real.rpow_def_of_pos hA_pos]; congr 1; ring] at h2
            exact h2
          exact hε_hi.trans this)
    refine ⟨k', pts', w', hpts', ?_, hgap⟩
    calc ∑ i : Fin k', w'.pmf i * pts' i ≤ ∑ i : Fin k', w'.pmf i * A :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpts' i).2 (w'.nonneg i)
      _ = A := by rw [← Finset.sum_mul, w'.sum_one, one_mul]
  have hmem : minSupportEps lam₀ A A ε ∈ S_eps := Nat.sInf_mem hne
  obtain ⟨pts', w', hpts', _, hgap⟩ := hmem
  exact hlb_any (minSupportEps lam₀ A A ε) pts' w' hpts' hgap

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
