/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkAssembly

/-!
# Lemma 2 (Part 3, Main): Second Commutator Pass and Uniform Bulk Flatness

Completes Lemma 2(3) (`lem:digamma-mix`, eqs. (10)–(11) and Appendix A) of
`paper/poisson-channel-support-bounds/main.tex` by combining `lemma2_part3_pass1`
with the second commutator pass (`bumpCutoff 0.035 0.07 0.985 0.987`) and
`lemma2_part3_discrete_lipschitz_upgrade`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

set_option maxHeartbeats 400000 in
/-- **Lemma 2 (Part 3, Complete — eqs. (10) and (11)):**
    For every `λ₀ ≥ 0` and `hρ : DigammaInfDivInput`, there exist constants `B₀ ≥ 1000`,
    `C₁, C₂, C₃ > 0` depending only on `λ₀` and `hρ` such that for every `A ≥ 1` with
    `B := A + λ₀ ≥ B₀` and every `ShamaiOptimizer lam₀ A`:
    1. `∑_{y ≤ 0.01 B} symKL(q_A(y), q(y)) ≤ C₁`,
    2. `∑_{0.005 B ≤ y ≤ 0.97 B} symKL(q_A(y), q(y)) ≤ C₂ * B^(-1/4)`,
    3. For every `y₀ ∈ [0.01 B, 0.94 B]`, `|q_A(y₀)/q(y₀) - 1| ≤ C₃ * B^(-1/12)` and
       `|g_A(y₀)| ≤ 2 * C₃ * B^(-1/12)`. -/
theorem lemma2_part3_full (hρ : DigammaInfDivInput) {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ (B₀ C₁ C₂ C₃ : ℝ), 1000 ≤ B₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {A : ℝ} (hA : 1 ≤ A) (hB : B₀ ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A),
        (∑ y ∈ Finset.Icc 0 (Nat.floor ((1 / 100 : ℝ) * (A + lam₀))),
          symKL (opt.rescaledQ y) (digammaWeight y) ≤ C₁) ∧
        (∑ y ∈ Finset.Icc (Nat.ceil ((5 / 1000 : ℝ) * (A + lam₀)))
            (Nat.floor ((97 / 100 : ℝ) * (A + lam₀))),
          symKL (opt.rescaledQ y) (digammaWeight y) ≤ C₂ * (A + lam₀) ^ (-(1 / 4 : ℝ))) ∧
        (∀ y₀ : ℕ, (1 / 100 : ℝ) * (A + lam₀) ≤ (y₀ : ℝ) → (y₀ : ℝ) ≤ (94 / 100 : ℝ) * (A + lam₀) →
          |opt.rescaledQ y₀ / digammaWeight y₀ - 1| ≤ C₃ * (A + lam₀) ^ (-(1 / 12 : ℝ)) ∧
          |opt.logRatio y₀| ≤ 2 * C₃ * (A + lam₀) ^ (-(1 / 12 : ℝ))) := by
  obtain ⟨M, hM, hM_dom⟩ := exists_global_dom_const
  obtain ⟨c_q, hcq, hcq_bound⟩ := digammaWeight_ge_inv_one_add_sqrt
  obtain ⟨K, hK_pos, hK_bound⟩ := rescaledLogRatio_quad_bound hlam
  obtain ⟨K_comm, hKcomm_pos, hKcomm_bound⟩ := abs_commutatorOp_le
  obtain ⟨C_4, hC4_pos, hC4_bound⟩ := bulk_ratio_lipschitz
  obtain ⟨C₁, C₁', hC₁_pos, hC₁'_pos, hpass1⟩ := lemma2_part3_pass1 hρ hlam
  set C_tail2 : ℝ := K_comm * 500 * K * 100000000 * (2 / (1 / 16000000 : ℝ) ^ 2)
  set C₂ : ℝ := 2 * Real.exp 1 * (2 / (1 / 1000 : ℝ) ^ 2) + 500 * K_comm * C₁' + C_tail2 + 1
  set C₃ : ℝ := max (4 * C_4)
    (max ((32 * M * C_4 * C₂ / (c_q / 2)) ^ (1 / 3 : ℝ))
         ((4 * M * C₂ / ((c_q / 2) * (3 / 100 : ℝ))) ^ (1 / 2 : ℝ)))
  set B₀ : ℝ := max 100000 (max (10000 * lam₀ + 10000) ((2 * C₃ + 1) ^ 12))
  have hC₂_pos : 0 < C₂ := by
    have h2 : 0 ≤ C_tail2 := by dsimp [C_tail2]; positivity
    dsimp [C₂]; positivity
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le (by positivity : 0 < 4 * C_4) (le_max_left _ _)
  refine ⟨B₀, C₁, C₂, C₃, (by norm_num : (1000 : ℝ) ≤ 100000).trans (le_max_left _ _), hC₁_pos, hC₂_pos, hC₃_pos, ?_⟩
  intro A hA hB opt
  set B : ℝ := A + lam₀
  have hB_ge : 100000 ≤ B := (le_max_left _ _).trans hB
  have hB_lam : 10000 * lam₀ + 10000 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hB_C3 : (2 * C₃ + 1) ^ 12 ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  set R : ℝ := 2 * Real.sqrt B
  have hR_ge : 600 ≤ R := by
    dsimp [R]
    have : (300 : ℝ) ≤ Real.sqrt B := by rw [Real.le_sqrt (by norm_num) hB_pos.le]; linarith
    linarith
  have hR_pos : 0 < R := by linarith
  have hp1 := hpass1 hA hB_ge opt
  have hpart1 : ∑ y ∈ Finset.Icc 0 (Nat.floor ((1 / 100 : ℝ) * B)),
      symKL (opt.rescaledQ y) (digammaWeight y) ≤ C₁ := hp1.1
  let I_mid : Finset ℕ := (Finset.range (Nat.floor B + 1)).filter (fun (y : ℕ) => rootCoord (y : ℝ) ≤ (988 / 1000 : ℝ) * R)
  have hImid_gA : ∑ y ∈ I_mid, digammaWeight y * |opt.logRatio y| ≤ C₁' * Real.sqrt R := hp1.2
  have hmem_Imid : ∀ y : ℕ, rootCoord (y : ℝ) ≤ (988 / 1000 : ℝ) * R → y ∈ I_mid := fun y hy => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hy⟩
    have hsq : 4 * (y : ℝ) < 4 * B := by
      have h1 : (2 * Real.sqrt (y : ℝ)) ^ 2 < (2 * Real.sqrt B) ^ 2 := by
        have hnn : 0 ≤ 2 * Real.sqrt (y : ℝ) := by positivity
        have : 2 * Real.sqrt (y : ℝ) < 2 * Real.sqrt B := by dsimp [R] at hy; unfold rootCoord at hy; linarith
        nlinarith
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg y), Real.sq_sqrt hB_pos.le] at h1; linarith
    have : (y : ℝ) < (Nat.floor B : ℝ) + 1 := lt_trans (by linarith) (Nat.lt_floor_add_one B)
    exact_mod_cast this
  -- **Second commutator pass** with `ξ₂ = bumpCutoff (35/1000) (70/1000) (985/1000) (987/1000)`!
  let ξ₂ : ℝ → ℝ := bumpCutoff (35 / 1000) (70 / 1000) (985 / 1000) (987 / 1000)
  let χ₂ : ℝ → ℝ := fun t => ξ₂ (rootCoord t / R)
  have hχ₂_cont : Continuous χ₂ :=
    (continuous_bumpCutoff _ _ _ _).comp ((continuous_const.mul Real.continuous_sqrt).div_const R)
  have hχ₂_bd : ∀ u, 0 ≤ χ₂ u ∧ χ₂ u ≤ 1 := fun u => bumpCutoff_mem_Icc _ _ _ _ _
  have hχ₂_supp : ∀ u, B < u → χ₂ u = 0 := fun u hu => by
    apply bumpCutoff_eq_zero_right (by norm_num)
    rw [le_div_iff₀ hR_pos]; unfold rootCoord; dsimp [R]
    have := Real.sqrt_le_sqrt hu.le; linarith
  have hcomm2 := commutator_identity hρ hlam hA opt hχ₂_cont hχ₂_bd hB_pos hχ₂_supp
  have hχ₂_zero_low : ∀ u : ℝ, 0 ≤ u → u ≤ (1 / 1000 : ℝ) * B → χ₂ u = 0 := fun u hu huB => by
    apply bumpCutoff_eq_zero_left (by norm_num)
    rw [div_le_iff₀ hR_pos]; unfold rootCoord; dsimp [R]
    have hsq : Real.sqrt u ≤ (35 / 1000 : ℝ) * Real.sqrt B := by
      have h1 : Real.sqrt ((1 / 1000 : ℝ) * B) ≤ (35 / 1000 : ℝ) * Real.sqrt B := by
        rw [Real.sqrt_mul (by norm_num)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg B)
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact (Real.sqrt_le_sqrt huB).trans h1
    linarith
  have hlhs2_le : (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ₂ (opt.pts i + lam₀) *
      (∑' y : ℕ, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)) -
      (∫ u in Ioi (0 : ℝ), χ₂ u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂(digammaMeasure hρ)) ≤
      2 * Real.exp 1 * (2 / (1 / 1000 : ℝ) ^ 2) / Real.sqrt R := by
    have hρ2_nn : 0 ≤ ∫ u in Ioi (0 : ℝ), χ₂ u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂(digammaMeasure hρ) := by
      refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
      have hu_pos : 0 < u := hu
      by_cases hu1 : u ≤ (1 / 1000 : ℝ) * B
      · rw [hχ₂_zero_low u hu_pos.le hu1, zero_mul]
      · push Not at hu1
        by_cases hu2 : u ≤ B
        · exact mul_nonneg (hχ₂_bd u).1 ((digammaDualGap_nonneg hu_pos.le).trans
            ((opt.kkt_logRatio hlam hA_pos).1 u (by linarith) hu2))
        · push Not at hu2; rw [hχ₂_supp u hu2, zero_mul]
    have hv2 : (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ₂ (opt.pts i + lam₀) *
        (∑' y : ℕ, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)) ≤
        2 * Real.exp 1 * (2 / (1 / 1000 : ℝ) ^ 2) / Real.sqrt R := by
      have hv_tot : ∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i ≤ 2 * Real.exp 1 * R := by
        let cellOf : Fin opt.k → ℕ := fun i => Nat.floor (rootCoord (opt.pts i + lam₀))
        let JR : ℕ := Nat.floor R + 1
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range JR) (g := cellOf)
          (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by
            unfold rootCoord; dsimp [R]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [(opt.pts_mem i).2])) (by norm_num)))))
          (f := fun i => Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i)
        rw [← hfib]
        have hcell_e : ∀ j ∈ Finset.range JR,
            ∑ i ∈ Finset.univ.filter (fun i => cellOf i = j),
              Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i ≤ Real.exp 1 := by
          intro j _
          have hc := opt.rootCellMass_le hlam hA_pos j
          rw [Finset.mul_sum] at hc
          convert hc using 2; congr 1; ext i
          simp only [unitCell, Set.mem_ofPred_eq]
          rw [show (cellOf i = j) ↔ ((j : ℝ) ≤ rootCoord (opt.pts i + lam₀) ∧ rootCoord (opt.pts i + lam₀) < (j : ℝ) + 1) from
            Nat.floor_eq_iff (by unfold rootCoord; positivity)]
          exact ⟨fun h => ⟨add_nonneg (opt.pts_mem i).1 hlam, h⟩, fun h => h.2⟩
        calc ∑ j ∈ Finset.range JR, ∑ i ∈ Finset.univ.filter (fun i => cellOf i = j),
              Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i
            ≤ ∑ _j ∈ Finset.range JR, Real.exp 1 := Finset.sum_le_sum hcell_e
          _ = (JR : ℝ) * Real.exp 1 := by simp
          _ ≤ 2 * Real.exp 1 * R := by
              dsimp [JR]; push_cast
              have := Nat.floor_le hR_pos.le
              nlinarith [Real.exp_pos 1]
      have hterm : ∀ i : Fin opt.k,
          Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ₂ (opt.pts i + lam₀) *
            (∑' y : ℕ, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y) ≤
          (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) * Real.exp (-((1 / 1000 : ℝ) * B)) := by
        intro i
        rw [(opt.kkt_logRatio hlam hA_pos).2 i]
        have hu_nn : 0 ≤ opt.pts i + lam₀ := add_nonneg (opt.pts_mem i).1 hlam
        by_cases hu1 : opt.pts i + lam₀ ≤ (1 / 1000 : ℝ) * B
        · rw [hχ₂_zero_low _ hu_nn hu1, mul_zero, zero_mul]
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i)) (Real.exp_pos _).le
        · push Not at hu1
          have h1 : χ₂ (opt.pts i + lam₀) * digammaDualGap (opt.pts i + lam₀) ≤ Real.exp (-((1 / 1000 : ℝ) * B)) :=
            calc χ₂ (opt.pts i + lam₀) * digammaDualGap (opt.pts i + lam₀)
                ≤ 1 * Real.exp (-(opt.pts i + lam₀)) :=
                  mul_le_mul (hχ₂_bd _).2 (digammaDualGap_le_exp_neg hu_nn) (digammaDualGap_nonneg hu_nn) zero_le_one
              _ = Real.exp (-(opt.pts i + lam₀)) := one_mul _
              _ ≤ Real.exp (-((1 / 1000 : ℝ) * B)) := Real.exp_le_exp.mpr (by linarith)
          rw [mul_assoc (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i)]
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i))
      calc ∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ₂ (opt.pts i + lam₀) *
            (∑' y : ℕ, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)
          ≤ ∑ i : Fin opt.k, (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) * Real.exp (-((1 / 1000 : ℝ) * B)) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) * Real.exp (-((1 / 1000 : ℝ) * B)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * Real.exp 1 * R) * Real.exp (-((1 / 1000 : ℝ) * B)) :=
            mul_le_mul_of_nonneg_right hv_tot (Real.exp_pos _).le
        _ ≤ 2 * Real.exp 1 * (2 / (1 / 1000 : ℝ) ^ 2) / Real.sqrt R := by
            have hR2 : R ^ 2 = 4 * B := by dsimp [R]; rw [mul_pow, Real.sq_sqrt hB_pos.le]; ring
            have hexp_le : Real.exp (-((1 / 1000 : ℝ) * B)) ≤ Real.exp (-((1 / 1000 : ℝ) * (R / 2) ^ 2)) := by
              apply Real.exp_le_exp.mpr; nlinarith
            have hp4 := pow4_mul_exp_neg_sq_le (c := 1 / 1000) (r := R / 2) (by norm_num)
            have h1 : R * Real.sqrt R * Real.exp (-((1 / 1000 : ℝ) * B)) ≤ 2 / (1 / 1000 : ℝ) ^ 2 := by
              have ha : R * Real.sqrt R * Real.exp (-((1 / 1000 : ℝ) * B)) ≤
                  (R / 2) ^ 4 * Real.exp (-((1 / 1000 : ℝ) * (R / 2) ^ 2)) := by
                have hR_small : R * Real.sqrt R ≤ (R / 2) ^ 4 := by
                  have hrt : Real.sqrt R ≤ R := by rw [Real.sqrt_le_left hR_pos.le]; nlinarith
                  have : R ^ 2 ≤ R ^ 4 / 16 := by nlinarith
                  nlinarith
                exact mul_le_mul hR_small hexp_le (Real.exp_pos _).le (by positivity)
              exact ha.trans hp4
            rw [le_div_iff₀ (Real.sqrt_pos.mpr hR_pos)]
            calc 2 * Real.exp 1 * R * Real.exp (-((1 / 1000 : ℝ) * B)) * Real.sqrt R
                = 2 * Real.exp 1 * (R * Real.sqrt R * Real.exp (-((1 / 1000 : ℝ) * B))) := by ring
              _ ≤ 2 * Real.exp 1 * (2 / (1 / 1000 : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hcomm2_sum_le : |∑' y : ℕ, commutatorOp hρ opt χ₂ y * opt.logRatio y| ≤
      (500 * K_comm * C₁' + C_tail2) / Real.sqrt R := by
    have hL2 : ∀ s t : ℝ, |ξ₂ s - ξ₂ t| ≤ 500 * |s - t| := fun s t => by
      have h := bumpCutoff_lipschitz (show (35 / 1000 : ℝ) < 70 / 1000 by norm_num)
        (show (985 / 1000 : ℝ) < 987 / 1000 by norm_num) s t
      have hmax : max (1 / ((70 / 1000 : ℝ) - 35 / 1000)) (1 / ((987 / 1000 : ℝ) - 985 / 1000)) = 500 := by norm_num
      rw [hmax] at h; exact h
    have hpt2 : ∀ y : ℕ, |commutatorOp hρ opt χ₂ y * opt.logRatio y| ≤
        (K_comm * 500 / R) * digammaWeight y * |opt.logRatio y| *
          Real.exp (-(distToIcc (rootCoord (y : ℝ)) ((35 / 1000 : ℝ) * R) ((987 / 1000 : ℝ) * R) ^ 2) / 8) := fun y => by
      rw [abs_mul]
      have h1 := hKcomm_bound hρ hlam hA_pos opt (a := 35 / 1000) (b := 987 / 1000)
        (by norm_num : (0 : ℝ) ≤ 500) (by norm_num) hR_pos hL2
        (fun s t hs ht => by dsimp [ξ₂]; rw [bumpCutoff_eq_zero_left (by norm_num) hs, bumpCutoff_eq_zero_left (by norm_num) ht])
        (fun s t hs ht => by dsimp [ξ₂]; rw [bumpCutoff_eq_zero_right (by norm_num) hs, bumpCutoff_eq_zero_right (by norm_num) ht]) y
      have hmul := mul_le_mul_of_nonneg_right h1 (abs_nonneg (opt.logRatio y))
      linarith
    have hbulk2 : ∑ y ∈ I_mid, |commutatorOp hρ opt χ₂ y * opt.logRatio y| ≤
        500 * K_comm * C₁' / Real.sqrt R := by
      have h1 : ∑ y ∈ I_mid, |commutatorOp hρ opt χ₂ y * opt.logRatio y| ≤
          (K_comm * 500 / R) * ∑ y ∈ I_mid, digammaWeight y * |opt.logRatio y| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => (hpt2 y).trans ?_
        have hsq_nn : 0 ≤ distToIcc (rootCoord (y : ℝ)) ((35 / 1000 : ℝ) * R) ((987 / 1000 : ℝ) * R) ^ 2 := sq_nonneg _
        have hexp1 : Real.exp (-(distToIcc (rootCoord (y : ℝ)) ((35 / 1000 : ℝ) * R) ((987 / 1000 : ℝ) * R) ^ 2) / 8) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have hnn : 0 ≤ (K_comm * 500 / R) * digammaWeight y * |opt.logRatio y| := by
          have := digammaWeight_pos y; positivity
        nlinarith
      calc ∑ y ∈ I_mid, |commutatorOp hρ opt χ₂ y * opt.logRatio y|
          ≤ (K_comm * 500 / R) * (C₁' * Real.sqrt R) := h1.trans (mul_le_mul_of_nonneg_left hImid_gA (by positivity))
        _ = 500 * K_comm * C₁' / Real.sqrt R := by
            have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
            have hne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
            field_simp; rw [hsq]
    have htail2 := tail_weighted_quad_gauss_le (R₀ := (987 / 1000 : ℝ) * R) (by linarith)
      (δ₀ := (1 / 1000 : ℝ) * R) (by positivity)
    have hdom2 : ∀ y : ℕ, (if y ∈ I_mid then (0 : ℝ) else |commutatorOp hρ opt χ₂ y * opt.logRatio y|) ≤
        (K_comm * 500 * K / R) *
          (if (987 / 1000 : ℝ) * R + (1 / 1000 : ℝ) * R ≤ rootCoord (y : ℝ) then
            digammaWeight y * (1 + (y : ℝ)) ^ 2 * Real.exp (-((rootCoord (y : ℝ) - (987 / 1000 : ℝ) * R) ^ 2) / 8)
          else 0) := by
      intro y
      by_cases hy : y ∈ I_mid
      · simp only [hy, ↓reduceIte]
        split_ifs <;> [exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (digammaWeight_pos y).le (sq_nonneg _)) (Real.exp_pos _).le); rw [mul_zero]]
      · simp only [hy, ↓reduceIte]
        have hry_ge : (987 / 1000 : ℝ) * R + (1 / 1000 : ℝ) * R ≤ rootCoord (y : ℝ) := by
          have hnot : ¬ (rootCoord (y : ℝ) ≤ (988 / 1000 : ℝ) * R) := fun h => hy (hmem_Imid y h)
          push Not at hnot; linarith
        simp only [hry_ge, ↓reduceIte]
        have hdist : rootCoord (y : ℝ) - (987 / 1000 : ℝ) * R ≤
            distToIcc (rootCoord (y : ℝ)) ((35 / 1000 : ℝ) * R) ((987 / 1000 : ℝ) * R) :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hexp_le : Real.exp (-(distToIcc (rootCoord (y : ℝ)) ((35 / 1000 : ℝ) * R) ((987 / 1000 : ℝ) * R) ^ 2) / 8) ≤
            Real.exp (-((rootCoord (y : ℝ) - (987 / 1000 : ℝ) * R) ^ 2) / 8) := by
          apply Real.exp_le_exp.mpr
          have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ rootCoord (y : ℝ) - (987 / 1000 : ℝ) * R) hdist 2
          linarith
        have h1 := hpt2 y; have h2 := hK_bound hA opt y
        have ha := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity : 0 ≤ K_comm * 500 / R) (digammaWeight_pos y).le)
        have h3 := mul_le_mul ha hexp_le (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (by positivity) (digammaWeight_pos y).le) (by positivity))
        exact (h1.trans h3).trans_eq (by ring)
    have hs_tail2 : Summable (fun y : ℕ => if y ∈ I_mid then (0 : ℝ) else |commutatorOp hρ opt χ₂ y * opt.logRatio y|) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) hdom2
        (htail2.1.mul_left _)
    have htail2_bd : ∑' y : ℕ, (if y ∈ I_mid then (0 : ℝ) else |commutatorOp hρ opt χ₂ y * opt.logRatio y|) ≤
        C_tail2 / Real.sqrt R := by
      calc ∑' y : ℕ, (if y ∈ I_mid then (0 : ℝ) else |commutatorOp hρ opt χ₂ y * opt.logRatio y|)
          ≤ (K_comm * 500 * K / R) * (100000000 * ((987 / 1000 : ℝ) * R) ^ 4 * Real.exp (-(((1 / 1000 : ℝ) * R) ^ 2) / 16)) := by
            have h1 := hs_tail2.tsum_le_tsum hdom2 (htail2.1.mul_left _)
            rw [tsum_mul_left] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left htail2.2 (by positivity))
        _ ≤ C_tail2 / Real.sqrt R := by
            dsimp [C_tail2]
            have h987 : ((987 / 1000 : ℝ) * R) ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
            have hexp_eq : -(((1 / 1000 : ℝ) * R) ^ 2) / 16 = -((1 / 16000000 : ℝ) * R ^ 2) := by ring
            rw [hexp_eq]
            have hp4 := pow4_mul_exp_neg_sq_le (c := 1 / 16000000) (r := R) (by norm_num)
            have hrt_le : Real.sqrt R ≤ R := by rw [Real.sqrt_le_left hR_pos.le]; nlinarith
            have hdiv : R ^ 4 / R * Real.sqrt R ≤ R ^ 4 := by
              have h1 : R ^ 4 / R = R ^ 3 := by field_simp [hR_pos.ne']
              rw [h1]; nlinarith
            rw [le_div_iff₀ (Real.sqrt_pos.mpr hR_pos)]
            have h1 : (K_comm * 500 * K / R) * (100000000 * ((987 / 1000 : ℝ) * R) ^ 4 * Real.exp (-((1 / 16000000 : ℝ) * R ^ 2))) * Real.sqrt R ≤
                (K_comm * 500 * K * 100000000) * ((R ^ 4 / R * Real.sqrt R) * Real.exp (-((1 / 16000000 : ℝ) * R ^ 2))) := by
              have hb : (K_comm * 500 * K / R) * (100000000 * ((987 / 1000 : ℝ) * R) ^ 4 * Real.exp (-((1 / 16000000 : ℝ) * R ^ 2))) * Real.sqrt R ≤
                  (K_comm * 500 * K / R) * (100000000 * R ^ 4 * Real.exp (-((1 / 16000000 : ℝ) * R ^ 2))) * Real.sqrt R := by gcongr
              refine hb.trans_eq ?_; ring
            exact h1.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le).trans hp4) (by positivity))
    set g2 : ℕ → ℝ := fun y => commutatorOp hρ opt χ₂ y * opt.logRatio y
    have hs_fin2 : Summable (fun y : ℕ => if y ∈ I_mid then |g2 y| else 0) :=
      summable_of_ne_finset_zero (s := I_mid) fun y hy => by simp [hy]
    have hs_abs2 : Summable (fun y : ℕ => |g2 y|) :=
      (hs_fin2.add hs_tail2).congr fun y => by by_cases hy : y ∈ I_mid <;> simp [hy, g2]
    have hnorm2 : |∑' y : ℕ, g2 y| ≤ ∑' y : ℕ, |g2 y| := by
      have hs_norm : Summable (fun y : ℕ => ‖g2 y‖) := by simpa [Real.norm_eq_abs] using hs_abs2
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
    have hsplit2 : ∑' y : ℕ, |g2 y| =
        (∑ y ∈ I_mid, |g2 y|) + (∑' y : ℕ, if y ∈ I_mid then (0 : ℝ) else |g2 y|) := by
      have hfin_eq : ∑' y : ℕ, (if y ∈ I_mid then |g2 y| else 0) = ∑ y ∈ I_mid, |g2 y| := by
        rw [tsum_eq_sum (s := I_mid) fun y hy => by simp [hy]]
        exact Finset.sum_congr rfl fun y hy => by simp [hy]
      rw [← hfin_eq, ← Summable.tsum_add hs_fin2 hs_tail2]
      exact tsum_congr fun y => by by_cases hy : y ∈ I_mid <;> simp [hy, g2]
    rw [add_div]
    exact hnorm2.trans (hsplit2.le.trans (add_le_add hbulk2 htail2_bd))
  have hpart2 : ∑ y ∈ Finset.Icc (Nat.ceil ((5 / 1000 : ℝ) * B)) (Nat.floor ((97 / 100 : ℝ) * B)),
      symKL (opt.rescaledQ y) (digammaWeight y) ≤ C₂ * B ^ (-(1 / 4 : ℝ)) := by
    have hsym2_le : ∑' y : ℕ, χ₂ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y) ≤ C₂ / Real.sqrt R := by
      have hneg : -(∑' y : ℕ, commutatorOp hρ opt χ₂ y * opt.logRatio y) ≤
          |∑' y : ℕ, commutatorOp hρ opt χ₂ y * opt.logRatio y| := neg_le_abs _
      have hadd : (2 * Real.exp 1 * (2 / (1 / 1000 : ℝ) ^ 2)) / Real.sqrt R +
          (500 * K_comm * C₁' + C_tail2) / Real.sqrt R =
          (2 * Real.exp 1 * (2 / (1 / 1000 : ℝ) ^ 2) + 500 * K_comm * C₁' + C_tail2) / Real.sqrt R := by ring
      have h1 : (2 * Real.exp 1 * (2 / (1 / 1000 : ℝ) ^ 2) + 500 * K_comm * C₁' + C_tail2) / Real.sqrt R ≤
          C₂ / Real.sqrt R := div_le_div_of_nonneg_right (by dsimp [C₂]; linarith) (Real.sqrt_nonneg R)
      linarith [hcomm2.2.2]
    have hinv_rtR : (Real.sqrt R)⁻¹ ≤ B ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hB_pos.le, inv_le_inv₀ (Real.sqrt_pos.mpr hR_pos) (Real.rpow_pos_of_pos hB_pos _)]
      have h1 : B ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt B) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hB_pos.le]; congr 1; norm_num
      rw [h1]; exact Real.sqrt_le_sqrt (by dsimp [R]; linarith [Real.sqrt_pos.mpr hB_pos])
    have heq : ∑ y ∈ Finset.Icc (Nat.ceil ((5 / 1000 : ℝ) * B)) (Nat.floor ((97 / 100 : ℝ) * B)),
        symKL (opt.rescaledQ y) (digammaWeight y) =
        ∑ y ∈ Finset.Icc (Nat.ceil ((5 / 1000 : ℝ) * B)) (Nat.floor ((97 / 100 : ℝ) * B)),
          χ₂ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy_lo : (5 / 1000 : ℝ) * B ≤ (y : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).1)
      have hy_hi : (y : ℝ) ≤ (97 / 100 : ℝ) * B := (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).2).trans (Nat.floor_le (by positivity))
      have hχ2 : χ₂ (y : ℝ) = 1 := by
        apply bumpCutoff_eq_one (by norm_num) (by norm_num)
        · rw [le_div_iff₀ hR_pos]; unfold rootCoord; dsimp [R]
          have h1 : (70 / 1000 : ℝ) * Real.sqrt B ≤ Real.sqrt (y : ℝ) := by
            have hsq : ((70 / 1000 : ℝ) * Real.sqrt B) ^ 2 ≤ (y : ℝ) := by
              rw [mul_pow, Real.sq_sqrt hB_pos.le]; linarith
            exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
          linarith
        · rw [div_le_iff₀ hR_pos]; unfold rootCoord; dsimp [R]
          have h1 : Real.sqrt (y : ℝ) ≤ (985 / 1000 : ℝ) * Real.sqrt B := by
            have hsq : (y : ℝ) ≤ ((985 / 1000 : ℝ) * Real.sqrt B) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hB_pos.le]; linarith
            exact (Real.sqrt_le_sqrt hsq).trans (Real.sqrt_sq (by positivity)).le
          linarith
      rw [hχ2, one_mul]
    rw [heq]
    have hsum_le := (Summable.sum_le_tsum (Finset.Icc (Nat.ceil ((5 / 1000 : ℝ) * B)) (Nat.floor ((97 / 100 : ℝ) * B)))
      (fun (y : ℕ) _ =>
        mul_nonneg (hχ₂_bd (y : ℝ)).1 (symKL_nonneg (opt.rescaledQ_pos hlam hA_pos y) (digammaWeight_pos y))) hcomm2.1).trans hsym2_le
    calc ∑ y ∈ Finset.Icc (Nat.ceil ((5 / 1000 : ℝ) * B)) (Nat.floor ((97 / 100 : ℝ) * B)),
          χ₂ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y)
        ≤ C₂ / Real.sqrt R := hsum_le
      _ = C₂ * (Real.sqrt R)⁻¹ := div_eq_mul_inv _ _
      _ ≤ C₂ * B ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hinv_rtR hC₂_pos.le
  -- **Discrete Lipschitz Upgrade** (`lemma2_part3_discrete_lipschitz_upgrade`)!
  refine ⟨hpart1, hpart2, fun y₀ hy₀_lo hy₀_hi => ?_⟩
  have hup := lemma2_part3_discrete_lipschitz_upgrade (B := B) (M := M) (c_q := c_q / 2)
    (C_4 := C_4) (C_J := C₂) (by linarith) hM.le (by positivity) hC4_pos hC₂_pos.le
    (opt.rescaledQ_pos hlam hA_pos) digammaWeight_pos
    (fun y _ _ => hM_dom hlam hA_pos opt y)
    (fun y _ hyhi => by
      have h1 := hcq_bound y
      have h2 : 1 + Real.sqrt (y : ℝ) ≤ 2 * Real.sqrt B := by
        have hrt : Real.sqrt (y : ℝ) ≤ Real.sqrt B := Real.sqrt_le_sqrt (by linarith)
        have h1B : 1 ≤ Real.sqrt B := by rw [Real.le_sqrt zero_le_one hB_pos.le]; linarith
        linarith
      calc c_q / 2 / Real.sqrt B = c_q / (2 * Real.sqrt B) := by ring
        _ ≤ c_q / (1 + Real.sqrt (y : ℝ)) := div_le_div_of_nonneg_left hcq.le (by positivity) h2
        _ ≤ digammaWeight y := h1)
    (fun y hylo hyhi => hC4_bound hlam hA_pos (by linarith) opt y hylo hyhi)
    hpart2 hy₀_lo hy₀_hi
  dsimp only at hup
  refine ⟨hup, ?_⟩
  have hsmall : C₃ * B ^ (-(1 / 12 : ℝ)) ≤ 1 / 2 := by
    have hpow : (2 * C₃ + 1) ≤ B ^ (1 / 12 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hB_C3 (show (0 : ℝ) ≤ 1 / 12 by norm_num)
      rw [← Real.rpow_natCast (2 * C₃ + 1) 12, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (12 : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    rw [Real.rpow_neg hB_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hB_pos _)]
    linarith
  set t : ℝ := opt.rescaledQ y₀ / digammaWeight y₀ - 1
  have ht_abs : |t| ≤ C₃ * B ^ (-(1 / 12 : ℝ)) := hup
  have ht_half : |t| ≤ 1 / 2 := ht_abs.trans hsmall
  have h1t : 1 + t = opt.rescaledQ y₀ / digammaWeight y₀ := by dsimp [t]; ring
  unfold ShamaiOptimizer.logRatio
  rw [← h1t, abs_le]
  have h1t_pos : 0 < 1 + t := by linarith [(abs_le.mp ht_half).1]
  constructor
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
    rw [Real.log_inv] at hlog
    have hneg : -Real.log (1 + t) ≤ -t / (1 + t) := by
      have hid : (1 + t)⁻¹ - 1 = -t / (1 + t) := by field_simp [h1t_pos.ne']; ring
      linarith
    have hbd : -t / (1 + t) ≤ 2 * |t| := by
      rw [div_le_iff₀ h1t_pos]
      have h1 : 1 / 2 ≤ 1 + t := by linarith only [(abs_le.mp ht_half).1]
      have h2 : -t ≤ |t| := neg_le_abs t
      have h3 : 2 * |t| * (1 / 2) ≤ 2 * |t| * (1 + t) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (abs_nonneg t))
      linarith only [h2, h3]
    linarith only [hneg, hbd, ht_abs]
  · have hlog := Real.log_le_sub_one_of_pos h1t_pos
    have h1 : t ≤ |t| := le_abs_self t
    linarith only [hlog, h1, ht_abs, abs_nonneg t]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
