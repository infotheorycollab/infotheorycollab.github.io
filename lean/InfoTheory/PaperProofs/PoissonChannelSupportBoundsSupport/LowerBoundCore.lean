/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CellAndLikelihood
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaMeasure
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MellinDensityFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DeconvolutionKernel
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkBounds
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessAndLowerBound
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompressionConsequences

/-!
# Core Analytic Lemmas for Theorem 3 and Corollary 1

Establishes the shared analytic engine for Theorem 3 (`thm:a23-lower`) and
Corollary 1 (`cor:tradeoff`, the sharp `Θ(√(A log(1/ε)))` level–loss tradeoff)
of `paper/poisson-channel-support-bounds/main.tex`:
1. **Capacity-gap KL bound (eq. (21)):** For any feasible finite input `(pts', w')` on `[0, A]`,
   `D(Q' ‖ Q_A) ≤ C_A - I(P'; W)`.
2. **Weighted `ℓ²` output accuracy:** `w_y p_y(y) ≤ 4` for all `y : ℕ`, hence
   `∑' y, w_y (q'(y) - q_A(y))^2 ≤ 16 e^{2 C_A} ε` whenever `C_A - I(P'; W) ≤ ε`,
   and by Lemma 3 (`lem:gram-unitary`), `‖φ * (ṽ' - ṽ_A)‖_{L²(ℝ)}^2 ≤ (16 / √(4π)) e^{2 C_A} ε`.
3. **Total-variation bound via Hellinger:** `∑' y, |Q'(y) - Q_A(y)| ≤ 2 √ε`.
4. **Fejér integral & `L²` norm of `K_{τ,σ}`:**
   `∫ t, fejerH τ t = π / τ`, `∫ t, (deconvKernel τ σ t)^2 ≤ C_σ exp(4 κ τ^2)`,
   and Gaussian tail `∫_{|t| ≥ W} |deconvKernel τ σ t| ≤ C_σ exp(2 κ τ^2 - W^2 / (4(σ^2 - 1)))`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Capacity-Gap KL Bound `D(Q' ‖ Q_A) ≤ C_A - I(P'; W)` -/

/-- Exact divergence identity: for any feasible finite input `(pts', w')` on `[0, A]`
    and any `ShamaiOptimizer lam₀ A`, `D(Q' ‖ Q_A) ≤ C_A - I(P'; W)`. -/
theorem kl_output_le_capacity_gap {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) {k' : ℕ} (pts' : Fin k' → ℝ)
    (hpts' : ∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) (w' : ProbDist (Fin k')) :
    Summable (fun y : ℕ => relativeTerm (outputPmf lam₀ pts' w' y) (opt.optQ y)) ∧
    (∑' y : ℕ, relativeTerm (outputPmf lam₀ pts' w' y) (opt.optQ y)) ≤
      dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts' w' := by
  let Q' : ℕ → ℝ := outputPmf lam₀ pts' w'
  let Q_A : ℕ → ℝ := opt.optQ
  have hQ'_nn : ∀ y, 0 ≤ Q' y := fun y =>
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (w'.nonneg i) (poissonPmf_nonneg (add_nonneg (hpts' i).1 hlam) y)
  have hQ_A_pos : ∀ y, 0 < Q_A y := opt.optQ_pos hlam hA
  -- For each `i : Fin k'`, `relativeTerm (p_{u'_i} y) (Q_A y)` is summable with sum `poissonKL (pts' i + lam₀) Q_A ≤ C_A`!
  have hQ_A_sum : HasSum Q_A 1 := by
    unfold Q_A ShamaiOptimizer.optQ outputPmf
    have hfin : HasSum (fun y : ℕ => ∑ i : Fin opt.k, opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y)
        (∑ i : Fin opt.k, opt.w.pmf i * 1) :=
      hasSum_sum fun i _ => (poissonPmf_hasSum_one (add_nonneg (opt.pts_mem i).1 hlam)).mul_left (opt.w.pmf i)
    simpa [opt.w.sum_one] using hfin
  have hQ'_sum : HasSum Q' 1 := by
    unfold Q' outputPmf
    have hfin : HasSum (fun y : ℕ => ∑ i : Fin k', w'.pmf i * poissonPmf (pts' i + lam₀) y)
        (∑ i : Fin k', w'.pmf i * 1) :=
      hasSum_sum fun i _ => (poissonPmf_hasSum_one (add_nonneg (hpts' i).1 hlam)).mul_left (w'.pmf i)
    simpa [w'.sum_one] using hfin
  have hkl_i_summable : ∀ i : Fin k',
      Summable (fun y : ℕ => relativeTerm (poissonPmf (pts' i + lam₀) y) (Q_A y)) := by
    intro i
    have hu : 0 ≤ pts' i + lam₀ := add_nonneg (hpts' i).1 hlam
    have hs_ent : Summable (fun y : ℕ => poissonPmf (pts' i + lam₀) y * Real.log (poissonPmf (pts' i + lam₀) y)) := by
      have h := (poissonLaw (pts' i + lam₀) hu).entropySummable
      refine h.neg.congr fun y => ?_
      simp [entropyTerm, poissonLaw, poissonPmf_eq_poissonTrans_zero]
    have hs_cross := opt.summable_poissonPmf_mul_log_optQ hlam hA hu
    have hs_p := (poissonPmf_hasSum_one hu).summable
    have hs_q := hQ_A_sum.summable
    refine (((hs_ent.sub hs_cross).sub hs_p).add hs_q).congr fun y => ?_
    unfold relativeTerm; ring
  -- Pointwise chain rule:
  -- `∑_i w'_i relativeTerm (p_{u'_i} y) (Q_A y) = relativeTerm (Q' y) (Q_A y) + ∑_i w'_i relativeTerm (p_{u'_i} y) (Q' y)`
  have hpt_chain : ∀ y : ℕ,
      (∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q_A y)) =
        relativeTerm (Q' y) (Q_A y) +
        (∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q' y)) := by
    intro y
    by_cases hQ'0 : Q' y = 0
    · -- If `Q' y = 0`, then every `w'_i * p_{u'_i}(y) = 0`!
      have hzero : ∀ i : Fin k', w'.pmf i * poissonPmf (pts' i + lam₀) y = 0 := by
        intro i
        have hle : w'.pmf i * poissonPmf (pts' i + lam₀) y ≤ Q' y :=
          Finset.single_le_sum (f := fun j => w'.pmf j * poissonPmf (pts' j + lam₀) y)
            (fun j _ => mul_nonneg (w'.nonneg j) (poissonPmf_nonneg (add_nonneg (hpts' j).1 hlam) y))
            (Finset.mem_univ i)
        linarith [mul_nonneg (w'.nonneg i) (poissonPmf_nonneg (add_nonneg (hpts' i).1 hlam) y)]
      have hlhs : ∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q_A y) = Q_A y := by
        have : ∀ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q_A y) = w'.pmf i * Q_A y := by
          intro i
          rcases mul_eq_zero.mp (hzero i) with hw0 | hp0
          · rw [hw0, zero_mul, zero_mul]
          · unfold relativeTerm; rw [hp0]; ring
        simp_rw [this, ← Finset.sum_mul, w'.sum_one, one_mul]
      have hrhs2 : ∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q' y) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases mul_eq_zero.mp (hzero i) with hw0 | hp0
        · rw [hw0, zero_mul]
        · unfold relativeTerm; rw [hp0, hQ'0]; ring
      rw [hlhs, hrhs2, add_zero]
      unfold relativeTerm; rw [hQ'0]; ring
    · -- `Q' y > 0`, pure algebra!
      have h1 : ∀ i : Fin k',
          w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q_A y) -
          w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q' y) =
          w'.pmf i * poissonPmf (pts' i + lam₀) y * (Real.log (Q' y) - Real.log (Q_A y)) +
          w'.pmf i * (Q_A y - Q' y) := fun i => by
        unfold relativeTerm; ring
      have hdiff : (∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q_A y)) -
          (∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q' y)) =
          relativeTerm (Q' y) (Q_A y) := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, w'.sum_one, one_mul]
        change Q' y * (Real.log (Q' y) - Real.log (Q_A y)) + (Q_A y - Q' y) = relativeTerm (Q' y) (Q_A y)
        unfold relativeTerm; ring
      linarith
  have hlhs_summable : Summable (fun y : ℕ => ∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q_A y)) :=
    summable_sum fun i _ => (hkl_i_summable i).mul_left (w'.pmf i)
  have hrel_Q'_nn : ∀ y, 0 ≤ relativeTerm (Q' y) (Q_A y) := fun y =>
    relativeTerm_nonneg (hQ'_nn y) (hQ_A_pos y)
  have hrel_cond_nn : ∀ y, 0 ≤ ∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q' y) := by
    intro y
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hw0 : w'.pmf i = 0
    · rw [hw0, zero_mul]
    · have hw_pos : 0 < w'.pmf i := lt_of_le_of_ne (w'.nonneg i) (Ne.symm hw0)
      refine mul_nonneg (w'.nonneg i) ?_
      by_cases hQ'0 : Q' y = 0
      · have hle : w'.pmf i * poissonPmf (pts' i + lam₀) y ≤ Q' y :=
          Finset.single_le_sum (f := fun j => w'.pmf j * poissonPmf (pts' j + lam₀) y)
            (fun j _ => mul_nonneg (w'.nonneg j) (poissonPmf_nonneg (add_nonneg (hpts' j).1 hlam) y))
            (Finset.mem_univ i)
        have h0 : w'.pmf i * poissonPmf (pts' i + lam₀) y = 0 :=
          le_antisymm (hQ'0 ▸ hle) (mul_nonneg (w'.nonneg i) (poissonPmf_nonneg (add_nonneg (hpts' i).1 hlam) y))
        have hp0 : poissonPmf (pts' i + lam₀) y = 0 := (mul_eq_zero.mp h0).resolve_left hw_pos.ne'
        unfold relativeTerm; rw [hp0, hQ'0]; norm_num
      · exact relativeTerm_nonneg (poissonPmf_nonneg (add_nonneg (hpts' i).1 hlam) y)
          (lt_of_le_of_ne (hQ'_nn y) (Ne.symm hQ'0))
  -- Cleanly prove `hrel_cond_nn` without `exfalso`!
  have hrel_Q'_summable : Summable (fun y : ℕ => relativeTerm (Q' y) (Q_A y)) :=
    Summable.of_nonneg_of_le hrel_Q'_nn (fun y => by linarith [hpt_chain y, hrel_cond_nn y]) hlhs_summable
  have hcond_summable : Summable (fun y : ℕ => ∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q' y)) :=
    Summable.of_nonneg_of_le hrel_cond_nn (fun y => by linarith [hpt_chain y, hrel_Q'_nn y]) hlhs_summable
  -- Compare sums: `LHS = ∑_i w'_i poissonKL (pts' i + lam₀) Q_A ≤ C_A`, and `∑' y, cond y = dtpcMINats lam₀ pts' w'`!
  have htsum_eq : (∑' y : ℕ, ∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q_A y)) =
      (∑' y : ℕ, relativeTerm (Q' y) (Q_A y)) +
      (∑' y : ℕ, ∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q' y)) := by
    rw [← Summable.tsum_add hrel_Q'_summable hcond_summable]
    exact tsum_congr hpt_chain
  have hlhs_le : (∑' y : ℕ, ∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q_A y)) ≤
      dtpcCapNats lam₀ A A := by
    rw [Summable.tsum_finsetSum fun i _ => (hkl_i_summable i).mul_left (w'.pmf i)]
    calc ∑ i : Fin k', ∑' y : ℕ, w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q_A y)
        = ∑ i : Fin k', w'.pmf i * poissonKL (pts' i + lam₀) Q_A := by
          refine Finset.sum_congr rfl fun i _ => by rw [tsum_mul_left]; rfl
      _ ≤ ∑ i : Fin k', w'.pmf i * dtpcCapNats lam₀ A A :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (opt.kkt_le (pts' i) (hpts' i).1 (hpts' i).2) (w'.nonneg i)
      _ = dtpcCapNats lam₀ A A := by rw [← Finset.sum_mul, w'.sum_one, one_mul]
  -- Identify `∑' y, ∑_i w'_i relativeTerm (p_{u'_i} y) (Q' y) = dtpcMINats lam₀ pts' w'`!
  have hmi_eq : (∑' y : ℕ, ∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q' y)) =
      dtpcMINats lam₀ pts' w' := by
    rw [dtpcMINats_eq_countableMI hlam pts' (fun i => (hpts' i).1) w']
    unfold countableMI
    have hmix_eq : ∀ y, (mixLaw w' (poissonRows (fun i => pts' i + lam₀)
        (fun i => add_nonneg (hpts' i).1 hlam))).pmf y = Q' y := fun y => by
      simp [mixLaw, poissonRows, poissonLaw, Q', outputPmf, poissonPmf_eq_poissonTrans_zero]
    have hrow_eq : ∀ i y, (poissonRows (fun i => pts' i + lam₀)
        (fun i => add_nonneg (hpts' i).1 hlam) i).pmf y = poissonPmf (pts' i + lam₀) y := fun i y => by
      simp [poissonRows, poissonLaw, poissonPmf_eq_poissonTrans_zero]
    have hH_mix : countableEntropy (mixLaw w' (poissonRows (fun i => pts' i + lam₀)
        (fun i => add_nonneg (hpts' i).1 hlam))) = ∑' y : ℕ, entropyTerm (Q' y) := by
      unfold countableEntropy; exact tsum_congr fun y => by rw [hmix_eq y]
    have hH_row : ∀ i : Fin k', countableEntropy (poissonRows (fun i => pts' i + lam₀)
        (fun i => add_nonneg (hpts' i).1 hlam) i) = ∑' y : ℕ, entropyTerm (poissonPmf (pts' i + lam₀) y) := fun i => by
      unfold countableEntropy; exact tsum_congr fun y => by rw [hrow_eq i y]
    rw [hH_mix]; simp_rw [hH_row]
    have hs_mix : Summable (fun y : ℕ => entropyTerm (Q' y)) := by
      have h := (mixLaw w' (poissonRows (fun i => pts' i + lam₀)
        (fun i => add_nonneg (hpts' i).1 hlam))).entropySummable
      exact h.congr fun y => by rw [hmix_eq y]
    have hs_row : ∀ i : Fin k', Summable (fun y : ℕ => w'.pmf i * entropyTerm (poissonPmf (pts' i + lam₀) y)) := fun i => by
      have h := (poissonRows (fun i => pts' i + lam₀) (fun i => add_nonneg (hpts' i).1 hlam) i).entropySummable
      exact (h.congr fun y => by rw [hrow_eq i y]).mul_left (w'.pmf i)
    have hsum_row : ∑ i : Fin k', w'.pmf i * ∑' y : ℕ, entropyTerm (poissonPmf (pts' i + lam₀) y) =
        ∑' y : ℕ, ∑ i : Fin k', w'.pmf i * entropyTerm (poissonPmf (pts' i + lam₀) y) := by
      rw [Summable.tsum_finsetSum fun i _ => hs_row i]
      refine Finset.sum_congr rfl fun i _ => (tsum_mul_left).symm
    rw [hsum_row, ← Summable.tsum_sub hs_mix (summable_sum fun i _ => hs_row i)]
    refine tsum_congr fun y => ?_
    -- Pointwise: `∑_i w'_i relativeTerm (p_i y) (Q' y) = entropyTerm (Q' y) - ∑_i w'_i entropyTerm (p_i y)`!
    have hsum_p : ∑ i : Fin k', w'.pmf i * poissonPmf (pts' i + lam₀) y = Q' y := rfl
    have h1 : ∑ i : Fin k', w'.pmf i * relativeTerm (poissonPmf (pts' i + lam₀) y) (Q' y) =
        (∑ i : Fin k', w'.pmf i * (poissonPmf (pts' i + lam₀) y * Real.log (poissonPmf (pts' i + lam₀) y))) -
        (∑ i : Fin k', w'.pmf i * poissonPmf (pts' i + lam₀) y) * Real.log (Q' y) -
        (∑ i : Fin k', w'.pmf i * poissonPmf (pts' i + lam₀) y) +
        (∑ i : Fin k', w'.pmf i) * Q' y := by
      simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by unfold relativeTerm; ring
    rw [h1, hsum_p, w'.sum_one, one_mul, sub_add_cancel]
    unfold entropyTerm
    have h2 : ∑ i : Fin k', w'.pmf i * (-poissonPmf (pts' i + lam₀) y * Real.log (poissonPmf (pts' i + lam₀) y)) =
        -(∑ i : Fin k', w'.pmf i * (poissonPmf (pts' i + lam₀) y * Real.log (poissonPmf (pts' i + lam₀) y))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2]; ring
  exact ⟨hrel_Q'_summable, by linarith⟩

/-! ## 2. Weighted `ℓ²` Output Accuracy and Total-Variation Bound -/

/-- Elementary bound `centralBinomWeight y * poissonPmf (y : ℝ) y ≤ 4` for all `y : ℕ`. -/
lemma centralBinomWeight_mul_poissonPmf_diag_le_four (y : ℕ) :
    centralBinomWeight y * poissonPmf (y : ℝ) y ≤ 4 := by
  have hw_le : centralBinomWeight y ≤ 2 * (1 + Real.sqrt (y : ℝ)) := by
    have hsq : ∀ n : ℕ, centralBinomWeight n ^ 2 ≤ 4 * (n : ℝ) + 1 := by
      intro n; induction n with
      | zero => simp [centralBinomWeight_zero]
      | succ k ih =>
        rw [centralBinomWeight_succ, div_pow, mul_pow, div_le_iff₀ (by positivity)]
        push_cast
        have hdiff : (4 * ((k : ℝ) + 1) + 1) * (2 * (k : ℝ) + 1) ^ 2 -
            (4 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) ^ 2 = 1 := by ring
        have hmul := mul_le_mul_of_nonneg_right ih (sq_nonneg (2 * (k : ℝ) + 2))
        linarith
    have h1 : centralBinomWeight y ^ 2 ≤ (2 * (1 + Real.sqrt (y : ℝ))) ^ 2 := by
      have h2 : (2 * (1 + Real.sqrt (y : ℝ))) ^ 2 = 4 * (1 + 2 * Real.sqrt (y : ℝ) + (y : ℝ)) := by
        rw [mul_pow, add_sq, one_pow, mul_one, Real.sq_sqrt (Nat.cast_nonneg y)]; ring
      nlinarith [hsq y, Real.sqrt_nonneg (y : ℝ)]
    nlinarith [centralBinomWeight_pos y, Real.sqrt_nonneg (y : ℝ)]
  have hp_le := poissonPmf_diag_le y
  calc centralBinomWeight y * poissonPmf (y : ℝ) y
      ≤ (2 * (1 + Real.sqrt (y : ℝ))) * (2 / (1 + Real.sqrt (y : ℝ))) :=
        mul_le_mul hw_le hp_le (poissonPmf_nonneg (Nat.cast_nonneg y) y) (by positivity)
    _ = 4 := by field_simp [(show (0 : ℝ) < 1 + Real.sqrt (y : ℝ) by positivity).ne']; ring

/-- **Corollary 1, Step 1 (Weighted `ℓ²` accuracy of `q' - q_A`):**
    If `(pts', w')` on `[0, A]` has capacity gap at most `ε ≥ 0`, then
    `∑' y, w_y * (e^{C_A} Q'(y) - q_A(y))^2 ≤ 16 * e^{2 C_A} * ε`. -/
theorem weighted_l2_rescaled_diff_le {lam₀ A ε : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) {k' : ℕ} (pts' : Fin k' → ℝ)
    (hpts' : ∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) (w' : ProbDist (Fin k'))
    (hgap : dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts' w' ≤ ε) :
    Summable (fun y : ℕ => centralBinomWeight y *
        (Real.exp (dtpcCapNats lam₀ A A) * outputPmf lam₀ pts' w' y - opt.rescaledQ y) ^ 2) ∧
    (∑' y : ℕ, centralBinomWeight y *
        (Real.exp (dtpcCapNats lam₀ A A) * outputPmf lam₀ pts' w' y - opt.rescaledQ y) ^ 2) ≤
      16 * Real.exp (2 * dtpcCapNats lam₀ A A) * ε := by
  have hkl := kl_output_le_capacity_gap hlam hA opt pts' hpts' w'
  let Q' : ℕ → ℝ := outputPmf lam₀ pts' w'
  let Q_A : ℕ → ℝ := opt.optQ
  have hQ'_le : ∀ y : ℕ, Q' y ≤ poissonPmf (y : ℝ) y := fun y => by
    unfold Q' outputPmf
    calc ∑ i : Fin k', w'.pmf i * poissonPmf (pts' i + lam₀) y
        ≤ ∑ i : Fin k', w'.pmf i * poissonPmf (y : ℝ) y := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w'.nonneg i)
          have h1 := poissonPmf_le_diag_exp (add_nonneg (hpts' i).1 hlam) y
          have h2 : Real.exp (-((rootCoord (pts' i + lam₀) - rootCoord (y : ℝ)) ^ 2) / 4) ≤ 1 := by
            apply Real.exp_le_one_iff.mpr
            have hsq : 0 ≤ (rootCoord (pts' i + lam₀) - rootCoord (y : ℝ)) ^ 2 := sq_nonneg _
            linarith
          nlinarith [poissonPmf_nonneg (Nat.cast_nonneg y) y]
      _ = poissonPmf (y : ℝ) y := by rw [← Finset.sum_mul, w'.sum_one, one_mul]
  have hQA_le : ∀ y : ℕ, Q_A y ≤ poissonPmf (y : ℝ) y := fun y => by
    unfold Q_A ShamaiOptimizer.optQ outputPmf
    calc ∑ i : Fin opt.k, opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y
        ≤ ∑ i : Fin opt.k, opt.w.pmf i * poissonPmf (y : ℝ) y := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (opt.w.nonneg i)
          have h1 := poissonPmf_le_diag_exp (add_nonneg (opt.pts_mem i).1 hlam) y
          have h2 : Real.exp (-((rootCoord (opt.pts i + lam₀) - rootCoord (y : ℝ)) ^ 2) / 4) ≤ 1 := by
            apply Real.exp_le_one_iff.mpr
            have hsq : 0 ≤ (rootCoord (opt.pts i + lam₀) - rootCoord (y : ℝ)) ^ 2 := sq_nonneg _
            linarith
          nlinarith [poissonPmf_nonneg (Nat.cast_nonneg y) y]
      _ = poissonPmf (y : ℝ) y := by rw [← Finset.sum_mul, opt.w.sum_one, one_mul]
  have hpt : ∀ y : ℕ,
      centralBinomWeight y * (Real.exp (dtpcCapNats lam₀ A A) * Q' y - opt.rescaledQ y) ^ 2 ≤
        16 * Real.exp (2 * dtpcCapNats lam₀ A A) * relativeTerm (Q' y) (Q_A y) := by
    intro y
    have hQ'_nn : 0 ≤ Q' y := Finset.sum_nonneg fun i _ =>
      mul_nonneg (w'.nonneg i) (poissonPmf_nonneg (add_nonneg (hpts' i).1 hlam) y)
    have hQA_pos : 0 < Q_A y := opt.optQ_pos hlam hA y
    have hsq_diff : (Q' y - Q_A y) ^ 2 ≤ 2 * (Q' y + Q_A y) * (Real.sqrt (Q' y) - Real.sqrt (Q_A y)) ^ 2 := by
      have hid : Q' y - Q_A y = (Real.sqrt (Q' y) - Real.sqrt (Q_A y)) * (Real.sqrt (Q' y) + Real.sqrt (Q_A y)) := by
        nlinarith [Real.sq_sqrt hQ'_nn, Real.sq_sqrt hQA_pos.le]
      rw [hid, mul_pow]
      have hsum_sq : (Real.sqrt (Q' y) + Real.sqrt (Q_A y)) ^ 2 ≤ 2 * (Q' y + Q_A y) := by
        nlinarith [sq_nonneg (Real.sqrt (Q' y) - Real.sqrt (Q_A y)), Real.sq_sqrt hQ'_nn, Real.sq_sqrt hQA_pos.le]
      nlinarith [sq_nonneg (Real.sqrt (Q' y) - Real.sqrt (Q_A y))]
    have hhell := sq_sqrt_sub_le_relativeTerm hQ'_nn hQA_pos
    have hsum_le : Q' y + Q_A y ≤ 2 * poissonPmf (y : ℝ) y := by linarith [hQ'_le y, hQA_le y]
    have hwp := centralBinomWeight_mul_poissonPmf_diag_le_four y
    have hexp2 : Real.exp (dtpcCapNats lam₀ A A) ^ 2 = Real.exp (2 * dtpcCapNats lam₀ A A) := by
      rw [← Real.exp_nat_mul]; simp
    have hfactor : Real.exp (dtpcCapNats lam₀ A A) * Q' y - opt.rescaledQ y =
        Real.exp (dtpcCapNats lam₀ A A) * (Q' y - Q_A y) := by
      unfold ShamaiOptimizer.rescaledQ; ring
    rw [hfactor, mul_pow, hexp2]
    have h1 : centralBinomWeight y * (Q' y - Q_A y) ^ 2 ≤ 16 * relativeTerm (Q' y) (Q_A y) := by
      calc centralBinomWeight y * (Q' y - Q_A y) ^ 2
          ≤ centralBinomWeight y * (2 * (Q' y + Q_A y) * (Real.sqrt (Q' y) - Real.sqrt (Q_A y)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_diff (centralBinomWeight_pos y).le
        _ ≤ centralBinomWeight y * (2 * (2 * poissonPmf (y : ℝ) y) * relativeTerm (Q' y) (Q_A y)) := by
            refine mul_le_mul_of_nonneg_left ?_ (centralBinomWeight_pos y).le
            exact mul_le_mul (by linarith) hhell (sq_nonneg _) (by linarith [poissonPmf_nonneg (Nat.cast_nonneg y) y])
        _ = 4 * (centralBinomWeight y * poissonPmf (y : ℝ) y) * relativeTerm (Q' y) (Q_A y) := by ring
        _ ≤ 4 * 4 * relativeTerm (Q' y) (Q_A y) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (relativeTerm_nonneg hQ'_nn hQA_pos)
        _ = 16 * relativeTerm (Q' y) (Q_A y) := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * dtpcCapNats lam₀ A A)).le
    linarith
  have hs_rhs : Summable (fun y : ℕ => 16 * Real.exp (2 * dtpcCapNats lam₀ A A) * relativeTerm (Q' y) (Q_A y)) :=
    hkl.1.mul_left _
  have hs_lhs : Summable (fun y : ℕ => centralBinomWeight y *
      (Real.exp (dtpcCapNats lam₀ A A) * Q' y - opt.rescaledQ y) ^ 2) :=
    Summable.of_nonneg_of_le (fun y => mul_nonneg (centralBinomWeight_pos y).le (sq_nonneg _)) hpt hs_rhs
  refine ⟨hs_lhs, ?_⟩
  calc ∑' y : ℕ, centralBinomWeight y * (Real.exp (dtpcCapNats lam₀ A A) * Q' y - opt.rescaledQ y) ^ 2
      ≤ ∑' y : ℕ, 16 * Real.exp (2 * dtpcCapNats lam₀ A A) * relativeTerm (Q' y) (Q_A y) :=
        hs_lhs.tsum_le_tsum hpt hs_rhs
    _ = 16 * Real.exp (2 * dtpcCapNats lam₀ A A) * ∑' y : ℕ, relativeTerm (Q' y) (Q_A y) := tsum_mul_left
    _ ≤ 16 * Real.exp (2 * dtpcCapNats lam₀ A A) * ε :=
        mul_le_mul_of_nonneg_left (hkl.2.trans hgap) (by positivity)

/-- **Total-variation bound via Hellinger–Cauchy–Schwarz:**
    For any feasible `(pts', w')` with capacity gap `≤ ε` (`ε ≥ 0`),
    `∑' y, |Q'(y) - Q_A(y)| ≤ 2 √ε`. -/
theorem l1_output_diff_le_two_sqrt_eps {lam₀ A ε : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (hε : 0 ≤ ε)
    (opt : ShamaiOptimizer lam₀ A) {k' : ℕ} (pts' : Fin k' → ℝ)
    (hpts' : ∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) (w' : ProbDist (Fin k'))
    (hgap : dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts' w' ≤ ε) :
    Summable (fun y : ℕ => |outputPmf lam₀ pts' w' y - opt.optQ y|) ∧
    (∑' y : ℕ, |outputPmf lam₀ pts' w' y - opt.optQ y|) ≤ 2 * Real.sqrt ε := by
  have hkl := kl_output_le_capacity_gap hlam hA opt pts' hpts' w'
  let Q' : ℕ → ℝ := outputPmf lam₀ pts' w'
  let Q_A : ℕ → ℝ := opt.optQ
  have hQ'_nn : ∀ y, 0 ≤ Q' y := fun y =>
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (w'.nonneg i) (poissonPmf_nonneg (add_nonneg (hpts' i).1 hlam) y)
  have hQ'_sum : HasSum Q' 1 := by
    unfold Q' outputPmf
    have hfin : HasSum (fun y : ℕ => ∑ i : Fin k', w'.pmf i * poissonPmf (pts' i + lam₀) y)
        (∑ i : Fin k', w'.pmf i * 1) :=
      hasSum_sum fun i _ => (poissonPmf_hasSum_one (add_nonneg (hpts' i).1 hlam)).mul_left (w'.pmf i)
    simpa [w'.sum_one] using hfin
  have hQA_sum : HasSum Q_A 1 := by
    unfold Q_A ShamaiOptimizer.optQ outputPmf
    have hfin : HasSum (fun y : ℕ => ∑ i : Fin opt.k, opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y)
        (∑ i : Fin opt.k, opt.w.pmf i * 1) :=
      hasSum_sum fun i _ => (poissonPmf_hasSum_one (add_nonneg (opt.pts_mem i).1 hlam)).mul_left (opt.w.pmf i)
    simpa [opt.w.sum_one] using hfin
  have hpart : ∀ N : ℕ, ∑ y ∈ Finset.range N, |Q' y - Q_A y| ≤ 2 * Real.sqrt ε := by
    intro N
    have hsq : (∑ y ∈ Finset.range N, |Q' y - Q_A y|) ^ 2 ≤ 4 * ε := by
      have hrewrite : ∀ y : ℕ, |Q' y - Q_A y| =
          |Real.sqrt (Q' y) - Real.sqrt (Q_A y)| * (Real.sqrt (Q' y) + Real.sqrt (Q_A y)) := fun y => by
        have hQA_pos := opt.optQ_pos hlam hA y
        have hid : Q' y - Q_A y = (Real.sqrt (Q' y) - Real.sqrt (Q_A y)) * (Real.sqrt (Q' y) + Real.sqrt (Q_A y)) := by
          nlinarith [Real.sq_sqrt (hQ'_nn y), Real.sq_sqrt hQA_pos.le]
        rw [hid, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      simp_rw [hrewrite]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun y => |Real.sqrt (Q' y) - Real.sqrt (Q_A y)|)
        (fun y => Real.sqrt (Q' y) + Real.sqrt (Q_A y))
      have h1 : ∑ y ∈ Finset.range N, |Real.sqrt (Q' y) - Real.sqrt (Q_A y)| ^ 2 ≤ ε := by
        calc ∑ y ∈ Finset.range N, |Real.sqrt (Q' y) - Real.sqrt (Q_A y)| ^ 2
            = ∑ y ∈ Finset.range N, (Real.sqrt (Q' y) - Real.sqrt (Q_A y)) ^ 2 := by
              refine Finset.sum_congr rfl fun y _ => sq_abs _
          _ ≤ ∑ y ∈ Finset.range N, relativeTerm (Q' y) (Q_A y) :=
              Finset.sum_le_sum fun y _ => sq_sqrt_sub_le_relativeTerm (hQ'_nn y) (opt.optQ_pos hlam hA y)
          _ ≤ ∑' y : ℕ, relativeTerm (Q' y) (Q_A y) :=
              hkl.1.sum_le_tsum (Finset.range N) fun y _ => relativeTerm_nonneg (hQ'_nn y) (opt.optQ_pos hlam hA y)
          _ ≤ ε := hkl.2.trans hgap
      have h2 : ∑ y ∈ Finset.range N, (Real.sqrt (Q' y) + Real.sqrt (Q_A y)) ^ 2 ≤ 4 := by
        calc ∑ y ∈ Finset.range N, (Real.sqrt (Q' y) + Real.sqrt (Q_A y)) ^ 2
            ≤ ∑ y ∈ Finset.range N, 2 * (Q' y + Q_A y) := by
              refine Finset.sum_le_sum fun y _ => ?_
              nlinarith [sq_nonneg (Real.sqrt (Q' y) - Real.sqrt (Q_A y)),
                Real.sq_sqrt (hQ'_nn y), Real.sq_sqrt (opt.optQ_pos hlam hA y).le]
          _ = 2 * ((∑ y ∈ Finset.range N, Q' y) + (∑ y ∈ Finset.range N, Q_A y)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ 2 * (1 + 1) := by
              have ha := hQ'_sum.summable.sum_le_tsum (Finset.range N) fun y _ => hQ'_nn y
              have hb := hQA_sum.summable.sum_le_tsum (Finset.range N) fun y _ => (opt.optQ_pos hlam hA y).le
              rw [hQ'_sum.tsum_eq] at ha; rw [hQA_sum.tsum_eq] at hb; linarith
          _ = 4 := by norm_num
      have hprod := mul_le_mul h1 h2 (Finset.sum_nonneg fun y _ => sq_nonneg _) hε
      linarith
    have hrhs_sq : (2 * Real.sqrt ε) ^ 2 = 4 * ε := by rw [mul_pow, Real.sq_sqrt hε]; ring
    nlinarith [Finset.sum_nonneg (s := Finset.range N) (f := fun y => |Q' y - Q_A y|) (fun y _ => abs_nonneg _),
      Real.sqrt_nonneg ε]
  have hsum : Summable (fun y : ℕ => |Q' y - Q_A y|) :=
    summable_of_sum_range_le (fun y => abs_nonneg _) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-! ## 3. `L²` and Tail Bounds for the Deconvolution Kernel `K_{τ,σ}` -/

/-- `L²` norm bound on `deconvKernel τ σ`:
    `∫ x : ℝ, (deconvKernel τ σ x)^2 ≤ (σ^2 / √(σ^2 - 1)) * √π * exp(4 κ τ^2)`. -/
theorem l2_deconvKernel_le {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    let κ := σ ^ 2 / (σ ^ 2 - 1)
    Integrable (fun x : ℝ => (deconvKernel τ σ x) ^ 2) volume ∧
    (∫ x : ℝ, (deconvKernel τ σ x) ^ 2) ≤
      (σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi * Real.exp (4 * κ * τ ^ 2) := by
  intro κ
  have hσ2 : 0 < σ ^ 2 - 1 := by nlinarith
  have hdom : Integrable (fun x : ℝ =>
      (σ ^ 2 / (σ ^ 2 - 1)) * Real.exp (4 * κ * τ ^ 2) * Real.exp (-(1 / (σ ^ 2 - 1)) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (show 0 < 1 / (σ ^ 2 - 1) by positivity)).const_mul _
  have hpt : ∀ x : ℝ, (deconvKernel τ σ x) ^ 2 ≤
      (σ ^ 2 / (σ ^ 2 - 1)) * Real.exp (4 * κ * τ ^ 2) * Real.exp (-(1 / (σ ^ 2 - 1)) * x ^ 2) := by
    intro x
    have h1 := abs_deconvKernel_le hτ hσ x
    have h2 : (deconvKernel τ σ x) ^ 2 ≤
        ((σ / Real.sqrt (σ ^ 2 - 1)) * Real.exp (2 * κ * τ ^ 2 - x ^ 2 / (2 * (σ ^ 2 - 1)))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine h2.trans_eq ?_
    rw [mul_pow, div_pow, Real.sq_sqrt hσ2.le, ← Real.exp_nat_mul]
    rw [mul_assoc (σ ^ 2 / (σ ^ 2 - 1)), ← Real.exp_add]
    congr 2; push_cast; field_simp; ring
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (deconvKernel τ σ x) ^ 2) volume := by
    -- `deconvKernel τ σ` is continuous!
    have hcont : Continuous (deconvKernel τ σ) := by
      unfold deconvKernel
      refine ((continuous_const.mul (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1)))))).mul ?_)
      have hcont2 : Continuous (fun x : ℝ => ∫ η in Ioc (-2 * τ) (2 * τ),
          fejerHat τ η * Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) * Real.cos (σ ^ 2 / (σ ^ 2 - 1) * η * x)) := by
        refine continuous_of_dominated
          (bound := fun η => fejerHat τ η * Real.exp (2 * κ * τ ^ 2)) ?_ ?_ ?_ ?_
        · intro x
          exact (((continuous_fejerHat τ).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
        · intro x
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (fejerHat_nonneg hτ η),
            abs_of_nonneg (Real.exp_pos _).le]
          have hη2 : η ^ 2 ≤ (2 * τ) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg η) (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩) 2
          have hexp : Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) ≤ Real.exp (2 * κ * τ ^ 2) :=
            Real.exp_le_exp.mpr (by dsimp [κ]; nlinarith [show 0 < σ ^ 2 / (σ ^ 2 - 1) by positivity])
          calc fejerHat τ η * Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) * |Real.cos (σ ^ 2 / (σ ^ 2 - 1) * η * x)|
              ≤ fejerHat τ η * Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                  (mul_nonneg (fejerHat_nonneg hτ η) (Real.exp_pos _).le)
            _ ≤ fejerHat τ η * Real.exp (2 * κ * τ ^ 2) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp (fejerHat_nonneg hτ η)
        · exact ((continuous_fejerHat τ).mul continuous_const).integrableOn_Ioc
        · filter_upwards with η; fun_prop
      exact hcont2.congr fun x => (intervalIntegral.integral_of_le (by linarith)).symm
    exact (hcont.pow 2).aestronglyMeasurable
  have hint : Integrable (fun x : ℝ => (deconvKernel τ σ x) ^ 2) volume :=
    hdom.mono' hmeas (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
  refine ⟨hint, ?_⟩
  calc ∫ x : ℝ, (deconvKernel τ σ x) ^ 2
      ≤ ∫ x : ℝ, (σ ^ 2 / (σ ^ 2 - 1)) * Real.exp (4 * κ * τ ^ 2) * Real.exp (-(1 / (σ ^ 2 - 1)) * x ^ 2) :=
        integral_mono hint hdom hpt
    _ = (σ ^ 2 / (σ ^ 2 - 1)) * Real.exp (4 * κ * τ ^ 2) * Real.sqrt (Real.pi / (1 / (σ ^ 2 - 1))) := by
        rw [integral_const_mul, integral_gaussian]
    _ = (σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi * Real.exp (4 * κ * τ ^ 2) := by
        rw [one_div, div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le]
        have hsq : Real.sqrt (σ ^ 2 - 1) ^ 2 = σ ^ 2 - 1 := Real.sq_sqrt hσ2.le
        have hne : Real.sqrt (σ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hσ2).ne'
        field_simp; rw [hsq]

/-- Tail `L¹` bound on `deconvKernel τ σ`: for `W ≥ 0`,
    `∫_{|x| ≥ W} |deconvKernel τ σ x| ≤ σ * √(2π) * exp(2 κ τ^2 - W^2 / (4 (σ^2 - 1)))`. -/
theorem tail_l1_deconvKernel_le {τ σ W : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) (hW : 0 ≤ W) :
    let κ := σ ^ 2 / (σ ^ 2 - 1)
    ∫ x in {x : ℝ | W ≤ |x|}, |deconvKernel τ σ x| ≤
      2 * σ * Real.sqrt Real.pi * Real.exp (2 * κ * τ ^ 2 - W ^ 2 / (4 * (σ ^ 2 - 1))) := by
  intro κ
  have hσ2 : 0 < σ ^ 2 - 1 := by nlinarith
  -- On `|x| ≥ W`, `exp(-x^2 / (2 (σ^2 - 1))) ≤ exp(-W^2 / (4 (σ^2 - 1))) * exp(-x^2 / (4 (σ^2 - 1)))`!
  have hdom : IntegrableOn (fun x : ℝ =>
      (σ / Real.sqrt (σ ^ 2 - 1)) * Real.exp (2 * κ * τ ^ 2 - W ^ 2 / (4 * (σ ^ 2 - 1))) *
        Real.exp (-(1 / (4 * (σ ^ 2 - 1))) * x ^ 2)) {x : ℝ | W ≤ |x|} volume :=
    ((integrable_exp_neg_mul_sq (show 0 < 1 / (4 * (σ ^ 2 - 1)) by positivity)).const_mul _).integrableOn
  have hpt : ∀ x ∈ {x : ℝ | W ≤ |x|}, |deconvKernel τ σ x| ≤
      (σ / Real.sqrt (σ ^ 2 - 1)) * Real.exp (2 * κ * τ ^ 2 - W ^ 2 / (4 * (σ ^ 2 - 1))) *
        Real.exp (-(1 / (4 * (σ ^ 2 - 1))) * x ^ 2) := by
    intro x hx
    have h1 := abs_deconvKernel_le hτ hσ x
    refine h1.trans ?_
    rw [mul_assoc (σ / Real.sqrt (σ ^ 2 - 1)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hWsq : W ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hW hx 2
    have hdiv : W ^ 2 / (4 * (σ ^ 2 - 1)) ≤ x ^ 2 / (4 * (σ ^ 2 - 1)) :=
      div_le_div_of_nonneg_right hWsq (by positivity)
    have hsplit : x ^ 2 / (2 * (σ ^ 2 - 1)) = x ^ 2 / (4 * (σ ^ 2 - 1)) + (1 / (4 * (σ ^ 2 - 1))) * x ^ 2 := by
      field_simp; ring
    linarith
  have hint_abs : IntegrableOn (fun x : ℝ => |deconvKernel τ σ x|) {x : ℝ | W ≤ |x|} volume := by
    have h2 := (l2_deconvKernel_le hτ hσ).1
    have hmeas : AEStronglyMeasurable (fun x : ℝ => |deconvKernel τ σ x|) (volume.restrict {x : ℝ | W ≤ |x|}) := by
      have hcont_abs : Continuous (fun x : ℝ => |deconvKernel τ σ x|) := by
        -- Reuse the continuity from `h2`? Actually `deconvKernel` is continuous!
        have hcont : Continuous (deconvKernel τ σ) := by
          unfold deconvKernel
          refine ((continuous_const.mul (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1)))))).mul ?_)
          have hcont2 : Continuous (fun x : ℝ => ∫ η in Ioc (-2 * τ) (2 * τ),
              fejerHat τ η * Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) * Real.cos (σ ^ 2 / (σ ^ 2 - 1) * η * x)) := by
            refine continuous_of_dominated (bound := fun η => fejerHat τ η * Real.exp (2 * κ * τ ^ 2)) ?_ ?_ ?_ ?_
            · intro x; exact (((continuous_fejerHat τ).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
            · intro x; filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (fejerHat_nonneg hτ η),
                abs_of_nonneg (Real.exp_pos _).le]
              have hη2 : η ^ 2 ≤ (2 * τ) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg η) (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩) 2
              have hexp : Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) ≤ Real.exp (2 * κ * τ ^ 2) :=
                Real.exp_le_exp.mpr (by dsimp [κ]; nlinarith [show 0 < σ ^ 2 / (σ ^ 2 - 1) by positivity])
              calc fejerHat τ η * Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) * |Real.cos (σ ^ 2 / (σ ^ 2 - 1) * η * x)|
                  ≤ fejerHat τ η * Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) * 1 :=
                    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                      (mul_nonneg (fejerHat_nonneg hτ η) (Real.exp_pos _).le)
                _ ≤ fejerHat τ η * Real.exp (2 * κ * τ ^ 2) := by
                    rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp (fejerHat_nonneg hτ η)
            · exact ((continuous_fejerHat τ).mul continuous_const).integrableOn_Ioc
            · filter_upwards with η; fun_prop
          exact hcont2.congr fun x => (intervalIntegral.integral_of_le (by linarith)).symm
        exact hcont.abs
      exact hcont_abs.aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const continuous_abs.measurable)] with x hx
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hpt x hx
  have hmono := setIntegral_mono_on hint_abs hdom
    (measurableSet_le measurable_const continuous_abs.measurable) hpt
  have hfull : ∫ x in {x : ℝ | W ≤ |x|},
      (σ / Real.sqrt (σ ^ 2 - 1)) * Real.exp (2 * κ * τ ^ 2 - W ^ 2 / (4 * (σ ^ 2 - 1))) *
        Real.exp (-(1 / (4 * (σ ^ 2 - 1))) * x ^ 2) ≤
      ∫ x : ℝ, (σ / Real.sqrt (σ ^ 2 - 1)) * Real.exp (2 * κ * τ ^ 2 - W ^ 2 / (4 * (σ ^ 2 - 1))) *
        Real.exp (-(1 / (4 * (σ ^ 2 - 1))) * x ^ 2) :=
    setIntegral_le_integral ((integrable_exp_neg_mul_sq (show 0 < 1 / (4 * (σ ^ 2 - 1)) by positivity)).const_mul _)
      (Eventually.of_forall fun x => by positivity)
  refine (hmono.trans hfull).trans_eq ?_
  rw [integral_const_mul, integral_gaussian, one_div, div_inv_eq_mul,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hne : Real.sqrt (σ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hσ2).ne'
  field_simp

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
