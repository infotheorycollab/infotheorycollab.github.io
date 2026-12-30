/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CellAndLikelihood
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaExpectation
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkFlatness
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaMeasure
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GramUnitaryMeasure

/-!
# Lemma 2 (Part 3, Step 1): Global Domination, KKT in `g_A`, Quadratic Bound, and Discrete Lipschitz

Establishes the analytic inputs to the commutator identity and discrete Lipschitz upgrade
for Lemma 2(3) (`lem:digamma-mix`, Appendix A of `paper/poisson-channel-support-bounds/main.tex`):
1. Global domination `q_A(y) ≤ M * q(y)` for an absolute constant `M > 1`.
2. KKT equivalence in `g_A(y) = log(q_A(y) / q(y))`: `E_{p_u}[g_A(Y)] ≥ d(u)` on `[λ₀, A + λ₀]`,
   with equality on `supp(P_A)`.
3. Uniform quadratic growth `|g_A(y)| ≤ K_{λ₀} (1 + y)^2`.
4. Unit-cell bound `∑_{y ∈ J_j} q(y) |g_A(y)| ≤ 2 e^4 log M` for interior cells.
5. Discrete Lipschitz bound `|q_A(y+1)/q(y+1) - q_A(y)/q(y)| ≤ C_4 / √B` on `[0.005 B, 0.97 B]`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Log-likelihood ratio `g_A(y) = log(q_A(y) / q(y))` of a `ShamaiOptimizer`. -/
noncomputable def ShamaiOptimizer.logRatio {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) (y : ℕ) : ℝ :=
  Real.log (opt.rescaledQ y / digammaWeight y)

/-- Helper: `opt.optQ` has a positive Poisson lower bound `w_{iA} p_{A+λ₀}(y) ≤ optQ y ≤ 1`,
    so `p_u(y) * log(optQ y)` is summable for every `u ≥ 0`. -/
lemma ShamaiOptimizer.summable_poissonPmf_mul_log_optQ {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun y : ℕ => poissonPmf u y * Real.log (opt.optQ y)) := by
  obtain ⟨iA, hiA⟩ := opt.endpoints.2
  have hwA : 0 < opt.w.pmf iA := opt.w_pos iA
  have hB : 0 < A + lam₀ := add_pos_of_pos_of_nonneg hA hlam
  have hle1 : ∀ y : ℕ, opt.optQ y ≤ 1 := fun y => by
    unfold ShamaiOptimizer.optQ outputPmf
    calc ∑ i : Fin opt.k, opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y
        ≤ ∑ i : Fin opt.k, opt.w.pmf i * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (poissonPmf_le_one (add_nonneg (opt.pts_mem i).1 hlam) y) (opt.w.nonneg i)
      _ = 1 := by simp [opt.w.sum_one]
  have hge : ∀ y : ℕ, opt.w.pmf iA * poissonPmf (A + lam₀) y ≤ opt.optQ y := fun y => by
    unfold ShamaiOptimizer.optQ outputPmf
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y := fun i _ =>
      mul_nonneg (opt.w.nonneg i) (poissonPmf_nonneg (add_nonneg (opt.pts_mem i).1 hlam) y)
    have h1 := Finset.single_le_sum hnn (Finset.mem_univ iA)
    rwa [hiA] at h1
  -- `|log(optQ y)| = -log(optQ y) ≤ -log(w_{iA}) + (A + lam₀) + y |log(A + lam₀)| + log(y!)`
  -- Since `log(y!) ≤ y * log(y + 1) ≤ y^2 + y`, we get a quadratic bound `C * (1 + y + y^2)`.
  set C : ℝ := max 1 (|Real.log (opt.w.pmf iA)| + (A + lam₀) + |Real.log (A + lam₀)| + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound : ∀ y : ℕ, |Real.log (opt.optQ y)| ≤ C * (1 + (y : ℝ) + (y : ℝ) ^ 2) := by
    intro y
    have hpos_y := opt.optQ_pos hlam hA y
    rw [abs_of_nonpos (Real.log_nonpos hpos_y.le (hle1 y))]
    have hlog_ge : Real.log (opt.w.pmf iA * poissonPmf (A + lam₀) y) ≤ Real.log (opt.optQ y) :=
      Real.log_le_log (mul_pos hwA (poissonPmf_pos hB y)) (hge y)
    have hfac_le : Real.log (y.factorial : ℝ) ≤ (y : ℝ) ^ 2 := by
      have h1 : (y.factorial : ℝ) ≤ (max 1 (y : ℝ)) ^ y := by
        have hnat : y.factorial ≤ (max 1 y) ^ y := by
          have : y.factorial ≤ y ^ y := Nat.factorial_le_pow y
          exact this.trans (Nat.pow_le_pow_left (le_max_right 1 y) y)
        exact_mod_cast hnat
      have hmax_pos : (0 : ℝ) < max 1 (y : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h2 : Real.log (y.factorial : ℝ) ≤ (y : ℝ) * Real.log (max 1 (y : ℝ)) := by
        calc Real.log (y.factorial : ℝ)
            ≤ Real.log ((max 1 (y : ℝ)) ^ y) := Real.log_le_log (by positivity) h1
          _ = (y : ℝ) * Real.log (max 1 (y : ℝ)) := Real.log_pow _ _
      have h3 : Real.log (max 1 (y : ℝ)) ≤ (y : ℝ) := by
        rcases eq_or_ne y 0 with rfl | hy
        · simp
        · have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hy
          rw [max_eq_right hy1]
          linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hy1)]
      nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have hlog_p : Real.log (opt.w.pmf iA * poissonPmf (A + lam₀) y) =
        Real.log (opt.w.pmf iA) - (A + lam₀) + (y : ℝ) * Real.log (A + lam₀) - Real.log (y.factorial : ℝ) := by
      unfold poissonPmf
      rw [Real.log_mul hwA.ne' (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos _).ne' (pow_pos hB y).ne',
        Real.log_exp, Real.log_pow]
      ring
    have hneg_le : -Real.log (opt.optQ y) ≤
        |Real.log (opt.w.pmf iA)| + (A + lam₀) + (y : ℝ) * |Real.log (A + lam₀)| + (y : ℝ) ^ 2 := by
      have h1 : -Real.log (opt.w.pmf iA) ≤ |Real.log (opt.w.pmf iA)| := neg_le_abs _
      have h2 : -(y : ℝ) * Real.log (A + lam₀) ≤ (y : ℝ) * |Real.log (A + lam₀)| := by
        have := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (A + lam₀))) (Nat.cast_nonneg (α := ℝ) y)
        linarith
      linarith
    have hC1 : |Real.log (opt.w.pmf iA)| + (A + lam₀) ≤ C := by
      have : |Real.log (opt.w.pmf iA)| + (A + lam₀) + |Real.log (A + lam₀)| + 1 ≤ C := le_max_right _ _
      linarith [abs_nonneg (Real.log (A + lam₀))]
    have hC2 : |Real.log (A + lam₀)| ≤ C := by
      have : |Real.log (opt.w.pmf iA)| + (A + lam₀) + |Real.log (A + lam₀)| + 1 ≤ C := le_max_right _ _
      linarith [abs_nonneg (Real.log (opt.w.pmf iA)), hB]
    have hC3 : 1 ≤ C := le_max_left _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) y, sq_nonneg (y : ℝ)]
  have h1 : Summable (fun y : ℕ => poissonPmf u y * (C * (1 + (y : ℝ) + (y : ℝ) ^ 2))) := by
    have hs0 := (poissonPmf_hasSum_one hu).summable
    have hs1 := (poissonPmf_hasSum_mean hu).summable
    have hs2 : Summable (fun y : ℕ => poissonPmf u y * (y : ℝ) ^ 2) := by
      have hshift : Summable (fun y : ℕ => poissonPmf u y * ((y : ℝ) * ((y : ℝ) - 1))) := by
        rw [← summable_nat_add_iff 2]
        have h := (poissonPmf_hasSum_one hu).summable.mul_left (u ^ 2)
        refine h.congr fun k => ?_
        unfold poissonPmf
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
        have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      exact (hshift.add hs1).congr fun y => by ring
    have htot := ((hs0.add hs1).add hs2).mul_left C
    refine htot.congr fun y => by ring
  refine Summable.of_norm_bounded h1 fun y => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu y)]
  exact mul_le_mul_of_nonneg_left (hbound y) (poissonPmf_nonneg hu y)

/-! ## 1. Global Domination `q_A(y) ≤ M * q(y)` -/

/-- Absolute global domination constant `M > 1` such that `q_A(y) ≤ M * q(y)` for every
    `ShamaiOptimizer` and every `y : ℕ`. -/
theorem exists_global_dom_const :
    ∃ M : ℝ, 1 < M ∧
      ∀ {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (opt : ShamaiOptimizer lam₀ A) (y : ℕ),
        opt.rescaledQ y ≤ M * digammaWeight y := by
  obtain ⟨M₀, hM₀, hM₀_bound⟩ := rescaledOutput_le_envelope
  obtain ⟨c_q, hcq, hcq_bound⟩ := digammaWeight_ge_inv_one_add_sqrt
  refine ⟨max 2 (M₀ / c_q), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro lam₀ A hlam hA opt y
  have h1 := hM₀_bound hlam opt.pts (fun i => (opt.pts_mem i).1) opt.w
    (opt.optQ_pos hlam hA)
    (fun i => opt.summable_poissonPmf_mul_log_optQ hlam hA (add_nonneg (opt.pts_mem i).1 hlam))
    (fun i => by rw [opt.achieves]; exact (opt.kkt_eq i).le)
    y
  rw [opt.achieves] at h1
  have h2 := hcq_bound y
  have hinv_le : (1 + Real.sqrt (y : ℝ))⁻¹ ≤ digammaWeight y / c_q := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < 1 + Real.sqrt (y : ℝ)) hcq]
    have h2' := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + Real.sqrt (y : ℝ))).mp h2
    linarith
  calc opt.rescaledQ y
      ≤ M₀ * (1 + Real.sqrt (y : ℝ))⁻¹ := h1
    _ ≤ M₀ * (digammaWeight y / c_q) := mul_le_mul_of_nonneg_left hinv_le (by linarith)
    _ = (M₀ / c_q) * digammaWeight y := by ring
    _ ≤ max 2 (M₀ / c_q) * digammaWeight y :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (digammaWeight_pos y).le

/-- Unit-cell rescaled mass bound directly on `ShamaiOptimizer`. -/
lemma ShamaiOptimizer.rootCellMass_le {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) (j : ℕ) :
    Real.exp (dtpcCapNats lam₀ A A) *
      (∑ i ∈ Finset.univ.filter (fun i => opt.pts i + lam₀ ∈ unitCell j), opt.w.pmf i) ≤ Real.exp 1 := by
  have h := rootCellMass_rescaled_le_exp_one hlam opt.pts (fun i => (opt.pts_mem i).1) opt.w
    (opt.optQ_pos hlam hA)
    (fun i => opt.summable_poissonPmf_mul_log_optQ hlam hA (add_nonneg (opt.pts_mem i).1 hlam))
    (fun i => by rw [opt.achieves]; exact (opt.kkt_eq i).le)
    j
  rwa [opt.achieves] at h

/-! ## 2. KKT Equivalence in `g_A(y) = log(q_A(y) / q(y))` (eq. (9)) -/

/-- Exact identity relating `poissonKL u opt.optQ` to `digammaDualGap u` and `opt.logRatio`:
    `poissonKL u opt.optQ = digammaDualGap u + C_A - ∑' y, p_u(y) * g_A(y)`. -/
theorem ShamaiOptimizer.poissonKL_eq_digamma_sub_logRatio {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun y : ℕ => poissonPmf u y * opt.logRatio y) ∧
    poissonKL u opt.optQ =
      digammaDualGap u + dtpcCapNats lam₀ A A - ∑' y : ℕ, poissonPmf u y * opt.logRatio y := by
  have hdig : HasSum (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf u y / digammaWeight y))
      (digammaDualGap u) := by
    rcases hu.eq_or_lt with rfl | hu_pos
    · exact lemma2_part2_digamma_KL_zero
    · exact lemma2_part2_digamma_KL hu_pos
  -- Note `optQ` sums to 1!
  have hoptQ_sum : HasSum opt.optQ 1 := by
    unfold ShamaiOptimizer.optQ outputPmf
    have hfin : HasSum (fun y : ℕ => ∑ i : Fin opt.k, opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y)
        (∑ i : Fin opt.k, opt.w.pmf i * 1) :=
      hasSum_sum fun i _ => (poissonPmf_hasSum_one (add_nonneg (opt.pts_mem i).1 hlam)).mul_left (opt.w.pmf i)
    simpa [opt.w.sum_one] using hfin
  -- `p_u(y) * log(p_u(y) / Q_A(y))` is summable:
  have hkl_sum : HasSum (fun y : ℕ => relativeTerm (poissonPmf u y) (opt.optQ y))
      (poissonKL u opt.optQ) := by
    -- Show `Summable (fun y => relativeTerm (p_u y) (optQ y))`:
    have hs_ent : Summable (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf u y)) := by
      have h := (poissonLaw u hu).entropySummable
      refine h.neg.congr fun y => ?_
      simp [entropyTerm, poissonLaw, poissonPmf_eq_poissonTrans_zero]
    have hs_cross := opt.summable_poissonPmf_mul_log_optQ hlam hA hu
    have hs_p := (poissonPmf_hasSum_one hu).summable
    have hs_q := hoptQ_sum.summable
    have hs_rel : Summable (fun y : ℕ => relativeTerm (poissonPmf u y) (opt.optQ y)) := by
      refine (((hs_ent.sub hs_cross).sub hs_p).add hs_q).congr fun y => ?_
      unfold relativeTerm; ring
    exact hs_rel.hasSum
  have hpq_diff : HasSum (fun y : ℕ => opt.optQ y - poissonPmf u y) 0 := by
    have := hoptQ_sum.sub (poissonPmf_hasSum_one hu)
    simpa using this
  have hkl_log : HasSum (fun y : ℕ => poissonPmf u y * (Real.log (poissonPmf u y) - Real.log (opt.optQ y)))
      (poissonKL u opt.optQ) := by
    have := hkl_sum.sub hpq_diff
    rw [sub_zero] at this
    refine this.congr_fun fun y => ?_
    unfold relativeTerm; ring
  have hC_sum : HasSum (fun y : ℕ => poissonPmf u y * dtpcCapNats lam₀ A A) (dtpcCapNats lam₀ A A) := by
    simpa using (poissonPmf_hasSum_one hu).mul_right (dtpcCapNats lam₀ A A)
  have hg_sum : HasSum (fun y : ℕ => poissonPmf u y * opt.logRatio y)
      (digammaDualGap u + dtpcCapNats lam₀ A A - poissonKL u opt.optQ) := by
    have hcomb := (hdig.add hC_sum).sub hkl_log
    refine hcomb.congr_fun fun y => ?_
    rcases eq_or_lt_of_le (poissonPmf_nonneg hu y) with hp0 | hp_pos
    · rw [← hp0]; simp
    · unfold ShamaiOptimizer.logRatio ShamaiOptimizer.rescaledQ
      have hq_pos := digammaWeight_pos y
      have hQ_pos := opt.optQ_pos hlam hA y
      rw [Real.log_div hp_pos.ne' hq_pos.ne',
        Real.log_div (mul_pos (Real.exp_pos _) hQ_pos).ne' hq_pos.ne',
        Real.log_mul (Real.exp_pos _).ne' hQ_pos.ne', Real.log_exp]
      ring
  exact ⟨hg_sum.summable, by linarith [hg_sum.tsum_eq]⟩

/-- KKT inequality in `g_A` form (eq. (9)): `E_{p_u}[g_A(Y)] ≥ d(u)` for all `u ∈ [λ₀, A + λ₀]`,
    with equality at every support point `u = pts i + λ₀`. -/
theorem ShamaiOptimizer.kkt_logRatio {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) :
    (∀ u : ℝ, lam₀ ≤ u → u ≤ A + lam₀ →
      digammaDualGap u ≤ ∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∧
    (∀ i : Fin opt.k,
      ∑' y : ℕ, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y =
        digammaDualGap (opt.pts i + lam₀)) := by
  constructor
  · intro u hu1 hu2
    have h1 := (opt.poissonKL_eq_digamma_sub_logRatio hlam hA (by linarith)).2
    dsimp [ShamaiOptimizer.optQ] at h1
    have h2 := opt.kkt_le (u - lam₀) (by linarith) (by linarith)
    rw [sub_add_cancel] at h2
    linarith
  · intro i
    have h1 := (opt.poissonKL_eq_digamma_sub_logRatio hlam hA (add_nonneg (opt.pts_mem i).1 hlam)).2
    dsimp [ShamaiOptimizer.optQ] at h1
    have h2 := opt.kkt_eq i
    linarith

/-! ## 3. Uniform Quadratic Bound `|g_A(y)| ≤ K_{λ₀} (1 + y)^2` -/

/-- Auxiliary: `∑_{j ≥ j0} j^2 exp(-j^2 / 4)` tail is small for large `j0` (in fact `u e^{-u} ≤ 2 e^{-u/2}`). -/
lemma mul_exp_neg_le_two_exp_neg_half {u : ℝ} (hu : 0 ≤ u) :
    u * Real.exp (-u) ≤ 2 * Real.exp (-(u / 2)) := by
  have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have h2 : u * Real.exp (-(u / 2)) ≤ 2 := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (u / 2) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  calc u * Real.exp (-u) = (u * Real.exp (-(u / 2))) * Real.exp (-(u / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * Real.exp (-(u / 2)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- Uniform quadratic bound on `|g_A(y)|`: for every `λ₀ ≥ 0`, there exists `K_{λ₀} > 0`
    such that for every `A ≥ 1`, every `ShamaiOptimizer lam₀ A`, and every `y : ℕ`,
    `|g_A(y)| ≤ K_{λ₀} * (1 + y)^2`. -/
theorem rescaledLogRatio_quad_bound {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {A : ℝ} (hA : 1 ≤ A) (opt : ShamaiOptimizer lam₀ A) (y : ℕ),
        |opt.logRatio y| ≤ K * (1 + (y : ℝ)) ^ 2 := by
  obtain ⟨M, hM, hM_dom⟩ := exists_global_dom_const
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM
  -- Step 1: At `u₀ = lam₀ + 1`, `g_A(1) ≥ log M - log M / p_{u₀}(1)`, so `q_A(1) ≥ c_1 > 0`.
  set u₀ : ℝ := lam₀ + 1
  have hu₀ : 0 < u₀ := by dsimp [u₀]; linarith
  set p1 : ℝ := poissonPmf u₀ 1
  have hp1 : 0 < p1 := poissonPmf_pos hu₀ 1
  set c₁ : ℝ := digammaWeight 1 * Real.exp (Real.log M - Real.log M / p1)
  have hc₁ : 0 < c₁ := mul_pos (digammaWeight_pos 1) (Real.exp_pos _)
  -- Step 2: Choose `d ∈ (0, 1)` small and `D ≥ 4` large depending only on `c₁`!
  set d : ℝ := min (1 / 2) (c₁ / (16 * Real.exp 1))
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  have hd_le1 : d ≤ 1 / 2 := min_le_left _ _
  -- For `D ≥ 4`, if `u ≥ D` and `u ∈ J_j`, then `j + 1 > 2 √D ≥ 4`, so `j ≥ 3` and `u ≥ j^2/4 ≥ j`,
  -- so `u e^{-u} ≤ 2 e^{-u/2} ≤ 2 e^{-j/2}`.
  -- Summing `2 e * e^{-j/2}` over `j ≥ J_D` gives `≤ 2 e * e^{-J_D/2} / (1 - e^{-1/2}) ≤ 8 e * e^{-J_D/2}`.
  set J_D : ℕ := max 4 (Nat.ceil (2 * Real.log (32 * Real.exp 1 / c₁)) + 2)
  set D : ℝ := ((J_D + 1 : ℕ) : ℝ) ^ 2 / 4
  have hJD_ge : 4 ≤ J_D := le_max_left _ _
  have hD_pos : 0 < D := by dsimp [D]; positivity
  -- Constant `K` depending only on `lam₀`:
  set K : ℝ := max (Real.log M) (|Real.log (c₁ / 2)| + D + |Real.log d| + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le hlogM_pos (le_max_left _ _)
  refine ⟨K, hK_pos, ?_⟩
  intro A hA opt y
  have hA_pos : 0 < A := by linarith
  have hg_le : ∀ z : ℕ, opt.logRatio z ≤ Real.log M := fun z => by
    unfold ShamaiOptimizer.logRatio
    have h1 := hM_dom hlam hA_pos opt z
    have h2 : opt.rescaledQ z / digammaWeight z ≤ M := (div_le_iff₀ (digammaWeight_pos z)).mpr h1
    exact Real.log_le_log (div_pos (opt.rescaledQ_pos hlam hA_pos z) (digammaWeight_pos z)) h2
  -- Prove `c₁ ≤ opt.rescaledQ 1`
  have hqA1_ge : c₁ ≤ opt.rescaledQ 1 := by
    have hkkt := (opt.kkt_logRatio hlam hA_pos).1 u₀ (by dsimp [u₀]; linarith) (by dsimp [u₀]; linarith)
    have hsum_g := (opt.poissonKL_eq_digamma_sub_logRatio hlam hA_pos hu₀.le).1
    have hsum_diff : Summable (fun z : ℕ => poissonPmf u₀ z * (Real.log M - opt.logRatio z)) := by
      have h1 := (poissonPmf_hasSum_one hu₀.le).summable.mul_right (Real.log M)
      exact (h1.sub hsum_g).congr fun z => by ring
    have hnn : ∀ z : ℕ, 0 ≤ poissonPmf u₀ z * (Real.log M - opt.logRatio z) := fun z =>
      mul_nonneg (poissonPmf_nonneg hu₀.le z) (by linarith [hg_le z])
    have hsingle : p1 * (Real.log M - opt.logRatio 1) ≤
        ∑' z : ℕ, poissonPmf u₀ z * (Real.log M - opt.logRatio z) :=
      hsum_diff.le_tsum 1 (fun z _ => hnn z)
    have htsum_eq : ∑' z : ℕ, poissonPmf u₀ z * (Real.log M - opt.logRatio z) =
        Real.log M - ∑' z : ℕ, poissonPmf u₀ z * opt.logRatio z := by
      have h1 : (fun z : ℕ => poissonPmf u₀ z * (Real.log M - opt.logRatio z)) =
          (fun z : ℕ => poissonPmf u₀ z * Real.log M - poissonPmf u₀ z * opt.logRatio z) :=
        funext fun z => by ring
      rw [h1, Summable.tsum_sub ((poissonPmf_hasSum_one hu₀.le).summable.mul_right _) hsum_g,
        tsum_mul_right, (poissonPmf_hasSum_one hu₀.le).tsum_eq, one_mul]
    have hd_nn : 0 ≤ digammaDualGap u₀ := digammaDualGap_nonneg hu₀.le
    have hg1_ge : Real.log M - Real.log M / p1 ≤ opt.logRatio 1 := by
      have hle : p1 * (Real.log M - opt.logRatio 1) ≤ Real.log M := by linarith
      have hdiv : Real.log M - opt.logRatio 1 ≤ Real.log M / p1 := (le_div_iff₀' hp1).mpr hle
      linarith
    have hexp := Real.exp_le_exp.mpr hg1_ge
    unfold ShamaiOptimizer.logRatio at hexp
    rw [Real.exp_log (div_pos (opt.rescaledQ_pos hlam hA_pos 1) (digammaWeight_pos 1)),
      le_div_iff₀ (digammaWeight_pos 1)] at hexp
    dsimp [c₁]; linarith
  -- Bound low tail (`u < d`) and high tail (`u > D`) of `q_A(1) = ∑_i v_i u_i e^{-u_i}`
  let u : Fin opt.k → ℝ := fun i => opt.pts i + lam₀
  let v : Fin opt.k → ℝ := fun i => Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i
  have hv_nn : ∀ i, 0 ≤ v i := fun i => mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i)
  have hu_nn : ∀ i, 0 ≤ u i := fun i => add_nonneg (opt.pts_mem i).1 hlam
  have hqA1_eq : opt.rescaledQ 1 = ∑ i : Fin opt.k, v i * (u i * Real.exp (-(u i))) := by
    unfold ShamaiOptimizer.rescaledQ ShamaiOptimizer.optQ outputPmf poissonPmf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [v, u]; ring
  -- Low tail: `u_i < d ≤ 1/2` implies `2 √u_i < 2`, so `u_i ∈ J_0 ∪ J_1`!
  have hlow : ∑ i ∈ Finset.univ.filter (fun i => u i < d), v i * (u i * Real.exp (-(u i))) ≤ c₁ / 4 := by
    have hle1 : ∑ i ∈ Finset.univ.filter (fun i => u i < d), v i * (u i * Real.exp (-(u i))) ≤
        d * ∑ i ∈ Finset.univ.filter (fun i => u i < d), v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hui : u i < d := (Finset.mem_filter.mp hi).2
      have hexp1 : Real.exp (-(u i)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu_nn i])
      have hprod : u i * Real.exp (-(u i)) ≤ d := by nlinarith [hu_nn i]
      nlinarith [hv_nn i]
    have hsub : Finset.univ.filter (fun i => u i < d) ⊆
        Finset.univ.filter (fun i => u i ∈ unitCell 0) ∪
        Finset.univ.filter (fun i => u i ∈ unitCell 1) := by
      intro i hi
      have hui : u i < d := (Finset.mem_filter.mp hi).2
      have hrt : rootCoord (u i) < 2 := by
        unfold rootCoord
        have : Real.sqrt (u i) < 1 := by
          rw [Real.sqrt_lt' zero_lt_one]; linarith
        linarith
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, unitCell, Set.mem_setOf_eq]
      rcases lt_or_ge (rootCoord (u i)) 1 with h0 | h1
      · left; exact ⟨hu_nn i, by unfold rootCoord; positivity, by simpa using h0⟩
      · right; exact ⟨hu_nn i, by simpa using h1, by norm_num; linarith⟩
    have hsum_cells : ∑ i ∈ Finset.univ.filter (fun i => u i < d), v i ≤ 2 * Real.exp 1 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hv_nn i)
      have h2 : ∑ i ∈ Finset.univ.filter (fun i => u i ∈ unitCell 0) ∪
            Finset.univ.filter (fun i => u i ∈ unitCell 1), v i ≤
          (∑ i ∈ Finset.univ.filter (fun i => u i ∈ unitCell 0), v i) +
          (∑ i ∈ Finset.univ.filter (fun i => u i ∈ unitCell 1), v i) := by
        have hu := Finset.sum_union_inter (s₁ := Finset.univ.filter (fun i => u i ∈ unitCell 0))
          (s₂ := Finset.univ.filter (fun i => u i ∈ unitCell 1)) (f := v)
        have hinter_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => u i ∈ unitCell 0) ∩
            Finset.univ.filter (fun i => u i ∈ unitCell 1), v i :=
          Finset.sum_nonneg fun i _ => hv_nn i
        linarith
      have hc0 := opt.rootCellMass_le hlam hA_pos 0
      have hc1 := opt.rootCellMass_le hlam hA_pos 1
      rw [Finset.mul_sum] at hc0 hc1
      linarith
    have hd_c : d * (2 * Real.exp 1) ≤ c₁ / 4 := by
      have hd2 : d ≤ c₁ / (16 * Real.exp 1) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hd2 (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
      have hsimp : c₁ / (16 * Real.exp 1) * (2 * Real.exp 1) = c₁ / 8 := by
        field_simp [(Real.exp_pos 1).ne']; ring
      linarith
    calc ∑ i ∈ Finset.univ.filter (fun i => u i < d), v i * (u i * Real.exp (-(u i)))
        ≤ d * ∑ i ∈ Finset.univ.filter (fun i => u i < d), v i := hle1
      _ ≤ d * (2 * Real.exp 1) := mul_le_mul_of_nonneg_left hsum_cells hd_pos.le
      _ ≤ c₁ / 4 := hd_c
  -- High tail: `u_i > D` implies `cellOf i ≥ J_D + 1`!
  have hhigh : ∑ i ∈ Finset.univ.filter (fun i => D < u i), v i * (u i * Real.exp (-(u i))) ≤ c₁ / 4 := by
    let cellOf : Fin opt.k → ℕ := fun i => Nat.floor (rootCoord (u i))
    let N : ℕ := (Finset.univ.image cellOf).sup id + 1
    have hcell_lt : ∀ i : Fin opt.k, cellOf i < N := fun i =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem cellOf (Finset.mem_univ i)))
    have hcell_ge : ∀ i ∈ Finset.univ.filter (fun i => D < u i), J_D + 1 ≤ cellOf i := by
      intro i hi
      have hui : D < u i := (Finset.mem_filter.mp hi).2
      dsimp [cellOf]
      refine Nat.le_floor ?_
      unfold rootCoord
      have h1 : ((J_D + 1 : ℕ) : ℝ) / 2 < Real.sqrt (u i) := by
        rw [Real.lt_sqrt (by positivity)]
        dsimp [D] at hui; linarith
      linarith
    have hterm : ∀ i ∈ Finset.univ.filter (fun i => D < u i),
        v i * (u i * Real.exp (-(u i))) ≤ v i * (2 * Real.exp (-((cellOf i : ℝ) / 2))) := by
      intro i hi
      refine mul_le_mul_of_nonneg_left ?_ (hv_nn i)
      refine (mul_exp_neg_le_two_exp_neg_half (hu_nn i)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hge := hcell_ge i hi
      have hfl : (cellOf i : ℝ) ≤ 2 * Real.sqrt (u i) := Nat.floor_le (by unfold rootCoord; positivity)
      have hsq : (cellOf i : ℝ) ^ 2 ≤ 4 * u i := by
        have h1 : (cellOf i : ℝ) ^ 2 ≤ (2 * Real.sqrt (u i)) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (cellOf i)]
        rw [mul_pow, Real.sq_sqrt (hu_nn i)] at h1; linarith
      have hc4 : (4 : ℝ) ≤ (cellOf i : ℝ) := by exact_mod_cast (show 4 ≤ cellOf i by omega)
      nlinarith
    calc ∑ i ∈ Finset.univ.filter (fun i => D < u i), v i * (u i * Real.exp (-(u i)))
        ≤ ∑ i ∈ Finset.univ.filter (fun i => D < u i), v i * (2 * Real.exp (-((cellOf i : ℝ) / 2))) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ (Finset.range N).filter (fun j => J_D + 1 ≤ j),
            (∑ i ∈ Finset.univ.filter (fun i => u i ∈ unitCell j), v i) *
              (2 * Real.exp (-((j : ℝ) / 2))) := by
          have hpart := Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun i => D < u i))
            (t := (Finset.range N).filter (fun j => J_D + 1 ≤ j))
            (g := cellOf)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hcell_lt i), hcell_ge i hi⟩)
            (f := fun i => v i * (2 * Real.exp (-((cellOf i : ℝ) / 2))))
          rw [← hpart]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_mul]
          have hsub_fib : (Finset.univ.filter (fun i => D < u i)).filter (fun i => cellOf i = j) ⊆
              Finset.univ.filter (fun i => u i ∈ unitCell j) := by
            intro i hi
            have hcij : cellOf i = j := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, unitCell, Set.mem_setOf_eq]
            have hfl := (Nat.floor_eq_iff (show 0 ≤ rootCoord (u i) by unfold rootCoord; positivity)).mp hcij
            exact ⟨hu_nn i, hfl.1, hfl.2⟩
          calc ∑ i ∈ (Finset.univ.filter (fun i => D < u i)).filter (fun i => cellOf i = j),
                  v i * (2 * Real.exp (-((cellOf i : ℝ) / 2)))
              = ∑ i ∈ (Finset.univ.filter (fun i => D < u i)).filter (fun i => cellOf i = j),
                  v i * (2 * Real.exp (-((j : ℝ) / 2))) :=
                Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i => u i ∈ unitCell j),
                  v i * (2 * Real.exp (-((j : ℝ) / 2))) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_fib fun i _ _ =>
                  mul_nonneg (hv_nn i) (by positivity)
      _ ≤ ∑ j ∈ (Finset.range N).filter (fun j => J_D + 1 ≤ j),
            Real.exp 1 * (2 * Real.exp (-((j : ℝ) / 2))) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc := opt.rootCellMass_le hlam hA_pos j
          rwa [Finset.mul_sum] at hc
      _ ≤ 2 * Real.exp 1 * Real.exp (-((J_D + 1 : ℕ) : ℝ) / 2) * (1 - Real.exp (-1 / 2 : ℝ))⁻¹ := by
          have hfactor : ∀ j ∈ (Finset.range N).filter (fun j => J_D + 1 ≤ j),
              Real.exp 1 * (2 * Real.exp (-((j : ℝ) / 2))) =
              2 * Real.exp 1 * Real.exp (-((J_D + 1 : ℕ) : ℝ) / 2) *
                (Real.exp (-1 / 2 : ℝ)) ^ (j - (J_D + 1)) := by
            intro j hj
            have hge : J_D + 1 ≤ j := (Finset.mem_filter.mp hj).2
            rw [← Real.exp_nat_mul]
            have hcast : ((j - (J_D + 1) : ℕ) : ℝ) = (j : ℝ) - ((J_D + 1 : ℕ) : ℝ) := by
              have : (j - (J_D + 1)) + (J_D + 1) = j := Nat.sub_add_cancel hge
              have h' : ((j - (J_D + 1) : ℕ) : ℝ) + ((J_D + 1 : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast this
              linarith
            calc Real.exp 1 * (2 * Real.exp (-((j : ℝ) / 2)))
                = 2 * Real.exp 1 * Real.exp (-((j : ℝ) / 2)) := by ring
              _ = 2 * Real.exp 1 * (Real.exp (-((J_D + 1 : ℕ) : ℝ) / 2) *
                    Real.exp (((j - (J_D + 1) : ℕ) : ℝ) * (-1 / 2 : ℝ))) := by
                  rw [← Real.exp_add, hcast]; congr 2; ring
              _ = 2 * Real.exp 1 * Real.exp (-((J_D + 1 : ℕ) : ℝ) / 2) *
                    Real.exp (((j - (J_D + 1) : ℕ) : ℝ) * (-1 / 2 : ℝ)) := by ring
          rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have himg : ∑ j ∈ (Finset.range N).filter (fun j => J_D + 1 ≤ j),
                (Real.exp (-1 / 2 : ℝ)) ^ (j - (J_D + 1)) =
              ∑ k ∈ ((Finset.range N).filter (fun j => J_D + 1 ≤ j)).image (fun j => j - (J_D + 1)),
                (Real.exp (-1 / 2 : ℝ)) ^ k := by
            symm; refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ hEq => ?_
            simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂; omega
          rw [himg]
          have hsub : ((Finset.range N).filter (fun j => J_D + 1 ≤ j)).image (fun j => j - (J_D + 1)) ⊆
              Finset.range (N + 1) := by
            intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
          have h1mr : 0 < 1 - Real.exp (-1 / 2 : ℝ) := by
            have : Real.exp (-1 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
            linarith
          rw [inv_eq_one_div, le_div_iff₀ h1mr]
          have hmul := geom_sum_mul_neg (Real.exp (-1 / 2 : ℝ)) (N + 1)
          have hpow_nn : 0 ≤ Real.exp (-1 / 2 : ℝ) ^ (N + 1) := by positivity
          linarith
      _ ≤ c₁ / 4 := by
          have hinv : (1 - Real.exp (-1 / 2 : ℝ))⁻¹ ≤ 4 := by
            have hexp : Real.exp (1 / 2 : ℝ) ≥ 3 / 2 := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
            have hle : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
              rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
              linarith
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have hJD_log : 2 * Real.log (32 * Real.exp 1 / c₁) ≤ ((J_D + 1 : ℕ) : ℝ) := by
            have h1 : Nat.ceil (2 * Real.log (32 * Real.exp 1 / c₁)) ≤ J_D :=
              (Nat.le_add_right _ 2).trans (le_max_right _ _)
            have h2 : 2 * Real.log (32 * Real.exp 1 / c₁) ≤ (J_D : ℝ) :=
              (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
            push_cast; linarith
          have hexp_le : Real.exp (-((J_D + 1 : ℕ) : ℝ) / 2) ≤ c₁ / (32 * Real.exp 1) := by
            have h1 : Real.exp (-((J_D + 1 : ℕ) : ℝ) / 2) ≤ Real.exp (-Real.log (32 * Real.exp 1 / c₁)) :=
              Real.exp_le_exp.mpr (by linarith)
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
            exact h1
          have hinv_nn : 0 ≤ (1 - Real.exp (-1 / 2 : ℝ))⁻¹ := by
            have : Real.exp (-1 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
            exact inv_nonneg.mpr (by linarith)
          have hprod : 2 * Real.exp 1 * Real.exp (-((J_D + 1 : ℕ) : ℝ) / 2) * (1 - Real.exp (-1 / 2 : ℝ))⁻¹ ≤
              2 * Real.exp 1 * (c₁ / (32 * Real.exp 1)) * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hinv hinv_nn (by positivity)
          have hsimp : 2 * Real.exp 1 * (c₁ / (32 * Real.exp 1)) * 4 = c₁ / 4 := by
            field_simp [(Real.exp_pos 1).ne']; ring
          linarith
  -- Middle mass `v_A([d, D]) ≥ c₁ / 2`!
  have hmid : c₁ / 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => d ≤ u i ∧ u i ≤ D), v i := by
    have hsplit : ∑ i : Fin opt.k, v i * (u i * Real.exp (-(u i))) ≤
        (∑ i ∈ Finset.univ.filter (fun i => u i < d), v i * (u i * Real.exp (-(u i)))) +
        (∑ i ∈ Finset.univ.filter (fun i => d ≤ u i ∧ u i ≤ D), v i * (u i * Real.exp (-(u i)))) +
        (∑ i ∈ Finset.univ.filter (fun i => D < u i), v i * (u i * Real.exp (-(u i)))) := by
      have hpt : ∀ i : Fin opt.k,
          v i * (u i * Real.exp (-(u i))) ≤
            (if u i < d then v i * (u i * Real.exp (-(u i))) else 0) +
            (if d ≤ u i ∧ u i ≤ D then v i * (u i * Real.exp (-(u i))) else 0) +
            (if D < u i then v i * (u i * Real.exp (-(u i))) else 0) := by
        intro i
        have hnn : 0 ≤ v i * (u i * Real.exp (-(u i))) :=
          mul_nonneg (hv_nn i) (mul_nonneg (hu_nn i) (Real.exp_pos _).le)
        have hD_ge1 : 1 ≤ D := by
          dsimp [D]
          have : (4 : ℝ) ≤ (J_D : ℝ) := by exact_mod_cast hJD_ge
          push_cast; nlinarith
        by_cases h1 : u i < d
        · simp [h1, not_le.mpr h1, not_lt.mpr (by linarith : u i ≤ D)]
        · push Not at h1
          by_cases h2 : u i ≤ D
          · simp [not_lt.mpr h1, h1, h2, not_lt.mpr h2]
          · push Not at h2
            simp [not_lt.mpr h1, not_le.mpr h2, h2]
      calc ∑ i : Fin opt.k, v i * (u i * Real.exp (-(u i)))
          ≤ ∑ i : Fin opt.k,
              ((if u i < d then v i * (u i * Real.exp (-(u i))) else 0) +
               (if d ≤ u i ∧ u i ≤ D then v i * (u i * Real.exp (-(u i))) else 0) +
               (if D < u i then v i * (u i * Real.exp (-(u i))) else 0)) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_filter]
    have hmid_le : ∑ i ∈ Finset.univ.filter (fun i => d ≤ u i ∧ u i ≤ D), v i * (u i * Real.exp (-(u i))) ≤
        ∑ i ∈ Finset.univ.filter (fun i => d ≤ u i ∧ u i ≤ D), v i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : u i * Real.exp (-(u i)) ≤ 1 := by
        have := Real.add_one_le_exp (u i)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith
      nlinarith [hv_nn i]
    linarith
  -- Lower bound `q_A(y) ≥ (c₁ / 2) * exp(-D) * d^y / y!`
  have hqA_lb : (c₁ / 2) * Real.exp (-D) * d ^ y / (y.factorial : ℝ) ≤ opt.rescaledQ y := by
    have h1 : opt.rescaledQ y = ∑ i : Fin opt.k, v i * poissonPmf (u i) y := by
      unfold ShamaiOptimizer.rescaledQ ShamaiOptimizer.optQ outputPmf
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by dsimp [v, u]; ring
    rw [h1]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun i : Fin opt.k => d ≤ u i ∧ u i ≤ D) Finset.univ)
      (fun i _ _ => mul_nonneg (hv_nn i) (poissonPmf_nonneg (hu_nn i) y))
    refine le_trans ?_ hsub
    calc (c₁ / 2) * Real.exp (-D) * d ^ y / (y.factorial : ℝ)
        = (c₁ / 2) * (Real.exp (-D) * d ^ y / (y.factorial : ℝ)) := by ring
      _ ≤ (∑ i ∈ Finset.univ.filter (fun i => d ≤ u i ∧ u i ≤ D), v i) *
            (Real.exp (-D) * d ^ y / (y.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hmid (by positivity)
      _ = ∑ i ∈ Finset.univ.filter (fun i => d ≤ u i ∧ u i ≤ D),
            v i * (Real.exp (-D) * d ^ y / (y.factorial : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => d ≤ u i ∧ u i ≤ D), v i * poissonPmf (u i) y := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv_nn i)
          have hui := (Finset.mem_filter.mp hi).2
          unfold poissonPmf
          gcongr
          exact hui.2
          exact hui.1
  -- Conclude `|g_A(y)| ≤ K * (1 + y)^2`
  rw [abs_le]
  constructor
  · have hq_le1 : digammaWeight y ≤ 1 := by
      rcases y.eq_zero_or_pos with rfl | hy
      · simp [digammaWeight]
      · exact (digammaWeight_le_poissonPmf_diag hy).trans (poissonPmf_le_one (Nat.cast_nonneg y) y)
    have hratio : (c₁ / 2) * Real.exp (-D) * d ^ y / (y.factorial : ℝ) ≤ opt.rescaledQ y / digammaWeight y :=
      hqA_lb.trans (le_div_self (opt.rescaledQ_pos hlam hA_pos y).le (digammaWeight_pos y) hq_le1)
    have hlog_lb : Real.log ((c₁ / 2) * Real.exp (-D) * d ^ y / (y.factorial : ℝ)) ≤ opt.logRatio y :=
      Real.log_le_log (by positivity) hratio
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (pow_pos hd_pos y).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow] at hlog_lb
    have hfac_le : Real.log (y.factorial : ℝ) ≤ (y : ℝ) ^ 2 := by
      have hnat : y.factorial ≤ (max 1 y) ^ y :=
        (Nat.factorial_le_pow y).trans (Nat.pow_le_pow_left (le_max_right 1 y) y)
      have h1 : (y.factorial : ℝ) ≤ (max 1 (y : ℝ)) ^ y := by exact_mod_cast hnat
      have h2 : Real.log (y.factorial : ℝ) ≤ (y : ℝ) * Real.log (max 1 (y : ℝ)) := by
        calc Real.log (y.factorial : ℝ)
            ≤ Real.log ((max 1 (y : ℝ)) ^ y) := Real.log_le_log (by positivity) h1
          _ = (y : ℝ) * Real.log (max 1 (y : ℝ)) := Real.log_pow _ _
      have h3 : Real.log (max 1 (y : ℝ)) ≤ (y : ℝ) := by
        rcases eq_or_ne y 0 with rfl | hy
        · simp
        · have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hy
          rw [max_eq_right hy1]
          linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hy1)]
      nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have hK_ge : |Real.log (c₁ / 2)| + D + |Real.log d| + 1 ≤ K := le_max_right _ _
    have h1 : -|Real.log (c₁ / 2)| ≤ Real.log (c₁ / 2) := neg_abs_le _
    have h2 : -((y : ℝ) * |Real.log d|) ≤ (y : ℝ) * Real.log d := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log d)) (Nat.cast_nonneg (α := ℝ) y)
      linarith
    have hy_nn : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    nlinarith [abs_nonneg (Real.log (c₁ / 2)), abs_nonneg (Real.log d)]
  · have hK_ge : Real.log M ≤ K := le_max_left _ _
    have hsq : (1 : ℝ) ≤ (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
    nlinarith [hg_le y]

/-! ## 4. Unit-Cell `q(y) |g_A(y)|` Bound and Discrete Lipschitz Bound -/

/-- Exact ratio of consecutive digamma weights: `q(y + 1) / q(y) = exp(ψ(y + 1)) / (y + 1)`
    for `y ≥ 1`, hence `|q(y + 1) - q(y)| ≤ q(y) / (y + 1)`. -/
theorem digammaWeight_succ_diff_le {y : ℕ} (hy : 1 ≤ y) :
    |digammaWeight (y + 1) - digammaWeight y| ≤ digammaWeight y / ((y : ℝ) + 1) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hpsi_succ : realDigamma ((y + 1 : ℕ) : ℝ) = realDigamma (y : ℝ) + (y : ℝ)⁻¹ := by
    push_cast
    rw [realDigamma_add_one hy_pos, one_div]
  have hratio : digammaWeight (y + 1) / digammaWeight y =
      Real.exp (realDigamma ((y + 1 : ℕ) : ℝ)) / ((y : ℝ) + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    simp only [digammaWeight]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    have hexp_div : Real.exp (((m + 1 + 1 : ℕ) : ℝ) * realDigamma ((m + 1 + 1 : ℕ) : ℝ) - ((m + 1 + 1 : ℕ) : ℝ)) /
        Real.exp (((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) =
        Real.exp (realDigamma ((m + 1 + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_sub]; congr 1
      have hmul : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hy_pos.ne'
      push_cast at hmul hpsi_succ ⊢
      nlinarith
    calc Real.exp (((m + 1 + 1 : ℕ) : ℝ) * realDigamma ((m + 1 + 1 : ℕ) : ℝ) - ((m + 1 + 1 : ℕ) : ℝ)) /
            (((m + 1 + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) /
            (Real.exp (((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((m + 1).factorial : ℝ))
        = (Real.exp (((m + 1 + 1 : ℕ) : ℝ) * realDigamma ((m + 1 + 1 : ℕ) : ℝ) - ((m + 1 + 1 : ℕ) : ℝ)) /
            Real.exp (((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))) / ((m + 1 + 1 : ℕ) : ℝ) := by
          have hy1ne : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
      _ = Real.exp (realDigamma ((m + 1 + 1 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ) + 1) := by
          rw [hexp_div]; push_cast; rfl
  have hbinet : realDigamma ((y + 1 : ℕ) : ℝ) =
      Real.log ((y + 1 : ℕ) : ℝ) - 1 / (2 * ((y + 1 : ℕ) : ℝ)) -
        ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-((y + 1 : ℕ) : ℝ) * v) :=
    binet_digamma_nat (Nat.succ_pos y)
  have hint_nn : 0 ≤ ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-((y + 1 : ℕ) : ℝ) * v) :=
    setIntegral_nonneg measurableSet_Ioi fun v hv =>
      mul_nonneg (binetH_nonneg hv) (Real.exp_pos _).le
  have hint_le : ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-((y + 1 : ℕ) : ℝ) * v) ≤
      1 / (12 * ((y + 1 : ℕ) : ℝ) ^ 2) := by
    have hdom : IntegrableOn (fun v : ℝ => (1 / 12 : ℝ) * (v ^ 1 * Real.exp (-((y + 1 : ℕ) : ℝ) * v)))
        (Ioi 0) volume := by
      have h1 := integrableOn_pow_mul_exp_neg_mul_Ioi (x := ((y + 1 : ℕ) : ℝ)) (by positivity) 1
      exact h1.const_mul (1 / 12 : ℝ)
    have hmono := setIntegral_mono_on (integrableOn_binetH_mul_exp (x := ((y + 1 : ℕ) : ℝ)) (by positivity))
      hdom measurableSet_Ioi fun v hv => by
        rw [pow_one]
        have := binetH_le hv
        have hexp := (Real.exp_pos (-((y + 1 : ℕ) : ℝ) * v)).le
        have hmul := mul_le_mul_of_nonneg_right this hexp
        linarith
    have hval : ∫ v in Ioi (0 : ℝ), v ^ 1 * Real.exp (-((y + 1 : ℕ) : ℝ) * v) =
        (1 : ℝ) / ((y + 1 : ℕ) : ℝ) ^ 2 := by
      have h := integral_pow_mul_exp_neg_mul_Ioi (x := ((y + 1 : ℕ) : ℝ)) (by positivity) 1
      simpa using h
    rw [integral_const_mul, hval] at hmono
    refine hmono.trans_eq ?_; ring
  have hhi : digammaWeight (y + 1) / digammaWeight y ≤ 1 := by
    rw [hratio, div_le_one hy1_pos]
    have hle_log : realDigamma ((y + 1 : ℕ) : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) := by
      rw [hbinet]
      have hpos_half : (0 : ℝ) ≤ 1 / (2 * ((y + 1 : ℕ) : ℝ)) := by positivity
      linarith
    calc Real.exp (realDigamma ((y + 1 : ℕ) : ℝ))
        ≤ Real.exp (Real.log ((y + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hle_log
      _ = (y : ℝ) + 1 := by rw [Real.exp_log (by positivity)]; push_cast; rfl
  have hlo : 1 - 1 / ((y : ℝ) + 1) ≤ digammaWeight (y + 1) / digammaWeight y := by
    rw [hratio]
    have h1 : Real.log ((y + 1 : ℕ) : ℝ) - 1 / ((y + 1 : ℕ) : ℝ) ≤ realDigamma ((y + 1 : ℕ) : ℝ) := by
      rw [hbinet]
      have h3 : (1 : ℝ) / (12 * ((y + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (2 * ((y + 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hy1 : (1 : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ y + 1 by omega)
        nlinarith
      have h4 : 1 / (2 * ((y + 1 : ℕ) : ℝ)) + 1 / (2 * ((y + 1 : ℕ) : ℝ)) = 1 / ((y + 1 : ℕ) : ℝ) := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr h1
    rw [Real.exp_sub, Real.exp_log (by positivity)] at hexp
    have hdiv := div_le_div_of_nonneg_right hexp hy1_pos.le
    have hsimp : ((y + 1 : ℕ) : ℝ) / Real.exp (1 / ((y + 1 : ℕ) : ℝ)) / ((y : ℝ) + 1) =
        Real.exp (-(1 / ((y : ℝ) + 1))) := by
      rw [Real.exp_neg]; push_cast; field_simp [hy1_pos.ne']
    rw [hsimp] at hdiv
    have hlin : 1 - 1 / ((y : ℝ) + 1) ≤ Real.exp (-(1 / ((y : ℝ) + 1))) := by
      linarith [Real.add_one_le_exp (-(1 / ((y : ℝ) + 1)))]
    exact hlin.trans hdiv
  have hq_pos := digammaWeight_pos y
  have hdiff : digammaWeight (y + 1) - digammaWeight y =
      digammaWeight y * (digammaWeight (y + 1) / digammaWeight y - 1) := by
    field_simp [hq_pos.ne']
  rw [hdiff, abs_mul, abs_of_pos hq_pos, abs_of_nonpos (by linarith)]
  have : 1 - digammaWeight (y + 1) / digammaWeight y ≤ 1 / ((y : ℝ) + 1) := by linarith
  calc digammaWeight y * -(digammaWeight (y + 1) / digammaWeight y - 1)
      ≤ digammaWeight y * (1 / ((y : ℝ) + 1)) := mul_le_mul_of_nonneg_left (by linarith) hq_pos.le
    _ = digammaWeight y / ((y : ℝ) + 1) := by ring

/-- Unit-cell `q(y) |g_A(y)|` bound for every interior root cell `J_j` (`j ≥ 2`,
    `lam₀ ≤ (j + 1/2)^2 / 4 ≤ A + lam₀`). -/
theorem unitCell_weighted_abs_logRatio_le {M : ℝ} (hM : 1 < M)
    {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (opt : ShamaiOptimizer lam₀ A)
    (hdom : ∀ y : ℕ, opt.rescaledQ y ≤ M * digammaWeight y)
    {j : ℕ} (hj : 2 ≤ j)
    (hlo : lam₀ ≤ ((j : ℝ) + 1 / 2) ^ 2 / 4) (hhi : ((j : ℝ) + 1 / 2) ^ 2 / 4 ≤ A + lam₀) :
    ∑ y ∈ (Finset.range (j ^ 2 + 2 * j + 2)).filter (fun (y : ℕ) => (y : ℝ) ∈ unitCell j),
      digammaWeight y * |opt.logRatio y| ≤ 2 * Real.exp 4 * Real.log M := by
  set u : ℝ := ((j : ℝ) + 1 / 2) ^ 2 / 4
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM
  have hg_le : ∀ y : ℕ, opt.logRatio y ≤ Real.log M := fun y => by
    unfold ShamaiOptimizer.logRatio
    exact Real.log_le_log (div_pos (opt.rescaledQ_pos hlam hA y) (digammaWeight_pos y))
      ((div_le_iff₀ (digammaWeight_pos y)).mpr (hdom y))
  -- For `y ∈ unitCell j` (`j ≥ 2`), `y ≥ 1` and `p_u(y) ≥ exp(-4) * q(y)`!
  have hp_ge : ∀ y ∈ (Finset.range (j ^ 2 + 2 * j + 2)).filter (fun (y : ℕ) => (y : ℝ) ∈ unitCell j),
      Real.exp (-4) * digammaWeight y ≤ poissonPmf u y := by
    intro y hy
    have hmem : (y : ℝ) ∈ unitCell j := (Finset.mem_filter.mp hy).2
    have hj_le : (j : ℝ) ≤ 2 * Real.sqrt (y : ℝ) := hmem.2.1
    have hj_lt : 2 * Real.sqrt (y : ℝ) < (j : ℝ) + 1 := hmem.2.2
    have hy_ge1 : 1 ≤ y := by
      by_contra h0; push Not at h0
      have hy0 : y = 0 := by omega
      subst hy0; simp at hj_le
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hsq_lo : (j : ℝ) ^ 2 / 4 ≤ (y : ℝ) := by
      have : (j : ℝ) ^ 2 ≤ (2 * Real.sqrt (y : ℝ)) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at this; linarith
    have hsq_hi : (y : ℝ) ≤ ((j : ℝ) + 1) ^ 2 / 4 := by
      have : (2 * Real.sqrt (y : ℝ)) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at this; linarith
    have hdiff_le : |(y : ℝ) - u| ≤ ((j : ℝ) + 1) / 2 := by
      dsimp [u]; rw [abs_le]; constructor <;> nlinarith
    have hratio_le : ((y : ℝ) - u) ^ 2 / u ≤ 4 := by
      rw [div_le_iff₀ hu_pos]
      have h1 : ((y : ℝ) - u) ^ 2 ≤ (((j : ℝ) + 1) / 2) ^ 2 := by
        rw [← sq_abs ((y : ℝ) - u)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
      have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      dsimp [u]; nlinarith
    have hdiag := diag_exp_le_poissonPmf hu_pos y
    have hq_le := digammaWeight_le_poissonPmf_diag hy_ge1
    calc Real.exp (-4) * digammaWeight y
        ≤ Real.exp (-4) * poissonPmf (y : ℝ) y := mul_le_mul_of_nonneg_left hq_le (Real.exp_pos _).le
      _ ≤ poissonPmf (y : ℝ) y * Real.exp (-(((y : ℝ) - u) ^ 2) / u) := by
          rw [mul_comm (Real.exp (-4))]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (poissonPmf_nonneg (Nat.cast_nonneg y) y)
          rw [neg_div]; linarith
      _ ≤ poissonPmf u y := hdiag
  -- Also `E_{p_u}[|g_A(Y)|] ≤ 2 log M` since `|g| ≤ 2 log M - g`!
  have habs_le : ∀ y : ℕ, |opt.logRatio y| ≤ 2 * Real.log M - opt.logRatio y := fun y => by
    rw [abs_le]; constructor <;> linarith [hg_le y]
  have hsum_abs : Summable (fun y : ℕ => poissonPmf u y * (2 * Real.log M - opt.logRatio y)) := by
    have h1 := (poissonPmf_hasSum_one hu_pos.le).summable.mul_right (2 * Real.log M)
    have h2 := (opt.poissonKL_eq_digamma_sub_logRatio hlam hA hu_pos.le).1
    exact (h1.sub h2).congr fun y => by ring
  have hkkt := (opt.kkt_logRatio hlam hA).1 u hlo hhi
  have hd_nn := digammaDualGap_nonneg hu_pos.le
  set S := (Finset.range (j ^ 2 + 2 * j + 2)).filter (fun (y : ℕ) => (y : ℝ) ∈ unitCell j)
  have h1 : Real.exp (-4) * ∑ y ∈ S, digammaWeight y * |opt.logRatio y| ≤
      ∑ y ∈ S, poissonPmf u y * (2 * Real.log M - opt.logRatio y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hpy := hp_ge y hy
    calc Real.exp (-4) * (digammaWeight y * |opt.logRatio y|)
        = (Real.exp (-4) * digammaWeight y) * |opt.logRatio y| := by ring
      _ ≤ poissonPmf u y * |opt.logRatio y| := mul_le_mul_of_nonneg_right hpy (abs_nonneg _)
      _ ≤ poissonPmf u y * (2 * Real.log M - opt.logRatio y) :=
          mul_le_mul_of_nonneg_left (habs_le y) (poissonPmf_nonneg hu_pos.le y)
  have h2 : ∑ y ∈ S, poissonPmf u y * (2 * Real.log M - opt.logRatio y) ≤
      ∑' y : ℕ, poissonPmf u y * (2 * Real.log M - opt.logRatio y) :=
    hsum_abs.sum_le_tsum S fun y _ =>
      mul_nonneg (poissonPmf_nonneg hu_pos.le y) (by linarith [hg_le y])
  have h3 : ∑' y : ℕ, poissonPmf u y * (2 * Real.log M - opt.logRatio y) ≤ 2 * Real.log M := by
    have hfn : (fun y : ℕ => poissonPmf u y * (2 * Real.log M - opt.logRatio y)) =
        (fun y : ℕ => poissonPmf u y * (2 * Real.log M) - poissonPmf u y * opt.logRatio y) :=
      funext fun y => by ring
    rw [hfn, Summable.tsum_sub ((poissonPmf_hasSum_one hu_pos.le).summable.mul_right _)
      (opt.poissonKL_eq_digamma_sub_logRatio hlam hA hu_pos.le).1,
      tsum_mul_right, (poissonPmf_hasSum_one hu_pos.le).tsum_eq, one_mul]
    linarith
  have hmul := mul_le_mul_of_nonneg_left ((h1.trans h2).trans h3) (Real.exp_pos 4).le
  rw [← mul_assoc, ← Real.exp_add, show (4 : ℝ) + -4 = 0 by norm_num, Real.exp_zero, one_mul] at hmul
  linarith

/-- Auxiliary weighted Gaussian cell sum: for `m, N : ℕ`,
    `∑ j < N, (1 + |j - m| + |j - m|^2) * exp(-((max 0 (|j - m| - 1))^2 / 4)) ≤ 1200`. -/
lemma sum_cell_quad_gauss_le (m N : ℕ) :
    ∑ j ∈ Finset.range N,
      (1 + |(j : ℝ) - (m : ℝ)| + |(j : ℝ) - (m : ℝ)| ^ 2) *
        Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)) ≤ 1200 := by
  have hdecay : ∀ t : ℝ, 1 ≤ t →
      (1 + (t + 1) + (t + 1) ^ 2) * Real.exp (-(t ^ 2 / 4)) ≤ 56 * Real.exp (-(t / 8)) := by
    intro t ht
    have hpoly : 1 + (t + 1) + (t + 1) ^ 2 ≤ 7 * t ^ 2 := by nlinarith
    have htsq : t ^ 2 * Real.exp (-(t ^ 2 / 8)) ≤ 8 := by
      have h1 : t ^ 2 / 8 ≤ Real.exp (t ^ 2 / 8) := by linarith [Real.add_one_le_exp (t ^ 2 / 8)]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have htail : Real.exp (-(t ^ 2 / 8)) ≤ Real.exp (-(t / 8)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsplit : Real.exp (-(t ^ 2 / 4)) = Real.exp (-(t ^ 2 / 8)) * Real.exp (-(t ^ 2 / 8)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc (1 + (t + 1) + (t + 1) ^ 2) * (Real.exp (-(t ^ 2 / 8)) * Real.exp (-(t ^ 2 / 8)))
        ≤ (7 * t ^ 2) * (Real.exp (-(t ^ 2 / 8)) * Real.exp (-(t ^ 2 / 8))) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = 7 * (t ^ 2 * Real.exp (-(t ^ 2 / 8))) * Real.exp (-(t ^ 2 / 8)) := by ring
      _ ≤ 7 * 8 * Real.exp (-(t / 8)) := by
          have h1 : 7 * (t ^ 2 * Real.exp (-(t ^ 2 / 8))) ≤ 7 * 8 := by linarith
          exact mul_le_mul h1 htail (Real.exp_pos _).le (by norm_num)
      _ = 56 * Real.exp (-(t / 8)) := by ring
  have hpt : ∀ j : ℕ,
      (1 + |(j : ℝ) - (m : ℝ)| + |(j : ℝ) - (m : ℝ)| ^ 2) *
        Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)) ≤
        (if j + 1 = m ∨ j = m ∨ j = m + 1 then (3 : ℝ) else 0) +
        (if m + 2 ≤ j then 56 * (Real.exp (-1 / 8 : ℝ)) ^ (j - m - 1) else 0) +
        (if j + 2 ≤ m then 56 * (Real.exp (-1 / 8 : ℝ)) ^ (m - j - 1) else 0) := by
    intro j
    set d : ℝ := |(j : ℝ) - (m : ℝ)|
    have hd_nn : 0 ≤ d := abs_nonneg _
    by_cases hnear : j + 1 = m ∨ j = m ∨ j = m + 1
    · simp only [hnear, ↓reduceIte]
      have hd1 : d ≤ 1 := by
        dsimp [d]; rw [abs_le]
        rcases hnear with h | h | h
        · have : (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast h
          constructor <;> linarith
        · subst h; constructor <;> norm_num
        · have : (j : ℝ) = (m : ℝ) + 1 := by exact_mod_cast h
          constructor <;> linarith
      have hexp1 : Real.exp (-(((max (0 : ℝ) (d - 1)) ^ 2) / 4)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hpoly : 1 + d + d ^ 2 ≤ 3 := by nlinarith
      have h2 : (0 : ℝ) ≤ if m + 2 ≤ j then 56 * (Real.exp (-1 / 8 : ℝ)) ^ (j - m - 1) else 0 := by
        split_ifs <;> positivity
      have h3 : (0 : ℝ) ≤ if j + 2 ≤ m then 56 * (Real.exp (-1 / 8 : ℝ)) ^ (m - j - 1) else 0 := by
        split_ifs <;> positivity
      nlinarith [Real.exp_pos (-(((max (0 : ℝ) (d - 1)) ^ 2) / 4))]
    · simp only [hnear, ↓reduceIte, zero_add]
      rcases lt_or_gt_of_ne (show j ≠ m by omega) with hlt | hgt
      · have hj2 : j + 2 ≤ m := by omega
        have hnot : ¬ (m + 2 ≤ j) := by omega
        simp only [hj2, hnot, ↓reduceIte, zero_add]
        have hd : d - 1 = ((m - j - 1 : ℕ) : ℝ) := by
          dsimp [d]
          have hjlt : (j : ℝ) < (m : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          have : (m - j - 1 : ℕ) + j + 1 = m := by omega
          have hcast : ((m - j - 1 : ℕ) : ℝ) + (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
          linarith
        have ht1 : (1 : ℝ) ≤ ((m - j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - j - 1 by omega)
        have hdeq : d = ((m - j - 1 : ℕ) : ℝ) + 1 := by linarith
        rw [hd, max_eq_right (Nat.cast_nonneg _), ← Real.exp_nat_mul]
        have hstep := hdecay ((m - j - 1 : ℕ) : ℝ) ht1
        rw [← hdeq] at hstep
        refine le_trans (le_of_eq ?_) (hstep.trans (le_of_eq ?_))
        · congr 1
        · congr 1; congr 1; ring
      · have hj2 : m + 2 ≤ j := by omega
        have hnot : ¬ (j + 2 ≤ m) := by omega
        simp only [hj2, hnot, ↓reduceIte, add_zero]
        have hd : d - 1 = ((j - m - 1 : ℕ) : ℝ) := by
          dsimp [d]
          have hmlt : (m : ℝ) < (j : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          have : (j - m - 1 : ℕ) + m + 1 = j := by omega
          have hcast : ((j - m - 1 : ℕ) : ℝ) + (m : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
          linarith
        have ht1 : (1 : ℝ) ≤ ((j - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - m - 1 by omega)
        have hdeq : d = ((j - m - 1 : ℕ) : ℝ) + 1 := by linarith
        rw [hd, max_eq_right (Nat.cast_nonneg _), ← Real.exp_nat_mul]
        have hstep := hdecay ((j - m - 1 : ℕ) : ℝ) ht1
        rw [← hdeq] at hstep
        refine le_trans (le_of_eq ?_) (hstep.trans (le_of_eq ?_))
        · congr 1
        · congr 1; congr 1; ring
  have hgeom : (1 - Real.exp (-1 / 8 : ℝ))⁻¹ ≤ 9 := by
    have hexp : Real.exp (1 / 8 : ℝ) ≥ 9 / 8 := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    have hle : Real.exp (-1 / 8 : ℝ) ≤ 8 / 9 := by
      rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h1 : (∑ j ∈ Finset.range N, if j + 1 = m ∨ j = m ∨ j = m + 1 then (3 : ℝ) else 0) ≤ 9 := by
    have hsub : (Finset.range N).filter (fun j => j + 1 = m ∨ j = m ∨ j = m + 1) ⊆
        ({m - 1, m, m + 1} : Finset ℕ) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj ⊢; omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.range N).filter (fun j => j + 1 = m ∨ j = m ∨ j = m + 1)).card ≤ 3 := by
      refine (Finset.card_le_card hsub).trans ?_
      have := Finset.card_insert_le (m - 1) {m, m + 1}
      have := Finset.card_insert_le m {m + 1}
      have : ({m + 1} : Finset ℕ).card = 1 := Finset.card_singleton _
      omega
    have hc' : (((Finset.range N).filter (fun j => j + 1 = m ∨ j = m ∨ j = m + 1)).card : ℝ) ≤ 3 := by
      exact_mod_cast hc
    linarith
  have h2 : (∑ j ∈ Finset.range N, if m + 2 ≤ j then 56 * (Real.exp (-1 / 8 : ℝ)) ^ (j - m - 1) else 0) ≤ 56 * 9 := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have himg : ∑ j ∈ (Finset.range N).filter (fun j => m + 2 ≤ j), (Real.exp (-1 / 8 : ℝ)) ^ (j - m - 1) =
        ∑ k ∈ ((Finset.range N).filter (fun j => m + 2 ≤ j)).image (fun j => j - m - 1),
          (Real.exp (-1 / 8 : ℝ)) ^ k := by
      symm; refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ hEq => ?_
      simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂; omega
    rw [himg]
    have hsub : ((Finset.range N).filter (fun j => m + 2 ≤ j)).image (fun j => j - m - 1) ⊆
        Finset.range (N + 1) := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    refine le_trans ?_ hgeom
    have h1mr : 0 < 1 - Real.exp (-1 / 8 : ℝ) := by
      have : Real.exp (-1 / 8 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
    rw [inv_eq_one_div, le_div_iff₀ h1mr]
    have := geom_sum_mul_neg (Real.exp (-1 / 8 : ℝ)) (N + 1)
    have : 0 ≤ Real.exp (-1 / 8 : ℝ) ^ (N + 1) := by positivity
    linarith
  have h3 : (∑ j ∈ Finset.range N, if j + 2 ≤ m then 56 * (Real.exp (-1 / 8 : ℝ)) ^ (m - j - 1) else 0) ≤ 56 * 9 := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have himg : ∑ j ∈ (Finset.range N).filter (fun j => j + 2 ≤ m), (Real.exp (-1 / 8 : ℝ)) ^ (m - j - 1) =
        ∑ k ∈ ((Finset.range N).filter (fun j => j + 2 ≤ m)).image (fun j => m - j - 1),
          (Real.exp (-1 / 8 : ℝ)) ^ k := by
      symm; refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ hEq => ?_
      simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂; omega
    rw [himg]
    have hsub : ((Finset.range N).filter (fun j => j + 2 ≤ m)).image (fun j => m - j - 1) ⊆
        Finset.range (m + 1) := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    refine le_trans ?_ hgeom
    have h1mr : 0 < 1 - Real.exp (-1 / 8 : ℝ) := by
      have : Real.exp (-1 / 8 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
    rw [inv_eq_one_div, le_div_iff₀ h1mr]
    have := geom_sum_mul_neg (Real.exp (-1 / 8 : ℝ)) (m + 1)
    have : 0 ≤ Real.exp (-1 / 8 : ℝ) ^ (m + 1) := by positivity
    linarith
  calc ∑ j ∈ Finset.range N,
        (1 + |(j : ℝ) - (m : ℝ)| + |(j : ℝ) - (m : ℝ)| ^ 2) *
          Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4))
      ≤ ∑ j ∈ Finset.range N,
          ((if j + 1 = m ∨ j = m ∨ j = m + 1 then (3 : ℝ) else 0) +
           (if m + 2 ≤ j then 56 * (Real.exp (-1 / 8 : ℝ)) ^ (j - m - 1) else 0) +
           (if j + 2 ≤ m then 56 * (Real.exp (-1 / 8 : ℝ)) ^ (m - j - 1) else 0)) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 1200 := by linarith

/-- Discrete Lipschitz bound on `q_A(y)`: there is an absolute constant `C_2 > 0` such that
    for every `ShamaiOptimizer` and every `y ≥ 1`,
    `|q_A(y + 1) - q_A(y)| ≤ C_2 * q(y) / √y`. -/
theorem rescaledQ_succ_diff_le :
    ∃ C_2 : ℝ, 0 < C_2 ∧
      ∀ {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (opt : ShamaiOptimizer lam₀ A)
        {y : ℕ} (hy : 1 ≤ y),
        |opt.rescaledQ (y + 1) - opt.rescaledQ y| ≤ C_2 * digammaWeight y / Real.sqrt (y : ℝ) := by
  obtain ⟨c_q, hcq, hcq_bound⟩ := digammaWeight_ge_inv_one_add_sqrt
  refine ⟨9600 * Real.exp 1 / c_q, by positivity, ?_⟩
  intro lam₀ A hlam hA opt y hy
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hsqrt_y : 1 ≤ Real.sqrt (y : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hy)
  let u : Fin opt.k → ℝ := fun i => opt.pts i + lam₀
  let v : Fin opt.k → ℝ := fun i => Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i
  have hv_nn : ∀ i, 0 ≤ v i := fun i => mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i)
  have hu_nn : ∀ i, 0 ≤ u i := fun i => add_nonneg (opt.pts_mem i).1 hlam
  -- Exact difference formula: `q_A(y+1) - q_A(y) = ∑_i v_i (u_i / (y+1) - 1) p_{u_i}(y)`
  have hdiff_eq : opt.rescaledQ (y + 1) - opt.rescaledQ y =
      ∑ i : Fin opt.k, v i * ((u i / ((y : ℝ) + 1) - 1) * poissonPmf (u i) y) := by
    unfold ShamaiOptimizer.rescaledQ ShamaiOptimizer.optQ outputPmf
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsucc : poissonPmf (u i) (y + 1) = (u i / ((y : ℝ) + 1)) * poissonPmf (u i) y := by
      unfold poissonPmf
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast; field_simp [hy1_pos.ne', (show (y.factorial : ℝ) ≠ 0 by positivity)]
    rw [hsucc]; dsimp [v, u]; ring
  let cellOf : Fin opt.k → ℕ := fun i => Nat.floor (rootCoord (u i))
  let N : ℕ := (Finset.univ.image cellOf).sup id + 1
  have hcell_lt : ∀ i : Fin opt.k, cellOf i < N := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem cellOf (Finset.mem_univ i)))
  let m : ℕ := Nat.floor (rootCoord (y : ℝ))
  have hpt : ∀ i : Fin opt.k,
      |u i / ((y : ℝ) + 1) - 1| * poissonPmf (u i) y ≤
        (3 / Real.sqrt (y : ℝ)) * poissonPmf (y : ℝ) y *
          ((1 + |(cellOf i : ℝ) - (m : ℝ)| + |(cellOf i : ℝ) - (m : ℝ)| ^ 2) *
            Real.exp (-(((max (0 : ℝ) (|(cellOf i : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4))) := by
    intro i
    set δ : ℝ := |rootCoord (u i) - rootCoord (y : ℝ)|
    set d : ℝ := |(cellOf i : ℝ) - (m : ℝ)|
    have h1 : (cellOf i : ℝ) ≤ rootCoord (u i) := Nat.floor_le (by unfold rootCoord; positivity)
    have h2 : rootCoord (u i) < (cellOf i : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (m : ℝ) ≤ rootCoord (y : ℝ) := Nat.floor_le (by unfold rootCoord; positivity)
    have h4 : rootCoord (y : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hδ_le : δ ≤ d + 1 := by
      dsimp [δ, d]
      have hdiff : |(rootCoord (u i) - rootCoord (y : ℝ)) - ((cellOf i : ℝ) - (m : ℝ))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      linarith [abs_sub_abs_le_abs_sub (rootCoord (u i) - rootCoord (y : ℝ)) ((cellOf i : ℝ) - (m : ℝ))]
    have hmax_le : max (0 : ℝ) (d - 1) ≤ δ := by
      apply max_le (abs_nonneg _)
      dsimp [δ, d]
      have hdiff : |((cellOf i : ℝ) - (m : ℝ)) - (rootCoord (u i) - rootCoord (y : ℝ))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      linarith [abs_sub_abs_le_abs_sub ((cellOf i : ℝ) - (m : ℝ)) (rootCoord (u i) - rootCoord (y : ℝ))]
    -- `|u - y| = (1/4) |r(u) - r(y)| (r(u) + r(y)) ≤ (1/2) δ r(y) + (1/4) δ^2`
    have huy : |u i - (y : ℝ)| ≤ δ * Real.sqrt (y : ℝ) + δ ^ 2 / 4 := by
      have hid : u i - (y : ℝ) = (rootCoord (u i) - rootCoord (y : ℝ)) * (rootCoord (u i) + rootCoord (y : ℝ)) / 4 := by
        unfold rootCoord
        have hsq1 : Real.sqrt (u i) ^ 2 = u i := Real.sq_sqrt (hu_nn i)
        have hsq2 : Real.sqrt (y : ℝ) ^ 2 = (y : ℝ) := Real.sq_sqrt (Nat.cast_nonneg y)
        nlinarith
      rw [hid, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hsum : |rootCoord (u i) + rootCoord (y : ℝ)| ≤ δ + 2 * rootCoord (y : ℝ) := by
        have hnn : 0 ≤ rootCoord (u i) + rootCoord (y : ℝ) := by unfold rootCoord; positivity
        rw [abs_of_nonneg hnn]
        have : rootCoord (u i) - rootCoord (y : ℝ) ≤ δ := le_abs_self _
        linarith
      have hry : rootCoord (y : ℝ) = 2 * Real.sqrt (y : ℝ) := rfl
      have hmul := mul_le_mul_of_nonneg_left hsum (abs_nonneg (rootCoord (u i) - rootCoord (y : ℝ)))
      dsimp [δ] at hmul ⊢
      have hdiv : |rootCoord (u i) - rootCoord (y : ℝ)| * |rootCoord (u i) + rootCoord (y : ℝ)| / 4 ≤
          |rootCoord (u i) - rootCoord (y : ℝ)| * (|rootCoord (u i) - rootCoord (y : ℝ)| + 2 * rootCoord (y : ℝ)) / 4 :=
        div_le_div_of_nonneg_right hmul (by norm_num)
      rw [hry] at hdiv ⊢
      nlinarith
    -- `|u / (y + 1) - 1| = |u - y - 1| / (y + 1) ≤ (1 + δ √y + δ^2/4) / y ≤ (3 / √y) (1 + d + d^2)`
    have hfrac : |u i / ((y : ℝ) + 1) - 1| ≤ (3 / Real.sqrt (y : ℝ)) * (1 + d + d ^ 2) := by
      have hrewrite : u i / ((y : ℝ) + 1) - 1 = (u i - (y : ℝ) - 1) / ((y : ℝ) + 1) := by
        field_simp [hy1_pos.ne']; ring
      rw [hrewrite, abs_div, abs_of_pos hy1_pos]
      have hnum : |u i - (y : ℝ) - 1| ≤ |u i - (y : ℝ)| + 1 := by
        simpa using abs_sub (u i - (y : ℝ)) 1
      have hnum2 : |u i - (y : ℝ)| + 1 ≤ 3 * Real.sqrt (y : ℝ) * (1 + d + d ^ 2) := by
        have hδ_nn : 0 ≤ δ := abs_nonneg _
        have hd_nn : 0 ≤ d := abs_nonneg _
        have hδsq : δ ^ 2 ≤ (d + 1) ^ 2 := pow_le_pow_left₀ hδ_nn hδ_le 2
        have h1 : δ * Real.sqrt (y : ℝ) ≤ (d + 1) * Real.sqrt (y : ℝ) :=
          mul_le_mul_of_nonneg_right hδ_le (Real.sqrt_nonneg _)
        have h2 : δ ^ 2 / 4 ≤ (d + 1) ^ 2 / 4 * Real.sqrt (y : ℝ) := by
          have : (d + 1) ^ 2 / 4 ≤ (d + 1) ^ 2 / 4 * Real.sqrt (y : ℝ) :=
            le_mul_of_one_le_right (by positivity) hsqrt_y
          linarith
        nlinarith
      calc |u i - (y : ℝ) - 1| / ((y : ℝ) + 1)
          ≤ (3 * Real.sqrt (y : ℝ) * (1 + d + d ^ 2)) / ((y : ℝ) + 1) :=
            div_le_div_of_nonneg_right (hnum.trans hnum2) hy1_pos.le
        _ ≤ (3 * Real.sqrt (y : ℝ) * (1 + d + d ^ 2)) / (y : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hy_pos (by linarith)
        _ = (3 / Real.sqrt (y : ℝ)) * (1 + d + d ^ 2) := by
            have hsq : Real.sqrt (y : ℝ) ^ 2 = (y : ℝ) := Real.sq_sqrt hy_pos.le
            have hne : Real.sqrt (y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
            field_simp; rw [hsq]; ring
    have hp_le := poissonPmf_le_diag_exp (hu_nn i) y
    have hexp_le : Real.exp (-((rootCoord (u i) - rootCoord (y : ℝ)) ^ 2) / 4) ≤
        Real.exp (-(((max (0 : ℝ) (d - 1)) ^ 2) / 4)) := by
      apply Real.exp_le_exp.mpr
      have hsq : (max (0 : ℝ) (d - 1)) ^ 2 ≤ (rootCoord (u i) - rootCoord (y : ℝ)) ^ 2 := by
        rw [← sq_abs (rootCoord (u i) - rootCoord (y : ℝ))]
        exact pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
      linarith
    have hprod := mul_le_mul hfrac (hp_le.trans (mul_le_mul_of_nonneg_left hexp_le (poissonPmf_nonneg (Nat.cast_nonneg y) y)))
      (poissonPmf_nonneg (hu_nn i) y) (by positivity)
    linarith
  have hsum_le : |opt.rescaledQ (y + 1) - opt.rescaledQ y| ≤
      (3 / Real.sqrt (y : ℝ)) * poissonPmf (y : ℝ) y * Real.exp 1 * 1200 := by
    rw [hdiff_eq]
    calc |∑ i : Fin opt.k, v i * ((u i / ((y : ℝ) + 1) - 1) * poissonPmf (u i) y)|
        ≤ ∑ i : Fin opt.k, |v i * ((u i / ((y : ℝ) + 1) - 1) * poissonPmf (u i) y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin opt.k, v i * (|u i / ((y : ℝ) + 1) - 1| * poissonPmf (u i) y) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hv_nn i), abs_mul, abs_of_nonneg (poissonPmf_nonneg (hu_nn i) y)]
      _ ≤ ∑ i : Fin opt.k, v i * ((3 / Real.sqrt (y : ℝ)) * poissonPmf (y : ℝ) y *
            ((1 + |(cellOf i : ℝ) - (m : ℝ)| + |(cellOf i : ℝ) - (m : ℝ)| ^ 2) *
              Real.exp (-(((max (0 : ℝ) (|(cellOf i : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)))) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hv_nn i)
      _ = (3 / Real.sqrt (y : ℝ)) * poissonPmf (y : ℝ) y *
            ∑ j ∈ Finset.range N,
              (∑ i ∈ Finset.univ.filter (fun i => cellOf i = j), v i) *
              ((1 + |(j : ℝ) - (m : ℝ)| + |(j : ℝ) - (m : ℝ)| ^ 2) *
                Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4))) := by
          rw [Finset.mul_sum]
          have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range N) (g := cellOf)
            (fun i _ => Finset.mem_range.mpr (hcell_lt i))
            (f := fun i => v i * ((3 / Real.sqrt (y : ℝ)) * poissonPmf (y : ℝ) y *
              ((1 + |(cellOf i : ℝ) - (m : ℝ)| + |(cellOf i : ℝ) - (m : ℝ)| ^ 2) *
                Real.exp (-(((max (0 : ℝ) (|(cellOf i : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)))))
          rw [← hpart]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]; ring
      _ ≤ (3 / Real.sqrt (y : ℝ)) * poissonPmf (y : ℝ) y *
            ∑ j ∈ Finset.range N, Real.exp 1 *
              ((1 + |(j : ℝ) - (m : ℝ)| + |(j : ℝ) - (m : ℝ)| ^ 2) *
                Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
            (mul_nonneg (by positivity) (poissonPmf_nonneg (Nat.cast_nonneg y) y))
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcell := opt.rootCellMass_le hlam hA j
          rw [Finset.mul_sum] at hcell
          convert hcell using 2
          congr 1; ext i
          simp only [unitCell, Set.mem_ofPred_eq]
          rw [show (cellOf i = j) ↔ ((j : ℝ) ≤ rootCoord (u i) ∧ rootCoord (u i) < (j : ℝ) + 1) from
            Nat.floor_eq_iff (by unfold rootCoord; positivity)]
          exact ⟨fun h => ⟨hu_nn i, h⟩, fun h => h.2⟩
      _ = (3 / Real.sqrt (y : ℝ)) * poissonPmf (y : ℝ) y * Real.exp 1 *
            ∑ j ∈ Finset.range N,
              ((1 + |(j : ℝ) - (m : ℝ)| + |(j : ℝ) - (m : ℝ)| ^ 2) *
                Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4))) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (3 / Real.sqrt (y : ℝ)) * poissonPmf (y : ℝ) y * Real.exp 1 * 1200 :=
          mul_le_mul_of_nonneg_left (sum_cell_quad_gauss_le m N)
            (mul_nonneg (mul_nonneg (by positivity) (poissonPmf_nonneg (Nat.cast_nonneg y) y)) (Real.exp_pos _).le)
  have hdiag : poissonPmf (y : ℝ) y ≤ 2 * digammaWeight y / c_q := by
    have h1 := poissonPmf_diag_le y
    have h2 := hcq_bound y
    have h3 : (1 + Real.sqrt (y : ℝ))⁻¹ ≤ digammaWeight y / c_q := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < 1 + Real.sqrt (y : ℝ)) hcq]
      have h2' := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + Real.sqrt (y : ℝ))).mp h2
      linarith
    calc poissonPmf (y : ℝ) y ≤ 2 / (1 + Real.sqrt (y : ℝ)) := h1
      _ = 2 * (1 + Real.sqrt (y : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ 2 * (digammaWeight y / c_q) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 2 * digammaWeight y / c_q := by ring
  calc |opt.rescaledQ (y + 1) - opt.rescaledQ y|
      ≤ (3 / Real.sqrt (y : ℝ)) * poissonPmf (y : ℝ) y * Real.exp 1 * 1200 := hsum_le
    _ ≤ (3 / Real.sqrt (y : ℝ)) * (2 * digammaWeight y / c_q) * Real.exp 1 * 1200 := by
        gcongr
    _ = 7200 * (Real.exp 1 / c_q * digammaWeight y / Real.sqrt (y : ℝ)) := by ring
    _ ≤ 9600 * (Real.exp 1 / c_q * digammaWeight y / Real.sqrt (y : ℝ)) := by
        have hnn : 0 ≤ Real.exp 1 / c_q * digammaWeight y / Real.sqrt (y : ℝ) := by
          have := digammaWeight_pos y; positivity
        linarith
    _ = 9600 * Real.exp 1 / c_q * digammaWeight y / Real.sqrt (y : ℝ) := by ring

/-- Discrete Lipschitz bound on `h(y) = q_A(y) / q(y) - 1` on `[0.005 B, 0.97 B]`:
    there is an absolute constant `C_4 > 0` such that for `B = A + λ₀ ≥ 1000`,
    `|h(y + 1) - h(y)| ≤ C_4 / √B` for all `y` with `0.005 B ≤ y` and `y + 1 ≤ 0.97 B`. -/
theorem bulk_ratio_lipschitz :
    ∃ C_4 : ℝ, 0 < C_4 ∧
      ∀ {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (hB : 1000 ≤ A + lam₀)
        (opt : ShamaiOptimizer lam₀ A) (y : ℕ),
        (5 / 1000 : ℝ) * (A + lam₀) ≤ (y : ℝ) →
        ((y + 1 : ℕ) : ℝ) ≤ (97 / 100 : ℝ) * (A + lam₀) →
        |(opt.rescaledQ (y + 1) / digammaWeight (y + 1) - 1) -
          (opt.rescaledQ y / digammaWeight y - 1)| ≤ C_4 / Real.sqrt (A + lam₀) := by
  obtain ⟨M, hM, hM_dom⟩ := exists_global_dom_const
  obtain ⟨C_2, hC2, hC2_bound⟩ := rescaledQ_succ_diff_le
  refine ⟨40 * (C_2 + M), by positivity, ?_⟩
  intro lam₀ A hlam hA hB opt y hylo hyhi
  have hy_ge5 : (5 : ℝ) ≤ (y : ℝ) := by linarith
  have hy_ge1 : 1 ≤ y := by
    by_contra h0; push Not at h0
    have : y = 0 := by omega
    subst this; norm_num at hy_ge5
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have hqy := digammaWeight_pos y
  have hqy1 := digammaWeight_pos (y + 1)
  -- `q(y) / q(y + 1) ≤ 2` since `q(y + 1) ≥ (1 - 1/(y+1)) q(y) ≥ (1/2) q(y)`!
  have hq_ratio : digammaWeight y / digammaWeight (y + 1) ≤ 2 := by
    have hdiff := digammaWeight_succ_diff_le hy_ge1
    have hlo : digammaWeight y - digammaWeight y / ((y : ℝ) + 1) ≤ digammaWeight (y + 1) := by
      have := (abs_le.mp hdiff).1; linarith
    have hhalf : digammaWeight y / 2 ≤ digammaWeight (y + 1) := by
      have h1 : digammaWeight y / ((y : ℝ) + 1) ≤ digammaWeight y / 2 :=
        div_le_div_of_nonneg_left hqy.le (by norm_num) (by linarith)
      linarith
    rw [div_le_iff₀ hqy1]; linarith
  -- Algebraic identity: `q_A(y+1)/q(y+1) - q_A(y)/q(y) = ((q_A(y+1) - q_A(y)) - (q_A(y)/q(y)) (q(y+1) - q(y))) / q(y+1)`
  have hid : (opt.rescaledQ (y + 1) / digammaWeight (y + 1) - 1) -
      (opt.rescaledQ y / digammaWeight y - 1) =
      ((opt.rescaledQ (y + 1) - opt.rescaledQ y) -
        (opt.rescaledQ y / digammaWeight y) * (digammaWeight (y + 1) - digammaWeight y)) /
      digammaWeight (y + 1) := by
    field_simp [hqy.ne', hqy1.ne']; ring
  rw [hid, abs_div, abs_of_pos hqy1]
  have h1 := hC2_bound hlam hA opt hy_ge1
  have h2 := digammaWeight_succ_diff_le hy_ge1
  have h3 : opt.rescaledQ y / digammaWeight y ≤ M := (div_le_iff₀ hqy).mpr (hM_dom hlam hA opt y)
  have hsqrt_le : Real.sqrt (y : ℝ) ≤ (y : ℝ) + 1 := by
    have : Real.sqrt (y : ℝ) ≤ (y : ℝ) := by
      rw [Real.sqrt_le_left hy_pos.le]; nlinarith
    linarith
  have h2' : |digammaWeight (y + 1) - digammaWeight y| ≤ digammaWeight y / Real.sqrt (y : ℝ) :=
    h2.trans (div_le_div_of_nonneg_left hqy.le (Real.sqrt_pos.mpr hy_pos) hsqrt_le)
  have hnum : |(opt.rescaledQ (y + 1) - opt.rescaledQ y) -
      (opt.rescaledQ y / digammaWeight y) * (digammaWeight (y + 1) - digammaWeight y)| ≤
      (C_2 + M) * digammaWeight y / Real.sqrt (y : ℝ) := by
    have htri := abs_sub (opt.rescaledQ (y + 1) - opt.rescaledQ y)
      ((opt.rescaledQ y / digammaWeight y) * (digammaWeight (y + 1) - digammaWeight y))
    rw [abs_mul, abs_of_pos (div_pos (opt.rescaledQ_pos hlam hA y) hqy)] at htri
    have hprod : (opt.rescaledQ y / digammaWeight y) * |digammaWeight (y + 1) - digammaWeight y| ≤
        M * (digammaWeight y / Real.sqrt (y : ℝ)) :=
      mul_le_mul h3 h2' (abs_nonneg _) (by linarith)
    have hadd_eq : C_2 * digammaWeight y / Real.sqrt (y : ℝ) + M * (digammaWeight y / Real.sqrt (y : ℝ)) =
        (C_2 + M) * digammaWeight y / Real.sqrt (y : ℝ) := by ring
    linarith
  have hsqrtB : Real.sqrt (A + lam₀) ≤ 20 * Real.sqrt (y : ℝ) := by
    have hsq : Real.sqrt (400 * (y : ℝ)) = 20 * Real.sqrt (y : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 400), show Real.sqrt 400 = 20 by
        rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← hsq]
    exact Real.sqrt_le_sqrt (by linarith)
  calc |(opt.rescaledQ (y + 1) - opt.rescaledQ y) -
          (opt.rescaledQ y / digammaWeight y) * (digammaWeight (y + 1) - digammaWeight y)| /
        digammaWeight (y + 1)
      ≤ ((C_2 + M) * digammaWeight y / Real.sqrt (y : ℝ)) / digammaWeight (y + 1) :=
        div_le_div_of_nonneg_right hnum hqy1.le
    _ = (C_2 + M) * (digammaWeight y / digammaWeight (y + 1)) / Real.sqrt (y : ℝ) := by ring
    _ ≤ (C_2 + M) * 2 / Real.sqrt (y : ℝ) := by gcongr
    _ ≤ 40 * (C_2 + M) / Real.sqrt (A + lam₀) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hy_pos) (Real.sqrt_pos.mpr (by linarith))]
        nlinarith [show 0 < C_2 + M by linarith]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
