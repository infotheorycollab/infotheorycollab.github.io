import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.HighReplacementWalsh

/-!
# High-Replacement Achievability Core (Appendix C, Matching Lower Bound)

Provides the analytic, information-theoretic, and probabilistic primitives for the
matching achievability proof of Theorem 4(2):
1. `one_sub_binaryEntropy_ge`: `1 - binaryEntropy ((1 + z) / 2) ≥ z^2 / (2 ln 2)` for `z ∈ [-1, 1]`.
2. `mutualInfo_fairBool_ge_sq_div`: posterior-mean Cauchy–Schwarz lower bound
   `I(Z; W) ≥ (E[boolSign Z * w(W)])^2 / (2 ln 2 * E[w(W)^2])` for fair `Z : Bool`.
3. `shannonEntropy_fin_le_log2_mean`: geometric maximum-entropy bound
   `H(P) ≤ log_2(e * (μ + 1))` for any distribution `P` on `Fin N` with mean `μ`.
4. `exp_le_one_add_add_sq` and `editLen_mgf_bound`: sub-Gaussian MGF bound
   `E[exp(h * (T_t - μ * t))] ≤ exp(4 * ρ * n * h^2)` for `|h| ≤ 1/2` and `t ≤ n`.
5. `idsMI_repEnc_ge_sum_window`: `idsMI pd pi (m * ℓ) P_rep ≥ ∑_{j : Fin m} I(Z_j; W_j)`
   for the block-repetition code with deterministic output windows.
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ### 1. Elementary Entropy & Exponential Inequalities -/

/-- For all `z ∈ [-1, 1]`, `1 - binaryEntropy ((1 + z) / 2) ≥ z^2 / (2 * Real.log 2)`. -/
lemma one_sub_binaryEntropy_ge {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    z ^ 2 / (2 * Real.log 2) ≤ 1 - binaryEntropy ((1 + z) / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- By symmetry `z ↦ -z`, reduce to `0 ≤ z ≤ 1`.
  suffices hpos_case : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      x ^ 2 / (2 * Real.log 2) ≤ 1 - binaryEntropy ((1 + x) / 2) by
    by_cases hz0 : 0 ≤ z
    · exact hpos_case z hz0 hz2
    · push_neg at hz0
      have h := hpos_case (-z) (by linarith) (by linarith)
      have hsym : binaryEntropy ((1 + -z) / 2) = binaryEntropy ((1 + z) / 2) := by
        unfold binaryEntropy
        have h1 : 1 - (1 + -z) / 2 = (1 + z) / 2 := by ring
        have h2 : 1 - (1 + z) / 2 = (1 + -z) / 2 := by ring
        rw [h1, h2, add_comm]
      rw [hsym, neg_sq] at h
      exact h
  intro x hx0 hx1
  -- Boundary `x = 1`: `binaryEntropy 1 = 0`, and `1 / (2 ln 2) ≤ 1` since `ln 2 > 1/2` (as `e < 4`).
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · have hb1 : binaryEntropy ((1 + 1) / 2) = 0 := by
      unfold binaryEntropy negPLogP log2; norm_num
    rw [hb1, sub_zero, one_pow, div_le_one (by positivity)]
    -- `1 / 2 ≤ Real.log 2`, since `Real.log 2 ≥ 1 - 1/2 = 1/2`!
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      rw [Real.log_inv] at this; linarith
    linarith
  -- Interior `0 ≤ x < 1`: define `g(t) = (1 + t) ln(1 + t) + (1 - t) ln(1 - t) - t^2`.
  -- Note `1 - binaryEntropy ((1 + t) / 2) - t^2 / (2 ln 2) = g(t) / (2 ln 2)`!
  -- Derivative: `g'(t) = ln(1 + t) - ln(1 - t) - 2 t`, `g''(t) = 2 t^2 / (1 - t^2) ≥ 0` on `[0, 1)`.
  have hderiv_g' : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasDerivAt (fun y => Real.log (1 + y) - Real.log (1 - y) - 2 * y)
        (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht0 ht1
    have h1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + t)) t := by
      have hc := (Real.hasDerivAt_log (by linarith : 1 + t ≠ 0)).comp t ((hasDerivAt_id t).const_add 1)
      simpa [Function.comp_def, one_div] using hc
    have h2 : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - t)) t := by
      have hc := (Real.hasDerivAt_log (by linarith : 1 - t ≠ 0)).comp t ((hasDerivAt_id t).const_sub 1)
      have hne : 1 - t ≠ 0 := by linarith
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hc
    have h3 : HasDerivAt (fun y => 2 * y) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h4 := (h1.sub h2).sub h3
    have hval : 1 / (1 + t) - -1 / (1 - t) - 2 = 2 * t ^ 2 / (1 - t ^ 2) := by
      have hne1 : 1 + t ≠ 0 := by linarith
      have hne2 : 1 - t ≠ 0 := by linarith
      have hne3 : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    rw [hval] at h4; exact h4
  have hderiv_g : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasDerivAt (fun y => (1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y) - y ^ 2)
        (Real.log (1 + t) - Real.log (1 - t) - 2 * t) t := by
    intro t ht0 ht1
    have h1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + t) + 1) t := by
      have ha : HasDerivAt (fun y => 1 + y) 1 t := (hasDerivAt_id t).const_add 1
      have hb : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + t)) t := by
        have hc := (Real.hasDerivAt_log (by linarith : 1 + t ≠ 0)).comp t ha
        simpa [Function.comp_def, one_div] using hc
      have hm := ha.mul hb
      have hval : 1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t)) = Real.log (1 + t) + 1 := by
        have hne : 1 + t ≠ 0 := by linarith
        field_simp
      rw [hval] at hm; exact hm
    have h2 : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-Real.log (1 - t) - 1) t := by
      have ha : HasDerivAt (fun y => 1 - y) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - t)) t := by
        have hc := (Real.hasDerivAt_log (by linarith : 1 - t ≠ 0)).comp t ha
        simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hc
      have hm := ha.mul hb
      have hval : -1 * Real.log (1 - t) + (1 - t) * (-1 / (1 - t)) = -Real.log (1 - t) - 1 := by
        have hne : 1 - t ≠ 0 := by linarith
        field_simp; ring
      rw [hval] at hm; exact hm
    have h3 : HasDerivAt (fun y => y ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1; ring
    have h4 := (h1.add h2).sub h3
    have hval : (Real.log (1 + t) + 1) + (-Real.log (1 - t) - 1) - 2 * t =
        Real.log (1 + t) - Real.log (1 - t) - 2 * t := by ring
    rw [hval] at h4; exact h4
  have hg'_mono : MonotoneOn (fun y => Real.log (1 + y) - Real.log (1 - y) - 2 * y) (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact ((ContinuousOn.log (continuousOn_const.add continuousOn_id) fun y hy => by
          change 1 + y ≠ 0; exact ne_of_gt (by linarith [hy.1])).sub
        (ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun y hy => by
          change 1 - y ≠ 0; exact ne_of_gt (by linarith [hy.2]))).sub
        (continuousOn_const.mul continuousOn_id)
    · intro y hy; rw [interior_Icc] at hy
      exact (hderiv_g' y (le_of_lt hy.1) (lt_trans hy.2 hx_lt)).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Icc] at hy
      rw [(hderiv_g' y (le_of_lt hy.1) (lt_trans hy.2 hx_lt)).deriv]
      have hden : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2, hx_lt]
      exact div_nonneg (by positivity) (le_of_lt hden)
  have hg_mono : MonotoneOn (fun y => (1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y) - y ^ 2) (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact (((continuousOn_const.add continuousOn_id).mul
          (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun y hy => by
            change 1 + y ≠ 0; exact ne_of_gt (by linarith [hy.1]))).add
        ((continuousOn_const.sub continuousOn_id).mul
          (ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun y hy => by
            change 1 - y ≠ 0; exact ne_of_gt (by linarith [hy.2])))).sub
        (continuousOn_id.pow 2)
    · intro y hy; rw [interior_Icc] at hy
      exact (hderiv_g y (le_of_lt hy.1) (lt_trans hy.2 hx_lt)).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Icc] at hy
      rw [(hderiv_g y (le_of_lt hy.1) (lt_trans hy.2 hx_lt)).deriv]
      have h := hg'_mono (Set.left_mem_Icc.mpr hx0) ⟨le_of_lt hy.1, le_of_lt hy.2⟩ (le_of_lt hy.1)
      simpa using h
  have hg_nn : 0 ≤ (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) - x ^ 2 := by
    have h := hg_mono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    simpa using h
  -- Relate `1 - binaryEntropy ((1 + x) / 2)` to `((1 + x) ln(1 + x) + (1 - x) ln(1 - x)) / (2 ln 2)`!
  have hrel : 1 - binaryEntropy ((1 + x) / 2) =
      ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / (2 * Real.log 2) := by
    unfold binaryEntropy negPLogP log2
    have hp1 : 0 < (1 + x) / 2 := by linarith
    have hp2 : 0 < 1 - (1 + x) / 2 := by linarith
    rw [if_neg (not_le.mpr hp1), if_neg (not_le.mpr hp2)]
    have h1x : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
    rw [h1x, Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num)]
    have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2
    field_simp; ring
  rw [hrel]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Posterior-mean Cauchy–Schwarz mutual information bound (Appendix C):**
For any joint distribution `Q : ProbDist (Bool × β)` whose `Bool` marginal is fair (`1/2, 1/2`)
and any real-valued statistic `w : β → ℝ`,
`E_Q[boolSign b * w y]^2 ≤ (2 * Real.log 2 * E_Q[(w y)^2]) * mutualInfo Q`. -/
theorem mutualInfo_fairBool_ge_sq_div {β : Type*} [Fintype β]
    (Q : ProbDist (Bool × β))
    (hfair : ∀ b : Bool, (Q.fst).pmf b = 1 / 2)
    (w : β → ℝ) :
    (∑ p : Bool × β, Q.pmf p * (boolSign p.1 * w p.2)) ^ 2 ≤
      (2 * Real.log 2 * (∑ p : Bool × β, Q.pmf p * (w p.2) ^ 2)) * mutualInfo Q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Define `qY y = (Q.snd).pmf y` and posterior mean `M y = (Q(true, y) - Q(false, y)) / qY y` (or `0` if `qY y = 0`)
  let qY : β → ℝ := fun y => (Q.snd).pmf y
  let M : β → ℝ := fun y => if qY y = 0 then 0 else (Q.pmf (true, y) - Q.pmf (false, y)) / qY y
  have hqY_eq : ∀ y : β, qY y = Q.pmf (false, y) + Q.pmf (true, y) := fun y => by
    dsimp only [qY, ProbDist.snd]
    rw [Fintype.sum_bool, add_comm]
  have hqY_nn : ∀ y : β, 0 ≤ qY y := fun y => (Q.snd).nonneg y
  have hM_bound : ∀ y : β, -1 ≤ M y ∧ M y ≤ 1 := by
    intro y; dsimp only [M]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < qY y := lt_of_le_of_ne (hqY_nn y) (Ne.symm h0)
      rw [le_div_iff₀ hpos, div_le_iff₀ hpos, hqY_eq y]
      have hnnF := Q.nonneg (false, y); have hnnT := Q.nonneg (true, y)
      constructor <;> linarith
  -- Express `mutualInfo Q = 1 - ∑_y qY y * binaryEntropy ((1 + M y) / 2)`!
  have hMI_eq : mutualInfo Q = ∑ y : β, qY y * (1 - binaryEntropy ((1 + M y) / 2)) := by
    have hH1 : shannonEntropy Q.fst = 1 := by
      unfold shannonEntropy
      rw [Fintype.sum_bool, hfair false, hfair true]
      unfold negPLogP log2
      have hpos : (0 : ℝ) < 1 / 2 := by norm_num
      rw [if_neg (not_le.mpr hpos), one_div, Real.log_inv]
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2
      field_simp; ring
    have hmi_def : mutualInfo Q = shannonEntropy Q.fst + shannonEntropy Q.snd - shannonEntropy Q := rfl
    rw [hmi_def, hH1]
    have hsum_qY : ∑ y : β, qY y = 1 := Q.snd.sum_one
    have h1 : (1 : ℝ) + shannonEntropy Q.snd - shannonEntropy Q =
        ∑ y : β, (qY y + (negPLogP (qY y) - (negPLogP (Q.pmf (false, y)) + negPLogP (Q.pmf (true, y))))) := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type_right]
      simp_rw [Fintype.sum_bool, add_comm (negPLogP (Q.pmf (true, _)))]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_qY]
      dsimp only [qY]; ring
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h0 : qY y = 0
    · have hF0 : Q.pmf (false, y) = 0 := by
        have := hqY_eq y; linarith [Q.nonneg (false, y), Q.nonneg (true, y)]
      have hT0 : Q.pmf (true, y) = 0 := by
        have := hqY_eq y; linarith [Q.nonneg (false, y), Q.nonneg (true, y)]
      simp [h0, hF0, hT0, negPLogP]
    · have hpos : 0 < qY y := lt_of_le_of_ne (hqY_nn y) (Ne.symm h0)
      have hF_eq : Q.pmf (false, y) = qY y * (1 - (1 + M y) / 2) := by
        dsimp only [M]; rw [if_neg h0]
        have hne : qY y ≠ 0 := h0
        have := hqY_eq y; field_simp; linarith
      have hT_eq : Q.pmf (true, y) = qY y * ((1 + M y) / 2) := by
        dsimp only [M]; rw [if_neg h0]
        have hne : qY y ≠ 0 := h0
        have := hqY_eq y; field_simp; linarith
      have hneg_mul : ∀ {a b : ℝ}, 0 < a → 0 ≤ b →
          negPLogP (a * b) = -(a * b * log2 a) + a * negPLogP b := by
        intro a b ha hb
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp [negPLogP]
        · unfold negPLogP log2
          rw [if_neg (not_le.mpr (mul_pos ha hb_pos)), if_neg (not_le.mpr hb_pos),
            Real.log_mul (ne_of_gt ha) (ne_of_gt hb_pos)]
          ring
      have hbT_nn : 0 ≤ (1 + M y) / 2 := by linarith [(hM_bound y).1]
      have hbF_nn : 0 ≤ 1 - (1 + M y) / 2 := by linarith [(hM_bound y).2]
      rw [hF_eq, hT_eq, hneg_mul hpos hbF_nn, hneg_mul hpos hbT_nn]
      have hneg_q : negPLogP (qY y) = -(qY y * log2 (qY y)) := by
        unfold negPLogP; rw [if_neg (not_le.mpr hpos)]; ring
      rw [hneg_q]
      unfold binaryEntropy
      ring
  -- Lower bound `mutualInfo Q ≥ (1 / (2 ln 2)) * ∑_y qY y * (M y)^2`
  have hMI_ge : (1 / (2 * Real.log 2)) * (∑ y : β, qY y * (M y) ^ 2) ≤ mutualInfo Q := by
    rw [hMI_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 := one_sub_binaryEntropy_ge (hM_bound y).1 (hM_bound y).2
    have h2 := mul_le_mul_of_nonneg_left h1 (hqY_nn y)
    linarith [show 1 / (2 * Real.log 2) * (qY y * (M y) ^ 2) = qY y * ((M y) ^ 2 / (2 * Real.log 2)) by ring]
  -- Express `E[boolSign b * w y] = ∑_y qY y * M y * w y` and `E[w(y)^2] = ∑_y qY y * w(y)^2`
  have hcov : ∑ p : Bool × β, Q.pmf p * (boolSign p.1 * w p.2) = ∑ y : β, qY y * M y * w y := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_bool]
    dsimp only [M]
    split_ifs with h0
    · have hF0 : Q.pmf (false, y) = 0 := by
        have := hqY_eq y; linarith [Q.nonneg (false, y), Q.nonneg (true, y)]
      have hT0 : Q.pmf (true, y) = 0 := by
        have := hqY_eq y; linarith [Q.nonneg (false, y), Q.nonneg (true, y)]
      simp [h0, hF0, hT0]
    · simp only [boolSign, ↓reduceIte, Bool.false_eq_true]
      field_simp; ring
  have hvar : ∑ p : Bool × β, Q.pmf p * (w p.2) ^ 2 = ∑ y : β, qY y * (w y) ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_bool, hqY_eq y]; ring
  -- Cauchy–Schwarz: `(∑_y (√(qY y) M y) * (√(qY y) w y))^2 ≤ (∑_y qY y M(y)^2) * (∑_y qY y w(y)^2)`!
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
    (fun y => Real.sqrt (qY y) * M y) (fun y => Real.sqrt (qY y) * w y)
  have hcs_rew : (∑ y : β, qY y * M y * w y) ^ 2 ≤
      (∑ y : β, qY y * (M y) ^ 2) * (∑ y : β, qY y * (w y) ^ 2) := by
    have hl : ∀ y : β, (Real.sqrt (qY y) * M y) * (Real.sqrt (qY y) * w y) = qY y * M y * w y := fun y => by
      calc (Real.sqrt (qY y) * M y) * (Real.sqrt (qY y) * w y)
          = (Real.sqrt (qY y) * Real.sqrt (qY y)) * M y * w y := by ring
        _ = qY y * M y * w y := by rw [Real.mul_self_sqrt (hqY_nn y)]
    have hr1 : ∀ y : β, (Real.sqrt (qY y) * M y) ^ 2 = qY y * (M y) ^ 2 := fun y => by
      rw [mul_pow, Real.sq_sqrt (hqY_nn y)]
    have hr2 : ∀ y : β, (Real.sqrt (qY y) * w y) ^ 2 = qY y * (w y) ^ 2 := fun y => by
      rw [mul_pow, Real.sq_sqrt (hqY_nn y)]
    simpa only [hl, hr1, hr2] using hcs
  rw [hcov, hvar]
  have hvar_nn : 0 ≤ ∑ y : β, qY y * (w y) ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hqY_nn y) (sq_nonneg _)
  have h2ln2_mi : ∑ y : β, qY y * (M y) ^ 2 ≤ 2 * Real.log 2 * mutualInfo Q := by
    have := mul_le_mul_of_nonneg_left hMI_ge (by positivity : 0 ≤ 2 * Real.log 2)
    have hne : 2 * Real.log 2 ≠ 0 := by positivity
    linarith [show 2 * Real.log 2 * (1 / (2 * Real.log 2) * ∑ y : β, qY y * (M y) ^ 2) =
      ∑ y : β, qY y * (M y) ^ 2 by field_simp]
  calc (∑ y : β, qY y * M y * w y) ^ 2
      ≤ (∑ y : β, qY y * (M y) ^ 2) * (∑ y : β, qY y * (w y) ^ 2) := hcs_rew
    _ ≤ (2 * Real.log 2 * mutualInfo Q) * (∑ y : β, qY y * (w y) ^ 2) :=
        mul_le_mul_of_nonneg_right h2ln2_mi hvar_nn
    _ = (2 * Real.log 2 * (∑ y : β, qY y * (w y) ^ 2)) * mutualInfo Q := by ring

/-- **Geometric maximum-entropy bound:** For any distribution `P` on `Fin N` with mean `μ = ∑ k, P(k) * k`,
`shannonEntropy P ≤ log2 (Real.exp 1 * (μ + 1))`. -/
lemma shannonEntropy_fin_le_log2_mean {N : ℕ} (P : ProbDist (Fin N)) :
    shannonEntropy P ≤ log2 (Real.exp 1 * ((∑ k : Fin N, P.pmf k * (k.1 : ℝ)) + 1)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set μ : ℝ := ∑ k : Fin N, P.pmf k * (k.1 : ℝ)
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun k _ => mul_nonneg (P.nonneg k) (Nat.cast_nonneg _)
  -- If `μ = 0`, then `P` is supported on `k = 0`, so `H(P) = 0 ≤ log2 e`!
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · have hall0 : ∀ k : Fin N, k.1 ≠ 0 → P.pmf k = 0 := by
      intro k hk
      have hle := Finset.single_le_sum (f := fun j : Fin N => P.pmf j * (j.1 : ℝ))
        (fun j _ => mul_nonneg (P.nonneg j) (Nat.cast_nonneg _)) (Finset.mem_univ k)
      have hk_pos : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hmul0 : P.pmf k * (k.1 : ℝ) = 0 := le_antisymm (by linarith) (mul_nonneg (P.nonneg k) (le_of_lt hk_pos))
      exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hk_pos)
    have hH0 : shannonEntropy P = 0 := by
      cases N with
      | zero => exact Fin.elim0 (by exfalso; have := P.sum_one; simp at this)
      | succ N' =>
          have hP0 : P.pmf 0 = 1 := by
            have := P.sum_one
            rw [Finset.sum_eq_single (0 : Fin (N' + 1))] at this
            · exact this
            · intro k _ hk; exact hall0 k (fun h => hk (Fin.ext h))
            · intro h; exact absurd (Finset.mem_univ _) h
          unfold shannonEntropy
          rw [Finset.sum_eq_single (0 : Fin (N' + 1))]
          · rw [hP0]; unfold negPLogP log2; norm_num
          · intro k _ hk; rw [hall0 k (fun h => hk (Fin.ext h))]; simp [negPLogP]
          · intro h; exact absurd (Finset.mem_univ _) h
    rw [hH0, ← hμ0, zero_add, mul_one]
    unfold log2; rw [Real.log_exp]; positivity
  -- Positive mean `μ > 0`: let `p = 1 / (μ + 1) ∈ (0, 1)`, `q_k = p * (1 - p)^k`.
  set p : ℝ := 1 / (μ + 1)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_lt1 : p < 1 := by dsimp only [p]; rw [div_lt_one (by linarith)]; linarith
  have h1p_pos : 0 < 1 - p := by linarith
  let q : Fin N → ℝ := fun k => p * (1 - p) ^ k.1
  have hq_pos : ∀ k : Fin N, 0 < q k := fun k => mul_pos hp_pos (pow_pos h1p_pos k.1)
  have hq_sum_le : ∑ k : Fin N, q k ≤ 1 := by
    dsimp only [q]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (1 - p) ^ k) N, geom_sum_eq (ne_of_lt (by linarith))]
    have h1 : 1 - (1 - p) ^ N ≤ 1 := by linarith [pow_nonneg (le_of_lt h1p_pos) N]
    have hrew : p * (((1 - p) ^ N - 1) / ((1 - p) - 1)) = 1 - (1 - p) ^ N := by
      have hpne : p ≠ 0 := ne_of_gt hp_pos
      have hsub : (1 - p) - 1 = -p := by ring
      rw [hsub]; field_simp; ring
    rw [hrew]; exact h1
  -- Gibbs: `∑ P(k) * log(q k / P(k)) ≤ ∑ (q k - P(k)) ≤ 0`!
  have hgibbs : ∑ k : Fin N, (if 0 < P.pmf k then P.pmf k * Real.log (q k / P.pmf k) else 0) ≤ 0 := by
    have hpt : ∀ k : Fin N, (if 0 < P.pmf k then P.pmf k * Real.log (q k / P.pmf k) else 0) ≤ q k - P.pmf k := by
      intro k; split_ifs with hpos
      · have h1 := Real.log_le_sub_one_of_pos (div_pos (hq_pos k) hpos)
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
        have hne : P.pmf k ≠ 0 := ne_of_gt hpos
        linarith [show P.pmf k * (q k / P.pmf k - 1) = q k - P.pmf k by field_simp]
      · have h0 : P.pmf k = 0 := le_antisymm (not_lt.mp hpos) (P.nonneg k)
        rw [h0, sub_zero]; exact le_of_lt (hq_pos k)
    calc ∑ k : Fin N, (if 0 < P.pmf k then P.pmf k * Real.log (q k / P.pmf k) else 0)
        ≤ ∑ k : Fin N, (q k - P.pmf k) := Finset.sum_le_sum fun k _ => hpt k
      _ = (∑ k : Fin N, q k) - (∑ k : Fin N, P.pmf k) := Finset.sum_sub_distrib _ _
      _ ≤ 1 - 1 := by rw [P.sum_one]; linarith
      _ = 0 := sub_self 1
  -- Expand `-∑ P(k) log P(k) ≤ -∑ P(k) log q(k) = -log p - μ log(1 - p) ≤ log(μ + 1) + 1 = log(e (μ + 1))`!
  have hlog_ent : ∑ k : Fin N, (if 0 < P.pmf k then -(P.pmf k * Real.log (P.pmf k)) else 0) ≤
      Real.log (Real.exp 1 * (μ + 1)) := by
    have hsplit : ∑ k : Fin N, (if 0 < P.pmf k then P.pmf k * Real.log (q k / P.pmf k) else 0) =
        (∑ k : Fin N, P.pmf k * Real.log (q k)) +
        ∑ k : Fin N, (if 0 < P.pmf k then -(P.pmf k * Real.log (P.pmf k)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hpos
      · rw [Real.log_div (ne_of_gt (hq_pos k)) (ne_of_gt hpos)]; ring
      · have h0 : P.pmf k = 0 := le_antisymm (not_lt.mp hpos) (P.nonneg k)
        simp [h0]
    have hlogq : ∑ k : Fin N, P.pmf k * Real.log (q k) = Real.log p + μ * Real.log (1 - p) := by
      have hterm : ∀ k : Fin N, P.pmf k * Real.log (q k) =
          P.pmf k * Real.log p + (P.pmf k * (k.1 : ℝ)) * Real.log (1 - p) := fun k => by
        dsimp only [q]
        rw [Real.log_mul (ne_of_gt hp_pos) (ne_of_gt (pow_pos h1p_pos k.1)), Real.log_pow]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]; rfl
    have h1p_eq : 1 - p = μ / (μ + 1) := by
      dsimp only [p]; have hne : μ + 1 ≠ 0 := by linarith
      field_simp; ring
    have hneg_log_1p : -(μ * Real.log (1 - p)) ≤ 1 := by
      rw [h1p_eq, Real.log_div (ne_of_gt hμ_pos) (by linarith)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < μ + 1) hμ_pos)
      rw [Real.log_div (by linarith) (ne_of_gt hμ_pos)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hμ_pos)
      have hne : μ ≠ 0 := ne_of_gt hμ_pos
      linarith [show μ * ((μ + 1) / μ - 1) = 1 by field_simp; ring]
    have hneg_log_p : -Real.log p = Real.log (μ + 1) := by
      dsimp only [p]; rw [one_div, Real.log_inv, neg_neg]
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [hgibbs, hsplit, hlogq, hneg_log_1p, hneg_log_p]
  have hH_eq : shannonEntropy P =
      (∑ k : Fin N, (if 0 < P.pmf k then -(P.pmf k * Real.log (P.pmf k)) else 0)) / Real.log 2 := by
    unfold shannonEntropy
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold negPLogP log2
    by_cases hpos : 0 < P.pmf k
    · rw [if_neg (not_le.mpr hpos), if_pos hpos]; ring
    · have hle : P.pmf k ≤ 0 := not_lt.mp hpos
      rw [if_pos hle, if_neg hpos, zero_div]
  rw [hH_eq]
  unfold log2
  exact div_le_div_of_nonneg_right hlog_ent (le_of_lt hlog2)

/-- Elementary quadratic upper bound: `Real.exp z ≤ 1 + z + z^2` for all `|z| ≤ 1`. -/
lemma exp_le_one_add_add_sq {z : ℝ} (hz : |z| ≤ 1) : Real.exp z ≤ 1 + z + z ^ 2 := by
  have hz1 := abs_le.mp hz
  -- `Real.exp_bound` gives `|exp z - ∑_{m < 3} z^m / m!| ≤ |z|^3 * (4 / (3! * 3))` for `|z| ≤ 1`!
  have hb := Real.exp_bound (x := z) hz (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, z ^ m / (Nat.factorial m : ℝ)) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hup := (abs_le.mp hb).2
  have hcube : |z| ^ 3 ≤ z ^ 2 := by
    have h1 : |z| ^ 3 = |z| * |z| ^ 2 := by ring
    rw [h1, sq_abs]
    nlinarith [sq_nonneg z]
  have hcoeff : (3 : ℕ).succ / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) = (2 / 9 : ℝ) := by
    norm_num [Nat.factorial]
  rw [hcoeff] at hup
  linarith [show (2 / 9 : ℝ) * |z| ^ 3 ≤ (1 / 2 : ℝ) * z ^ 2 by linarith [sq_nonneg z]]

/-! ### 2. Sub-Gaussian MGF Bound for Partial Output Lengths `T_t` -/

/-- Partial output length `T_t(e) = ∑_{i : Fin n, i.1 < t} editLen (e i)`. -/
def partialOutLen {n : ℕ} (t : ℕ) (e : Fin n → Edit) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < t), editLen (e i)

/-- **Sub-Gaussian MGF bound (Appendix C):**
For `pd = 1 - ρ`, `pi = ρ * (1 - u)` (`ρ ∈ (0, 1]`, `u ∈ [0, 1]`), `μ = ρ * (2 - u)`,
`t ≤ n`, and `|h| ≤ 1 / 2`:
`E_{E ~ editDist}[exp(h * (T_t(E) - μ * t))] ≤ exp(4 * ρ * n * h^2)`. -/
theorem editLen_mgf_bound {ρ u : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {n t : ℕ} (htn : t ≤ n) {h : ℝ} (hh : |h| ≤ 1 / 2) :
    let pd : ℝ := 1 - ρ
    let pi : ℝ := ρ * (1 - u)
    let μ : ℝ := ρ * (2 - u)
    (∑ e : Fin n → Edit,
      (editDist pd pi (by linarith) (by nlinarith) (by nlinarith) n).pmf e *
        Real.exp (h * ((partialOutLen t e : ℝ) - μ * (t : ℝ)))) ≤
      Real.exp (4 * ρ * (n : ℝ) * h ^ 2) := by
  intro pd pi μ
  have hpd : 0 ≤ pd := by dsimp only [pd]; linarith
  have hpi : 0 ≤ pi := by dsimp only [pi]; nlinarith
  have hp : pd + pi ≤ 1 := by dsimp only [pd, pi]; nlinarith
  -- Single-symbol MGF bound: `∑ e : Edit, editProb1 pd pi e * exp(h * (editLen e - μ)) ≤ exp(4 * ρ * h^2)`!
  have h1_mgf : (∑ e : Edit, editProb1 pd pi e * Real.exp (h * ((editLen e : ℝ) - μ))) ≤
      Real.exp (4 * ρ * h ^ 2) := by
    have hmean : ∑ e : Edit, editProb1 pd pi e * ((editLen e : ℝ) - μ) = 0 := by
      have : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl
      rw [this]; simp [editProb1, editLen, pd, pi, μ]; ring
    have hvar_le : ∑ e : Edit, editProb1 pd pi e * ((editLen e : ℝ) - μ) ^ 2 ≤ 4 * ρ := by
      have : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl
      rw [this]; simp [editProb1, editLen, pd, pi, μ]
      have hident : (1 - ρ) * (-(ρ * (2 - u))) ^ 2 +
          (1 - (1 - ρ) - ρ * (1 - u)) * (1 - ρ * (2 - u)) ^ 2 +
          ρ * (1 - u) * (2 - ρ * (2 - u)) ^ 2 =
          ρ * (4 - 3 * u) - (ρ * (2 - u)) ^ 2 := by ring
      nlinarith [sq_nonneg (ρ * (2 - u))]
    have hpt : ∀ e : Edit, Real.exp (h * ((editLen e : ℝ) - μ)) ≤
        1 + h * ((editLen e : ℝ) - μ) + (h * ((editLen e : ℝ) - μ)) ^ 2 := by
      intro e
      refine exp_le_one_add_add_sq ?_
      rw [abs_mul]
      have hle2 : |(editLen e : ℝ) - μ| ≤ 2 := by
        have hμ0 : 0 ≤ μ := by dsimp only [μ]; nlinarith
        have hμ2 : μ ≤ 2 := by dsimp only [μ]; nlinarith
        cases e <;> simp only [editLen, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
          rw [abs_le] <;> constructor <;> linarith
      have := mul_le_mul hh hle2 (abs_nonneg _) (by norm_num)
      linarith
    calc ∑ e : Edit, editProb1 pd pi e * Real.exp (h * ((editLen e : ℝ) - μ))
        ≤ ∑ e : Edit, editProb1 pd pi e * (1 + h * ((editLen e : ℝ) - μ) + (h * ((editLen e : ℝ) - μ)) ^ 2) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hpt e) (editProb1_nonneg hpd hpi hp e)
      _ = (∑ e : Edit, editProb1 pd pi e) +
          h * (∑ e : Edit, editProb1 pd pi e * ((editLen e : ℝ) - μ)) +
          h ^ 2 * (∑ e : Edit, editProb1 pd pi e * ((editLen e : ℝ) - μ) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_one, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun e _ => by ring
          · refine Finset.sum_congr rfl fun e _ => by ring
      _ ≤ 1 + 0 + h ^ 2 * (4 * ρ) := by
          rw [editProb1_sum_one, hmean, mul_zero]
          linarith [mul_le_mul_of_nonneg_left hvar_le (sq_nonneg h)]
      _ = 1 + 4 * ρ * h ^ 2 := by ring
      _ ≤ Real.exp (4 * ρ * h ^ 2) := by linarith [Real.add_one_le_exp (4 * ρ * h ^ 2)]
  -- Factor the expectation over `Fin n → Edit` using `Fintype.prod_sum`!
  have hfac : (∑ e : Fin n → Edit,
      (editDist pd pi hpd hpi hp n).pmf e *
        Real.exp (h * ((partialOutLen t e : ℝ) - μ * (t : ℝ)))) =
      ∏ i : Fin n, ∑ a : Edit, editProb1 pd pi a *
        (if i.1 < t then Real.exp (h * ((editLen a : ℝ) - μ)) else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [editDist, iidDist, editDist1]
    have hcard_t : (Finset.univ.filter (fun i : Fin n => i.1 < t)).card = t := by
      have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < t)).card = (Finset.range t).card :=
        Finset.card_bij (fun i _ => i.1)
          (fun i hi => by rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) htn⟩,
            by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hexp_prod : Real.exp (h * ((partialOutLen t e : ℝ) - μ * (t : ℝ))) =
        ∏ i : Fin n, (if i.1 < t then Real.exp (h * ((editLen (e i) : ℝ) - μ)) else 1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i => i.1 < t)]
      have hnot : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < t),
          if i.1 < t then Real.exp (h * ((editLen (e i) : ℝ) - μ)) else 1) = 1 :=
        Finset.prod_eq_one fun i hi => by rw [Finset.mem_filter] at hi; rw [if_neg hi.2]
      rw [hnot, mul_one]
      have hyes : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < t),
          if i.1 < t then Real.exp (h * ((editLen (e i) : ℝ) - μ)) else 1) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < t), Real.exp (h * ((editLen (e i) : ℝ) - μ)) :=
        Finset.prod_congr rfl fun i hi => by rw [Finset.mem_filter] at hi; rw [if_pos hi.2]
      rw [hyes, ← Real.exp_sum]
      congr 1
      unfold partialOutLen; push_cast
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hcard_t, nsmul_eq_mul]; ring
    rw [hexp_prod, ← Finset.prod_mul_distrib]
  rw [hfac]
  calc ∏ i : Fin n, (∑ a : Edit, editProb1 pd pi a *
          (if i.1 < t then Real.exp (h * ((editLen a : ℝ) - μ)) else 1))
      ≤ ∏ _i : Fin n, Real.exp (4 * ρ * h ^ 2) := by
        have hprod_le : ∀ (s : Finset (Fin n)),
            (∏ i ∈ s, ∑ a : Edit, editProb1 pd pi a *
              (if i.1 < t then Real.exp (h * ((editLen a : ℝ) - μ)) else 1)) ≤
            ∏ _i ∈ s, Real.exp (4 * ρ * h ^ 2) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hjs ih =>
            rw [Finset.prod_insert hjs, Finset.prod_insert hjs]
            have hj_nn : 0 ≤ ∑ a : Edit, editProb1 pd pi a *
                (if j.1 < t then Real.exp (h * ((editLen a : ℝ) - μ)) else 1) :=
              Finset.sum_nonneg fun a _ =>
                mul_nonneg (editProb1_nonneg hpd hpi hp a) (by by_cases hj : j.1 < t <;> simp [hj, Real.exp_nonneg])
            have hj_le : (∑ a : Edit, editProb1 pd pi a *
                (if j.1 < t then Real.exp (h * ((editLen a : ℝ) - μ)) else 1)) ≤
                Real.exp (4 * ρ * h ^ 2) := by
              by_cases hj : j.1 < t
              · simp only [hj, ite_true]; exact h1_mgf
              · simp only [hj, ite_false, mul_one, editProb1_sum_one]
                exact Real.one_le_exp (by positivity)
            exact mul_le_mul hj_le ih (Finset.prod_nonneg fun i _ =>
              Finset.sum_nonneg fun a _ =>
                mul_nonneg (editProb1_nonneg hpd hpi hp a) (by by_cases hi : i.1 < t <;> simp [hi, Real.exp_nonneg]))
              (Real.exp_nonneg _)
        exact hprod_le Finset.univ
    _ = Real.exp (4 * ρ * (n : ℝ) * h ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1; ring

/-- Two-sided Chernoff tail bound from `editLen_mgf_bound`:
for `D ≥ 0` with `D ≤ 4 * ρ * n` and `t ≤ n`,
`Pr(|T_t - μ * t| > D) ≤ 2 * exp(-D^2 / (16 * ρ * n))`. -/
theorem editLen_chernoff_tail {ρ u : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {n t : ℕ} (htn : t ≤ n) (hn : 1 ≤ n) {D : ℝ} (hD0 : 0 ≤ D) (hD_le : D ≤ 4 * ρ * (n : ℝ)) :
    let pd : ℝ := 1 - ρ
    let pi : ℝ := ρ * (1 - u)
    let μ : ℝ := ρ * (2 - u)
    (∑ e ∈ Finset.univ.filter (fun e : Fin n → Edit => D < |(partialOutLen t e : ℝ) - μ * (t : ℝ)|),
      (editDist pd pi (by linarith) (by nlinarith) (by nlinarith) n).pmf e) ≤
      2 * Real.exp (-(D ^ 2) / (16 * ρ * (n : ℝ))) := by
  intro pd pi μ
  have hpd : 0 ≤ pd := by dsimp only [pd]; linarith
  have hpi : 0 ≤ pi := by dsimp only [pi]; nlinarith
  have hp : pd + pi ≤ 1 := by dsimp only [pd, pi]; nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set h0 : ℝ := D / (8 * ρ * (n : ℝ))
  have hh0_nn : 0 ≤ h0 := by dsimp only [h0]; positivity
  have hh0_le : h0 ≤ 1 / 2 := by
    dsimp only [h0]; rw [div_le_iff₀ (by positivity)]; linarith
  -- Upper tail `T_t - μ t > D` via Markov at `+h0`, lower tail `-(T_t - μ t) > D` via Markov at `-h0`
  have h_one_side : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      (∑ e ∈ Finset.univ.filter (fun e : Fin n → Edit => D < s * ((partialOutLen t e : ℝ) - μ * (t : ℝ))),
        (editDist pd pi hpd hpi hp n).pmf e) ≤ Real.exp (-(D ^ 2) / (16 * ρ * (n : ℝ))) := by
    intro s hs
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hmgf := editLen_mgf_bound hρ0 hρ1 hu0 hu1 htn (h := s * h0) (by
      rw [abs_mul, habs_s, one_mul, abs_of_nonneg hh0_nn]; exact hh0_le)
    have hsq_s : (s * h0) ^ 2 = h0 ^ 2 := by
      rw [mul_pow]; rcases hs with rfl | rfl <;> norm_num
    rw [hsq_s] at hmgf
    have hmarkov : Real.exp (h0 * D) *
        (∑ e ∈ Finset.univ.filter (fun e : Fin n → Edit => D < s * ((partialOutLen t e : ℝ) - μ * (t : ℝ))),
          (editDist pd pi hpd hpi hp n).pmf e) ≤ Real.exp (4 * ρ * (n : ℝ) * h0 ^ 2) := by
      rw [Finset.mul_sum]
      calc ∑ e ∈ Finset.univ.filter (fun e : Fin n → Edit => D < s * ((partialOutLen t e : ℝ) - μ * (t : ℝ))),
              Real.exp (h0 * D) * (editDist pd pi hpd hpi hp n).pmf e
          ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin n → Edit => D < s * ((partialOutLen t e : ℝ) - μ * (t : ℝ))),
              (editDist pd pi hpd hpi hp n).pmf e * Real.exp ((s * h0) * ((partialOutLen t e : ℝ) - μ * (t : ℝ))) := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [Finset.mem_filter] at he
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ((editDist pd pi hpd hpi hp n).nonneg e)
            have : h0 * D ≤ h0 * (s * ((partialOutLen t e : ℝ) - μ * (t : ℝ))) :=
              mul_le_mul_of_nonneg_left (le_of_lt he.2) hh0_nn
            linarith [show (s * h0) * ((partialOutLen t e : ℝ) - μ * (t : ℝ)) =
              h0 * (s * ((partialOutLen t e : ℝ) - μ * (t : ℝ))) by ring]
        _ ≤ ∑ e : Fin n → Edit,
              (editDist pd pi hpd hpi hp n).pmf e * Real.exp ((s * h0) * ((partialOutLen t e : ℝ) - μ * (t : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun e _ _ => mul_nonneg ((editDist pd pi hpd hpi hp n).nonneg e) (Real.exp_nonneg _))
        _ ≤ Real.exp (4 * ρ * (n : ℝ) * h0 ^ 2) := hmgf
    have hdiv := (le_div_iff₀' (Real.exp_pos (h0 * D))).mpr hmarkov
    rw [← Real.exp_sub] at hdiv
    have hexp_eq : 4 * ρ * (n : ℝ) * h0 ^ 2 - h0 * D = -(D ^ 2) / (16 * ρ * (n : ℝ)) := by
      dsimp only [h0]
      have hne : ρ * (n : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [hexp_eq] at hdiv
    exact hdiv
  have hsub : Finset.univ.filter (fun e : Fin n → Edit => D < |(partialOutLen t e : ℝ) - μ * (t : ℝ)|) ⊆
      Finset.univ.filter (fun e : Fin n → Edit => D < 1 * ((partialOutLen t e : ℝ) - μ * (t : ℝ))) ∪
      Finset.univ.filter (fun e : Fin n → Edit => D < (-1) * ((partialOutLen t e : ℝ) - μ * (t : ℝ))) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    rcases lt_abs.mp he with h | h
    · left; linarith
    · right; linarith
  calc ∑ e ∈ Finset.univ.filter (fun e : Fin n → Edit => D < |(partialOutLen t e : ℝ) - μ * (t : ℝ)|),
          (editDist pd pi hpd hpi hp n).pmf e
      ≤ ∑ e ∈ (Finset.univ.filter (fun e : Fin n → Edit => D < 1 * ((partialOutLen t e : ℝ) - μ * (t : ℝ))) ∪
               Finset.univ.filter (fun e : Fin n → Edit => D < (-1) * ((partialOutLen t e : ℝ) - μ * (t : ℝ)))),
          (editDist pd pi hpd hpi hp n).pmf e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => (editDist pd pi hpd hpi hp n).nonneg e)
    _ ≤ (∑ e ∈ Finset.univ.filter (fun e : Fin n → Edit => D < 1 * ((partialOutLen t e : ℝ) - μ * (t : ℝ))),
          (editDist pd pi hpd hpi hp n).pmf e) +
        (∑ e ∈ Finset.univ.filter (fun e : Fin n → Edit => D < (-1) * ((partialOutLen t e : ℝ) - μ * (t : ℝ))),
          (editDist pd pi hpd hpi hp n).pmf e) := by
        have h := Finset.sum_union_inter
          (s₁ := Finset.univ.filter (fun e : Fin n → Edit => D < 1 * ((partialOutLen t e : ℝ) - μ * (t : ℝ))))
          (s₂ := Finset.univ.filter (fun e : Fin n → Edit => D < (-1) * ((partialOutLen t e : ℝ) - μ * (t : ℝ))))
          (f := fun e => (editDist pd pi hpd hpi hp n).pmf e)
        have hinter : 0 ≤ ∑ e ∈ (Finset.univ.filter (fun e : Fin n → Edit => D < 1 * ((partialOutLen t e : ℝ) - μ * (t : ℝ))) ∩
            Finset.univ.filter (fun e : Fin n → Edit => D < (-1) * ((partialOutLen t e : ℝ) - μ * (t : ℝ)))),
            (editDist pd pi hpd hpi hp n).pmf e :=
          Finset.sum_nonneg fun e _ => (editDist pd pi hpd hpi hp n).nonneg e
        linarith
    _ ≤ Real.exp (-(D ^ 2) / (16 * ρ * (n : ℝ))) + Real.exp (-(D ^ 2) / (16 * ρ * (n : ℝ))) :=
        add_le_add (h_one_side 1 (Or.inl rfl)) (h_one_side (-1) (Or.inr rfl))
    _ = 2 * Real.exp (-(D ^ 2) / (16 * ρ * (n : ℝ))) := by ring

/-! ### 3. Block-Repetition Code, Window Sign-Sum, and Conditional Moment Identities -/

/-- Block-repetition encoder: repeats `z j` across block `j` of length `ℓ`. -/
def repEnc (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (z : Fin m → Bool) : Fin (m * ℓ) → Bool :=
  fun i => z ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm m ℓ))⟩

/-- Deterministic sign-sum over 0-based output window `[a, b)` of `y : OutType n`
(padding missing indices with `0`). -/
def winSignSum {n : ℕ} (a b : ℕ) (y : OutType n) : ℝ :=
  ∑ t ∈ Finset.Ico a b,
    if ht : t < y.1.1 then boolSign (y.2 ⟨t, ht⟩) else 0

/-- Given a fixed edit vector `e : Fin (m * ℓ) → Edit` and window `[a, b)`,
number of kept bits from block `i : Fin m` whose output index falls in `[a, b)`. -/
def keptInWin (m ℓ : ℕ) (a b : ℕ) (e : Fin (m * ℓ) → Edit) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun k : Fin (m * ℓ) =>
    k.1 / ℓ = i.1 ∧ e k = Edit.K ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b)).card

/-- Given a fixed edit vector `e : Fin (m * ℓ) → Edit` and window `[a, b)`,
number of replacement bits whose output index falls in `[a, b)`. -/
def replInWin (m ℓ : ℕ) (a b : ℕ) (e : Fin (m * ℓ) → Edit) : ℕ :=
  (Finset.univ.filter (fun k : Fin (m * ℓ) =>
    e k = Edit.I ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b)).card +
  (Finset.univ.filter (fun k : Fin (m * ℓ) =>
    e k = Edit.I ∧ a ≤ partialOutLen k.1 e + 1 ∧ partialOutLen k.1 e + 1 < b)).card

/-- Key structural lemma: `winSignSum a b (idsOut x e r)` equals the sum of `boolSign (x k)`
for kept positions landing in `[a, b)` plus `boolSign (r k).1 / (r k).2` for replacement bits landing in `[a, b)`! -/
lemma winSignSum_idsOut {n : ℕ} (a b : ℕ) (x : Fin n → Bool) (e : Fin n → Edit)
    (r : Fin n → Bool × Bool) :
    winSignSum a b (idsOut x e r) =
      (∑ k : Fin n, if e k = Edit.K ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b
        then boolSign (x k) else 0) +
      (∑ k : Fin n,
        ((if e k = Edit.I ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b
          then boolSign (r k).1 else 0) +
         (if e k = Edit.I ∧ a ≤ partialOutLen k.1 e + 1 ∧ partialOutLen k.1 e + 1 < b
          then boolSign (r k).2 else 0))) := by
  -- Prove by induction on `n` for arbitrary `a, b`!
  -- Actually, generalize `winSignSum` to `List Bool`:
  -- `listWinSum a b ys := ∑ t ∈ Finset.Ico a b, if ht : t < ys.length then boolSign (ys.get ⟨t, ht⟩) else 0`.
  -- Then `listWinSum a b (u ++ v) = listWinSum a b u + listWinSum (a - u.length) (b - u.length) v`?
  -- Wait: if `a < u.length ≤ b`, `a - u.length = 0` and `b - u.length` works too!
  -- Even cleaner: `listWinSum_shift (off : ℕ) (ys : List Bool) := ∑ t ∈ Finset.range ys.length, if a ≤ off + t ∧ off + t < b then boolSign (ys[t]) else 0`!
  -- That is IDENTICAL to `listWinSum a b (prefix ++ ys)` on the `ys` slice AND satisfies
  -- `listWinSum_shift off (u ++ v) = listWinSum_shift off u + listWinSum_shift (off + u.length) v` with ZERO subtraction!!
  let listWinShift : ℕ → List Bool → ℝ := fun off ys =>
    ∑ t : Fin ys.length, if a ≤ off + t.1 ∧ off + t.1 < b then boolSign (ys.get t) else 0
  have hshift_append : ∀ (off : ℕ) (u v : List Bool),
      listWinShift off (u ++ v) = listWinShift off u + listWinShift (off + u.length) v := by
    intro off u v
    dsimp only [listWinShift]
    -- Split `Fin (u ++ v).length` via `Fin.addCases` (i.e. `finCongr` + `Fin.sum_univ_add`)!
    let e_fin : Fin (u.length + v.length) ≃ Fin (u ++ v).length := finCongr (List.length_append).symm
    rw [← Equiv.sum_comp e_fin, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hget : (u ++ v).get (e_fin (Fin.castAdd v.length t)) = u.get t := by
        simp only [List.get_eq_getElem, e_fin, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        exact List.getElem_append_left t.isLt
      have hval : (e_fin (Fin.castAdd v.length t)).1 = t.1 := rfl
      rw [hval, hget]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hget : (u ++ v).get (e_fin (Fin.natAdd u.length t)) = v.get t := by
        simp only [List.get_eq_getElem, e_fin, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have hval : (e_fin (Fin.natAdd u.length t)).1 = u.length + t.1 := rfl
      simp only [hval, hget, add_assoc]
  -- Now prove `winSignSum a b (idsOut x e r) = listWinShift 0 (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r))`!
  have hwin_eq : winSignSum a b (idsOut x e r) =
      listWinShift 0 (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)) := by
    unfold winSignSum; dsimp only [listWinShift]
    set ys := idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico a b) (fun t => t < (idsOut x e r).1.1)]
    have hzero : (∑ t ∈ (Finset.Ico a b).filter (fun t => ¬ t < (idsOut x e r).1.1),
        if ht : t < (idsOut x e r).1.1 then boolSign ((idsOut x e r).2 ⟨t, ht⟩) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => dif_neg (Finset.mem_filter.mp ht).2
    rw [hzero, add_zero]
    rw [← Finset.sum_filter (p := fun t : Fin ys.length => a ≤ 0 + t.1 ∧ 0 + t.1 < b)]
    refine Finset.sum_bij (fun t ht => ⟨t, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      rw [Finset.mem_Ico] at ht
      exact ⟨Finset.mem_univ _, by simp [ht.1.1], by simp [ht.1.2]⟩
    · intro t₁ _ t₂ _ h
      exact congrArg Fin.val h
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨t.1, ?_, by ext; rfl⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, t.isLt⟩
    · intro t ht
      have hlt : t < (idsOut x e r).1.1 := (Finset.mem_filter.mp ht).2
      rw [dif_pos hlt]
      rfl
  rw [hwin_eq]
  -- Prove by induction on `n` for arbitrary `off : ℕ`!
  have hgen : ∀ (n : ℕ) (off : ℕ) (x : Fin n → Bool) (e : Fin n → Edit) (r : Fin n → Bool × Bool),
      listWinShift off (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)) =
        (∑ k : Fin n, if e k = Edit.K ∧ a ≤ off + partialOutLen k.1 e ∧ off + partialOutLen k.1 e < b
          then boolSign (x k) else 0) +
        (∑ k : Fin n,
          ((if e k = Edit.I ∧ a ≤ off + partialOutLen k.1 e ∧ off + partialOutLen k.1 e < b
            then boolSign (r k).1 else 0) +
           (if e k = Edit.I ∧ a ≤ off + partialOutLen k.1 e + 1 ∧ off + partialOutLen k.1 e + 1 < b
            then boolSign (r k).2 else 0))) := by
    intro n
    induction n with
    | zero =>
      intro off x e r
      simp [listWinShift, idsOutList]
    | succ n ih =>
      intro off x e r
      simp only [List.ofFn_succ, idsOutList]
      rw [hshift_append, editOut_length, ih (off + editLen (e 0)) (fun i => x i.succ)
        (fun i => e i.succ) (fun i => r i.succ)]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      -- First handle `partialOutLen 0 e = 0` and `partialOutLen (k.succ.1) e = editLen (e 0) + partialOutLen k.1 (e ∘ Fin.succ)`!
      have hp0 : partialOutLen 0 e = 0 := by
        unfold partialOutLen
        have hempty : Finset.univ.filter (fun i : Fin (n + 1) => i.1 < 0) = ∅ := by
          ext i; simp
        rw [hempty, Finset.sum_empty]
      have hpsucc : ∀ k : Fin n,
          partialOutLen k.succ.1 e = editLen (e 0) + partialOutLen k.1 (fun i => e i.succ) := by
        intro k
        unfold partialOutLen
        rw [Finset.sum_filter, Fin.sum_univ_succ]
        have h0 : (0 : Fin (n + 1)).1 < k.succ.1 := Nat.zero_lt_succ k.1
        rw [if_pos h0, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : (i.succ.1 < k.succ.1) ↔ (i.1 < k.1) := Nat.succ_lt_succ_iff
        simp only [hiff]
      have hhead : listWinShift off (editOut (x 0) (e 0) (r 0)) =
          (if e 0 = Edit.K ∧ a ≤ off + partialOutLen 0 e ∧ off + partialOutLen 0 e < b
            then boolSign (x 0) else 0) +
          ((if e 0 = Edit.I ∧ a ≤ off + partialOutLen 0 e ∧ off + partialOutLen 0 e < b
            then boolSign (r 0).1 else 0) +
           (if e 0 = Edit.I ∧ a ≤ off + partialOutLen 0 e + 1 ∧ off + partialOutLen 0 e + 1 < b
            then boolSign (r 0).2 else 0)) := by
        rw [hp0, add_zero]
        dsimp only [listWinShift]
        cases h : e 0 with
        | D =>
          simp only [editOut, reduceCtorEq, false_and, ite_false, add_zero]
          exact Finset.sum_eq_zero fun t _ => Fin.elim0 t
        | K =>
          simp only [editOut, true_and, reduceCtorEq, false_and, ite_false, add_zero]
          change (∑ t : Fin 1, if a ≤ off + t.1 ∧ off + t.1 < b then boolSign ([x 0].get t) else 0) = _
          rw [Fin.sum_univ_one]
          simp
        | I =>
          simp only [editOut, reduceCtorEq, false_and, ite_false, true_and, zero_add]
          change (∑ t : Fin 2, if a ≤ off + t.1 ∧ off + t.1 < b then boolSign ([(r 0).1, (r 0).2].get t) else 0) = _
          rw [Fin.sum_univ_two]
          simp
      rw [hhead]
      have htail1 : (∑ k : Fin n,
          if e k.succ = Edit.K ∧ a ≤ off + editLen (e 0) + partialOutLen k.1 (fun i => e i.succ) ∧
              off + editLen (e 0) + partialOutLen k.1 (fun i => e i.succ) < b
            then boolSign (x k.succ) else 0) =
          ∑ k : Fin n,
          if e k.succ = Edit.K ∧ a ≤ off + partialOutLen k.succ.1 e ∧
              off + partialOutLen k.succ.1 e < b
            then boolSign (x k.succ) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [add_assoc, ← hpsucc k]
      have htail2 : (∑ k : Fin n,
          ((if e k.succ = Edit.I ∧ a ≤ off + editLen (e 0) + partialOutLen k.1 (fun i => e i.succ) ∧
              off + editLen (e 0) + partialOutLen k.1 (fun i => e i.succ) < b
            then boolSign (r k.succ).1 else 0) +
           (if e k.succ = Edit.I ∧ a ≤ off + editLen (e 0) + partialOutLen k.1 (fun i => e i.succ) + 1 ∧
              off + editLen (e 0) + partialOutLen k.1 (fun i => e i.succ) + 1 < b
            then boolSign (r k.succ).2 else 0))) =
          ∑ k : Fin n,
          ((if e k.succ = Edit.I ∧ a ≤ off + partialOutLen k.succ.1 e ∧
              off + partialOutLen k.succ.1 e < b
            then boolSign (r k.succ).1 else 0) +
           (if e k.succ = Edit.I ∧ a ≤ off + partialOutLen k.succ.1 e + 1 ∧
              off + partialOutLen k.succ.1 e + 1 < b
            then boolSign (r k.succ).2 else 0)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : off + editLen (e 0) + partialOutLen k.1 (fun i => e i.succ) = off + partialOutLen k.succ.1 e := by
          rw [add_assoc, ← hpsucc k]
        simp only [h1]
      rw [htail1, htail2]
      simp only [Fin.val_zero]
      exact add_add_add_comm _ _ _ _
  simpa only [zero_add] using hgen n 0 x e r

/-- Rewrite the kept-bit contribution of `repEnc m ℓ hℓ z` in terms of `keptInWin`:
for fixed `e`, `∑_k [k kept in [a,b)] * boolSign (repEnc z k) = ∑_i keptInWin m ℓ a b e i * boolSign (z i)`. -/
lemma kept_sum_repEnc (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ) (z : Fin m → Bool)
    (e : Fin (m * ℓ) → Edit) :
    (∑ k : Fin (m * ℓ), if e k = Edit.K ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b
      then boolSign (repEnc m ℓ hℓ z k) else 0) =
      ∑ i : Fin m, (keptInWin m ℓ a b e i : ℝ) * boolSign (z i) := by
  have hpart : ∀ k : Fin (m * ℓ),
      (if e k = Edit.K ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b
        then boolSign (repEnc m ℓ hℓ z k) else 0) =
      ∑ i : Fin m, if k.1 / ℓ = i.1 ∧ e k = Edit.K ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b
        then boolSign (z i) else 0 := by
    intro k
    let i0 : Fin m := ⟨k.1 / ℓ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm m ℓ))⟩
    rw [Finset.sum_eq_single i0]
    · simp only [i0, repEnc, true_and]
    · intro i _ hne
      have hne_val : k.1 / ℓ ≠ i.1 := fun h => hne (Fin.ext h.symm)
      simp [hne_val]
    · intro h; exact absurd (Finset.mem_univ i0) h
  simp_rw [hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold keptInWin
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Uniform average of `boolSign (z i)` over `z : Fin m → Bool` is `0`. -/
lemma uniform_avg_boolSign {m : ℕ} (i : Fin m) :
    ∑ z : Fin m → Bool, (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z * boolSign (z i) = 0 := by
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  simp only [ProbDist.uniform, hcard, ← Finset.mul_sum]
  suffices h0 : ∑ z : Fin m → Bool, boolSign (z i) = 0 by rw [h0, mul_zero]
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun z => Function.update z i (!(z i))
      invFun := fun z => Function.update z i (!(z i))
      left_inv := fun z => by ext k; by_cases hk : k = i <;> simp [Function.update, hk]
      right_inv := fun z => by ext k; by_cases hk : k = i <;> simp [Function.update, hk] }
  have hflip := Equiv.sum_comp flip (fun z : Fin m → Bool => boolSign (z i))
  have hneg : ∀ z : Fin m → Bool, boolSign (flip z i) = -boolSign (z i) := by
    intro z; simp only [flip, Equiv.coe_fn_mk, Function.update_self]
    cases z i <;> simp [boolSign]
  simp_rw [hneg, Finset.sum_neg_distrib] at hflip
  linarith

/-- Uniform average of `boolSign (z i) * boolSign (z j)` over `z : Fin m → Bool` is `δ_{i,j}`. -/
lemma uniform_avg_boolSign_mul {m : ℕ} (i j : Fin m) :
    ∑ z : Fin m → Bool, (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z *
      (boolSign (z i) * boolSign (z j)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hsq : ∀ z : Fin m → Bool, boolSign (z i) * boolSign (z i) = 1 := fun z => by
      cases z i <;> simp [boolSign]
    simp_rw [hsq, mul_one, ProbDist.sum_one]
  · rw [if_neg hij]
    have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
    simp only [ProbDist.uniform, hcard, ← Finset.mul_sum]
    suffices h0 : ∑ z : Fin m → Bool, boolSign (z i) * boolSign (z j) = 0 by rw [h0, mul_zero]
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun z => Function.update z i (!(z i))
        invFun := fun z => Function.update z i (!(z i))
        left_inv := fun z => by ext k; by_cases hk : k = i <;> simp [Function.update, hk]
        right_inv := fun z => by ext k; by_cases hk : k = i <;> simp [Function.update, hk] }
    have hflip := Equiv.sum_comp flip (fun z : Fin m → Bool => boolSign (z i) * boolSign (z j))
    have hneg : ∀ z : Fin m → Bool, boolSign (flip z i) * boolSign (flip z j) = -(boolSign (z i) * boolSign (z j)) := by
      intro z
      simp only [flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne (Ne.symm hij)]
      cases z i <;> cases z j <;> simp [boolSign]
    simp_rw [hneg, Finset.sum_neg_distrib] at hflip
    linarith

lemma replDist_eq_iidDist (n : ℕ) :
    replDist n = iidDist (ProbDist.uniform : ProbDist (Bool × Bool)) n := by
  apply probDist_ext; intro r
  rw [replDist_pmf]
  dsimp only [iidDist, ProbDist.uniform]
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
  norm_num

/-- Uniform average of `boolSign (r k).1` or `boolSign (r k).2` over `replDist n` is `0`. -/
lemma replDist_avg_boolSign_fst {n : ℕ} (k : Fin n) :
    ∑ r : Fin n → Bool × Bool, (replDist n).pmf r * boolSign (r k).1 = 0 := by
  rw [replDist_eq_iidDist, iidDist_sum_coord (ProbDist.uniform : ProbDist (Bool × Bool)) (fun p => boolSign p.1) k]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  norm_num [ProbDist.uniform, boolSign]

lemma replDist_avg_boolSign_snd {n : ℕ} (k : Fin n) :
    ∑ r : Fin n → Bool × Bool, (replDist n).pmf r * boolSign (r k).2 = 0 := by
  rw [replDist_eq_iidDist, iidDist_sum_coord (ProbDist.uniform : ProbDist (Bool × Bool)) (fun p => boolSign p.2) k]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  norm_num [ProbDist.uniform, boolSign]

/-- Uniform average of `boolSign (r k).1 * boolSign (r k).2` over `replDist n` is `0`. -/
lemma replDist_avg_boolSign_fst_snd {n : ℕ} (k : Fin n) :
    ∑ r : Fin n → Bool × Bool, (replDist n).pmf r * (boolSign (r k).1 * boolSign (r k).2) = 0 := by
  rw [replDist_eq_iidDist, iidDist_sum_coord (ProbDist.uniform : ProbDist (Bool × Bool))
    (fun p => boolSign p.1 * boolSign p.2) k]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  norm_num [ProbDist.uniform, boolSign]

/-- Uniform average of `(∑_k (c1 k * boolSign (r k).1 + c2 k * boolSign (r k).2))` over `replDist n` is `0`. -/
lemma replDist_avg_lin {n : ℕ} (c1 c2 : Fin n → ℝ) :
    ∑ r : Fin n → Bool × Bool, (replDist n).pmf r *
      (∑ k : Fin n, (c1 k * boolSign (r k).1 + c2 k * boolSign (r k).2)) = 0 := by
  simp_rw [Finset.mul_sum, mul_add]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ r : Fin n → Bool × Bool, (replDist n).pmf r * (c1 k * boolSign (r k).1) = 0 := by
    have : ∀ r, (replDist n).pmf r * (c1 k * boolSign (r k).1) =
        c1 k * ((replDist n).pmf r * boolSign (r k).1) := fun r => by ring
    simp_rw [this, ← Finset.mul_sum, replDist_avg_boolSign_fst, mul_zero]
  have h2 : ∑ r : Fin n → Bool × Bool, (replDist n).pmf r * (c2 k * boolSign (r k).2) = 0 := by
    have : ∀ r, (replDist n).pmf r * (c2 k * boolSign (r k).2) =
        c2 k * ((replDist n).pmf r * boolSign (r k).2) := fun r => by ring
    simp_rw [this, ← Finset.mul_sum, replDist_avg_boolSign_snd, mul_zero]
  rw [h1, h2, add_zero]

/-- Uniform average of `(∑_k (c1 k * boolSign (r k).1 + c2 k * boolSign (r k).2))^2` over `replDist n`
is `∑_k (c1 k^2 + c2 k^2)`. -/
lemma replDist_avg_lin_sq {n : ℕ} (c1 c2 : Fin n → ℝ) :
    ∑ r : Fin n → Bool × Bool, (replDist n).pmf r *
      (∑ k : Fin n, (c1 k * boolSign (r k).1 + c2 k * boolSign (r k).2)) ^ 2 =
      ∑ k : Fin n, (c1 k ^ 2 + c2 k ^ 2) := by
  let g : Fin n → (Bool × Bool) → ℝ := fun k p => c1 k * boolSign p.1 + c2 k * boolSign p.2
  have hexp : ∀ r : Fin n → Bool × Bool,
      (∑ k : Fin n, g k (r k)) ^ 2 =
        ∑ k : Fin n, ∑ k' : Fin n, g k (r k) * g k' (r k') := fun r => by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  have hrew : ∀ r : Fin n → Bool × Bool,
      (replDist n).pmf r * (∑ k : Fin n, (c1 k * boolSign (r k).1 + c2 k * boolSign (r k).2)) ^ 2 =
        (replDist n).pmf r * ∑ k : Fin n, ∑ k' : Fin n, g k (r k) * g k' (r k') :=
    fun r => congrArg ((replDist n).pmf r * ·) (hexp r)
  simp_rw [hrew]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single k]
  · have hdiag : ∀ r : Fin n → Bool × Bool,
        g k (r k) * g k (r k) =
          (c1 k ^ 2 + c2 k ^ 2) + 2 * c1 k * c2 k * (boolSign (r k).1 * boolSign (r k).2) := fun r => by
      dsimp only [g]
      have h1 : boolSign (r k).1 ^ 2 = 1 := by cases (r k).1 <;> simp [boolSign]
      have h2 : boolSign (r k).2 ^ 2 = 1 := by cases (r k).2 <;> simp [boolSign]
      nlinarith
    simp_rw [hdiag, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
    have hcross : ∑ r : Fin n → Bool × Bool,
        (replDist n).pmf r * (2 * c1 k * c2 k * (boolSign (r k).1 * boolSign (r k).2)) = 0 := by
      have : ∀ r, (replDist n).pmf r * (2 * c1 k * c2 k * (boolSign (r k).1 * boolSign (r k).2)) =
          (2 * c1 k * c2 k) * ((replDist n).pmf r * (boolSign (r k).1 * boolSign (r k).2)) := fun r => by ring
      simp_rw [this, ← Finset.mul_sum, replDist_avg_boolSign_fst_snd, mul_zero]
    rw [hcross, add_zero]
  · intro k' _ hne
    have h2 := iidDist_sum_two_coords (ProbDist.uniform : ProbDist (Bool × Bool)) (g k) (g k') hne.symm
    rw [← replDist_eq_iidDist] at h2
    rw [h2]
    have hg0 : ∀ j : Fin n, ∑ p : Bool × Bool, (ProbDist.uniform : ProbDist (Bool × Bool)).pmf p * g j p = 0 := by
      intro j; dsimp only [g]
      have hcard : (Fintype.card (Bool × Bool) : ℝ) = 4 := by norm_num
      have hpmf : ∀ p : Bool × Bool, (ProbDist.uniform : ProbDist (Bool × Bool)).pmf p = 1 / 4 := fun p => by
        dsimp only [ProbDist.uniform]; rw [hcard]
      simp_rw [hpmf]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      simp only [boolSign, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [hg0 k, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Conditional cross-moment identity (Appendix C):**
For fixed edit vector `e : Fin (m * ℓ) → Edit`, averaging over uniform `z : Fin m → Bool` and `r : Fin (m * ℓ) → Bool × Bool`:
`E_{Z,R}[boolSign (Z j) * winSignSum a b (idsOut (repEnc m ℓ hℓ Z) e R)] = keptInWin m ℓ a b e j`. -/
theorem cond_cross_moment (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ) (e : Fin (m * ℓ) → Edit) (j : Fin m) :
    ∑ z : Fin m → Bool, (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z *
      (∑ r : Fin (m * ℓ) → Bool × Bool, (replDist (m * ℓ)).pmf r *
        (boolSign (z j) * winSignSum a b (idsOut (repEnc m ℓ hℓ z) e r))) =
      (keptInWin m ℓ a b e j : ℝ) := by
  let c1 : Fin (m * ℓ) → ℝ := fun k =>
    if e k = Edit.I ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b then 1 else 0
  let c2 : Fin (m * ℓ) → ℝ := fun k =>
    if e k = Edit.I ∧ a ≤ partialOutLen k.1 e + 1 ∧ partialOutLen k.1 e + 1 < b then 1 else 0
  let R_sum : (Fin (m * ℓ) → Bool × Bool) → ℝ := fun r =>
    ∑ k : Fin (m * ℓ), (c1 k * boolSign (r k).1 + c2 k * boolSign (r k).2)
  have hinner : ∀ z : Fin m → Bool,
      (∑ r : Fin (m * ℓ) → Bool × Bool, (replDist (m * ℓ)).pmf r *
        (boolSign (z j) * winSignSum a b (idsOut (repEnc m ℓ hℓ z) e r))) =
      boolSign (z j) * (∑ i : Fin m, (keptInWin m ℓ a b e i : ℝ) * boolSign (z i)) := by
    intro z
    set S := ∑ i : Fin m, (keptInWin m ℓ a b e i : ℝ) * boolSign (z i)
    have hrw : ∀ r : Fin (m * ℓ) → Bool × Bool,
        boolSign (z j) * winSignSum a b (idsOut (repEnc m ℓ hℓ z) e r) =
          boolSign (z j) * S + boolSign (z j) * R_sum r := by
      intro r
      have h1 : winSignSum a b (idsOut (repEnc m ℓ hℓ z) e r) = S + R_sum r := by
        rw [winSignSum_idsOut, kept_sum_repEnc]
        congr 1; dsimp only [R_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [c1, c2]; split_ifs <;> ring
      rw [h1, mul_add]
    simp_rw [hrw, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
    have h0 : ∑ r : Fin (m * ℓ) → Bool × Bool,
        (replDist (m * ℓ)).pmf r * (boolSign (z j) * R_sum r) = 0 := by
      have : ∀ r, (replDist (m * ℓ)).pmf r * (boolSign (z j) * R_sum r) =
          boolSign (z j) * ((replDist (m * ℓ)).pmf r * R_sum r) := fun r => by ring
      simp_rw [this, ← Finset.mul_sum]
      dsimp only [R_sum]; rw [replDist_avg_lin, mul_zero]
    rw [h0, add_zero]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin m,
      (∑ z : Fin m → Bool, (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z *
        (boolSign (z j) * ((keptInWin m ℓ a b e i : ℝ) * boolSign (z i)))) =
      if j = i then (keptInWin m ℓ a b e i : ℝ) else 0 := by
    intro i
    have : ∀ z, (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z *
        (boolSign (z j) * ((keptInWin m ℓ a b e i : ℝ) * boolSign (z i))) =
        (keptInWin m ℓ a b e i : ℝ) *
          ((ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z * (boolSign (z j) * boolSign (z i))) := fun z => by ring
    simp_rw [this, ← Finset.mul_sum, uniform_avg_boolSign_mul]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Conditional second-moment identity (Appendix C):**
For fixed edit vector `e : Fin (m * ℓ) → Edit`, averaging over uniform `z : Fin m → Bool` and `r : Fin (m * ℓ) → Bool × Bool`:
`E_{Z,R}[winSignSum^2] = replInWin m ℓ a b e + ∑_i (keptInWin m ℓ a b e i)^2`. -/
theorem cond_second_moment (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ) (e : Fin (m * ℓ) → Edit) :
    ∑ z : Fin m → Bool, (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z *
      (∑ r : Fin (m * ℓ) → Bool × Bool, (replDist (m * ℓ)).pmf r *
        (winSignSum a b (idsOut (repEnc m ℓ hℓ z) e r)) ^ 2) =
      (replInWin m ℓ a b e : ℝ) + ∑ i : Fin m, ((keptInWin m ℓ a b e i : ℝ)) ^ 2 := by
  let c1 : Fin (m * ℓ) → ℝ := fun k =>
    if e k = Edit.I ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b then 1 else 0
  let c2 : Fin (m * ℓ) → ℝ := fun k =>
    if e k = Edit.I ∧ a ≤ partialOutLen k.1 e + 1 ∧ partialOutLen k.1 e + 1 < b then 1 else 0
  have hrepl_eq : ∑ k : Fin (m * ℓ), (c1 k ^ 2 + c2 k ^ 2) = (replInWin m ℓ a b e : ℝ) := by
    unfold replInWin; push_cast
    rw [Finset.sum_add_distrib]
    congr 1
    · dsimp only [c1]
      have : ∀ k : Fin (m * ℓ),
          (if e k = Edit.I ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b then (1 : ℝ) else 0) ^ 2 =
          if e k = Edit.I ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b then 1 else 0 := fun k => by
        split_ifs <;> norm_num
      simp_rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    · dsimp only [c2]
      have : ∀ k : Fin (m * ℓ),
          (if e k = Edit.I ∧ a ≤ partialOutLen k.1 e + 1 ∧ partialOutLen k.1 e + 1 < b then (1 : ℝ) else 0) ^ 2 =
          if e k = Edit.I ∧ a ≤ partialOutLen k.1 e + 1 ∧ partialOutLen k.1 e + 1 < b then 1 else 0 := fun k => by
        split_ifs <;> norm_num
      simp_rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let R_sum : (Fin (m * ℓ) → Bool × Bool) → ℝ := fun r =>
    ∑ k : Fin (m * ℓ), (c1 k * boolSign (r k).1 + c2 k * boolSign (r k).2)
  have hinner : ∀ z : Fin m → Bool,
      (∑ r : Fin (m * ℓ) → Bool × Bool, (replDist (m * ℓ)).pmf r *
        (winSignSum a b (idsOut (repEnc m ℓ hℓ z) e r)) ^ 2) =
      (∑ i : Fin m, (keptInWin m ℓ a b e i : ℝ) * boolSign (z i)) ^ 2 + (replInWin m ℓ a b e : ℝ) := by
    intro z
    set S := ∑ i : Fin m, (keptInWin m ℓ a b e i : ℝ) * boolSign (z i)
    have hrw : ∀ r : Fin (m * ℓ) → Bool × Bool,
        (winSignSum a b (idsOut (repEnc m ℓ hℓ z) e r)) ^ 2 =
          S ^ 2 + 2 * S * R_sum r + (R_sum r) ^ 2 := by
      intro r
      have h1 : winSignSum a b (idsOut (repEnc m ℓ hℓ z) e r) = S + R_sum r := by
        rw [winSignSum_idsOut, kept_sum_repEnc]
        congr 1; dsimp only [R_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [c1, c2]; split_ifs <;> ring
      rw [h1]; ring
    simp_rw [hrw, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
    have h0 : ∑ r : Fin (m * ℓ) → Bool × Bool,
        (replDist (m * ℓ)).pmf r * (2 * S * R_sum r) = 0 := by
      have : ∀ r, (replDist (m * ℓ)).pmf r * (2 * S * R_sum r) =
          (2 * S) * ((replDist (m * ℓ)).pmf r * R_sum r) := fun r => by ring
      simp_rw [this, ← Finset.mul_sum]
      dsimp only [R_sum]; rw [replDist_avg_lin, mul_zero]
    have h2 : ∑ r : Fin (m * ℓ) → Bool × Bool, (replDist (m * ℓ)).pmf r * (R_sum r) ^ 2 =
        (replInWin m ℓ a b e : ℝ) := by
      dsimp only [R_sum]; rw [replDist_avg_lin_sq, hrepl_eq]
    rw [h0, add_zero, h2]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
  rw [add_comm]
  congr 1
  have hexp : ∀ z : Fin m → Bool,
      (∑ i : Fin m, (keptInWin m ℓ a b e i : ℝ) * boolSign (z i)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m,
          ((keptInWin m ℓ a b e i : ℝ) * (keptInWin m ℓ a b e j : ℝ)) * (boolSign (z i) * boolSign (z j)) := by
    intro z; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin m,
      (∑ z : Fin m → Bool, (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z *
        (((keptInWin m ℓ a b e i : ℝ) * (keptInWin m ℓ a b e j : ℝ)) * (boolSign (z i) * boolSign (z j)))) =
      if i = j then ((keptInWin m ℓ a b e i : ℝ)) ^ 2 else 0 := by
    intro j
    have : ∀ z, (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z *
        (((keptInWin m ℓ a b e i : ℝ) * (keptInWin m ℓ a b e j : ℝ)) * (boolSign (z i) * boolSign (z j))) =
        ((keptInWin m ℓ a b e i : ℝ) * (keptInWin m ℓ a b e j : ℝ)) *
          ((ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z * (boolSign (z i) * boolSign (z j))) := fun z => by ring
    simp_rw [this, ← Finset.mul_sum, uniform_avg_boolSign_mul]
    split_ifs with hij
    · subst hij; ring
    · ring
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ### 4. Chain Rule / Subadditivity for Block-Repetition Mutual Information -/

lemma shannonEntropy_map_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (P : ProbDist α) :
    shannonEntropy (P.map f) = shannonEntropy P := by
  unfold shannonEntropy
  have h1 : ∀ y : β, negPLogP ((P.map f).pmf y) =
      if h : ∃ x, f x = y then negPLogP (P.pmf h.choose) else 0 := by
    intro y
    by_cases h : ∃ x, f x = y
    · rw [dif_pos h]
      congr 1
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single h.choose]
      · rw [if_pos h.choose_spec]
      · intro x _ hne; rw [if_neg (fun hx => hne (hf (hx.trans h.choose_spec.symm)))]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dif_neg h]
      have h0 : (P.map f).pmf y = 0 := by
        simp only [ProbDist.map]
        exact Finset.sum_eq_zero fun x _ => if_neg (fun hx => h ⟨x, hx⟩)
      rw [h0, negPLogP_zero]
  simp_rw [h1]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset β) (fun y => ∃ x, f x = y)]
  have hzero : (∑ y ∈ Finset.univ.filter (fun y : β => ¬ ∃ x, f x = y),
      if h : ∃ x, f x = y then negPLogP (P.pmf h.choose) else 0) = 0 :=
    Finset.sum_eq_zero fun y hy => dif_neg (Finset.mem_filter.mp hy).2
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · intro x _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, ⟨x, rfl⟩⟩
  · intro x₁ _ x₂ _ h; exact hf h
  · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨hy.2.choose, Finset.mem_univ _, hy.2.choose_spec⟩
  · intro x _
    have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
    rw [dif_pos hex, hf hex.choose_spec]

/-- Conditional entropy subadditivity: `H(A, B | Y) ≤ H(A | Y) + H(B | Y)`. -/
lemma condEntropy_prod_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Q : ProbDist ((α × β) × γ)) :
    condEntropy Q ≤
      condEntropy (Q.map (fun p => (p.1.1, p.2))) +
      condEntropy (Q.map (fun p => (p.1.2, p.2))) := by
  let P : ProbDist (α × β × γ) := Q.map (fun p => (p.1.1, p.1.2, p.2))
  have hcmi := condMutualInfo_nonneg P
  have hP_eq : shannonEntropy P = shannonEntropy Q := by
    let e : (α × β) × γ ≃ α × β × γ := Equiv.prodAssoc α β γ
    exact shannonEntropy_map_equiv e Q
  have h13 : P.map (fun t => (t.1, t.2.2)) = Q.map (fun p => (p.1.1, p.2)) := by
    dsimp only [P]; rw [map_comp_eq]; rfl
  have h23 : P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun p => (p.1.2, p.2)) := by
    dsimp only [P]; rw [map_comp_eq]; rfl
  have h3 : P.map (fun t => t.2.2) = Q.snd := by
    dsimp only [P]; rw [map_comp_eq, probDist_snd_eq_map]; rfl
  have h13_snd : (Q.map (fun p => (p.1.1, p.2))).snd = Q.snd := by
    rw [probDist_snd_eq_map, map_comp_eq, probDist_snd_eq_map]; rfl
  have h23_snd : (Q.map (fun p => (p.1.2, p.2))).snd = Q.snd := by
    rw [probDist_snd_eq_map, map_comp_eq, probDist_snd_eq_map]; rfl
  unfold condMutualInfo at hcmi
  rw [hP_eq, h13, h23, h3] at hcmi
  unfold condEntropy
  rw [h13_snd, h23_snd]
  linarith

/-- Conditional entropy subadditivity over `Fin m`:
`H(Z_0, ..., Z_{m-1} | Y) ≤ ∑ j : Fin m, H(Z_j | Y)`. -/
lemma condEntropy_fin_le_sum {β : Type*} [Fintype β] [DecidableEq β] :
    ∀ (m : ℕ) (Q : ProbDist ((Fin m → Bool) × β)),
      condEntropy Q ≤ ∑ j : Fin m, condEntropy (Q.map (fun p => (p.1 j, p.2)))
  | 0, Q => by
    have h0 : condEntropy Q = 0 := by
      have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
      have hle := condEntropy_le_log2_card Q
      rw [hcard, Nat.cast_one, show log2 1 = 0 by simp [log2]] at hle
      exact le_antisymm hle (condEntropy_nonneg Q)
    simp [h0]
  | m + 1, Q => by
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun z => (z 0, fun i => z i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun z => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by ext <;> simp }
    let Q' : ProbDist ((Bool × (Fin m → Bool)) × β) := Q.map (fun p => (e p.1, p.2))
    have hQ'_eq : condEntropy Q' = condEntropy Q := by
      unfold condEntropy
      have h1 : shannonEntropy Q' = shannonEntropy Q :=
        shannonEntropy_map_equiv (Equiv.prodCongr e (Equiv.refl β)) Q
      have h2 : Q'.snd = Q.snd := by
        rw [probDist_snd_eq_map, probDist_snd_eq_map]; dsimp only [Q']; rw [map_comp_eq]; rfl
      rw [h1, h2]
    have hsub := condEntropy_prod_le Q'
    have hhead : Q'.map (fun p => (p.1.1, p.2)) = Q.map (fun p => (p.1 0, p.2)) := by
      dsimp only [Q']; rw [map_comp_eq]; rfl
    have htail_dist : Q'.map (fun p => (p.1.2, p.2)) = Q.map (fun p => (fun i : Fin m => p.1 i.succ, p.2)) := by
      dsimp only [Q']; rw [map_comp_eq]; rfl
    have hih := condEntropy_fin_le_sum m (Q'.map (fun p => (p.1.2, p.2)))
    have hih_rw : ∑ j : Fin m, condEntropy ((Q'.map (fun p => (p.1.2, p.2))).map (fun p => (p.1 j, p.2))) =
        ∑ j : Fin m, condEntropy (Q.map (fun p => (p.1 j.succ, p.2))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [htail_dist, map_comp_eq]; rfl
    rw [Fin.sum_univ_succ, ← hQ'_eq, ← hhead, ← hih_rw]
    linarith

/-- **Block-repetition mutual information lower bound (Appendix C):**
For `P_rep := ProbDist.uniform.map (repEnc m ℓ hℓ)`,
`idsMI pd pi (m * ℓ) P_rep ≥ ∑ j : Fin m, mutualInfo (Q_ZY.map (fun p => (p.1 j, p.2)))`,
where `Q_ZY` is the joint distribution of `(Z, idsOut (repEnc m ℓ hℓ Z) E R)`. -/
theorem idsMI_repEnc_ge_sum_window {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let P_rep : ProbDist (Fin (m * ℓ) → Bool) :=
      (ProbDist.uniform : ProbDist (Fin m → Bool)).map (repEnc m ℓ hℓ)
    let Q_ZY : ProbDist ((Fin m → Bool) × OutType (m * ℓ)) :=
      ((ProbDist.uniform : ProbDist (Fin m → Bool)).prod
        ((editDist pd pi hpd hpi hp (m * ℓ)).prod (replDist (m * ℓ)))).map
        (fun t => (t.1, idsOut (repEnc m ℓ hℓ t.1) t.2.1 t.2.2))
    ∑ j : Fin m, mutualInfo (Q_ZY.map (fun p => (p.1 j, p.2))) ≤ idsMI pd pi (m * ℓ) P_rep := by
  intro P_rep Q_ZY
  rw [idsMI_eq_mutualInfo pd pi hpd hpi hp (m * ℓ) P_rep]
  -- First show `mutualInfo (idsXYDist ... P_rep) = mutualInfo Q_ZY` since `repEnc` is injective!
  have hrep_inj : Function.Injective (repEnc m ℓ hℓ) := by
    intro z₁ z₂ h
    ext j
    have hk : j.1 * ℓ < m * ℓ := Nat.mul_lt_mul_of_pos_right j.isLt (by omega)
    have hval := congrFun h ⟨j.1 * ℓ, hk⟩
    simp only [repEnc, Nat.mul_div_cancel _ (by omega : 0 < ℓ)] at hval
    exact hval
  have hQ_XY_eq : idsXYDist pd pi hpd hpi hp (m * ℓ) P_rep =
      Q_ZY.map (fun p => (repEnc m ℓ hℓ p.1, p.2)) := by
    apply probDist_ext
    rintro ⟨x, y⟩
    rw [idsXYDist_pmf]
    have hcomp : (Q_ZY.map (fun p => (repEnc m ℓ hℓ p.1, p.2))).pmf (x, y) =
        ∑ z : Fin m → Bool, ∑ er : (Fin (m * ℓ) → Edit) × (Fin (m * ℓ) → Bool × Bool),
          if (repEnc m ℓ hℓ z, idsOut (repEnc m ℓ hℓ z) er.1 er.2) = (x, y) then
            (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z *
              ((editDist pd pi hpd hpi hp (m * ℓ)).pmf er.1 * (replDist (m * ℓ)).pmf er.2)
          else 0 := by
      dsimp only [Q_ZY]
      rw [map_comp_eq]
      simp only [ProbDist.map, ProbDist.prod, Function.comp_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun er _ => ?_
      split_ifs <;> rfl
    rw [hcomp]
    dsimp only [P_rep, ProbDist.map]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : repEnc m ℓ hℓ z = x
    · rw [if_pos hz, ← hz, idsProb_eq_sum_edit_repl, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have he : (editDist pd pi hpd hpi hp (m * ℓ)).pmf e = ∏ i, editProb1 pd pi (e i) := rfl
      rw [he, replDist_pmf]
      have hcond : (idsOut (repEnc m ℓ hℓ z) e r = y) ↔
          (idsOutList (List.ofFn (repEnc m ℓ hℓ z)) (List.ofFn e) (List.ofFn r) = List.ofFn y.2) := by
        constructor
        · intro h; rw [← h, idsOut_toList]
        · intro h; apply outType_ext; rw [idsOut_toList, h]
      by_cases hc : idsOut (repEnc m ℓ hℓ z) e r = y
      · simp [hc, hcond.mp hc]; ring
      · simp [hc, mt hcond.mpr hc]
    · rw [if_neg hz, zero_mul]
      symm; refine Finset.sum_eq_zero fun er _ => ?_
      have hne : (repEnc m ℓ hℓ z, idsOut (repEnc m ℓ hℓ z) er.1 er.2) ≠ (x, y) := fun h =>
        hz (congrArg Prod.fst h)
      rw [if_neg hne]
  -- `mutualInfo` is invariant under injective map on first coordinate!
  have hmi_eq : mutualInfo (idsXYDist pd pi hpd hpi hp (m * ℓ) P_rep) = mutualInfo Q_ZY := by
    rw [hQ_XY_eq]
    unfold mutualInfo
    have hfst : (Q_ZY.map (fun p => (repEnc m ℓ hℓ p.1, p.2))).fst = Q_ZY.fst.map (repEnc m ℓ hℓ) := by
      rw [probDist_fst_eq_map, probDist_fst_eq_map, map_comp_eq (P := Q_ZY), map_comp_eq (P := Q_ZY)]; rfl
    have hsnd : (Q_ZY.map (fun p => (repEnc m ℓ hℓ p.1, p.2))).snd = Q_ZY.snd := by
      rw [probDist_snd_eq_map, probDist_snd_eq_map, map_comp_eq (P := Q_ZY)]; rfl
    rw [hfst, hsnd, shannonEntropy_map_injective (repEnc m ℓ hℓ) hrep_inj Q_ZY.fst]
    have hpair_inj : Function.Injective (fun p : (Fin m → Bool) × OutType (m * ℓ) => (repEnc m ℓ hℓ p.1, p.2)) := by
      intro p₁ p₂ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (hrep_inj h.1) h.2
    rw [shannonEntropy_map_injective _ hpair_inj Q_ZY]
  rw [hmi_eq]
  -- Now use `mutualInfo Q_ZY = H(Z) - H(Z | Y)` and `condEntropy_fin_le_sum`!
  have hQ_fst : Q_ZY.fst = (ProbDist.uniform : ProbDist (Fin m → Bool)) := by
    rw [probDist_fst_eq_map]
    apply probDist_ext; intro z
    dsimp only [Q_ZY]; rw [map_comp_eq]
    simp only [ProbDist.map, ProbDist.prod, Function.comp_apply]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ z' : Fin m → Bool,
        (∑ er : (Fin (m * ℓ) → Edit) × (Fin (m * ℓ) → Bool × Bool),
          if z' = z then (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z' *
            ((editDist pd pi hpd hpi hp (m * ℓ)).pmf er.1 * (replDist (m * ℓ)).pmf er.2) else 0) =
        if z' = z then (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z' else 0 := by
      intro z'
      split_ifs
      · rw [← Finset.mul_sum, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ProbDist.sum_one, mul_one, ProbDist.sum_one, mul_one]
      · simp
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hH_Z : shannonEntropy Q_ZY.fst = (m : ℝ) := by
    rw [hQ_fst]
    unfold shannonEntropy
    have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
    have hpmf : ∀ z : Fin m → Bool, (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z = 1 / (2 : ℝ) ^ m := fun z => by
      dsimp only [ProbDist.uniform]; rw [hcard]
    simp_rw [hpmf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    unfold negPLogP log2
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
    rw [if_neg (not_le.mpr hpos), one_div, Real.log_inv, Real.log_pow]
    have hne1 : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hne2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp
  have hQ_j_fst : ∀ j : Fin m, (Q_ZY.map (fun p => (p.1 j, p.2))).fst = (ProbDist.uniform : ProbDist Bool) := by
    intro j
    rw [probDist_fst_eq_map, map_comp_eq (P := Q_ZY)]
    have h1 : (Q_ZY.map (Prod.fst ∘ fun p : (Fin m → Bool) × OutType (m * ℓ) => (p.1 j, p.2))) =
        Q_ZY.fst.map (fun z : Fin m → Bool => z j) := by
      rw [probDist_fst_eq_map, map_comp_eq (P := Q_ZY)]; rfl
    rw [h1, hQ_fst]
    apply probDist_ext; intro b
    simp only [ProbDist.map, ProbDist.uniform, Fintype.card_bool, Nat.cast_ofNat]
    have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
    rw [hcard, ← Finset.sum_filter (f := fun _ : Fin m → Bool => (1 : ℝ) / (2 : ℝ) ^ m),
      Finset.sum_const, nsmul_eq_mul]
    -- Count `{z : Fin m → Bool | z j = b}` = `2^(m - 1)`!
    have hcount : ((Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card : ℝ) = (2 : ℝ) ^ m / 2 := by
      have htot : (Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card +
          (Finset.univ.filter (fun z : Fin m → Bool => z j = !b)).card = Fintype.card (Fin m → Bool) := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases z j <;> cases b <;> simp
        · rw [Finset.disjoint_filter]; intro z _ h1 h2; rw [h1] at h2; cases b <;> simp at h2
      have heq : (Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card =
          (Finset.univ.filter (fun z : Fin m → Bool => z j = !b)).card := by
        refine Finset.card_bij (fun z _ => Function.update z j (!b)) ?_ ?_ ?_
        · intro z hz; rw [Finset.mem_filter] at hz ⊢
          exact ⟨Finset.mem_univ _, by simp⟩
        · intro z₁ hz₁ z₂ hz₂ h
          rw [Finset.mem_filter] at hz₁ hz₂
          ext k
          by_cases hk : k = j
          · subst hk; rw [hz₁.2, hz₂.2]
          · have := congrFun h k; simpa [Function.update, hk] using this
        · intro z hz; rw [Finset.mem_filter] at hz
          refine ⟨Function.update z j b, ?_, ?_⟩
          · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp⟩
          · ext k; by_cases hk : k = j
            · subst hk; simp [hz.2]
            · simp [Function.update, hk]
      have hcast : (2 : ℝ) * ((Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card : ℝ) = (2 : ℝ) ^ m := by
        have : 2 * (Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card = Fintype.card (Fin m → Bool) := by
          omega
        exact_mod_cast this.trans (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
      linarith
    have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hfin : ((Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card : ℝ) * (1 / (2 : ℝ) ^ m) = 1 / 2 := by
      rw [hcount]; field_simp
    convert hfin using 3
    congr 1; ext a; simp
  have hH_Zj : ∀ j : Fin m, shannonEntropy (Q_ZY.map (fun p => (p.1 j, p.2))).fst = 1 := by
    intro j; rw [hQ_j_fst j]
    unfold shannonEntropy
    rw [Fintype.sum_bool]
    have hpmf : ∀ b : Bool, (ProbDist.uniform : ProbDist Bool).pmf b = 1 / 2 := fun b => by
      dsimp only [ProbDist.uniform]; norm_num
    rw [hpmf true, hpmf false]
    unfold negPLogP log2
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    rw [if_neg (not_le.mpr hpos), one_div, Real.log_inv]
    have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp; ring
  have hMI_Z : mutualInfo Q_ZY = (m : ℝ) - condEntropy Q_ZY := by
    have : mutualInfo Q_ZY = shannonEntropy Q_ZY.fst - condEntropy Q_ZY := by
      unfold mutualInfo condEntropy; ring
    rw [this, hH_Z]
  have hMI_Zj : ∀ j : Fin m,
      mutualInfo (Q_ZY.map (fun p => (p.1 j, p.2))) = 1 - condEntropy (Q_ZY.map (fun p => (p.1 j, p.2))) := by
    intro j
    have : mutualInfo (Q_ZY.map (fun p => (p.1 j, p.2))) =
        shannonEntropy (Q_ZY.map (fun p => (p.1 j, p.2))).fst - condEntropy (Q_ZY.map (fun p => (p.1 j, p.2))) := by
      unfold mutualInfo condEntropy; ring
    rw [this, hH_Zj j]
  simp_rw [hMI_Zj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hMI_Z]
  linarith [condEntropy_fin_le_sum m Q_ZY]

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
