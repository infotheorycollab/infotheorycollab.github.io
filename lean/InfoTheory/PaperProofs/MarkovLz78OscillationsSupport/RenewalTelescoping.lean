import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalAndParser

/-!
# Renewal decomposition from the centered left tail

The positive minimum transition cost sends every argument of the iterated
renewal operator to negative infinity. An exponentially decaying reward is
absolutely summable along these iterations.
-/

noncomputable section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem renewalOp_sub {s : ℕ} (M : PosMarkov s) (g h : Fin s → ℝ → ℝ) :
    renewalOp M (fun i x => g i x - h i x) =
      fun i x => renewalOp M g i x - renewalOp M h i x := by
  funext i x
  simp [renewalOp, mul_sub, Finset.sum_sub_distrib]

/-- If the centered profile tends to zero on the left, its renewal residual
recovers the profile by the Markov renewal series. -/
theorem eq_renewalSeries_of_left_limit {s : ℕ} (M : PosMarkov s)
    (g : Fin s → ℝ → ℝ) (hg : ∀ i, Tendsto (g i) atBot (𝓝 0))
    (hdecay : IsExpDecayReward (fun i x => g i x - renewalOp M g i x))
    (i : Fin s) (x : ℝ) :
    g i x = renewalSeries M (fun j y => g j y - renewalOp M g j y) i x := by
  let K := renewalOp M
  let f : Fin s → ℝ → ℝ := fun j y => g j y - K g j y
  let a := -Real.log M.pMax
  have ha : 0 < a := neg_pos.mpr (Real.log_neg M.pMax_pos M.pMax_lt_one)
  have hacost (j k : Fin s) : a ≤ M.cost j k :=
    neg_le_neg (Real.log_le_log (M.pos j k) (M.le_pMax j k))
  have hiter (n : ℕ) (b e : ℝ) (h : ∀ j y, y ≤ b → |g j y| ≤ e) :
      ∀ j y, y ≤ b + (n : ℝ) * a → |K^[n] g j y| ≤ e := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro j y hy
      rw [Function.iterate_succ_apply']
      change |∑ k, M.P j k * K^[n] g k (y - M.cost j k)| ≤ e
      calc
        _ ≤ ∑ k, |M.P j k * K^[n] g k (y - M.cost j k)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, M.P j k * e := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (M.pos j k).le]
          exact mul_le_mul_of_nonneg_left (ih k _ (by
            push_cast at hy
            nlinarith [hacost j k])) (M.pos j k).le
        _ = e := by rw [← Finset.sum_mul, M.row_sum, one_mul]
  have hrem : Tendsto (fun n : ℕ => K^[n] g i x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro e he
    have htail : ∀ᶠ y in (atBot : Filter ℝ), ∀ j : Fin s, |g j y| < e / 2 := by
      refine Filter.eventually_all.mpr fun j => ?_
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
        (hg j).eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos he))
    obtain ⟨b, hb⟩ := Filter.eventually_atBot.mp htail
    obtain ⟨N, hN⟩ := exists_nat_gt ((x - b) / a)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hxbound : x ≤ b + (n : ℝ) * a := by
      have hNa := (div_lt_iff₀ ha).mp hN
      linarith [mul_le_mul_of_nonneg_right hn' ha.le]
    rw [Real.dist_eq, sub_zero]
    exact (hiter n b (e / 2) (fun j y hy => (hb y hy j).le) i x hxbound).trans_lt
      (half_lt_self he)
  obtain ⟨_, C, c, hC, hc, hbound⟩ := hdecay
  let q := Real.exp (-c * a)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by
    rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hc ha))
  have hb (n : ℕ) : ∀ j y, |K^[n] f j y| ≤ C * Real.exp (c * y) * q ^ n := by
    induction n with
    | zero =>
      intro j y
      simp only [Function.iterate_zero_apply, pow_zero, mul_one]
      exact (hbound j y).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          rw [neg_mul, ← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_abs_le y) hc.le)) hC)
    | succ n ih =>
      intro j y
      rw [Function.iterate_succ_apply']
      change |∑ k, M.P j k * K^[n] f k (y - M.cost j k)| ≤ _
      calc
        _ ≤ ∑ k, |M.P j k * K^[n] f k (y - M.cost j k)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, M.P j k * (C * Real.exp (c * y) * q ^ (n + 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (M.pos j k).le]
          apply mul_le_mul_of_nonneg_left _ (M.pos j k).le
          refine (ih k _).trans ?_
          have hshift : Real.exp (c * (y - M.cost j k)) ≤ Real.exp (c * y) * q := by
            rw [show Real.exp (c * y) * q = Real.exp (c * y + -(c * a)) by
              unfold q; rw [Real.exp_add, neg_mul]]
            exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (hacost j k) hc.le])
          calc
            _ ≤ C * (Real.exp (c * y) * q) * q ^ n :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hC) (by positivity)
            _ = _ := by rw [pow_succ]; ring
        _ = _ := by rw [← Finset.sum_mul, M.row_sum, one_mul]
  have hs : Summable (fun n : ℕ => ‖K^[n] f i x‖) := by
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left
      (C * Real.exp (c * x))).of_nonneg_of_le (fun n => norm_nonneg _) ?_
    intro n
    rw [Real.norm_eq_abs]
    exact hb n i x
  have hdiff (n : ℕ) : K^[n] f = fun j y => K^[n] g j y - K^[n + 1] g j y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      change renewalOp M (fun j y => K^[n] g j y - K^[n + 1] g j y) = _
      rw [renewalOp_sub]
      simp only [Function.iterate_succ_apply']
      rfl
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, K^[k] f i x) = g i x - K^[n] g i x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, hdiff n]; ring
  have hS : HasSum (fun n : ℕ => K^[n] f i x) (g i x) := by
    apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
    simpa only [hsum, sub_zero] using tendsto_const_nhds.sub hrem
  exact hS.tsum_eq.symm

end InfoTheory.PaperProofs.MarkovLz78Oscillations
