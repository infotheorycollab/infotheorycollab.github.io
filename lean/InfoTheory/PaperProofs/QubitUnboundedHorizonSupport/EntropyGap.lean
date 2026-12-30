import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Integrated

/-!
# Entropy gap of two matrices with a common diagonal

Integrating the reduced majorant and passing to the limit in the log-determinant identity gives
`(S(B) - S(A)) ln 2 ≤ ½ Σ_{x,y} j²(1-|c|²) W(d_x,d_y) + Σ_x α_x d_x`.
-/

open scoped BigOperators Matrix ComplexOrder Topology
open Matrix Filter MeasureTheory

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitLogDet QubitEdgePenalty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ι → ℝ} {j : ι → ι → ℝ} {c : ι → ι → ℂ} {κ : ℝ} {MA MB : Matrix ι ι ℂ}
  {Kinv : ι → ι → ℂ}

theorem vertexWeight_nonneg (hj : ∀ x y, 0 ≤ j x y) (hκ : 0 ≤ κ) (x : ι) :
    0 ≤ vertexWeight j κ x := by
  have hkc (u x : ι) : 0 ≤ (if u = x then (1 : ℝ) else 0) + j u x := by
    have := hj u x; split_ifs <;> linarith
  unfold vertexWeight walk3a walk3b walk4a walk4b walk5a walk5b
  have := hj
  apply add_nonneg (add_nonneg ?_ ?_) ?_
  · apply div_nonneg _ (by norm_num)
    apply add_nonneg <;> refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_ <;>
      exact mul_nonneg (mul_nonneg (hj _ _) (hj _ _)) (hj _ _)
  · apply div_nonneg _ (by norm_num)
    apply add_nonneg <;> refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => ?_ <;>
      exact mul_nonneg (mul_nonneg (mul_nonneg (hj _ _) (hj _ _)) (hj _ _)) (hj _ _)
  · apply div_nonneg (mul_nonneg hκ _) (by norm_num)
    apply add_nonneg <;> refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_ <;>
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hj _ _) (hj _ _)) (hj _ _))
        (hj _ _)) (hkc _ _)

private theorem continuousOn_quadPart (H : TwoMatrixData d j c κ MA MB Kinv) :
    ContinuousOn (quadPart d j c) (Set.Ici 0) := by
  have hf (x : ι) := continuousOn_factor (H.hd x)
  have h : ContinuousOn (fun t => (1 / 2 : ℝ) * ∑ x, ∑ y,
      factor (d x) t * factor (d y) t * (j x y ^ 2 * (1 - ‖c x y‖ ^ 2))) (Set.Ici 0) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _
      fun y _ => ((hf x).mul (hf y)).mul continuousOn_const)
  exact h

private theorem continuousOn_vertexPart (H : TwoMatrixData d j c κ MA MB Kinv) :
    ContinuousOn (fun t => ∑ x, factor (d x) t ^ 2 * vertexWeight j κ x) (Set.Ici 0) :=
  continuousOn_finsetSum _ fun x _ =>
    ((continuousOn_factor (H.hd x)).pow 2).mul continuousOn_const

private theorem continuousOn_reduced (H : TwoMatrixData d j c κ MA MB Kinv) :
    ContinuousOn (fun t => quadPart d j c t + ∑ x, factor (d x) t ^ 2 * vertexWeight j κ x)
      (Set.Ici 0) :=
  (continuousOn_quadPart H).add (continuousOn_vertexPart H)

theorem integral_reduced_le (H : TwoMatrixData d j c κ MA MB Kinv) (hκ : 0 ≤ κ) {T : ℝ}
    (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, quadPart d j c t + ∑ x, factor (d x) t ^ 2 * vertexWeight j κ x) ≤
      (1 / 2) * (∑ x, ∑ y, (j x y ^ 2 * (1 - ‖c x y‖ ^ 2)) * edgeWeight (d x) (d y)) +
        ∑ x, vertexWeight j κ x * d x := by
  have hf (x : ι) := continuousOn_factor (H.hd x)
  have hII (x y : ι) (r : ℝ) :
      IntervalIntegrable (fun t => factor (d x) t * factor (d y) t * r) volume 0 T :=
    intervalIntegrable_of_continuousOn_Ici (((hf x).mul (hf y)).mul continuousOn_const) hT
  have hq (x y : ι) : 0 ≤ j x y ^ 2 * (1 - ‖c x y‖ ^ 2) := by
    have h1 : ‖c x y‖ ^ 2 ≤ 1 := by
      have := H.hc x y; nlinarith [norm_nonneg (c x y)]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hQint : IntervalIntegrable (quadPart d j c) volume 0 T :=
    intervalIntegrable_of_continuousOn_Ici (continuousOn_quadPart H) hT
  have hVint : IntervalIntegrable (fun t => ∑ x, factor (d x) t ^ 2 * vertexWeight j κ x)
      volume 0 T :=
    intervalIntegrable_of_continuousOn_Ici (continuousOn_vertexPart H) hT
  rw [intervalIntegral.integral_add hQint hVint]
  apply add_le_add
  · unfold quadPart
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [intervalIntegral.integral_finsetSum fun x _ => ?_]
    · refine Finset.sum_le_sum fun x _ => ?_
      rw [intervalIntegral.integral_finsetSum fun y _ => hII x y _]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [intervalIntegral.integral_mul_const, mul_comm]
      exact mul_le_mul_of_nonneg_left (integral_factor_mul_le (H.hd x) (H.hd y) hT) (hq x y)
    · exact intervalIntegrable_of_continuousOn_Ici (continuousOn_finsetSum _ fun y _ =>
        ((hf x).mul (hf y)).mul continuousOn_const) hT
  · rw [intervalIntegral.integral_finsetSum fun x _ => ?_]
    · refine Finset.sum_le_sum fun x _ => ?_
      rw [intervalIntegral.integral_mul_const, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (vertexWeight_nonneg H.hj hκ x)
      simpa only [pow_two] using integral_factor_sq_le (H.hd x) hT
    · exact intervalIntegrable_of_continuousOn_Ici (((hf x).pow 2).mul continuousOn_const) hT

/-- Lemma 3 before the cube-specific walk estimates: the entropy gap in nats. -/
theorem entropy_gap_le {n : ℕ} {d : Fin n → ℝ} {j : Fin n → Fin n → ℝ} {c : Fin n → Fin n → ℂ}
    {MA MB : Matrix (Fin n) (Fin n) ℂ} {Kinv : Fin n → Fin n → ℂ}
    (H : TwoMatrixData d j c κ MA MB Kinv) (hκ : 0 ≤ κ) :
    (InfoTheory.matEntropy MB - InfoTheory.matEntropy MA) * Real.log 2 ≤
      (1 / 2) * (∑ x, ∑ y, (j x y ^ 2 * (1 - ‖c x y‖ ^ 2)) * edgeWeight (d x) (d y)) +
        ∑ x, vertexWeight j κ x * d x := by
  have hdnn (x : Fin n) : 0 ≤ d x := (H.hd x).le
  have hdiagA (x : Fin n) : MA x x = (d x : ℂ) := by
    rw [H.hMA]; simp [H.hjdiag, Real.mul_self_sqrt (hdnn x)]
  have hdiagB (x : Fin n) : MB x x = (d x : ℂ) := by
    rw [H.hMB]; simp [H.hjdiag, Real.mul_self_sqrt (hdnn x)]
  have htr : MB.trace = MA.trace := by
    simp only [Matrix.trace, Matrix.diag, hdiagA, hdiagB]
  have hlim := tendsto_logDet_entropy_difference H.hB H.hA htr
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  set g := fun t => quadPart d j c t + ∑ x, factor (d x) t ^ 2 * vertexWeight j κ x with hg
  have hg0 : ∀ t, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    have hq (x y : Fin n) : 0 ≤ j x y ^ 2 * (1 - ‖c x y‖ ^ 2) := by
      have h1 : ‖c x y‖ ^ 2 ≤ 1 := by
        have := H.hc x y; nlinarith [norm_nonneg (c x y)]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    apply add_nonneg
    · unfold quadPart
      apply mul_nonneg (by norm_num)
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      exact mul_nonneg (mul_nonneg (factor_pos (H.hd x) ht).le (factor_pos (H.hd y) ht).le)
        (hq x y)
    · exact Finset.sum_nonneg fun x _ =>
        mul_nonneg (sq_nonneg _) (vertexWeight_nonneg H.hj hκ x)
  have hgint : IntervalIntegrable g volume 0 T :=
    intervalIntegrable_of_continuousOn_Ici (continuousOn_reduced H) hT.le
  have hbound := integral_reduced_le H hκ hT.le
  by_cases hf : IntervalIntegrable (fun t => logDet (shift MB t) - logDet (shift MA t)) volume 0 T
  · refine le_trans ?_ hbound
    apply intervalIntegral.integral_mono_on_of_le_Ioo hT.le hf hgint
    intro t ht
    exact (logDet_shift_sub_le H ht.1).trans (walkBound_le_reduced H hκ ht.1.le)
  · rw [intervalIntegral.integral_undef hf]
    exact (intervalIntegral.integral_nonneg hT.le fun t ht => hg0 t ht.1).trans hbound

end InfoTheory.PaperProofs.QubitUnboundedHorizon
