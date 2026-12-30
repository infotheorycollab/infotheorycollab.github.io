import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeConcentration

/-! Simultaneous good events for every fixed prefix of every state
stack, with the polynomial exception probability used by LZ78. -/

noncomputable section

open Finset MeasureTheory Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private def tapeErrorThreshold (m : ℕ) : ℝ := ((m : ℝ) + 2) ^ (2 / 3 : ℝ)

private def tapeHeadsCorrect {s : ℕ} : Set (MarkovTape s) := {v | ∀ a, v a 0 = a.1}

private def tapeDepthFail {s : ℕ} (M : PosMarkov s) (m : ℕ) (u : Fin s × Fin m) :
    Set (MarkovTape s) :=
  let R := dstLogCutoff M.pMax 11 m
  let k := u.2.val + 1
  {v | tapeErrorThreshold m ≤ |markovTapeCappedDepth u.1 k R v -
    ∫ w, markovTapeCappedDepth u.1 k R w ∂independentMarkovTapeLaw M|}

private def tapePredictionFail {s : ℕ} (M : PosMarkov s) (m : ℕ) (u : Fin s × Fin s × Fin m) :
    Set (MarkovTape s) :=
  let k := u.2.2.val + 1
  {v | tapeErrorThreshold m ≤
    |markovTapePredictedMark M u.1 u.2.1 k v - markovStackMeanMark M u.1 u.2.1 k|}

private def tapeMarkErrorFail {s : ℕ} (M : PosMarkov s) (m : ℕ) (u : Fin s × Fin s × Fin m) :
    Set (MarkovTape s) := {v | tapeErrorThreshold m ≤
      |markovTapeStackMarkError M u.1 u.2.1 (u.2.2.val + 1) v|}

private def tapeFailure {s : ℕ} (M : PosMarkov s) (m : ℕ) : Set (MarkovTape s) :=
  markovTapeBadDepth m (dstLogCutoff M.pMax 11 m) ∪
    ((⋃ u, tapeDepthFail M m u) ∪ ((⋃ u, tapePredictionFail M m u) ∪ (⋃ u, tapeMarkErrorFail M m u)))

/-- The heads are correct, all sampled depths fall below the cutoff,
and every stack prefix obeys its depth and mark tolerances. -/
def adaptiveTapeGood {s : ℕ} (M : PosMarkov s) (m : ℕ) : Set (MarkovTape s) :=
  tapeHeadsCorrect \ tapeFailure M m

private theorem measurable_finiteTapeObservable {s : ℕ} (i : Fin s) (k : ℕ)
    (F : DSTMarkovTape s k → ℝ) :
    Measurable (fun v => F (markovTapeStackWindow i k k v)) :=
  (Measurable.of_discrete (f := F)).comp (measurable_markovTapeStackWindow i k k)

theorem measurableSet_adaptiveTapeGood {s : ℕ} (M : PosMarkov s) (m : ℕ) :
    MeasurableSet (adaptiveTapeGood M m) := by
  have hHeads : MeasurableSet (tapeHeadsCorrect (s := s)) := by
    rw [show tapeHeadsCorrect (s := s) = ⋂ a : MarkovTapeAddress s,
        (fun v : MarkovTape s => v a 0) ⁻¹' {a.1} by ext v; simp [tapeHeadsCorrect]]
    exact MeasurableSet.iInter fun a =>
      ((measurable_pi_apply 0).comp (measurable_pi_apply a)) (measurableSet_singleton _)
  have hD (u : Fin s × Fin m) : MeasurableSet (tapeDepthFail M m u) := by
    let k := u.2.val + 1
    let R := dstLogCutoff M.pMax 11 m
    let D := markovTapeCappedDepth u.1 k R
    have hObs : Measurable D := measurable_finiteTapeObservable u.1 k fun w =>
      ((observeMarkovTape u.1 w).map (fun p : ℕ × Fin s => min R p.1)).sum
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hObs.sub measurable_const))
  have hP (u : Fin s × Fin s × Fin m) : MeasurableSet (tapePredictionFail M m u) := by
    let k := u.2.2.val + 1
    let F := markovTapePredictedMark M u.1 u.2.1 k
    have hObs : Measurable F := measurable_finiteTapeObservable u.1 k
      (markovStackNodeStat u.1 (fun w => (w.getLast?).elim 0 (fun r => M.P r u.2.1)))
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hObs.sub measurable_const))
  have hT (u : Fin s × Fin s × Fin m) : MeasurableSet (tapeMarkErrorFail M m u) := by
    let k := u.2.2.val + 1
    have hObs : Measurable (markovTapeStackMarkError M u.1 u.2.1 k) :=
      measurable_finiteTapeObservable u.1 k (fun w => accumulatedStackScore dstInsert
        (dstInsertionMarkError M u.2.1) ∅ (markovTapeStrings u.1 w))
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp hObs)
  exact hHeads.diff ((measurableSet_markovTapeBadDepth m _).union
    ((MeasurableSet.iUnion hD).union ((MeasurableSet.iUnion hP).union (MeasurableSet.iUnion hT))))

private theorem gaussian_mark_tail_le_cap_tail (k R : ℕ) (hk : 0 < k) (hR : 1 ≤ R) (t : ℝ) :
    Real.exp (-t ^ 2 / (2 * (k : ℝ))) ≤
      Real.exp (-2 * t ^ 2 / ((k : ℝ) * (2 * (R : ℝ)) ^ 2)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hDen : (k : ℝ) * (2 * (1 : ℝ)) ^ 2 ≤ (k : ℝ) * (2 * (R : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) _) hk'.le
  apply Real.exp_le_exp.mpr
  have h := div_le_div_of_nonneg_left (show 0 ≤ 2 * t ^ 2 by positivity)
    (show 0 < (k : ℝ) * (2 * (1 : ℝ)) ^ 2 by positivity) hDen
  calc
    _ = -(2 * t ^ 2 / ((k : ℝ) * (2 * (1 : ℝ)) ^ 2)) := by ring
    _ ≤ - (2 * t ^ 2 / ((k : ℝ) * (2 * (R : ℝ)) ^ 2)) := neg_le_neg h
    _ = _ := by ring

/-- All prefix deviations and the high-depth event have a simultaneous
exception probability of order `m⁻⁶`. -/
theorem adaptiveTapeGood_prob {s : ℕ} (hMc : McDiarmidFiniteTwoSidedInput) (M : PosMarkov s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      (independentMarkovTapeLaw M).real (adaptiveTapeGood M m)ᶜ ≤ C / (m : ℝ) ^ 6 := by
  let μ := independentMarkovTapeLaw M
  let K : ℝ := 1 + 2 * (s : ℝ) + 4 * (s : ℝ) ^ 2
  have hHeads : μ.real (tapeHeadsCorrect (s := s))ᶜ = 0 := by
    apply (measureReal_eq_zero_iff (by finiteness)).2
    change μ {v : MarkovTape s | ¬ (∀ a, v a 0 = a.1)} = 0
    exact ae_iff.mp (independentMarkovTape_head_ae M)
  have hTail : ∀ᶠ m : ℕ in atTop, 1 ≤ m → μ.real (adaptiveTapeGood M m)ᶜ ≤ K / (m : ℝ) ^ 6 := by
    filter_upwards [eventually_ge_atTop s, dstLogCutoff_boundedDiff_tail_eventually M]
      with m hmS hTail
    intro hm
    let b := (m : ℝ) + 2
    let R := dstLogCutoff M.pMax 11 m
    let t := tapeErrorThreshold m
    have hb : 0 < b := by dsimp [b]; positivity
    have ht : 0 ≤ t := Real.rpow_nonneg hb.le _
    have hR : 1 ≤ R := dstLogCutoff_pos _ _ _
    have hPoint (k : Fin m) :
        Real.exp (-2 * t ^ 2 / (((k.val + 1 : ℕ) : ℝ) * (2 * (R : ℝ)) ^ 2)) ≤ b ^ (-9 : ℝ) :=
      hTail (k.val + 1) (by omega) (Nat.succ_le_of_lt k.isLt)
    have hMarkPoint (k : Fin m) :
        Real.exp (-t ^ 2 / (2 * ((k.val + 1 : ℕ) : ℝ))) ≤ b ^ (-9 : ℝ) :=
      (gaussian_mark_tail_le_cap_tail _ R (by omega) hR t).trans (hPoint k)
    have hD (u : Fin s × Fin m) : μ.real (tapeDepthFail M m u) ≤ 2 * b ^ (-9 : ℝ) :=
      (markovTapeCappedDepth_abs_tail (k := u.2.val + 1) (R := R) hMc M u.1 (by omega) (by omega) ht).trans
        (mul_le_mul_of_nonneg_left (hPoint u.2) (by norm_num))
    have hP (u : Fin s × Fin s × Fin m) : μ.real (tapePredictionFail M m u) ≤ 2 * b ^ (-9 : ℝ) :=
      (markovTapePredictedMark_abs_tail (k := u.2.2.val + 1) hMc M u.1 u.2.1 (by omega) ht).trans
        (mul_le_mul_of_nonneg_left (hMarkPoint u.2.2) (by norm_num))
    have hT (u : Fin s × Fin s × Fin m) : μ.real (tapeMarkErrorFail M m u) ≤ 2 * b ^ (-9 : ℝ) :=
      (markovTapeStackMarkError_tail M u.1 u.2.1 (u.2.2.val + 1) (by omega) ht).trans
        (mul_le_mul_of_nonneg_left (hMarkPoint u.2.2) (by norm_num))
    have hCap : μ.real (markovTapeBadDepth m R) ≤ b ^ (-8 : ℝ) :=
      (markovTapeBadDepth_prob_le M m R hR).trans
        (dstLogCutoff_all_pairs M.pMax_pos M.pMax_lt_one s m (by omega))
    have hDU : μ.real (⋃ u, tapeDepthFail M m u) ≤ (s : ℝ) * (m : ℝ) * (2 * b ^ (-9 : ℝ)) := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun u _ => hD u).trans_eq ?_)
      simp
    have hPU : μ.real (⋃ u, tapePredictionFail M m u) ≤
        (s : ℝ) ^ 2 * (m : ℝ) * (2 * b ^ (-9 : ℝ)) := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun u _ => hP u).trans_eq ?_)
      simp [pow_two, mul_assoc]
    have hTU : μ.real (⋃ u, tapeMarkErrorFail M m u) ≤
        (s : ℝ) ^ 2 * (m : ℝ) * (2 * b ^ (-9 : ℝ)) := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun u _ => hT u).trans_eq ?_)
      simp [pow_two, mul_assoc]
    have hReduce : (m : ℝ) * b ^ (-9 : ℝ) ≤ b ^ (-8 : ℝ) := by
      calc
        _ ≤ b * b ^ (-9 : ℝ) := mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (Real.rpow_nonneg hb.le _)
        _ = b ^ (1 : ℝ) * b ^ (-9 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hb]; norm_num
    have hCoeff : 0 ≤ 2 * (s : ℝ) + 4 * (s : ℝ) ^ 2 := by positivity
    have hBound : μ.real (tapeFailure M m) ≤ K * b ^ (-8 : ℝ) := by
      have hUF := measureReal_union_le (μ := μ) (markovTapeBadDepth m R)
        ((⋃ u, tapeDepthFail M m u) ∪ ((⋃ u, tapePredictionFail M m u) ∪ (⋃ u, tapeMarkErrorFail M m u)))
      have hU1 := measureReal_union_le (μ := μ) (⋃ u, tapeDepthFail M m u)
        ((⋃ u, tapePredictionFail M m u) ∪ (⋃ u, tapeMarkErrorFail M m u))
      have hU2 := measureReal_union_le (μ := μ) (⋃ u, tapePredictionFail M m u) (⋃ u, tapeMarkErrorFail M m u)
      calc
        _ ≤ μ.real (markovTapeBadDepth m R) +
            (μ.real (⋃ u, tapeDepthFail M m u) +
              (μ.real (⋃ u, tapePredictionFail M m u) + μ.real (⋃ u, tapeMarkErrorFail M m u))) :=
          hUF.trans (add_le_add le_rfl (hU1.trans (add_le_add le_rfl hU2)))
        _ ≤ b ^ (-8 : ℝ) + ((s : ℝ) * (m : ℝ) * (2 * b ^ (-9 : ℝ)) +
            ((s : ℝ) ^ 2 * (m : ℝ) * (2 * b ^ (-9 : ℝ)) +
              (s : ℝ) ^ 2 * (m : ℝ) * (2 * b ^ (-9 : ℝ)))) :=
          add_le_add hCap (add_le_add hDU (add_le_add hPU hTU))
        _ = b ^ (-8 : ℝ) + (2 * (s : ℝ) + 4 * (s : ℝ) ^ 2) * ((m : ℝ) * b ^ (-9 : ℝ)) := by
          ring
        _ ≤ b ^ (-8 : ℝ) + (2 * (s : ℝ) + 4 * (s : ℝ) ^ 2) * b ^ (-8 : ℝ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hReduce hCoeff)
        _ = _ := by dsimp only [K]; ring
    have hBpow : b ^ (-8 : ℝ) ≤ 1 / (m : ℝ) ^ 6 := by
      rw [Real.rpow_neg hb.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← one_div]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hb1 : 1 ≤ b := by dsimp [b]; linarith
      exact one_div_le_one_div_of_le (by positivity)
        ((pow_le_pow_left₀ (by positivity) (by dsimp [b]; linarith) 6).trans
          (pow_le_pow_right₀ hb1 (by norm_num)))
    have hK : 0 ≤ K := by dsimp [K]; positivity
    rw [adaptiveTapeGood, Set.compl_sdiff]
    calc
      _ ≤ μ.real (tapeFailure M m) + μ.real (tapeHeadsCorrect (s := s))ᶜ := measureReal_union_le _ _
      _ ≤ K * b ^ (-8 : ℝ) := by rw [hHeads, add_zero]; exact hBound
      _ ≤ _ := by simpa only [one_div, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hBpow hK
  obtain ⟨N, hN⟩ := eventually_atTop.mp hTail
  let C := max K ((N : ℝ) ^ 6)
  have hC : 0 ≤ C := (by dsimp [K]; positivity : 0 ≤ K).trans (le_max_left _ _)
  refine ⟨C, hC, fun m hm => ?_⟩
  by_cases hNm : N ≤ m
  · exact (hN m hNm hm).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_not_ge hNm)
    have hPow : (m : ℝ) ^ 6 ≤ C :=
      (pow_le_pow_left₀ (by positivity) hmN 6).trans (le_max_right _ _)
    exact (measureReal_le_one).trans ((le_div_iff₀ (by positivity)).mpr (by simpa using hPow))

private theorem tapeErrorThreshold_div_tendsto :
    Tendsto (fun m : ℕ => tapeErrorThreshold m / (m : ℝ)) atTop (𝓝 0) := by
  let b (m : ℕ) := (m : ℝ) + 2
  have hCast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hB : Tendsto b atTop atTop := tendsto_atTop_add_const_right _ _ hCast
  have hInv : Tendsto (fun m : ℕ => (2 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hCast
  have hRatio : Tendsto (fun m : ℕ => b m / (m : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hInv
    simp only [add_zero] at h
    refine h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun m hm => ?_)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [b, add_div, div_self hmR.ne']
  have hRoot : Tendsto (fun m => b m ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hB
  refine (hRatio.div_atTop hRoot).congr' ((eventually_gt_atTop (0 : ℕ)).mono fun m hm => ?_)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : 0 < b m := by dsimp [b]; positivity
  have hPow : b m ^ (2 / 3 : ℝ) * b m ^ (1 / 3 : ℝ) = b m := by
    rw [← Real.rpow_add hb, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  change (b m / (m : ℝ)) / b m ^ (1 / 3 : ℝ) = b m ^ (2 / 3 : ℝ) / (m : ℝ)
  field_simp [hmR.ne', (Real.rpow_pos_of_pos hb _).ne']
  linear_combination -hPow

private theorem tapeObserveDepth_eq_feed {s : ℕ} (v : MarkovTape s)
    (h : v ∈ tapeHeadsCorrect) (i : Fin s) (k : ℕ) :
    markovTapeDepth i k v =
      stackScore (fun d _ => (d : ℝ)) (adaptiveStackWords (markovTapeFeed v) i k) := by
  rw [markovTapeDepth, markovTapeStack_observe_eq_feed v h]
  simp only [stackScore]
  push_cast
  simp only [List.map_map, Function.comp_def]

private theorem tapeObserveMark_eq_feed {s : ℕ} (v : MarkovTape s)
    (h : v ∈ tapeHeadsCorrect) (i j : Fin s) (k : ℕ) :
    markovTapeMarkCount i j k v =
      stackScore (fun _ l => if l = j then 1 else 0) (adaptiveStackWords (markovTapeFeed v) i k) := by
  change ((observeMarkovTape i (markovTapeStackWindow i k k v)).map
      (fun p => if p.2 = j then (1 : ℝ) else 0)).sum = _
  rw [markovTapeStack_observe_eq_feed v h]
  rfl

/-- On the simultaneous good event, every prefix has a vanishing
horizon-normalized error about its exact finite depth mean. -/
theorem adaptiveTapeGood_depth_error {s : ℕ} (M : PosMarkov s) :
    ∀ E > 0, ∀ᶠ m : ℕ in atTop, ∀ v ∈ adaptiveTapeGood M m, ∀ i : Fin s, ∀ k ≤ m,
      |stackScore (fun d _ => (d : ℝ)) (adaptiveStackWords (markovTapeFeed v) i k) -
        markovStackMeanDepth M i k| ≤ E * (m : ℝ) := by
  intro E hE
  have hInv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hRatio : Tendsto (fun m : ℕ => (tapeErrorThreshold m + 1) / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using tapeErrorThreshold_div_tendsto.add hInv
  filter_upwards [eventually_ge_atTop s, eventually_gt_atTop (0 : ℕ), hRatio.eventually_lt_const hE]
    with m hmS hm hRate
  intro v hv i k hkm
  obtain ⟨hHead, hGood⟩ := hv
  by_cases hk : k = 0
  · subst k
    simp only [adaptiveStackWords, List.ofFn_zero, stackScore, dstStackObservations, List.map_nil,
      List.sum_nil, markovStackMeanDepth_zero, sub_self, abs_zero]
    positivity
  let k' : Fin m := ⟨k - 1, by omega⟩
  have hk' : k'.val + 1 = k := by dsimp [k']; omega
  let R := dstLogCutoff M.pMax 11 m
  let D := markovTapeCappedDepth i k R
  let μ := independentMarkovTapeLaw M
  have hNoCap : v ∉ markovTapeBadDepth m R := fun h => hGood (Or.inl h)
  have hNoDepth : v ∉ tapeDepthFail M m (i, k') :=
    fun h => hGood (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨(i, k'), h⟩)))
  have hD : |D v - ∫ u, D u ∂μ| ≤ tapeErrorThreshold m := by
    apply (lt_of_not_ge ?_).le
    simpa only [tapeDepthFail, Set.mem_ofPred_eq, hk', D, μ, R] using hNoDepth
  have hCap := (markovTapeBadDepth_prob_le M m R (dstLogCutoff_pos _ _ _)).trans
    (dstLogCutoff_all_pairs M.pMax_pos M.pMax_lt_one s m (by omega))
  let b := (m : ℝ) + 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  have hSize : (k : ℝ) ^ 2 * b ^ (-8 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hb.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, div_le_one (by positivity)]
    exact (pow_le_pow_left₀ (by positivity) (hkmR.trans (by dsimp [b]; linarith)) 2).trans
      (pow_le_pow_right₀ hb1 (by norm_num))
  have hBias : |(∫ u, D u ∂μ) - markovStackMeanDepth M i k| ≤ 1 :=
    (markovTapeCappedDepth_expectation_error M i hkm).trans
      ((mul_le_mul_of_nonneg_left hCap (by positivity)).trans hSize)
  have hEq : D v = stackScore (fun d _ => (d : ℝ)) (adaptiveStackWords (markovTapeFeed v) i k) := by
    dsimp only [D]
    rw [markovTapeCappedDepth, markovTapeStack_observe_capped_eq v i hkm hNoCap]
    exact tapeObserveDepth_eq_feed v hHead i k
  rw [← hEq]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  exact ((abs_sub_le (D v) (∫ u, D u ∂μ) _).trans (add_le_add hD hBias)).trans
    ((div_lt_iff₀ hmR).1 hRate).le

/-- On the simultaneous good event, every actual mark count has a
vanishing horizon-normalized error about its true finite mean. -/
theorem adaptiveTapeGood_mark_error {s : ℕ} (M : PosMarkov s) :
    ∀ E > 0, ∀ᶠ m : ℕ in atTop, ∀ v ∈ adaptiveTapeGood M m, ∀ i j : Fin s, ∀ k ≤ m,
      |stackScore (fun _ l => if l = j then 1 else 0) (adaptiveStackWords (markovTapeFeed v) i k) -
        markovStackMeanMark M i j k| ≤ E * (m : ℝ) := by
  intro E hE
  have hRatio : Tendsto (fun m : ℕ => (2 * tapeErrorThreshold m) / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using tapeErrorThreshold_div_tendsto.const_mul 2
  filter_upwards [eventually_gt_atTop (0 : ℕ), hRatio.eventually_lt_const hE] with m hm hRate
  intro v hv i j k hkm
  obtain ⟨hHead, hGood⟩ := hv
  by_cases hk : k = 0
  · subst k
    simp only [adaptiveStackWords, List.ofFn_zero, stackScore, dstStackObservations, List.map_nil,
      List.sum_nil, markovStackMeanMark_zero, sub_self, abs_zero]
    positivity
  let k' : Fin m := ⟨k - 1, by omega⟩
  have hk' : k'.val + 1 = k := by dsimp [k']; omega
  have hNoPred : v ∉ tapePredictionFail M m (i, j, k') :=
    fun h => hGood (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨(i, j, k'), h⟩))))
  have hNoMark : v ∉ tapeMarkErrorFail M m (i, j, k') :=
    fun h => hGood (Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(i, j, k'), h⟩))))
  have hP : |markovTapePredictedMark M i j k v - markovStackMeanMark M i j k| ≤ tapeErrorThreshold m := by
    apply (lt_of_not_ge ?_).le
    simpa only [tapePredictionFail, Set.mem_ofPred_eq, hk'] using hNoPred
  have hMark : |markovTapeStackMarkError M i j k v| ≤ tapeErrorThreshold m := by
    apply (lt_of_not_ge ?_).le
    simpa only [tapeMarkErrorFail, Set.mem_ofPred_eq, hk'] using hNoMark
  have hEq : markovTapeStackMarkError M i j k v =
      markovTapeMarkCount i j k v - markovTapePredictedMark M i j k v :=
    dstStackMarkError_eq_observed_sub_nodeStat M j (markovTapeStrings i (markovTapeStackWindow i k k v))
  rw [← tapeObserveMark_eq_feed v hHead i j k]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ |markovTapeMarkCount i j k v - markovTapePredictedMark M i j k v| +
        |markovTapePredictedMark M i j k v - markovStackMeanMark M i j k| := abs_sub_le _ _ _
    _ ≤ 2 * tapeErrorThreshold m := by rw [← hEq]; linarith only [hMark, hP]
    _ ≤ _ := ((div_lt_iff₀ hmR).mp hRate).le

end InfoTheory.PaperProofs.MarkovLz78Oscillations
