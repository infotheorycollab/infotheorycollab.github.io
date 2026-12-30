import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.LargeQ

/-! Remaining parts of the large-degree proposition, and the reduction of the two explicit
sub-Kesten--Stigum cases to finite numerical inequalities. -/

open Finset BigOperators Filter Topology MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {q d : ℕ}

-- This linter reduces the types of hypotheses and would try to evaluate the finite box sums.
set_option linter.constructorNameAsVariable false

/-- For fixed signal degree the likelihood rate strictly decreases in the background degree. -/
theorem likelihoodRate_strictAntiOn (hq : 2 ≤ q) (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (fun b => likelihoodRate d q (withinDegree d q b s) b) (Set.Ioi 0) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hp0 : 0 < ((q : ℝ) ^ (d - 1))⁻¹ := by positivity
  have hp1 : ((q : ℝ) ^ (d - 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega))
  have h := edgeLikelihood_strictAnti (d := d) (by omega) hp0 hp1 hs
  refine h.congr fun b _ => ?_
  exact (likelihoodRate_eq_edgeLikelihood (by omega) d b s).symm

/-- The extinction probability decays exponentially in the signal degree. -/
theorem extinctionProb_le_exp {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 2 ≤ s) :
    extinctionProb k s ≤ Real.exp (-(s / 2)) := by
  have hhalf : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp (-(s * (1 - x ^ k))) ≤ Real.exp (-(s / 2)) := by
    intro x hx
    refine Real.exp_le_exp.mpr ?_
    have h1 : x ^ k ≤ 1 / 2 := (pow_le_of_le_one hx.1 (hx.2.trans (by norm_num)) (by omega)).trans hx.2
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ s)
    linarith
  have he : Real.exp (-(s / 2)) ≤ 1 / 2 := by
    have h1 : Real.exp (-(s / 2)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 := Real.exp_neg_one_lt_d9
    linarith
  let f (x : ℝ) : ℝ := x - Real.exp (-(s * (1 - x ^ k)))
  have hf0 : f 0 ≤ 0 := by simp only [f]; linarith [Real.exp_pos (-(s * (1 - (0 : ℝ) ^ k)))]
  have hf1 : 0 ≤ f (1 / 2) := by
    simp only [f]; linarith [hhalf (1 / 2) ⟨by norm_num, le_rfl⟩]
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by fun_prop : ContinuousOn f (Set.Icc 0 (1 / 2))) ⟨hf0, hf1⟩
  have hyeq : y = Real.exp (-(s * (1 - y ^ k))) := by simp only [f] at hy0; linarith
  refine ((extinctionProb_isLeast k s).2 ⟨⟨hy.1, hy.2.trans (by norm_num)⟩, hyeq⟩).trans ?_
  rw [hyeq]; exact hhalf y hy

/-- The component-entropy factor vanishes at large signal degree. -/
theorem componentFactor_tendsto_zero (hd : 2 ≤ d) :
    Tendsto (componentFactor d) atTop (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ => Real.exp (-(s / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
  have h1 : Tendsto (fun s : ℝ => s * Real.exp (-(s / 2))) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    have h3 := h2.const_mul 2
    rw [mul_zero] at h3
    refine h3.congr fun s => ?_
    simp only [Function.comp_apply, id, pow_one]; ring
  have h4 := h0.add h1
  rw [add_zero] at h4
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [eventually_ge_atTop 2] with s hs
  obtain ⟨hu0, hu1⟩ := extinctionProb_mem (d - 1) s
  have hu := extinctionProb_le_exp (k := d - 1) (by omega) hs
  unfold componentFactor
  set u := extinctionProb (d - 1) s
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hk1 : ((d - 1 : ℕ) : ℝ) / d ≤ 1 := by
    rw [div_le_one hd']; exact_mod_cast (by omega : d - 1 ≤ d)
  have hk0 : 0 ≤ ((d - 1 : ℕ) : ℝ) / d := by positivity
  have hpow : u ^ d ≤ u := pow_le_of_le_one hu0.le hu1 (by omega)
  have h5 : ((d - 1 : ℕ) : ℝ) / d * s * u ^ d ≤ s * Real.exp (-(s / 2)) := by
    calc _ ≤ 1 * s * u ^ d := by gcongr
      _ ≤ 1 * s * Real.exp (-(s / 2)) := by gcongr; exact hpow.trans hu
      _ = _ := by ring
  have h6 : 0 ≤ ((d - 1 : ℕ) : ℝ) / d * s * u ^ d := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Real.exp_pos (-(s / 2))]

/-- The Gaussian softmax entropy is positive. -/
theorem gaussianEntropy_pos (hq : 2 ≤ q) {μ : ℝ} (hμ : 0 ≤ μ) : 0 < gaussianEntropy q μ := by
  rw [gaussianEntropy_eq_integral_gaussianReal q hμ]
  have hpos (z : Fin q → ℝ) : 0 < softmaxEntropy z := by
    have hS : 0 < ∑ j, Real.exp (z j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, by omega⟩, mem_univ _⟩
    have hlt (r : Fin q) : 0 < softmax z r ∧ softmax z r < 1 := by
      unfold softmax
      refine ⟨div_pos (Real.exp_pos _) hS, (div_lt_one hS).mpr ?_⟩
      obtain ⟨r', hr'⟩ : ∃ r' : Fin q, r' ≠ r := by
        have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
        exact exists_ne r
      exact Finset.single_lt_sum hr' (mem_univ r) (mem_univ r') (Real.exp_pos _)
        fun _ _ _ => (Real.exp_pos _).le
    unfold softmaxEntropy
    refine Finset.sum_pos (fun r _ => ?_) ⟨⟨0, by omega⟩, mem_univ _⟩
    rw [Real.negMulLog, neg_mul, neg_pos]
    exact mul_neg_of_pos_of_neg (hlt r).1 (Real.log_neg (hlt r).1 (hlt r).2)
  have hcont : Continuous (fun z : Fin q → ℝ => softmaxEntropy z) :=
    continuous_softmaxEntropy fun i => continuous_apply i
  rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z).le)]
  · have : Function.support (fun z : Fin q → ℝ => softmaxEntropy z) = Set.univ :=
      Set.eq_univ_of_forall fun z => (hpos z).ne'
    rw [this]
    simp
  · refine Integrable.of_bound hcont.aestronglyMeasurable (q : ℝ) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos z)]
    exact softmaxEntropy_le_card _

/-- Finite Poisson box sum of the local entropy. -/
noncomputable def poissonBoxSum (d q : ℕ) (a b : ℝ) (u : Finset (Fin q → ℕ)) : ℝ :=
  ∑ τ ∈ u, (∏ r : Fin q, poissonWeight (monoFrac q d * if r.val = 0 then a else b) (τ r)) *
    softmaxEntropy (fun r => (τ r : ℝ) * Real.log (a / b))

/-- Concavity-box sum of the Gaussian softmax entropy. -/
noncomputable def gaussianBoxSum (d q N : ℕ) (K₀ B : ℝ) : ℝ :=
  ∑ t : Fin q → Fin N, (∏ i, normalBinMass B N (t i).val) *
    boxEntropy (gaussianLogits (gaussianSnr d q K₀) (fun i => gridMidpoint B N (t i).val))
      (gridStep B N * Real.sqrt (gaussianSnr d q K₀))

/-- The finite box for `(s, b) = (25, 1851)`. -/
def box25 : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun r => if r.val = 0 then Finset.Icc 31 156 else Finset.Icc 14 123

/-- The finite box for `(s, b) = (30, 2671)`. -/
def box30 : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun r => if r.val = 0 then Finset.Icc 56 202 else Finset.Icc 35 163

/-- **Three communities in 4-uniform hypergraphs, finite degree.** The hypotheses are the finite
inequalities certified by outward-rounded arithmetic. -/
theorem recovery_four_three_finite :
    (Real.log (3 : ℕ) < likelihoodRate 4 3 2526 1851 + poissonBoxSum 4 3 2526 1851 box25 →
      ksRatio 4 3 2526 1851 = 1875 / 1876 ∧ WeakRecovery 4 3 2526 1851) ∧
    (Real.log (3 : ℕ) < likelihoodRate 4 3 3481 2671 + poissonBoxSum 4 3 3481 2671 box30 →
      ksRatio 4 3 3481 2671 = 2700 / 2701 ∧ WeakRecovery 4 3 3481 2671) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  rotate_left
  · refine weakRecovery_of_poisson_box (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) box25 ?_
    unfold poissonBoxSum at h
    with_reducible exact h
  rotate_left
  · refine weakRecovery_of_poisson_box (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) box30 ?_
    unfold poissonBoxSum at h
    with_reducible exact h
  all_goals
    unfold ksRatio monoFrac meanDegree monoFrac
    norm_num

/-- Gaussian box reduction at Kesten--Stigum ratio `K₀`. -/
theorem weakRecovery_of_gaussian_box (hq : 2 ≤ q) (hd : 3 ≤ d) {N : ℕ} (hN : 0 < N) {K₀ B : ℝ}
    (hK : 0 < K₀) (hB : 0 < B) (h : Real.log q < limitRate d q K₀ + gaussianBoxSum d q N K₀ B) :
    ∀ᶠ s in atTop,
      ksRatio d q (withinDegree d q (ksBackground d K₀ s) s) (ksBackground d K₀ s) = K₀ ∧
      WeakRecovery d q (withinDegree d q (ksBackground d K₀ s) s) (ksBackground d K₀ s) := by
  have h1 : gaussianBoxSum d q N K₀ B ≤ gaussianEntropy q (gaussianSnr d q K₀) :=
    gaussian_box_lower_bound d q N hd hq hN K₀ B hK hB
  filter_upwards [weakRecovery_large_degree hq (by omega) hK (h.trans_le (add_le_add le_rfl h1)),
    eventually_gt_atTop 0] with s h2 hs
  exact ⟨ksRatio_ksBackground (by omega) (by omega) hK hs, h2⟩

/-- **Three communities in 4-uniform hypergraphs at ratio `0.95`.** -/
theorem recovery_four_three_large
    (h : Real.log (3 : ℕ) < limitRate 4 3 (95 / 100) + gaussianBoxSum 4 3 120 (95 / 100) (46 / 10)) :
    ∀ᶠ s in atTop, ksRatio 4 3 (withinDegree 4 3 (ksBackground 4 (95 / 100) s) s)
        (ksBackground 4 (95 / 100) s) = 95 / 100 ∧
      WeakRecovery 4 3 (withinDegree 4 3 (ksBackground 4 (95 / 100) s) s)
        (ksBackground 4 (95 / 100) s) := by
  refine weakRecovery_of_gaussian_box (N := 120) (B := 46 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  with_reducible exact h

/-- **Four communities in 3-uniform hypergraphs at ratio `0.996`.** -/
theorem recovery_three_four_large
    (h : Real.log (4 : ℕ) < limitRate 3 4 (996 / 1000) + gaussianBoxSum 3 4 110 (996 / 1000) (46 / 10)) :
    ∀ᶠ s in atTop, ksRatio 3 4 (withinDegree 3 4 (ksBackground 3 (996 / 1000) s) s)
        (ksBackground 3 (996 / 1000) s) = 996 / 1000 ∧
      WeakRecovery 3 4 (withinDegree 3 4 (ksBackground 3 (996 / 1000) s) s)
        (ksBackground 3 (996 / 1000) s) := by
  refine weakRecovery_of_gaussian_box (N := 110) (B := 46 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  with_reducible exact h

/-- The remaining small cases in which the large-degree condition fails. -/
theorem limitRate_small_cases :
    limitRate 3 2 1 < Real.log 2 ∧ limitRate 3 3 1 < Real.log 3 ∧
      limitRate 4 2 1 < Real.log 2 := by
  have h2 := Real.log_two_gt_d9
  have h3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  unfold limitRate
  refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> linarith

/-- **Component-entropy sub-KS thresholds.** For `d = 3, …, 7` and `q ≥ 5, 4, 3, 3, 2` recovery
holds at some ratio below one, for all large signal degrees. -/
theorem subKS_component_thresholds {d q : ℕ}
    (h : (d = 3 ∧ 5 ≤ q) ∨ (d = 4 ∧ 4 ≤ q) ∨ (d = 5 ∧ 3 ≤ q) ∨ (d = 6 ∧ 3 ≤ q) ∨ (d = 7 ∧ 2 ≤ q)) :
    2 * d * ((d - 1 : ℕ) : ℝ) * Real.log q / ((q : ℝ) ^ (d - 1) - 1) < 1 ∧
    ∀ K₀ : ℝ, 2 * d * ((d - 1 : ℕ) : ℝ) * Real.log q / ((q : ℝ) ^ (d - 1) - 1) < K₀ →
      ∀ᶠ s in atTop,
        ksRatio d q (withinDegree d q (ksBackground d K₀ s) s) (ksBackground d K₀ s) = K₀ ∧
        WeakRecovery d q (withinDegree d q (ksBackground d K₀ s) s) (ksBackground d K₀ s) := by
  obtain ⟨h3, h4, h5, h6, h7, -⟩ := limitRate_thresholds
  have hdq : 2 ≤ d ∧ 2 ≤ q ∧ Real.log q < limitRate d q 1 := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨by norm_num, by omega, h3 q h⟩
    · exact ⟨by norm_num, by omega, h4 q h⟩
    · exact ⟨by norm_num, by omega, h5 q h⟩
    · exact ⟨by norm_num, by omega, h6 q h⟩
    · exact ⟨by norm_num, by omega, h7 q h⟩
  obtain ⟨hd, hq, hlim⟩ := hdq
  have hk : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hQ : 0 < (q : ℝ) ^ (d - 1) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hlog : 0 < Real.log q := Real.log_pos hq1
  constructor
  · unfold limitRate at hlim
    rw [lt_div_iff₀ (by positivity)] at hlim
    rw [div_lt_one hQ]
    linarith
  · intro K₀ hK
    have hK0 : 0 < K₀ := lt_trans (by positivity) hK
    filter_upwards [weakRecovery_of_limitRate hq hd hK, eventually_gt_atTop 0] with s h1 hs
    exact ⟨ksRatio_ksBackground (by omega) hd hK0 hs, h1⟩

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
