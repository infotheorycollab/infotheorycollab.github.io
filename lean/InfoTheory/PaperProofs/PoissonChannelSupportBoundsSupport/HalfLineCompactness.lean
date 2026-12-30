/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.PeakLocalLimit
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Theorem 4 (Compactness & Output Limit): Tilted Prokhorov Extraction & Uniform `q_B → φ * μ`

Provides the measure-theoretic compactness and output-density convergence layer for Theorem 4:
1. `exp_dtpcCapNats_le_sqrt`: unconditional upper bound `exp(C_A) ≤ 9 e √B` for `B ≥ 1`.
2. `tentBCF`: continuous piecewise-linear tent function on `[a, b]` supported in `(a - 1, b + 1)`.
3. `truncPeakMeasure` & `tiltedPeakMeasure`: truncated peak measure on `[0, ⌊√B / 2⌋)` and its
   `e^{-x}`-tilted finite measure with uniform mass bounds `b e^{-H} ≤ m ≤ 15` and exponential
   tightness `ν ([0, k]ᶜ) ≤ 15 e^{-k}`.
4. `extract_tilted_subseq`: Prokhorov subsequence extraction along any sequence with `S_n → ∞`,
   yielding a nonzero cell-bounded measure `μ` on `[0, ∞)` with finite Gaussian-tilted
   exponential moments and weak convergence of the `e^{-x}`-tilted measures.
5. `peakScaledQ_tendsto_uniform`: uniform convergence `peakScaledQ (opt (φ n)) y → (φ * μ)(t_y)`
   on every compact `t`-interval `[-T, T]`.
-/

open scoped BigOperators Topology Real Classical NNReal BoundedContinuousFunction
open Filter Real Set MeasureTheory Metric
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Global `O(√B)` Bound on `exp(C_A)` & Piecewise-Linear Tent Functions -/

/-- Unconditional upper bound `exp(C_A) ≤ 9 e √(A + λ₀)` for `A + λ₀ ≥ 1` from Lemma 1. -/
lemma exp_dtpcCapNats_le_sqrt {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (hB1 : 1 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A) :
    Real.exp (dtpcCapNats lam₀ A A) ≤ 9 * Real.exp 1 * Real.sqrt (A + lam₀) := by
  set B : ℝ := A + lam₀
  have hB_pos : 0 < B := by linarith
  set N : ℕ := Nat.ceil (2 * Real.sqrt B) + 1
  have hcov : ∀ i : Fin opt.k, Nat.floor (2 * Real.sqrt (opt.pts i + lam₀)) ∈ Finset.range N := by
    intro i
    rw [Finset.mem_range]
    have hu_le : opt.pts i + lam₀ ≤ B := by dsimp [B]; linarith [(opt.pts_mem i).2]
    have hrt : 2 * Real.sqrt (opt.pts i + lam₀) ≤ 2 * Real.sqrt B := by gcongr
    have hfl : Nat.floor (2 * Real.sqrt (opt.pts i + lam₀)) ≤ Nat.ceil (2 * Real.sqrt B) :=
      Nat.floor_le_of_le (hrt.trans (Nat.le_ceil _))
    dsimp [N]; omega
  have hcell_sum : ∀ j : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => Nat.floor (2 * Real.sqrt (opt.pts i + lam₀)) = j),
        Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i ≤ Real.exp 1 := by
    intro j
    have h1 := opt.rootCellMass_le hlam hA j
    have hsub : Finset.univ.filter (fun i : Fin opt.k => Nat.floor (2 * Real.sqrt (opt.pts i + lam₀)) = j) ⊆
        Finset.univ.filter (fun i : Fin opt.k => opt.pts i + lam₀ ∈ unitCell j) := by
      intro i hi
      have hfl := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, add_nonneg (opt.pts_mem i).1 hlam, ?_, ?_⟩
      · change (j : ℝ) ≤ 2 * Real.sqrt (opt.pts i + lam₀)
        rw [← hfl]; exact Nat.floor_le (by positivity)
      · change 2 * Real.sqrt (opt.pts i + lam₀) < (j : ℝ) + 1
        rw [← hfl]; exact Nat.lt_floor_add_one _
    have hmono : ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => Nat.floor (2 * Real.sqrt (opt.pts i + lam₀)) = j),
        Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => opt.pts i + lam₀ ∈ unitCell j),
        Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
        mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hmono
    rw [← Finset.mul_sum]
    exact hmono.trans h1
  have htot : Real.exp (dtpcCapNats lam₀ A A) =
      ∑ j ∈ Finset.range N,
        ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => Nat.floor (2 * Real.sqrt (opt.pts i + lam₀)) = j),
          Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i := by
    rw [Finset.sum_fiberwise_of_maps_to (fun i _ => hcov i),
      ← Finset.mul_sum, opt.w.sum_one, mul_one]
  rw [htot]
  have hsum_le : ∑ j ∈ Finset.range N,
      ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => Nat.floor (2 * Real.sqrt (opt.pts i + lam₀)) = j),
        Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i ≤ (N : ℝ) * Real.exp 1 := by
    calc _ ≤ ∑ _j ∈ Finset.range N, Real.exp 1 := Finset.sum_le_sum fun j _ => hcell_sum j
      _ = (N : ℝ) * Real.exp 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN_le : (N : ℝ) ≤ 9 * Real.sqrt B := by
    have h1 : (Nat.ceil (2 * Real.sqrt B) : ℝ) < 2 * Real.sqrt B + 1 := Nat.ceil_lt_add_one (by positivity)
    have hrt1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB1
    dsimp [N]; push_cast; linarith
  have h9e : (N : ℝ) * Real.exp 1 ≤ (9 * Real.sqrt B) * Real.exp 1 :=
    mul_le_mul_of_nonneg_right hN_le (Real.exp_pos 1).le
  linarith

/-- Continuous piecewise-linear tent function equal to `1` on `[a, b]` and `0` outside `(a - δ, b + δ)`. -/
noncomputable def tentFn (a b δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)))

lemma tentFn_nonneg (a b δ x : ℝ) : 0 ≤ tentFn a b δ x := le_max_left _ _

lemma tentFn_le_one (a b δ x : ℝ) : tentFn a b δ x ≤ 1 := by
  unfold tentFn; exact max_le zero_le_one (min_le_left _ _)

lemma tentFn_eq_one_of_mem {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc a b) : tentFn a b δ x = 1 := by
  unfold tentFn
  have h1 : 1 ≤ (x - (a - δ)) / δ := by rw [one_le_div hδ]; linarith [hx.1]
  have h2 : 1 ≤ ((b + δ) - x) / δ := by rw [one_le_div hδ]; linarith [hx.2]
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

lemma tentFn_eq_zero_of_notMem {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ∉ Ioo (a - δ) (b + δ)) :
    tentFn a b δ x = 0 := by
  unfold tentFn
  have hle : min ((x - (a - δ)) / δ) (((b + δ) - x) / δ) ≤ 0 := by
    rcases le_or_gt x (a - δ) with h1 | h1
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    · have h2 : b + δ ≤ x := by by_contra hlt; push_neg at hlt; exact hx ⟨h1, hlt⟩
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  rw [max_eq_left ((min_le_right _ _).trans hle)]

lemma continuous_tentFn (a b δ : ℝ) : Continuous (tentFn a b δ) := by
  unfold tentFn; fun_prop

/-- `BoundedContinuousFunction` version of `tentFn a b δ`. -/
noncomputable def tentBCF (a b δ : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨tentFn a b δ, continuous_tentFn a b δ⟩ 1
    (fun x y => by
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [tentFn_nonneg a b δ x, tentFn_le_one a b δ x,
        tentFn_nonneg a b δ y, tentFn_le_one a b δ y])

/-! ## 2. Truncated & Tilted Peak Measures and Uniform Tightness -/

/-- Truncated peak measure on `[0, ⌊√B / 2⌋)` for a `ShamaiOptimizer lam₀ A`. -/
noncomputable def truncPeakMeasure {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) : Measure ℝ :=
  (peakMeasure opt).restrict (Ico (0 : ℝ) ((Nat.floor (Real.sqrt (A + lam₀) / 2) : ℕ) : ℝ))

/-- Exponentially tilted truncated peak measure `ν_opt = e^{-x} dμ_opt` on `[0, ⌊√B / 2⌋)`. -/
noncomputable def tiltedPeakMeasure {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) : Measure ℝ :=
  (truncPeakMeasure opt).withDensity (fun x => ENNReal.ofReal (Real.exp (-x)))

lemma truncPeakMeasure_Iio_zero {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) :
    truncPeakMeasure opt (Iio 0) = 0 := by
  unfold truncPeakMeasure
  rw [Measure.restrict_apply measurableSet_Iio,
    show Iio (0 : ℝ) ∩ Ico (0 : ℝ) ((Nat.floor (Real.sqrt (A + lam₀) / 2) : ℕ) : ℝ) = ∅ by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ico, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 _; linarith,
    measure_empty]

lemma truncPeakMeasure_Ico_le {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (hB4 : 4 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A) (j : ℕ) :
    truncPeakMeasure opt (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal (3 * Real.exp 1) := by
  unfold truncPeakMeasure
  rw [Measure.restrict_apply measurableSet_Ico]
  set N : ℕ := Nat.floor (Real.sqrt (A + lam₀) / 2)
  by_cases hj : j < N
  · have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
    have hN_le : (N : ℝ) ≤ Real.sqrt (A + lam₀) / 2 := Nat.floor_le (by positivity)
    exact (measure_mono inter_subset_left).trans
      (peakMeasure_Ico_le hlam hA opt (Nat.cast_nonneg j) (hj1.trans hN_le))
  · push_neg at hj
    have hemp : Ico (j : ℝ) ((j : ℝ) + 1) ∩ Ico (0 : ℝ) (N : ℝ) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 _
      have : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith [h1.1]
    rw [hemp, measure_empty]; exact bot_le

/-- Exponential tail bound for `tiltedPeakMeasure`: `ν_opt ([0, k]ᶜ) ≤ 15 e^{-k}` for every `k : ℕ`. -/
lemma tiltedPeakMeasure_compl_Icc_le {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (hB4 : 4 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A) (k : ℕ) :
    tiltedPeakMeasure opt (Icc (0 : ℝ) (k : ℝ))ᶜ ≤ ENNReal.ofReal (15 * Real.exp (-(k : ℝ))) := by
  unfold tiltedPeakMeasure
  rw [withDensity_apply _ measurableSet_Icc.compl]
  -- Decompose `[0, k]ᶜ ∩ [0, ∞) = ⋃_{j ≥ k} (Ico j (j+1) ∩ Ioi k) ⊆ ⋃_{j ≥ k} Ico j (j+1)`:
  have hsub : (Icc (0 : ℝ) (k : ℝ))ᶜ ⊆ Iio 0 ∪ ⋃ n : ℕ, Ico ((k + n : ℕ) : ℝ) (((k + n : ℕ) : ℝ) + 1) := by
    intro x hx
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · exact Or.inl hlt
    · right; simp only [mem_iUnion, mem_Ico]
      have hx_nn : 0 ≤ x := (Nat.cast_nonneg k).trans hgt.le
      have hk_le : k ≤ Nat.floor x := Nat.le_floor hgt.le
      refine ⟨Nat.floor x - k, ?_, ?_⟩
      · rw [Nat.add_sub_cancel' hk_le]; exact Nat.floor_le hx_nn
      · rw [Nat.add_sub_cancel' hk_le]; exact Nat.lt_floor_add_one x
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ =>
      Ico ((k + n : ℕ) : ℝ) (((k + n : ℕ) : ℝ) + 1)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((k + i : ℕ) : ℝ) + 1 ≤ ((k + j : ℕ) : ℝ) := by exact_mod_cast (show k + i + 1 ≤ k + j by omega)
      linarith [hi.2, hj.1]
    · have : ((k + j : ℕ) : ℝ) + 1 ≤ ((k + i : ℕ) : ℝ) := by exact_mod_cast (show k + j + 1 ≤ k + i by omega)
      linarith [hi.1, hj.2]
  have hmono := lintegral_mono_set (μ := truncPeakMeasure opt) (f := fun x => ENNReal.ofReal (Real.exp (-x))) hsub
  have hunion : ∫⁻ x in Iio (0 : ℝ) ∪ ⋃ n : ℕ, Ico ((k + n : ℕ) : ℝ) (((k + n : ℕ) : ℝ) + 1),
      ENNReal.ofReal (Real.exp (-x)) ∂truncPeakMeasure opt ≤
      (∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) ∂truncPeakMeasure opt) +
      ∫⁻ x in ⋃ n : ℕ, Ico ((k + n : ℕ) : ℝ) (((k + n : ℕ) : ℝ) + 1),
        ENNReal.ofReal (Real.exp (-x)) ∂truncPeakMeasure opt :=
    lintegral_union_le _ _ _
  rw [setLIntegral_measure_zero _ _ (truncPeakMeasure_Iio_zero opt), zero_add,
    lintegral_iUnion (fun _ => measurableSet_Ico) hdisj] at hunion
  have hterm : ∀ n : ℕ, ∫⁻ x in Ico ((k + n : ℕ) : ℝ) (((k + n : ℕ) : ℝ) + 1),
      ENNReal.ofReal (Real.exp (-x)) ∂truncPeakMeasure opt ≤
      ENNReal.ofReal (3 * Real.exp 1 * Real.exp (-(k : ℝ)) * (Real.exp (-1)) ^ n) := by
    intro n
    calc ∫⁻ x in Ico ((k + n : ℕ) : ℝ) (((k + n : ℕ) : ℝ) + 1),
          ENNReal.ofReal (Real.exp (-x)) ∂truncPeakMeasure opt
        ≤ ∫⁻ _x in Ico ((k + n : ℕ) : ℝ) (((k + n : ℕ) : ℝ) + 1),
          ENNReal.ofReal (Real.exp (-((k + n : ℕ) : ℝ))) ∂truncPeakMeasure opt :=
          setLIntegral_mono' measurableSet_Ico fun x hx =>
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hx.1]))
      _ = ENNReal.ofReal (Real.exp (-((k + n : ℕ) : ℝ))) *
            truncPeakMeasure opt (Ico ((k + n : ℕ) : ℝ) (((k + n : ℕ) : ℝ) + 1)) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (-((k + n : ℕ) : ℝ))) * ENNReal.ofReal (3 * Real.exp 1) :=
          mul_le_mul_right (truncPeakMeasure_Ico_le hlam hA hB4 opt (k + n)) _
      _ = ENNReal.ofReal (3 * Real.exp 1 * Real.exp (-(k : ℝ)) * (Real.exp (-1)) ^ n) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          rw [← Real.exp_nat_mul, mul_assoc (3 * Real.exp 1), ← Real.exp_add]
          push_cast
          rw [show -(k : ℝ) + (n : ℝ) * -1 = -((k : ℝ) + (n : ℝ)) by ring]
          ring
  have hsum_geo : Summable (fun n : ℕ => 3 * Real.exp 1 * Real.exp (-(k : ℝ)) * (Real.exp (-1)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have hgeo_le : ∑' n : ℕ, 3 * Real.exp 1 * Real.exp (-(k : ℝ)) * (Real.exp (-1)) ^ n ≤
      15 * Real.exp (-(k : ℝ)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
    -- `3 * e / (1 - e^{-1}) = 3 * e^2 / (e - 1)`. Using `2.718 < e < 2.719`: `3 * e^2 / (e - 1) < 12.9 < 15`!
    have he_lo : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_hi : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
    have h1e : 0 < 1 - Real.exp (-1) := by
      rw [Real.exp_neg, sub_pos, inv_lt_one_iff₀]; right; linarith
    have hrat : 3 * Real.exp 1 * (1 - Real.exp (-1))⁻¹ ≤ 15 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h1e, Real.exp_neg]
      have hinv : (Real.exp 1)⁻¹ ≤ 10 / 27 := by
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hrat (Real.exp_pos (-(k : ℝ))).le
    linarith
  calc ∫⁻ x in (Icc (0 : ℝ) (k : ℝ))ᶜ, ENNReal.ofReal (Real.exp (-x)) ∂truncPeakMeasure opt
      ≤ ∑' n : ℕ, ∫⁻ x in Ico ((k + n : ℕ) : ℝ) (((k + n : ℕ) : ℝ) + 1),
          ENNReal.ofReal (Real.exp (-x)) ∂truncPeakMeasure opt := hmono.trans hunion
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (3 * Real.exp 1 * Real.exp (-(k : ℝ)) * (Real.exp (-1)) ^ n) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n : ℕ, 3 * Real.exp 1 * Real.exp (-(k : ℝ)) * (Real.exp (-1)) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_geo).symm
    _ ≤ ENNReal.ofReal (15 * Real.exp (-(k : ℝ))) := ENNReal.ofReal_le_ofReal hgeo_le

lemma tiltedPeakMeasure_univ_le {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (hB4 : 4 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A) :
    tiltedPeakMeasure opt univ ≤ ENNReal.ofReal 15 := by
  have h1 : tiltedPeakMeasure opt univ = tiltedPeakMeasure opt (Icc (0 : ℝ) 0) +
      tiltedPeakMeasure opt (Icc (0 : ℝ) 0)ᶜ := by
    rw [← measure_union disjoint_compl_right measurableSet_Icc.compl, union_compl_self]
  -- Wait: `[0, 0] = {0}` has mass `≤ 3 e` at `0`! Better: just use `lintegral_le_tsum_cells` directly on `univ`!
  unfold tiltedPeakMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcell_bd : ∀ j : ℕ, ∀ x ∈ Ico (j : ℝ) ((j : ℝ) + 1), Real.exp (-x) ≤ Real.exp (-(j : ℝ)) :=
    fun j x hx => Real.exp_le_exp.mpr (by linarith [hx.1])
  have h1 := lintegral_le_tsum_cells (by positivity : 0 ≤ 3 * Real.exp 1)
    (truncPeakMeasure_Iio_zero opt) (truncPeakMeasure_Ico_le hlam hA hB4 opt) hcell_bd
  have hsum : Summable (fun j : ℕ => Real.exp (-(j : ℝ))) := by
    have heq : (fun j : ℕ => Real.exp (-(j : ℝ))) = fun j : ℕ => (Real.exp (-1)) ^ j := by
      ext j; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]; exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have htsum : ∑' j : ℕ, Real.exp (-(j : ℝ)) = (1 - Real.exp (-1))⁻¹ := by
    have heq : (fun j : ℕ => Real.exp (-(j : ℝ))) = fun j : ℕ => (Real.exp (-1)) ^ j := by
      ext j; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
  have hrat : 3 * Real.exp 1 * (1 - Real.exp (-1))⁻¹ ≤ 15 := by
    have he_lo : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_hi : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
    have h1e : 0 < 1 - Real.exp (-1) := by
      rw [Real.exp_neg, sub_pos, inv_lt_one_iff₀]; right; linarith
    rw [← div_eq_mul_inv, div_le_iff₀ h1e, Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ ≤ 10 / 27 := by
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    nlinarith
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂truncPeakMeasure opt
      ≤ ENNReal.ofReal (3 * Real.exp 1) * ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(j : ℝ))) := h1
    _ = ENNReal.ofReal (3 * Real.exp 1) * ENNReal.ofReal (∑' j : ℕ, Real.exp (-(j : ℝ))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsum]
    _ = ENNReal.ofReal (3 * Real.exp 1 * (1 - Real.exp (-1))⁻¹) := by
        rw [htsum, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal 15 := ENNReal.ofReal_le_ofReal hrat

/-- Uniform lower bound on the total mass of `tiltedPeakMeasure` for large `B = A + λ₀`. -/
lemma exists_tiltedPeakMeasure_univ_ge :
    ∃ (m_lo B₀ : ℝ), 0 < m_lo ∧ 16 ≤ B₀ ∧
      ∀ {lam₀ A : ℝ}, 0 ≤ lam₀ → 0 < A → B₀ ≤ A + lam₀ →
        ∀ (opt : ShamaiOptimizer lam₀ A),
          ENNReal.ofReal m_lo ≤ tiltedPeakMeasure opt univ := by
  obtain ⟨H, b, B₁, hH, hb, hB1, hnd⟩ := peakMeasure_nondeg
  set B₀ : ℝ := max B₁ (max 16 ((2 * (H + 2)) ^ 2))
  refine ⟨b * Real.exp (-H), B₀, by positivity, (le_max_left _ _).trans (le_max_right _ _),
    fun {lam₀ A} hlam hA hB opt => ?_⟩
  have hB_B1 : B₁ ≤ A + lam₀ := (le_max_left _ _).trans hB
  have hB_H : (2 * (H + 2)) ^ 2 ≤ A + lam₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have hrt_ge : 2 * (H + 2) ≤ Real.sqrt (A + lam₀) := by
    have h := Real.sqrt_le_sqrt hB_H
    rwa [Real.sqrt_sq (by positivity)] at h
  have hH_lt : H < ((Nat.floor (Real.sqrt (A + lam₀) / 2) : ℕ) : ℝ) := by
    have h1 : H + 2 ≤ Real.sqrt (A + lam₀) / 2 := by linarith
    have h2 : Real.sqrt (A + lam₀) / 2 - 1 < (Nat.floor (Real.sqrt (A + lam₀) / 2) : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.sqrt (A + lam₀) / 2)]
    linarith
  have hsub : Icc (0 : ℝ) H ⊆ Ico (0 : ℝ) ((Nat.floor (Real.sqrt (A + lam₀) / 2) : ℕ) : ℝ) :=
    fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hH_lt⟩
  unfold tiltedPeakMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ENNReal.ofReal (b * Real.exp (-H))
      = ENNReal.ofReal (Real.exp (-H)) * ENNReal.ofReal b := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    _ ≤ ENNReal.ofReal (Real.exp (-H)) * peakMeasure opt (Icc (0 : ℝ) H) :=
        mul_le_mul_right (hnd hlam hA hB_B1 opt) _
    _ = ENNReal.ofReal (Real.exp (-H)) * truncPeakMeasure opt (Icc (0 : ℝ) H) := by
        unfold truncPeakMeasure
        rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub]
    _ = ∫⁻ _x in Icc (0 : ℝ) H, ENNReal.ofReal (Real.exp (-H)) ∂truncPeakMeasure opt :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Icc (0 : ℝ) H, ENNReal.ofReal (Real.exp (-x)) ∂truncPeakMeasure opt :=
        setLIntegral_mono' measurableSet_Icc fun x hx =>
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hx.2]))
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂truncPeakMeasure opt :=
        setLIntegral_le_lintegral _ _

/-! ## 3. Prokhorov Subsequence Extraction (`extract_tilted_subseq`) -/

/-- **Prokhorov Subsequence Extraction for Tilted Peak Measures:**
    Along any sequence `(lam₀_n, A_n, opt_n)` with `B_n = A_n + lam₀_n → ∞`, there exists a
    strictly increasing subsequence `φ : ℕ → ℕ` and a Borel measure `μ` on `ℝ` such that:
    - `μ (Iio 0) = 0`, `μ univ ≠ 0`, `∀ j : ℕ, μ (Ico j (j + 1)) ≤ ofReal (9 * exp 1)`,
    - `μ` has finite Gaussian-tilted exponential moments of all orders,
    - for every `f : ℝ →ᵇ ℝ`,
      `∫ x, f x * exp(-x) ∂truncPeakMeasure (opt (φ n)) → ∫ x, f x * exp(-x) ∂μ`. -/
theorem extract_tilted_subseq
    {lam₀ A : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hB_tend : Tendsto (fun n => A n + lam₀ n) atTop atTop)
    (opt : ∀ n, ShamaiOptimizer (lam₀ n) (A n)) :
    ∃ (φ : ℕ → ℕ) (μ : Measure ℝ),
      StrictMono φ ∧
      μ (Iio 0) = 0 ∧
      μ univ ≠ 0 ∧
      (∀ j : ℕ, μ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal (9 * Real.exp 1)) ∧
      IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))) ∧
      (∀ M : ℝ, 0 < M → Integrable (fun x : ℝ => Real.exp (M * |x|))
        (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))))) ∧
      (∀ f : ℝ →ᵇ ℝ,
        Tendsto (fun n => ∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt (φ n)))
          atTop (nhds (∫ x, f x * Real.exp (-x) ∂μ))) := by
  obtain ⟨m_lo, B₀, hm_lo_pos, hB0_16, hmass_ge⟩ := exists_tiltedPeakMeasure_univ_ge
  have hev : ∀ᶠ n in atTop, B₀ ≤ A n + lam₀ n := hB_tend.eventually (eventually_ge_atTop B₀)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  -- For `n ≥ N₀`, define `m_n := (tiltedPeakMeasure (opt n) univ).toReal ∈ [m_lo, 15]` and
  -- `P_n := (ENNReal.ofReal m_n⁻¹) • tiltedPeakMeasure (opt n) : ProbabilityMeasure ℝ`.
  let mSeq : ℕ → ℝ := fun n =>
    if h : N₀ ≤ n then (tiltedPeakMeasure (opt n) univ).toReal else m_lo
  have hm_bounds : ∀ n, mSeq n ∈ Icc m_lo 15 := by
    intro n; dsimp [mSeq]
    split_ifs with hn
    · have hB := hN₀ n hn
      have hhi := tiltedPeakMeasure_univ_le (hlam n) (hA n) (by linarith) (opt n)
      have hlo := hmass_ge (hlam n) (hA n) hB (opt n)
      constructor
      · exact (ENNReal.toReal_ofReal hm_lo_pos.le).symm.trans_le
          (ENNReal.toReal_mono (hhi.trans_lt ENNReal.ofReal_lt_top).ne hlo)
      · exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hhi).trans_eq
          (ENNReal.toReal_ofReal (by norm_num))
    · have hB := hN₀ N₀ le_rfl
      have hhi := tiltedPeakMeasure_univ_le (hlam N₀) (hA N₀) (by linarith) (opt N₀)
      have hlo := hmass_ge (hlam N₀) (hA N₀) hB (opt N₀)
      have hle15 : m_lo ≤ 15 := by
        have := ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 15) |>.mp (hlo.trans hhi)
        exact this
      exact ⟨le_rfl, hle15⟩
  let PSeq_pos : ∀ n, N₀ ≤ n → ProbabilityMeasure ℝ := fun n h =>
    ⟨ENNReal.ofReal (mSeq n)⁻¹ • tiltedPeakMeasure (opt n), by
      refine ⟨?_⟩
      rw [Measure.smul_apply, smul_eq_mul]
      have hB := hN₀ n h
      have hhi := tiltedPeakMeasure_univ_le (hlam n) (hA n) (by linarith) (opt n)
      have hfin : tiltedPeakMeasure (opt n) univ ≠ ⊤ := (hhi.trans_lt ENNReal.ofReal_lt_top).ne
      have hm_pos : 0 < mSeq n := lt_of_lt_of_le hm_lo_pos (hm_bounds n).1
      have heq : tiltedPeakMeasure (opt n) univ = ENNReal.ofReal (mSeq n) := by
        dsimp [mSeq]; rw [if_pos h, ENNReal.ofReal_toReal hfin]
      rw [heq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), inv_mul_cancel₀ hm_pos.ne',
        ENNReal.ofReal_one]⟩
  let PSeq_zero : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let PSeq : ℕ → ProbabilityMeasure ℝ := fun n =>
    if h : N₀ ≤ n then PSeq_pos n h else PSeq_zero
  -- Tightness sequence `u k := (15 / m_lo) * exp(-k) → 0`:
  let u : ℕ → ℝ≥0 := fun k => ⟨(15 / m_lo) * Real.exp (-(k : ℝ)), by positivity⟩
  have hu_tend : Tendsto u atTop (nhds 0) := by
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun k : ℕ => (15 / m_lo) * Real.exp (-(k : ℝ))) atTop (nhds ((15 / m_lo) * 0)) := by
      refine tendsto_const_nhds.mul ?_
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    exact h1
  let Kset : Set (ProbabilityMeasure ℝ) := {P | ∀ k : ℕ, P (Icc (0 : ℝ) (k : ℝ))ᶜ ≤ u k}
  have hK_comp : IsCompact Kset :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu_tend
      (fun _ => isCompact_Icc) (Or.inl inferInstance)
  have hP_mem : ∀ n, PSeq n ∈ Kset := by
    intro n k
    by_cases hn : N₀ ≤ n
    · have hB := hN₀ n hn
      have hm_ge : m_lo ≤ mSeq n := (hm_bounds n).1
      have hm_pos : 0 < mSeq n := lt_of_lt_of_le hm_lo_pos hm_ge
      rw [← ENNReal.coe_le_coe]
      have hP_eq : ((PSeq n) (Icc (0 : ℝ) (k : ℝ))ᶜ : ENNReal) =
          (ENNReal.ofReal (mSeq n)⁻¹ • tiltedPeakMeasure (opt n)) (Icc (0 : ℝ) (k : ℝ))ᶜ := by
        have hp : PSeq n = PSeq_pos n hn := dif_pos hn
        rw [hp, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]; rfl
      rw [hP_eq, Measure.smul_apply, smul_eq_mul]
      calc ENNReal.ofReal (mSeq n)⁻¹ * tiltedPeakMeasure (opt n) (Icc (0 : ℝ) (k : ℝ))ᶜ
          ≤ ENNReal.ofReal (mSeq n)⁻¹ * ENNReal.ofReal (15 * Real.exp (-(k : ℝ))) :=
            mul_le_mul_right (tiltedPeakMeasure_compl_Icc_le (hlam n) (hA n) (by linarith) (opt n) k) _
        _ = ENNReal.ofReal ((mSeq n)⁻¹ * (15 * Real.exp (-(k : ℝ)))) :=
            (ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)).symm
        _ ≤ ENNReal.ofReal ((15 / m_lo) * Real.exp (-(k : ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            have hinv : (mSeq n)⁻¹ ≤ m_lo⁻¹ := inv_anti₀ hm_lo_pos hm_ge
            have h1 := mul_le_mul_of_nonneg_right hinv (show (0 : ℝ) ≤ 15 * Real.exp (-(k : ℝ)) by positivity)
            have h2 : m_lo⁻¹ * (15 * Real.exp (-(k : ℝ))) = (15 / m_lo) * Real.exp (-(k : ℝ)) := by ring
            linarith
        _ = (u k : ENNReal) := by
            rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
    · rw [← ENNReal.coe_le_coe]
      have hP_eq : ((PSeq n) (Icc (0 : ℝ) (k : ℝ))ᶜ : ENNReal) =
          Measure.dirac (0 : ℝ) (Icc (0 : ℝ) (k : ℝ))ᶜ := by
        have hp : PSeq n = PSeq_zero := dif_neg hn
        rw [hp, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]; rfl
      rw [hP_eq, Measure.dirac_apply' _ measurableSet_Icc.compl,
        Set.indicator_of_notMem (by simp : (0 : ℝ) ∉ (Icc (0 : ℝ) (k : ℝ))ᶜ)]
      exact bot_le
  -- Extract convergent subsequence `(P_{φ n}, m_{φ n}) → (P, m)` from `Kset ×ˢ Icc m_lo 15`:
  have hprod_comp : IsCompact (Kset ×ˢ Icc m_lo 15) := hK_comp.prod isCompact_Icc
  obtain ⟨⟨P, m⟩, ⟨_, hm_mem⟩, φ, hφ_mono, hφ_tend⟩ :=
    hprod_comp.tendsto_subseq (x := fun n => (PSeq n, mSeq n)) (fun n => ⟨hP_mem n, hm_bounds n⟩)
  have hP_tend : Tendsto (fun n => PSeq (φ n)) atTop (nhds P) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hm_tend : Tendsto (fun n => mSeq (φ n)) atTop (nhds m) :=
    (continuous_snd.tendsto _).comp hφ_tend
  have hm_pos : 0 < m := lt_of_lt_of_le hm_lo_pos hm_mem.1
  -- Define `ν = m • P` and `μ = e^x dν`:
  let ν : Measure ℝ := ENNReal.ofReal m • (P : Measure ℝ)
  let μ : Measure ℝ := ν.withDensity (fun x => ENNReal.ofReal (Real.exp x))
  have hν_eq : μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-x))) = ν := by
    dsimp [μ]
    rw [← withDensity_mul ν (by fun_prop) (by fun_prop)]
    have h1 : (fun x : ℝ => ENNReal.ofReal (Real.exp x)) * (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) = 1 := by
      ext x; simp only [Pi.mul_apply, Pi.one_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    rw [h1, withDensity_one]
  -- Key weak convergence identity on all `f : ℝ →ᵇ ℝ`:
  have htend_bcf : ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt (φ n)))
        atTop (nhds (∫ x, f x * Real.exp (-x) ∂μ)) := by
    intro f
    have hPf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_tend) f
    have hmul := hm_tend.mul hPf
    have hrhs : m * ∫ x, f x ∂P = ∫ x, f x * Real.exp (-x) ∂μ := by
      have h1 : ∫ x, f x ∂ν = m * ∫ x, f x ∂P := by
        dsimp [ν]; rw [integral_smul_measure, ENNReal.toReal_ofReal hm_pos.le, smul_eq_mul]
      rw [← h1, ← hν_eq,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
    rw [hrhs] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hφn : N₀ ≤ φ n := hn.trans (hφ_mono.id_le n)
    have hm_n_pos : 0 < mSeq (φ n) := lt_of_lt_of_le hm_lo_pos (hm_bounds (φ n)).1
    have hP_eq : (PSeq (φ n) : Measure ℝ) = ENNReal.ofReal (mSeq (φ n))⁻¹ • tiltedPeakMeasure (opt (φ n)) := by
      have hp : PSeq (φ n) = PSeq_pos (φ n) hφn := dif_pos hφn
      rw [hp]; rfl
    rw [hP_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hm_n_pos.le), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hm_n_pos.ne', one_mul]
    unfold tiltedPeakMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  -- Property 1: `μ (Iio 0) = 0`:
  have hsupp : μ (Iio 0) = 0 := by
    -- Show `ν (Iio 0) = 0` by covering `Iio 0` with `⋃ k : ℕ, Icc (-(k+1)) (-(1/(k+2)))` and testing with `tentBCF`!
    have hν0 : ν (Iio 0) = 0 := by
      have hunion : Iio (0 : ℝ) = ⋃ k : ℕ, Icc (-((k : ℝ) + 1)) (-(1 / ((k : ℝ) + 2))) := by
        ext x; simp only [mem_Iio, mem_iUnion, mem_Icc]
        constructor
        · intro hx
          obtain ⟨k₁, hk₁⟩ := exists_nat_gt (-x)
          obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / (-x))
          refine ⟨max k₁ k₂, ?_, ?_⟩
          · have h1 : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left k₁ k₂
            linarith
          · have h2 : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_right k₁ k₂
            have hpos : 0 < -x := by linarith
            have hden : 0 < ((max k₁ k₂ : ℕ) : ℝ) + 2 := by positivity
            have hmul1 : 1 < (k₂ : ℝ) * (-x) := by rwa [div_lt_iff₀ hpos] at hk₂
            have hdiv : 1 / (((max k₁ k₂ : ℕ) : ℝ) + 2) ≤ -x := by
              rw [div_le_iff₀ hden]; nlinarith
            linarith
        · rintro ⟨k, _, h2⟩
          have : 0 < 1 / ((k : ℝ) + 2) := by positivity
          linarith
      rw [hunion]
      refine measure_iUnion_null fun k => ?_
      set a : ℝ := -((k : ℝ) + 1)
      set b : ℝ := -(1 / ((k : ℝ) + 2))
      set δ : ℝ := 1 / (2 * ((k : ℝ) + 2))
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      have hbδ_lt : b + δ < 0 := by
        dsimp [b, δ]
        have hpos : 0 < (k : ℝ) + 2 := by positivity
        have heq : -(1 / ((k : ℝ) + 2)) + 1 / (2 * ((k : ℝ) + 2)) = -(1 / (2 * ((k : ℝ) + 2))) := by
          field_simp [hpos.ne']; ring
        rw [heq]; linarith
      let f : ℝ →ᵇ ℝ := tentBCF a b δ
      have hzero_n : ∀ n, ∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt (φ n)) = 0 := by
        intro n
        refine integral_eq_zero_of_ae ?_
        have hae : ∀ᵐ x ∂truncPeakMeasure (opt (φ n)), 0 ≤ x := by
          rw [ae_iff]; convert truncPeakMeasure_Iio_zero (opt (φ n)) using 2; ext x; simp
        filter_upwards [hae] with x hx
        have hnot : x ∉ Ioo (a - δ) (b + δ) := fun h => by linarith [h.2]
        have hf0 : f x = 0 := tentFn_eq_zero_of_notMem hδ_pos hnot
        rw [hf0, zero_mul]; rfl
      have hlim0 : ∫ x, f x * Real.exp (-x) ∂μ = 0 :=
        tendsto_nhds_unique (htend_bcf f) (by simp only [hzero_n]; exact tendsto_const_nhds)
      -- Convert back to `∫ f dν = 0`, which bounds `ν (Icc a b) = 0`:
      have hν_int0 : ∫ x, f x ∂ν = 0 := by
        rw [← hν_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        convert hlim0 using 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
      haveI : IsFiniteMeasure ν := ⟨by
        dsimp [ν]; rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
      have hle : (ν (Icc a b)).toReal ≤ ∫ x, f x ∂ν := by
        have h1 : (ν (Icc a b)).toReal = ∫ _x in Icc a b, (1 : ℝ) ∂ν := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
        rw [h1]
        have h2 : ∫ _x in Icc a b, (1 : ℝ) ∂ν = ∫ x in Icc a b, f x ∂ν :=
          setIntegral_congr_fun measurableSet_Icc fun x hx => (tentFn_eq_one_of_mem hδ_pos hx).symm
        rw [h2]
        exact setIntegral_le_integral (f.integrable ν) (Eventually.of_forall fun x => tentFn_nonneg a b δ x)
      have htr0 : (ν (Icc a b)).toReal = 0 := le_antisymm (hle.trans_eq hν_int0) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp htr0 |>.resolve_right (measure_ne_top ν _)
    dsimp [μ]
    rw [withDensity_apply _ measurableSet_Iio, setLIntegral_measure_zero _ _ hν0]
  -- Property 2: `μ univ ≠ 0`:
  have hnonzero : μ univ ≠ 0 := by
    intro h0
    have hν0 : ν univ = 0 := by
      have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp h0
      rw [← hν_eq, hμ0, withDensity_zero_left]; simp
    dsimp [ν] at hν0
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.ofReal_eq_zero] at hν0
    linarith
  -- Property 3: `∀ j : ℕ, μ (Ico j (j + 1)) ≤ ofReal (9 * exp 1)` via `tentBCF j (j + 1) 1`:
  have hcell : ∀ j : ℕ, μ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal (9 * Real.exp 1) := by
    intro j
    -- Test with `g(x) = tentFn j (j + 1) 1 x * exp x` (compactly supported on `[j - 1, j + 2]`, so bounded continuous!):
    have hcont_g : Continuous (fun x : ℝ => tentFn (j : ℝ) ((j : ℝ) + 1) 1 x * Real.exp x) :=
      (continuous_tentFn _ _ _).mul Real.continuous_exp
    have hbd_g : ∀ x : ℝ, |tentFn (j : ℝ) ((j : ℝ) + 1) 1 x * Real.exp x| ≤ Real.exp ((j : ℝ) + 2) := by
      intro x
      rw [abs_of_nonneg (mul_nonneg (tentFn_nonneg _ _ _ x) (Real.exp_pos _).le)]
      by_cases hx : x ∈ Ioo ((j : ℝ) - 1) ((j : ℝ) + 1 + 1)
      · calc tentFn (j : ℝ) ((j : ℝ) + 1) 1 x * Real.exp x
            ≤ 1 * Real.exp ((j : ℝ) + 2) :=
              mul_le_mul (tentFn_le_one _ _ _ x) (Real.exp_le_exp.mpr (by linarith [hx.2]))
                (Real.exp_pos _).le zero_le_one
          _ = Real.exp ((j : ℝ) + 2) := one_mul _
      · rw [tentFn_eq_zero_of_notMem zero_lt_one hx, zero_mul]; exact (Real.exp_pos _).le
    let gBCF : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => tentFn (j : ℝ) ((j : ℝ) + 1) 1 x * Real.exp x, hcont_g⟩ (2 * Real.exp ((j : ℝ) + 2))
      (fun x y => by
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]
        have hx := hbd_g x; have hy := hbd_g y
        exact (abs_sub _ _).trans (by linarith))
    have htend_g := htend_bcf gBCF
    have hsimp_g : ∀ x : ℝ, gBCF x * Real.exp (-x) = tentFn (j : ℝ) ((j : ℝ) + 1) 1 x := by
      intro x; change tentFn (j : ℝ) ((j : ℝ) + 1) 1 x * Real.exp x * Real.exp (-x) = _
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    simp_rw [hsimp_g] at htend_g
    -- For every `n ≥ N₀`, `∫ tentFn j (j+1) 1 ∂truncPeakMeasure (opt (φ n)) ≤ 9 * exp 1`!
    have hle_n : ∀ᶠ n in atTop,
        ∫ x, tentFn (j : ℝ) ((j : ℝ) + 1) 1 x ∂truncPeakMeasure (opt (φ n)) ≤ 9 * Real.exp 1 := by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hφn : N₀ ≤ φ n := hn.trans (hφ_mono.id_le n)
      have hB := hN₀ (φ n) hφn
      set S3 : Set ℝ := Ico ((j - 1 : ℕ) : ℝ) ((j - 1 : ℕ) + 1 : ℝ) ∪
        (Ico (j : ℝ) ((j : ℝ) + 1) ∪ Ico ((j + 1 : ℕ) : ℝ) (((j + 1 : ℕ) : ℝ) + 1))
      have hS3_meas : MeasurableSet S3 := measurableSet_Ico.union (measurableSet_Ico.union measurableSet_Ico)
      have hS3_le : truncPeakMeasure (opt (φ n)) S3 ≤ ENNReal.ofReal (9 * Real.exp 1) := by
        dsimp [S3]
        have h1 := truncPeakMeasure_Ico_le (hlam (φ n)) (hA (φ n)) (by linarith) (opt (φ n)) (j - 1)
        have h2 := truncPeakMeasure_Ico_le (hlam (φ n)) (hA (φ n)) (by linarith) (opt (φ n)) j
        have h3 := truncPeakMeasure_Ico_le (hlam (φ n)) (hA (φ n)) (by linarith) (opt (φ n)) (j + 1)
        calc truncPeakMeasure (opt (φ n)) _
            ≤ truncPeakMeasure (opt (φ n)) (Ico ((j - 1 : ℕ) : ℝ) ((j - 1 : ℕ) + 1 : ℝ)) +
              (truncPeakMeasure (opt (φ n)) (Ico (j : ℝ) ((j : ℝ) + 1)) +
               truncPeakMeasure (opt (φ n)) (Ico ((j + 1 : ℕ) : ℝ) (((j + 1 : ℕ) : ℝ) + 1))) :=
              (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
          _ ≤ ENNReal.ofReal (3 * Real.exp 1) + (ENNReal.ofReal (3 * Real.exp 1) + ENNReal.ofReal (3 * Real.exp 1)) :=
              add_le_add h1 (add_le_add h2 h3)
          _ = ENNReal.ofReal (9 * Real.exp 1) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hS3_fin : truncPeakMeasure (opt (φ n)) S3 ≠ ⊤ :=
        (hS3_le.trans_lt ENNReal.ofReal_lt_top).ne
      have hpt : ∀ᵐ x ∂truncPeakMeasure (opt (φ n)),
          tentFn (j : ℝ) ((j : ℝ) + 1) 1 x ≤ S3.indicator (fun _ => (1 : ℝ)) x := by
        have hae : ∀ᵐ x ∂truncPeakMeasure (opt (φ n)), 0 ≤ x := by
          rw [ae_iff]; convert truncPeakMeasure_Iio_zero (opt (φ n)) using 2; ext x; simp
        filter_upwards [hae] with x hx
        by_cases hxS : x ∈ S3
        · rw [Set.indicator_of_mem hxS]; exact tentFn_le_one _ _ _ x
        · rw [Set.indicator_of_notMem hxS]
          have hnot : x ∉ Ioo ((j : ℝ) - 1) ((j : ℝ) + 1 + 1) := by
            intro hmem
            apply hxS; dsimp [S3]
            by_cases hlt1 : x < (j : ℝ)
            · left; constructor
              · cases j with
                | zero => simp; exact hx
                | succ j' => push_cast at hmem ⊢; linarith [hmem.1]
              · cases j with
                | zero => simp at hlt1; linarith
                | succ j' => push_cast at hlt1 ⊢; linarith
            · push_neg at hlt1
              by_cases hlt2 : x < (j : ℝ) + 1
              · exact Or.inr (Or.inl ⟨hlt1, hlt2⟩)
              · push_neg at hlt2
                exact Or.inr (Or.inr ⟨by push_cast; exact hlt2, by push_cast; linarith [hmem.2]⟩)
          rw [tentFn_eq_zero_of_notMem zero_lt_one hnot]
      have hint_ind : Integrable (S3.indicator (fun _ => (1 : ℝ))) (truncPeakMeasure (opt (φ n))) :=
        (integrableOn_const (hs := hS3_fin)).integrable_indicator hS3_meas
      have hint_t : Integrable (tentFn (j : ℝ) ((j : ℝ) + 1) 1) (truncPeakMeasure (opt (φ n))) := by
        refine hint_ind.mono' (continuous_tentFn _ _ _).aestronglyMeasurable ?_
        filter_upwards [hpt] with x hx
        rw [Real.norm_of_nonneg (tentFn_nonneg _ _ _ x)]
        exact hx
      calc ∫ x, tentFn (j : ℝ) ((j : ℝ) + 1) 1 x ∂truncPeakMeasure (opt (φ n))
          ≤ ∫ x, S3.indicator (fun _ => (1 : ℝ)) x ∂truncPeakMeasure (opt (φ n)) :=
            integral_mono_ae hint_t hint_ind hpt
        _ = (truncPeakMeasure (opt (φ n)) S3).toReal := by
            rw [integral_indicator hS3_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
        _ ≤ 9 * Real.exp 1 :=
            (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hS3_le).trans_eq
              (ENNReal.toReal_ofReal (by positivity))
    have hlim_le : ∫ x, tentFn (j : ℝ) ((j : ℝ) + 1) 1 x ∂μ ≤ 9 * Real.exp 1 :=
      le_of_tendsto htend_g hle_n
    -- Now `μ (Ico j (j+1)) ≤ ofReal (∫ tentFn dμ) ≤ ofReal (9 * exp 1)`!
    have hμ_fin_cell : μ (Ico (j : ℝ) ((j : ℝ) + 1)) < ⊤ := by
      dsimp [μ]
      rw [withDensity_apply _ measurableSet_Ico]
      haveI : IsFiniteMeasure ν := ⟨by
        dsimp [ν]; rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
      calc ∫⁻ x in Ico (j : ℝ) ((j : ℝ) + 1), ENNReal.ofReal (Real.exp x) ∂ν
          ≤ ∫⁻ _x in Ico (j : ℝ) ((j : ℝ) + 1), ENNReal.ofReal (Real.exp ((j : ℝ) + 1)) ∂ν :=
            setLIntegral_mono' measurableSet_Ico fun x hx =>
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx.2.le)
        _ = ENNReal.ofReal (Real.exp ((j : ℝ) + 1)) * ν (Ico (j : ℝ) ((j : ℝ) + 1)) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
    have hint_t_μ : Integrable (tentFn (j : ℝ) ((j : ℝ) + 1) 1) μ := by
      haveI : IsFiniteMeasure ν := ⟨by
        dsimp [ν]; rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
      have hg_int : Integrable (fun x => gBCF x) ν := gBCF.integrable ν
      rw [← hν_eq] at hg_int
      have h1 := (integrable_withDensity_iff_integrable_smul₀' (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x)))).aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hg_int
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm, hsimp_g x]
    have htoReal : (μ (Ico (j : ℝ) ((j : ℝ) + 1))).toReal ≤ ∫ x, tentFn (j : ℝ) ((j : ℝ) + 1) 1 x ∂μ := by
      have h1 : (μ (Ico (j : ℝ) ((j : ℝ) + 1))).toReal = ∫ _x in Ico (j : ℝ) ((j : ℝ) + 1), (1 : ℝ) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      rw [h1]
      have h2 : ∫ _x in Ico (j : ℝ) ((j : ℝ) + 1), (1 : ℝ) ∂μ =
          ∫ x in Ico (j : ℝ) ((j : ℝ) + 1), tentFn (j : ℝ) ((j : ℝ) + 1) 1 x ∂μ :=
        setIntegral_congr_fun measurableSet_Ico fun x hx =>
          (tentFn_eq_one_of_mem zero_lt_one ⟨hx.1, hx.2.le⟩).symm
      rw [h2]
      exact setIntegral_le_integral hint_t_μ (Eventually.of_forall fun x => tentFn_nonneg _ _ _ x)
    rw [← ENNReal.ofReal_toReal hμ_fin_cell.ne]
    exact ENNReal.ofReal_le_ofReal (htoReal.trans hlim_le)
  -- Property 4 & 5: Gaussian-tilted finiteness & all exponential moments from `hcell` and `hsupp`:
  have htilted_fin : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    obtain ⟨K, _, hK⟩ := integral_exp_neg_sq_le_of_cell_bound (by positivity : 0 ≤ 9 * Real.exp 1)
      (show (0 : ℝ) < 1 / 2 by norm_num) hsupp hcell
    have h1 := (hK 0).1
    have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)) ∂μ =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (0 - x) ^ 2)) ∂μ := by
      congr 1; ext x; congr 2; ring
    rw [h2]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp h1.2
  have htilted_exp : ∀ M : ℝ, 0 < M → Integrable (fun x : ℝ => Real.exp (M * |x|))
      (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))) := by
    intro M hM
    obtain ⟨K, _, hK⟩ := integral_exp_neg_sq_le_of_cell_bound (by positivity : 0 ≤ 9 * Real.exp 1)
      (show (0 : ℝ) < 1 / 4 by norm_num) hsupp hcell
    rw [integrable_withDensity_iff_integrable_smul₀'
      (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcont_smul : Continuous (fun x : ℝ => (ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))).toReal • Real.exp (M * |x|)) := by
      have heq : (fun x : ℝ => (ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))).toReal • Real.exp (M * |x|)) =
          fun x : ℝ => Real.exp (-(x ^ 2) / 2) * Real.exp (M * |x|) := by
        ext x; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
      rw [heq]; fun_prop
    refine ((hK 0).1.const_mul (Real.exp (M ^ 2))).mono'
      hcont_smul.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have h0 : (0 - x) ^ 2 = |x| ^ 2 := by rw [zero_sub, neg_sq, sq_abs]
    rw [hsq, h0]
    nlinarith [sq_nonneg (|x| / 2 - M)]
  exact ⟨φ, μ, hφ_mono, hsupp, hnonzero, hcell, htilted_fin, htilted_exp, htend_bcf⟩

/-! ## 4. Uniform Convergence `peakScaledQ → φ * μ` on Compacts -/

/-- Continuity and positivity of `q_μ(t) = ∫ x, gaussPdf (t - x) ∂μ` for any nonzero cell-bounded `μ` on `[0, ∞)`. -/
lemma gaussConv_continuous_and_pos {μ : Measure ℝ} {M : ℝ} (hM : 0 < M)
    (hsupp : μ (Iio 0) = 0) (hnonzero : μ univ ≠ 0)
    (hcell : ∀ j : ℕ, μ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M) :
    Continuous (fun t : ℝ => ∫ x, gaussPdf (t - x) ∂μ) ∧
    ∀ t : ℝ, 0 < ∫ x, gaussPdf (t - x) ∂μ := by
  obtain ⟨K, _, hK⟩ := integral_exp_neg_sq_le_of_cell_bound hM.le
    (show (0 : ℝ) < 1 / 4 by norm_num) hsupp hcell
  constructor
  · rw [continuous_iff_continuousAt]
    intro t₀
    refine continuousAt_of_dominated
      (bound := fun x : ℝ => Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * (t₀ - x) ^ 2)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t =>
        (continuous_gaussPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (gaussPdf_pos _).le]
      refine (gaussPdf_le_exp (t - x)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdist : |t - t₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht
      have hsq1 : (t - t₀) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (t - t₀)]
      have htri : (t₀ - x) ^ 2 ≤ 2 * (t - x) ^ 2 + 2 * (t - t₀) ^ 2 := by
        nlinarith [sq_nonneg ((t - x) + (t - t₀))]
      nlinarith
    · exact (hK t₀).1.const_mul _
    · exact Eventually.of_forall fun x =>
        (continuous_gaussPdf.comp (continuous_id.sub continuous_const)).continuousAt
  · intro t
    -- Some unit cell `[j₀, j₀ + 1)` has positive mass:
    have hex : ∃ j₀ : ℕ, 0 < μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1)) := by
      by_contra hall; push_neg at hall
      have hzero : μ (Ici (0 : ℝ)) = 0 := by
        have hunion : Ici (0 : ℝ) = ⋃ j : ℕ, Ico (j : ℝ) ((j : ℝ) + 1) := by
          ext x; simp only [mem_Ici, mem_iUnion, mem_Ico]
          exact ⟨fun hx => ⟨Nat.floor x, Nat.floor_le hx, Nat.lt_floor_add_one x⟩,
            fun ⟨j, hj, _⟩ => (Nat.cast_nonneg j).trans hj⟩
        rw [hunion]; exact measure_iUnion_null fun j => le_antisymm (hall j) bot_le
      exact hnonzero (by rw [← Iio_union_Ici (a := (0 : ℝ))]; exact measure_union_null hsupp hzero)
    obtain ⟨j₀, hj₀⟩ := hex
    have hj₀_fin : μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1)) ≠ ⊤ := ((hcell j₀).trans_lt ENNReal.ofReal_lt_top).ne
    have hint_φ : Integrable (fun x : ℝ => gaussPdf (t - x)) μ :=
      (hK t).1.mono' (continuous_gaussPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (gaussPdf_pos _).le]
          exact (gaussPdf_le_exp (t - x)).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - x)])))
    set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 + ((j₀ : ℝ) + 1) ^ 2))
    have hc_pos : 0 < c := by positivity
    have hlow : c * (μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1))).toReal ≤ ∫ x in Ico (j₀ : ℝ) ((j₀ : ℝ) + 1), gaussPdf (t - x) ∂μ := by
      have hconst : ∫ _x in Ico (j₀ : ℝ) ((j₀ : ℝ) + 1), c ∂μ = c * (μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1))).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := hj₀_fin)) hint_φ.integrableOn
        measurableSet_Ico fun x hx => ?_
      dsimp [c]; unfold gaussPdf
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hx2 : x ^ 2 ≤ ((j₀ : ℝ) + 1) ^ 2 := by
        have hnn : 0 ≤ x := (Nat.cast_nonneg j₀).trans hx.1
        nlinarith [hx.2]
      nlinarith [sq_nonneg (t + x)]
    have hset := setIntegral_le_integral (s := Ico (j₀ : ℝ) ((j₀ : ℝ) + 1)) hint_φ
      (Eventually.of_forall fun x => (gaussPdf_pos _).le)
    have hm_pos : 0 < (μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1))).toReal := ENNReal.toReal_pos hj₀.ne' hj₀_fin
    linarith [mul_pos hc_pos hm_pos]

set_option maxHeartbeats 1200000 in
/-- **Uniform Output-Density Convergence on Compacts:**
    Under the tilted-weak convergence of `extract_tilted_subseq`, for any `T > 0` and `ε > 0`,
    eventually in `n`, for ALL `y : ℕ` with `|(B_{φ n} - y) / √B_{φ n}| ≤ T`:
    `|peakScaledQ (opt (φ n)) y - ∫ x, gaussPdf ((B_{φ n} - y) / √B_{φ n} - x) ∂μ| ≤ ε`. -/
theorem peakScaledQ_tendsto_uniform
    {lam₀ A : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hB_tend : Tendsto (fun n => A n + lam₀ n) atTop atTop)
    (opt : ∀ n, ShamaiOptimizer (lam₀ n) (A n))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {μ : Measure ℝ}
    (hsupp : μ (Iio 0) = 0)
    (hcell : ∀ j : ℕ, μ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal (9 * Real.exp 1))
    (htend_bcf : ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt (φ n)))
        atTop (nhds (∫ x, f x * Real.exp (-x) ∂μ)))
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y : ℕ,
      let B := A (φ n) + lam₀ (φ n)
      |(B - (y : ℝ)) / Real.sqrt B| ≤ T →
      |peakScaledQ (opt (φ n)) y - ∫ x, gaussPdf ((B - (y : ℝ)) / Real.sqrt B - x) ∂μ| ≤ ε := by
  -- Step 1: Choose cutoff `X : ℕ` large enough so that the tail `x ≥ X` contributes `≤ ε / 8`
  -- for BOTH `peakScaledQ` (via `poissonPmf_peak_gauss_dom`) and `φ * μ`!
  -- Specifically, for `t ∈ [-T, T]` and `x ≥ X ≥ T + 4`, `(x - t)^2 ≥ (x - T)^2 ≥ (x - T) * 4`,
  -- and `∑_{j ≥ X} 9 e * 4 * exp(-(j - T)^2 / 8) ≤ 1000 * exp(-(X - T)^2 / 16)`.
  obtain ⟨X_nat, hX_gt⟩ := exists_nat_gt (T + 4 + Real.sqrt (16 * Real.log (10000 / ε + 1)))
  set X : ℕ := X_nat + 1
  have hX_ge_T4 : T + 4 ≤ (X : ℝ) := by
    have : 0 ≤ Real.sqrt (16 * Real.log (10000 / ε + 1)) := Real.sqrt_nonneg _
    dsimp [X]; push_cast; linarith
  have hX_exp : 1000 * Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) ≤ ε / 8 := by
    have hdiff : Real.sqrt (16 * Real.log (10000 / ε + 1)) ≤ (X : ℝ) - 1 - T := by
      dsimp [X]; push_cast; linarith
    have hsq : 16 * Real.log (10000 / ε + 1) ≤ ((X : ℝ) - 1 - T) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2
      have hlog_nn : 0 ≤ Real.log (10000 / ε + 1) :=
        Real.log_nonneg (by have : 0 ≤ 10000 / ε := (by positivity); linarith)
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hexp : Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) ≤ (10000 / ε + 1)⁻¹ := by
      rw [← Real.exp_log (show (0 : ℝ) < 10000 / ε + 1 by positivity), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have hinv : (10000 / ε + 1)⁻¹ ≤ ε / 10000 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : (10000 / ε + 1) * (ε / 10000) = 1 + ε / 10000 := by field_simp [hε.ne']
      linarith [show 0 ≤ ε / 10000 by positivity]
    have h2 : 1000 * Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) ≤ 1000 * (ε / 10000) :=
      mul_le_mul_of_nonneg_left (hexp.trans hinv) (by norm_num)
    linarith
  -- Step 2: Uniform approximation of `t ↦ ∫ x, tentFn 0 X 1 x * gaussPdf (t - x) ∂(μ_n - μ)` on `[-T, T]`
  -- via a finite grid of `M_grid` points in `[-T, T]`!
  -- Notice `t ↦ gaussPdf (t - x)` is 1-Lipschitz in `t` (`|φ'(z)| = |z| φ(z) ≤ 1`)!
  have hφ_lip : ∀ t₁ t₂ z : ℝ, |gaussPdf (t₁ - z) - gaussPdf (t₂ - z)| ≤ |t₁ - t₂| := by
    intro t₁ t₂ z
    have hderiv : ∀ s : ℝ, HasDerivAt (fun u => gaussPdf (u - z)) (-(s - z) * gaussPdf (s - z)) s := by
      intro s; unfold gaussPdf
      have h1 : HasDerivAt (fun u : ℝ => -((u - z) ^ 2) / 2) (-(s - z)) s := by
        have ha := (((hasDerivAt_id s).sub_const z).pow 2).neg.div_const 2
        refine ha.congr_deriv ?_; norm_num; ring
      have h2 := h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      refine h2.congr_deriv ?_; ring
    have hbd : ∀ s : ℝ, ‖-(s - z) * gaussPdf (s - z)‖ ≤ 1 := by
      intro s
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (gaussPdf_pos _)]
      have h1 : |s - z| ≤ Real.exp (|s - z| ^ 2 / 2) := by
        have h2 : |s - z| ≤ 1 + |s - z| ^ 2 / 2 := by nlinarith [sq_nonneg (|s - z| - 1)]
        exact h2.trans (by linarith [Real.add_one_le_exp (|s - z| ^ 2 / 2)])
      have h2 : gaussPdf (s - z) ≤ Real.exp (-(|s - z| ^ 2 / 2)) := by
        have := gaussPdf_le_exp (s - z)
        rwa [← sq_abs (s - z), show -(1 / 2 : ℝ) * |s - z| ^ 2 = -(|s - z| ^ 2 / 2) by ring] at this
      have h3 := mul_le_mul h1 h2 (gaussPdf_pos _).le (Real.exp_pos _).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => gaussPdf (u - z)) (f' := fun s => -(s - z) * gaussPdf (s - z))
      (s := univ) (fun s _ => (hderiv s).hasDerivWithinAt) (fun s _ => hbd s) convex_univ
      (mem_univ t₂) (mem_univ t₁)
    simpa [Real.norm_eq_abs] using hmvt
  -- Total mass on `[0, X + 1]` is `≤ (X + 2) * 9 * exp 1` for both `μ_n` and `μ`!
  set M_X : ℝ := ((X : ℝ) + 2) * (9 * Real.exp 1)
  have hMX_pos : 0 < M_X := by positivity
  set δ_grid : ℝ := ε / (16 * M_X)
  have hδg_pos : 0 < δ_grid := by positivity
  -- Finite grid `G` covering `[-T, T]` with mesh `δ_grid`:
  set K_grid : ℕ := Nat.ceil (2 * T / δ_grid) + 1
  let gridPt : Fin K_grid → ℝ := fun k => -T + ((k : ℕ) : ℝ) * δ_grid
  -- For each `k : Fin K_grid`, `x ↦ tentFn 0 X 1 x * gaussPdf (gridPt k - x) * exp x` is a BCF!
  let testBCF : Fin K_grid → (ℝ →ᵇ ℝ) := fun k =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k - x) * Real.exp x,
        ((continuous_tentFn _ _ _).mul (continuous_gaussPdf.comp (continuous_const.sub continuous_id))).mul
          Real.continuous_exp⟩
      (2 * Real.exp ((X : ℝ) + 1))
      (fun x y => by
        have hbd : ∀ z : ℝ, |tentFn 0 (X : ℝ) 1 z * gaussPdf (gridPt k - z) * Real.exp z| ≤
            Real.exp ((X : ℝ) + 1) := by
          intro z
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (tentFn_nonneg _ _ _ z) (gaussPdf_pos _).le) (Real.exp_pos _).le)]
          by_cases hz : z ∈ Ioo (0 - 1 : ℝ) ((X : ℝ) + 1)
          · have hφ1 : gaussPdf (gridPt k - z) ≤ 1 :=
              (gaussPdf_le_exp _).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (gridPt k - z)]))
            have h1 : tentFn 0 (X : ℝ) 1 z * gaussPdf (gridPt k - z) ≤ 1 :=
              (mul_le_mul (tentFn_le_one _ _ _ z) hφ1 (gaussPdf_pos _).le zero_le_one).trans_eq (mul_one 1)
            exact (mul_le_mul h1 (Real.exp_le_exp.mpr hz.2.le) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
          · rw [tentFn_eq_zero_of_notMem zero_lt_one hz, zero_mul, zero_mul]; exact (Real.exp_pos _).le
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hbd x, hbd y]))
  have hgrid_ev : ∀ᶠ n in atTop, ∀ k : Fin K_grid,
      |∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k - x) ∂truncPeakMeasure (opt (φ n)) -
       ∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k - x) ∂μ| ≤ ε / 8 := by
    rw [eventually_all]
    intro k
    have ht := htend_bcf (testBCF k)
    have hsimp : ∀ x : ℝ, testBCF k x * Real.exp (-x) = tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k - x) := by
      intro x
      change tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k - x) * Real.exp x * Real.exp (-x) = _
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    simp_rw [hsimp] at ht
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (ε / 8) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (Real.dist_eq _ _ ▸ hN n hn).le
  -- Step 3: Stirling local limit on `|t_y| ≤ T, |x| ≤ X + 1` with tolerance `ε / (8 * M_X)`:
  obtain ⟨B_st, hBst_16, hst⟩ := stirling_poisson_local_limit (T := T) (X := (X : ℝ) + 1)
    (ε := ε / (8 * M_X)) hT.le (by positivity) (by positivity)
  -- Step 4: Choose `B_req` large enough for Stirling, `√B / 2 ≥ X + 2`, `B / 64` tail, and `y ∈ [(3/4) B, 2 B]`:
  set B_req : ℝ := max B_st (max (16 * ((X : ℝ) + T + 4) ^ 2)
    (max 100 (128 * Real.log (1000 * Real.exp 1 / ε + 1) + 1000)))
  have hBφ_tend : Tendsto (fun n => A (φ n) + lam₀ (φ n)) atTop atTop :=
    hB_tend.comp hφ_mono.tendsto_atTop
  filter_upwards [hgrid_ev, hBφ_tend.eventually (eventually_ge_atTop B_req)] with n hgrid hB_ge
  intro y B hty
  have hB_st : B_st ≤ B := (le_max_left _ _).trans hB_ge
  have hB_XT : 16 * ((X : ℝ) + T + 4) ^ 2 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB_ge
  have hB_100 : 100 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB_ge)
  have hB_log : 128 * Real.log (1000 * Real.exp 1 / ε + 1) + 1000 ≤ B :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB_ge)
  have hB_pos : 0 < B := by linarith
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hrtB_ge : 4 * ((X : ℝ) + T + 4) ≤ Real.sqrt B := by
    have h1 := Real.sqrt_le_sqrt hB_XT
    rwa [show 16 * ((X : ℝ) + T + 4) ^ 2 = (4 * ((X : ℝ) + T + 4)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h1
  set t_y : ℝ := (B - (y : ℝ)) / Real.sqrt B
  -- `y ∈ [(3/4) B, 2 B]`:
  have hy_lo : (3 / 4 : ℝ) * B ≤ (y : ℝ) := by
    have h1 : B - (y : ℝ) ≤ T * Real.sqrt B := (div_le_iff₀ hrtB_pos).mp (abs_le.mp hty).2
    have h2 : T * Real.sqrt B ≤ B / 4 := by
      have : 4 * T * Real.sqrt B ≤ Real.sqrt B * Real.sqrt B :=
        mul_le_mul_of_nonneg_right (by linarith) hrtB_pos.le
      rw [Real.mul_self_sqrt hB_pos.le] at this; linarith
    linarith
  have hy_hi : (y : ℝ) ≤ 2 * B := by
    have h1 : -(T * Real.sqrt B) ≤ B - (y : ℝ) := by
      have := (le_div_iff₀ hrtB_pos).mp (abs_le.mp hty).1; linarith
    have h2 : T * Real.sqrt B ≤ B := by
      have : 4 * T * Real.sqrt B ≤ Real.sqrt B * Real.sqrt B :=
        mul_le_mul_of_nonneg_right (by linarith) hrtB_pos.le
      rw [Real.mul_self_sqrt hB_pos.le] at this; linarith
    linarith
  -- Express `peakScaledQ (opt (φ n)) y` as a finite sum over `i : Fin (opt (φ n)).k`:
  let optn := opt (φ n)
  let xCoord : Fin optn.k → ℝ := fun i => peakCoord B (optn.pts i + lam₀ (φ n))
  let wt : Fin optn.k → ℝ := fun i => Real.exp (dtpcCapNats (lam₀ (φ n)) (A (φ n)) (A (φ n))) * optn.w.pmf i
  have hwt_nn : ∀ i, 0 ≤ wt i := fun i => mul_nonneg (Real.exp_pos _).le (optn.w.nonneg i)
  have hq_sum : peakScaledQ optn y =
      ∑ i : Fin optn.k, wt i * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y) := by
    unfold peakScaledQ ShamaiOptimizer.rescaledQ ShamaiOptimizer.optQ outputPmf
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; dsimp [wt]; ring
  -- Integral of any function against `truncPeakMeasure optn` equals finite sum over `xCoord i < N_tr`:
  set N_tr : ℕ := Nat.floor (Real.sqrt B / 2)
  have hNtr_ge : (X : ℝ) + 1 ≤ (N_tr : ℝ) := by
    have h1 : Real.sqrt B / 2 - 1 < (N_tr : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt B / 2)]
    linarith
  have htrunc_int : ∀ f : ℝ → ℝ,
      ∫ x, f x ∂truncPeakMeasure optn =
        ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => xCoord i < (N_tr : ℝ)), wt i * f (xCoord i) := by
    intro f
    unfold truncPeakMeasure peakMeasure
    have hind : ∀ s : Finset (Fin optn.k),
        ∫ x, f x ∂((∑ i ∈ s, ENNReal.ofReal (wt i) • Measure.dirac (xCoord i)).restrict (Ico (0 : ℝ) (N_tr : ℝ))) =
          ∑ i ∈ s.filter (fun i : Fin optn.k => xCoord i < (N_tr : ℝ)), wt i * f (xCoord i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Measure.restrict_add]
        have hfin_a : IsFiniteMeasure ((ENNReal.ofReal (wt a) • Measure.dirac (xCoord a)).restrict (Ico (0 : ℝ) (N_tr : ℝ))) :=
          ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.smul_apply, smul_eq_mul]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
        have hdir_eq : (ENNReal.ofReal (wt a) • Measure.dirac (xCoord a)).restrict (Ico (0 : ℝ) (N_tr : ℝ)) =
            if xCoord a < (N_tr : ℝ) then ENNReal.ofReal (wt a) • Measure.dirac (xCoord a) else 0 := by
          have hnn : 0 ≤ xCoord a := by
            dsimp [xCoord, peakCoord]; exact div_nonneg (by dsimp [B]; linarith [(optn.pts_mem a).2]) hrtB_pos.le
          split_ifs with hlt
          · ext t ht
            rw [Measure.restrict_apply ht, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
              Measure.dirac_apply' _ (ht.inter measurableSet_Ico), Measure.dirac_apply' _ ht]
            by_cases hmem : xCoord a ∈ t
            · rw [Set.indicator_of_mem (s := t ∩ Ico (0 : ℝ) (N_tr : ℝ)) ⟨hmem, hnn, hlt⟩,
                Set.indicator_of_mem hmem]
            · rw [Set.indicator_of_notMem (s := t ∩ Ico (0 : ℝ) (N_tr : ℝ)) (fun h => hmem h.1),
                Set.indicator_of_notMem hmem]
          · ext t ht
            rw [Measure.restrict_apply ht, Measure.smul_apply, smul_eq_mul,
              Measure.dirac_apply' _ (ht.inter measurableSet_Ico),
              Set.indicator_of_notMem (s := t ∩ Ico (0 : ℝ) (N_tr : ℝ)) (fun h => hlt h.2.2),
              mul_zero]; simp
        have hint_a : Integrable f ((ENNReal.ofReal (wt a) • Measure.dirac (xCoord a)).restrict (Ico (0 : ℝ) (N_tr : ℝ))) := by
          rw [hdir_eq]; split_ifs
          · exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_lt_top.ne
          · exact integrable_zero_measure
        have hint_s : Integrable f ((∑ i ∈ s, ENNReal.ofReal (wt i) • Measure.dirac (xCoord i)).restrict (Ico (0 : ℝ) (N_tr : ℝ))) := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simp [integrable_zero_measure]
          | @insert b t hb iht =>
            rw [Finset.sum_insert hb, Measure.restrict_add]
            refine Integrable.add_measure ?_ iht
            refine (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_lt_top.ne).mono_measure
              Measure.restrict_le_self
        rw [integral_add_measure hint_a hint_s, ih, hdir_eq, Finset.filter_insert]
        split_ifs with hlt
        · rw [Finset.sum_insert (by simp [ha]), integral_smul_measure, integral_dirac,
            ENNReal.toReal_ofReal (hwt_nn a), smul_eq_mul]
        · rw [integral_zero_measure, zero_add]
    exact hind Finset.univ
  -- Now compare `peakScaledQ optn y` with `∫ x, tentFn 0 X 1 x * gaussPdf (t_y - x) ∂truncPeakMeasure optn`:
  -- Split `i : Fin optn.k` into:
  -- (A) `xCoord i < X + 1`: `tentFn` is `1` on `[0, X]`, and on `[0, X + 1]` Stirling gives `≤ ε / 8` error!
  --     Wait: on `[X, X + 1]`, `(1 - tentFn) ≤ 1`, and `gaussPdf` / `√B p_u(y)` is ALREADY in the tail `x ≥ X`!
  -- (B) `X ≤ xCoord i < N_tr` (actually `X + 1 ≤ xCoord i` and `u ≥ B / 2`): Gaussian upper bound `≤ ε / 8`!
  -- (C) `u < B / 2`: exponential decay `exp(-B / 64)` * `9 e B` `≤ ε / 8`!
  -- Let's bound the 4 pieces cleanly!
  -- Piece 1: `|peakScaledQ optn y - ∑ i, wt i * (tentFn 0 X 1 (xCoord i) * (√B * poissonPmf (u_i) y))|`:
  have hpiece1 : |peakScaledQ optn y -
      ∑ i : Fin optn.k, wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y))| ≤
      ε / 4 := by
    rw [hq_sum, ← Finset.sum_sub_distrib]
    have hnonneg : ∀ i : Fin optn.k, 0 ≤ wt i * ((1 - tentFn 0 (X : ℝ) 1 (xCoord i)) *
        (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) := fun i =>
      mul_nonneg (hwt_nn i) (mul_nonneg (by linarith [tentFn_le_one 0 (X : ℝ) 1 (xCoord i)])
        (mul_nonneg hrtB_pos.le (poissonPmf_nonneg (add_nonneg (optn.pts_mem i).1 (hlam (φ n))) y)))
    have hrew : ∑ i : Fin optn.k, (wt i * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y) -
        wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y))) =
        ∑ i : Fin optn.k, wt i * ((1 - tentFn 0 (X : ℝ) 1 (xCoord i)) *
          (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, abs_of_nonneg (Finset.sum_nonneg fun i _ => hnonneg i)]
    -- Split `Fin optn.k` into `u_i < B / 2` and `u_i ≥ B / 2`:
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) < B / 2)]
    -- Subpiece 1a: `u_i < B / 2` ⇒ `poissonPmf u_i y ≤ exp(-B / 64)`, sum of `wt i` is `exp C_A ≤ 9 e √B`:
    have h1a : ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) < B / 2),
        wt i * ((1 - tentFn 0 (X : ℝ) 1 (xCoord i)) *
          (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) ≤ ε / 8 := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) < B / 2),
          wt i * ((1 - tentFn 0 (X : ℝ) 1 (xCoord i)) *
            (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) ≤
          wt i * (Real.sqrt B * Real.exp (-B / 64)) := by
        intro i hi
        have hu_lt := (Finset.mem_filter.mp hi).2
        have hpmf := poissonPmf_lower_half_exp_decay (by linarith)
          (add_nonneg (optn.pts_mem i).1 (hlam (φ n))) hu_lt.le hy_lo
        have h1t : 1 - tentFn 0 (X : ℝ) 1 (xCoord i) ≤ 1 := by linarith [tentFn_nonneg 0 (X : ℝ) 1 (xCoord i)]
        refine mul_le_mul_of_nonneg_left ?_ (hwt_nn i)
        exact (mul_le_mul h1t (mul_le_mul_of_nonneg_left hpmf hrtB_pos.le)
          (mul_nonneg hrtB_pos.le (poissonPmf_nonneg (add_nonneg (optn.pts_mem i).1 (hlam (φ n))) y))
          zero_le_one).trans_eq (one_mul _)
      calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) < B / 2),
              wt i * (Real.sqrt B * Real.exp (-B / 64)) := Finset.sum_le_sum hterm
        _ ≤ ∑ i : Fin optn.k, wt i * (Real.sqrt B * Real.exp (-B / 64)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by
              exact mul_nonneg (hwt_nn i) (by positivity)
        _ = Real.exp (dtpcCapNats (lam₀ (φ n)) (A (φ n)) (A (φ n))) * (Real.sqrt B * Real.exp (-B / 64)) := by
            rw [← Finset.sum_mul]; dsimp [wt]; rw [← Finset.mul_sum, optn.w.sum_one, mul_one]
        _ ≤ (9 * Real.exp 1 * Real.sqrt B) * (Real.sqrt B * Real.exp (-B / 64)) :=
            mul_le_mul_of_nonneg_right (exp_dtpcCapNats_le_sqrt (hlam (φ n)) (hA (φ n)) (by linarith) optn)
              (by positivity)
        _ = 9 * Real.exp 1 * (B * Real.exp (-B / 64)) := by
            rw [mul_assoc, ← mul_assoc (Real.sqrt B), Real.mul_self_sqrt hB_pos.le]
        _ ≤ ε / 8 := by
            -- `B * exp(-B/128) ≤ 128` (since `B/128 ≤ exp(B/128)`), and `exp(-B/128) ≤ (1000 e / ε + 1)⁻¹`:
            have hB128 : B * Real.exp (-B / 128) ≤ 128 := by
              have h1 : B / 128 ≤ Real.exp (B / 128) := by linarith [Real.add_one_le_exp (B / 128)]
              have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-B / 128)).le
              rw [← Real.exp_add, show -B / 128 + B / 128 = 0 by ring, Real.exp_zero] at h2
              linarith
            have hexp128 : Real.exp (-B / 128) ≤ ε / (1000 * Real.exp 1) := by
              have h1 : Real.log (1000 * Real.exp 1 / ε + 1) ≤ B / 128 := by linarith
              have h2 : Real.exp (-B / 128) ≤ (1000 * Real.exp 1 / ε + 1)⁻¹ := by
                rw [← Real.exp_log (show (0 : ℝ) < 1000 * Real.exp 1 / ε + 1 by positivity), ← Real.exp_neg]
                exact Real.exp_le_exp.mpr (by linarith)
              have h3 : (1000 * Real.exp 1 / ε + 1)⁻¹ ≤ ε / (1000 * Real.exp 1) := by
                rw [inv_le_iff_one_le_mul₀ (by positivity)]
                have heq : (1000 * Real.exp 1 / ε + 1) * (ε / (1000 * Real.exp 1)) =
                    1 + ε / (1000 * Real.exp 1) := by field_simp [hε.ne', (Real.exp_pos 1).ne']
                linarith [show 0 ≤ ε / (1000 * Real.exp 1) by positivity]
              exact h2.trans h3
            have hsplit : B * Real.exp (-B / 64) = (B * Real.exp (-B / 128)) * Real.exp (-B / 128) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            rw [hsplit]
            have hprod : 9 * Real.exp 1 * ((B * Real.exp (-B / 128)) * Real.exp (-B / 128)) ≤
                9 * Real.exp 1 * (128 * (ε / (1000 * Real.exp 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hB128 hexp128 (Real.exp_pos _).le (by norm_num)) (by positivity)
            -- Oops: `9 * 128 / 1000 = 1.152 > 1/8`! Notice we have `1000` extra in `hB_log`:
            -- `exp(-1000/128) < exp(-7) < 1/1000`, so `9 * 128 * exp(-7) < 1.2 / 1000 < 1/8`!
            have hexp_extra : Real.exp (-B / 128) ≤ (1 / 100) * (ε / (1000 * Real.exp 1)) := by
              have h1 : Real.log (1000 * Real.exp 1 / ε + 1) + 5 ≤ B / 128 := by linarith
              have h2 : Real.exp (-B / 128) ≤ Real.exp (-5) * (1000 * Real.exp 1 / ε + 1)⁻¹ := by
                rw [← Real.exp_log (show (0 : ℝ) < 1000 * Real.exp 1 / ε + 1 by positivity), ← Real.exp_neg, ← Real.exp_add]
                exact Real.exp_le_exp.mpr (by linarith)
              have he5 : Real.exp (-5 : ℝ) ≤ 1 / 100 := by
                have h5 : (100 : ℝ) ≤ Real.exp 5 := by
                  have h1' : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
                  have h5' : (27 / 10 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1'.le 5
                  rw [← Real.exp_nat_mul, show (5 : ℕ) * (1 : ℝ) = 5 by norm_num] at h5'
                  norm_num at h5'; linarith
                rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]; norm_num; exact h5
              have h3 : (1000 * Real.exp 1 / ε + 1)⁻¹ ≤ ε / (1000 * Real.exp 1) := by
                rw [inv_le_iff_one_le_mul₀ (by positivity)]
                have heq : (1000 * Real.exp 1 / ε + 1) * (ε / (1000 * Real.exp 1)) =
                    1 + ε / (1000 * Real.exp 1) := by field_simp [hε.ne', (Real.exp_pos 1).ne']
                linarith [show 0 ≤ ε / (1000 * Real.exp 1) by positivity]
              exact h2.trans (mul_le_mul he5 h3 (by positivity) (by norm_num))
            have hprod2 : 9 * Real.exp 1 * ((B * Real.exp (-B / 128)) * Real.exp (-B / 128)) ≤
                9 * Real.exp 1 * (128 * ((1 / 100) * (ε / (1000 * Real.exp 1)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hB128 hexp_extra (Real.exp_pos _).le (by norm_num)) (by positivity)
            have hsimp2 : 9 * Real.exp 1 * (128 * ((1 / 100) * (ε / (1000 * Real.exp 1)))) =
                (9 * 128 / 100000) * ε := by field_simp [(Real.exp_pos 1).ne']; ring
            rw [hsimp2] at hprod2; linarith
    -- Subpiece 1b: `u_i ≥ B / 2` and `1 - tentFn > 0` ⇒ `xCoord i ≥ X`:
    -- By `poissonPmf_peak_gauss_dom`, `√B * p_{u_i}(y) ≤ 4 * exp(-(x_i - t_y)^2 / 8)`.
    -- Group by unit cells `j = Nat.floor (xCoord i) ≥ X`, each cell has `≤ 3 e` (or `≤ 6 e` for the very last partial cell)!
    have h1b : ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => ¬ optn.pts i + lam₀ (φ n) < B / 2),
        wt i * ((1 - tentFn 0 (X : ℝ) 1 (xCoord i)) *
          (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) ≤ ε / 8 := by
      -- For every `i` with `u_i ≥ B / 2`, `xCoord i ∈ [0, √B / 2]`; if `xCoord i ≤ X`, `1 - tentFn = 0`!
      set J_max : ℕ := Nat.floor (Real.sqrt B / 2) + 1
      have hterm_le : ∀ i ∈ Finset.univ.filter (fun i : Fin optn.k => ¬ optn.pts i + lam₀ (φ n) < B / 2),
          wt i * ((1 - tentFn 0 (X : ℝ) 1 (xCoord i)) *
            (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) ≤
          if X ≤ Nat.floor (xCoord i) then
            wt i * (4 * Real.exp (-(((Nat.floor (xCoord i) : ℝ) - T) ^ 2) / 8))
          else 0 := by
        intro i hi
        have hu_ge : B / 2 ≤ optn.pts i + lam₀ (φ n) := not_lt.mp (Finset.mem_filter.mp hi).2
        have hu_le : optn.pts i + lam₀ (φ n) ≤ B := by dsimp [B]; linarith [(optn.pts_mem i).2]
        have hx_nn : 0 ≤ xCoord i := div_nonneg (by linarith) hrtB_pos.le
        by_cases hXfl : X ≤ Nat.floor (xCoord i)
        · rw [if_pos hXfl]
          have h1t : 1 - tentFn 0 (X : ℝ) 1 (xCoord i) ≤ 1 := by linarith [tentFn_nonneg 0 (X : ℝ) 1 (xCoord i)]
          have hdom := poissonPmf_peak_gauss_dom (by linarith) hu_ge hu_le hy_lo hy_hi
          have hdiff_eq : (optn.pts i + lam₀ (φ n) - (y : ℝ)) / Real.sqrt B = t_y - xCoord i := by
            dsimp [t_y, xCoord, peakCoord]; field_simp [hrtB_pos.ne']; ring
          rw [hdiff_eq] at hdom
          have hfl_ge_T : (0 : ℝ) ≤ (Nat.floor (xCoord i) : ℝ) - T := by
            have : (X : ℝ) ≤ (Nat.floor (xCoord i) : ℝ) := by exact_mod_cast hXfl
            linarith
          have hfl_le_x : (Nat.floor (xCoord i) : ℝ) ≤ xCoord i := Nat.floor_le hx_nn
          have hty_le_T : t_y ≤ T := (abs_le.mp hty).2
          have hsq : ((Nat.floor (xCoord i) : ℝ) - T) ^ 2 ≤ (t_y - xCoord i) ^ 2 := by
            have h1 : (Nat.floor (xCoord i) : ℝ) - T ≤ xCoord i - t_y := by linarith
            have h2 := pow_le_pow_left₀ hfl_ge_T h1 2
            rwa [show (xCoord i - t_y) ^ 2 = (t_y - xCoord i) ^ 2 by ring] at h2
          have hexp_le : 4 * Real.exp (-((t_y - xCoord i) ^ 2) / 8) ≤
              4 * Real.exp (-(((Nat.floor (xCoord i) : ℝ) - T) ^ 2) / 8) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ (hwt_nn i)
          exact (mul_le_mul h1t (hdom.trans hexp_le)
            (mul_nonneg hrtB_pos.le (poissonPmf_nonneg (by linarith) y)) zero_le_one).trans_eq (one_mul _)
        · rw [if_neg hXfl]
          have hx_le : xCoord i ≤ (X : ℝ) := by
            have hlt : Nat.floor (xCoord i) < X := Nat.lt_of_not_ge hXfl
            have h1 : (Nat.floor (xCoord i) : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast hlt
            linarith [Nat.lt_floor_add_one (xCoord i)]
          rw [tentFn_eq_one_of_mem zero_lt_one ⟨hx_nn, hx_le⟩, sub_self, zero_mul, mul_zero]
      -- Sum over fibers `j = Nat.floor (xCoord i)` for `j ∈ Finset.Ico X J_max`:
      set F_hi := Finset.univ.filter (fun i : Fin optn.k => ¬ optn.pts i + lam₀ (φ n) < B / 2)
      have hfib_maps : ∀ i ∈ F_hi, X ≤ Nat.floor (xCoord i) → Nat.floor (xCoord i) ∈ Finset.Ico X J_max := by
        intro i hi hXj
        rw [Finset.mem_Ico]; refine ⟨hXj, ?_⟩
        have hu_ge : B / 2 ≤ optn.pts i + lam₀ (φ n) := not_lt.mp (Finset.mem_filter.mp hi).2
        have hx_le : xCoord i ≤ Real.sqrt B / 2 := by
          dsimp [xCoord, peakCoord]
          rw [div_le_iff₀ hrtB_pos]
          have h1 : Real.sqrt B / 2 * Real.sqrt B = B / 2 := by
            rw [div_mul_eq_mul_div, Real.mul_self_sqrt hB_pos.le]
          linarith
        have hfl_le : Nat.floor (xCoord i) ≤ Nat.floor (Real.sqrt B / 2) := Nat.floor_mono hx_le
        dsimp [J_max]; omega
      -- In each cell `j < J_max`, the sum of `wt i` with `u_i ≥ B/2` and `⌊xCoord i⌋ = j` is `≤ 6 * exp 1`!
      have hcell_hi : ∀ j : ℕ,
          ∑ i ∈ F_hi.filter (fun i => Nat.floor (xCoord i) = j), wt i ≤ 6 * Real.exp 1 := by
        intro j
        by_cases hj : (j : ℝ) + 1 ≤ Real.sqrt B / 2
        · have h1 := peakMeasure_Ico_le (hlam (φ n)) (hA (φ n)) optn (Nat.cast_nonneg j) hj
          rw [peakMeasure_apply_set optn measurableSet_Ico] at h1
          have hsub : F_hi.filter (fun i => Nat.floor (xCoord i) = j) ⊆
              Finset.univ.filter (fun i : Fin optn.k => xCoord i ∈ Ico (j : ℝ) ((j : ℝ) + 1)) := by
            intro i hi
            rw [Finset.mem_filter] at hi ⊢
            have hu_ge : B / 2 ≤ optn.pts i + lam₀ (φ n) := not_lt.mp (Finset.mem_filter.mp hi.1).2
            have hx_nn : 0 ≤ xCoord i := div_nonneg (by dsimp [B]; linarith [(optn.pts_mem i).2]) hrtB_pos.le
            refine ⟨Finset.mem_univ i, ?_, ?_⟩
            · rw [← hi.2]; exact Nat.floor_le hx_nn
            · rw [← hi.2]; exact Nat.lt_floor_add_one _
          have hsum_le : ∑ i ∈ F_hi.filter (fun i => Nat.floor (xCoord i) = j), wt i ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => xCoord i ∈ Ico (j : ℝ) ((j : ℝ) + 1)), wt i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hwt_nn i
          have hle3 : ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => xCoord i ∈ Ico (j : ℝ) ((j : ℝ) + 1)), wt i ≤
              3 * Real.exp 1 := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (optn.w.nonneg i))] at h1
            have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
            refine le_trans (le_of_eq ?_) h2
            exact Finset.sum_congr (by ext i; simp [xCoord, B]) (fun _ _ => rfl)
          linarith [Real.exp_pos 1]
        · -- Boundary cell `√B / 2 - 1 < j ≤ √B / 2`: every `i ∈ F_hi` with `⌊xCoord i⌋ = j` has `u_i ∈ [B / 2, B / 2 + √B]`,
          -- so `2 √u_i ∈ [r₀, r₀ + 2]` where `r₀ = 2 √(B / 2)` (covered by 3 integer root cells, total mass `≤ 3 e ≤ 6 e`)!
          push_neg at hj
          set r₀ : ℝ := 2 * Real.sqrt (B / 2)
          set m₀ : ℕ := Nat.floor r₀
          have hr0_nn : 0 ≤ r₀ := by positivity
          have hcell0 := optn.rootCellMass_le (hlam (φ n)) (hA (φ n)) m₀
          have hcell1 := optn.rootCellMass_le (hlam (φ n)) (hA (φ n)) (m₀ + 1)
          have hcell2 := optn.rootCellMass_le (hlam (φ n)) (hA (φ n)) (m₀ + 2)
          have hsub : F_hi.filter (fun i => Nat.floor (xCoord i) = j) ⊆
              Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) ∈ unitCell m₀) ∪
              (Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) ∈ unitCell (m₀ + 1)) ∪
               Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) ∈ unitCell (m₀ + 2))) := by
            intro i hi
            rw [Finset.mem_filter] at hi
            have hu_ge : B / 2 ≤ optn.pts i + lam₀ (φ n) := not_lt.mp (Finset.mem_filter.mp hi.1).2
            have hx_nn : 0 ≤ xCoord i := div_nonneg (by dsimp [B]; linarith [(optn.pts_mem i).2]) hrtB_pos.le
            have hj_le_x : (j : ℝ) ≤ xCoord i := by rw [← hi.2]; exact Nat.floor_le hx_nn
            have hu_hi_j : optn.pts i + lam₀ (φ n) ≤ B / 2 + Real.sqrt B := by
              have h1 : B - (optn.pts i + lam₀ (φ n)) = xCoord i * Real.sqrt B := by
                dsimp [xCoord, peakCoord]; field_simp [hrtB_pos.ne']
              have h2 : (Real.sqrt B / 2 - 1) * Real.sqrt B ≤ xCoord i * Real.sqrt B :=
                mul_le_mul_of_nonneg_right (by linarith) hrtB_pos.le
              have h3 : (Real.sqrt B / 2 - 1) * Real.sqrt B = B / 2 - Real.sqrt B := by
                rw [sub_mul, div_mul_eq_mul_div, Real.mul_self_sqrt hB_pos.le, one_mul]
              linarith
            have hr_lo : r₀ ≤ 2 * Real.sqrt (optn.pts i + lam₀ (φ n)) := by
              dsimp [r₀]; gcongr
            have hr_hi : 2 * Real.sqrt (optn.pts i + lam₀ (φ n)) ≤ r₀ + 2 := by
              have hsq : (2 * Real.sqrt (optn.pts i + lam₀ (φ n))) ^ 2 ≤ (r₀ + 2) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by linarith)]
                dsimp [r₀]
                have hrt2 : Real.sqrt B ≤ 2 * Real.sqrt (B / 2) := by
                  have h1 : B ≤ 4 * (B / 2) := by linarith
                  have h2 := Real.sqrt_le_sqrt h1
                  rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
                    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
                have hsq2 : (2 * Real.sqrt (B / 2)) ^ 2 = 2 * B := by
                  rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
                nlinarith
              nlinarith [Real.sqrt_nonneg (optn.pts i + lam₀ (φ n)), hr0_nn]
            have hm_lo : (m₀ : ℝ) ≤ 2 * Real.sqrt (optn.pts i + lam₀ (φ n)) :=
              (Nat.floor_le hr0_nn).trans hr_lo
            have hm_hi : 2 * Real.sqrt (optn.pts i + lam₀ (φ n)) < ((m₀ + 2 : ℕ) : ℝ) + 1 := by
              have hfl : r₀ < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one r₀
              push_cast; linarith
            rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
            rcases lt_or_ge (2 * Real.sqrt (optn.pts i + lam₀ (φ n))) ((m₀ : ℝ) + 1) with hlt1 | hge1
            · exact Or.inl ⟨Finset.mem_univ i, by linarith, hm_lo, hlt1⟩
            · rcases lt_or_ge (2 * Real.sqrt (optn.pts i + lam₀ (φ n))) (((m₀ + 1 : ℕ) : ℝ) + 1) with hlt2 | hge2
              · exact Or.inr (Or.inl ⟨Finset.mem_univ i, by linarith, by unfold rootCoord; push_cast; exact hge1, hlt2⟩)
              · exact Or.inr (Or.inr ⟨Finset.mem_univ i, by linarith, by unfold rootCoord; push_cast at hge2 ⊢; linarith, hm_hi⟩)
          have hsum_union : ∀ s₁ s₂ : Finset (Fin optn.k),
              ∑ i ∈ s₁ ∪ s₂, wt i ≤ (∑ i ∈ s₁, wt i) + ∑ i ∈ s₂, wt i := by
            intro s₁ s₂
            have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := wt)
            have h2 : 0 ≤ ∑ i ∈ s₁ ∩ s₂, wt i := Finset.sum_nonneg fun i _ => hwt_nn i
            linarith
          calc ∑ i ∈ F_hi.filter (fun i => Nat.floor (xCoord i) = j), wt i
              ≤ ∑ i ∈ (Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) ∈ unitCell m₀) ∪
                  (Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) ∈ unitCell (m₀ + 1)) ∪
                   Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) ∈ unitCell (m₀ + 2)))), wt i :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hwt_nn i
            _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) ∈ unitCell m₀), wt i) +
                ((∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) ∈ unitCell (m₀ + 1)), wt i) +
                 (∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => optn.pts i + lam₀ (φ n) ∈ unitCell (m₀ + 2)), wt i)) :=
                (hsum_union _ _).trans (add_le_add le_rfl (hsum_union _ _))
            _ ≤ Real.exp 1 + (Real.exp 1 + Real.exp 1) := by
                dsimp [wt]; rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
                exact add_le_add hcell0 (add_le_add hcell1 hcell2)
            _ ≤ 6 * Real.exp 1 := by linarith [Real.exp_pos 1]
      -- Sum the geometric-Gaussian tail over `j ∈ Finset.Ico X J_max`:
      have htail_sum : ∑ j ∈ Finset.Ico X J_max,
          (6 * Real.exp 1) * (4 * Real.exp (-(((j : ℝ) - T) ^ 2) / 8)) ≤ ε / 8 := by
        -- For `j ≥ X ≥ T + 4`, `(j - T)^2 / 8 ≥ ((X - 1 - T)^2) / 16 + (j - X)`!
        have hterm_g : ∀ j ∈ Finset.Ico X J_max,
            (6 * Real.exp 1) * (4 * Real.exp (-(((j : ℝ) - T) ^ 2) / 8)) ≤
            24 * Real.exp 1 * Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) * (Real.exp (-1)) ^ (j - X) := by
          intro j hj
          have hjX : X ≤ j := (Finset.mem_Ico.mp hj).1
          have h24 : (6 * Real.exp 1) * (4 * Real.exp (-(((j : ℝ) - T) ^ 2) / 8)) =
              24 * Real.exp 1 * Real.exp (-(((j : ℝ) - T) ^ 2) / 8) := by ring
          rw [h24, mul_assoc (24 * Real.exp 1), ← Real.exp_nat_mul, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hsub_cast : ((j - X : ℕ) : ℝ) = (j : ℝ) - (X : ℝ) := Nat.cast_sub hjX
          rw [hsub_cast]
          have h1 : (X : ℝ) - 1 - T ≤ (j : ℝ) - T := by
            have : (X : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjX
            linarith
          have h2 : 4 ≤ (j : ℝ) - T := by
            have : (X : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjX
            linarith
          nlinarith [sq_nonneg ((j : ℝ) - T - ((X : ℝ) - 1 - T))]
        calc _ ≤ ∑ j ∈ Finset.Ico X J_max,
                24 * Real.exp 1 * Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) * (Real.exp (-1)) ^ (j - X) :=
              Finset.sum_le_sum hterm_g
          _ ≤ 24 * Real.exp 1 * Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) * (1 - Real.exp (-1))⁻¹ := by
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hbij : ∑ j ∈ Finset.Ico X J_max, (Real.exp (-1)) ^ (j - X) =
                  ∑ m ∈ Finset.range (J_max - X), (Real.exp (-1)) ^ m := by
                refine Finset.sum_bij (fun j _ => j - X)
                  (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
                  (fun j₁ hj₁ j₂ hj₂ h => by
                    have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega)
                  (fun m hm => ⟨X + m, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
                  (fun _ _ => rfl)
              rw [hbij, ← tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
              exact (summable_geometric_of_lt_one (Real.exp_pos _).le
                (Real.exp_lt_one_iff.mpr (by norm_num))).sum_le_tsum _ (fun _ _ => by positivity)
          _ ≤ 1000 * Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) := by
              have he_lo : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have he_hi : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
              have h1e : 0 < 1 - Real.exp (-1) := by
                rw [Real.exp_neg, sub_pos, inv_lt_one_iff₀]; right; linarith
              have h24 : 24 * Real.exp 1 * (1 - Real.exp (-1))⁻¹ ≤ 1000 := by
                rw [← div_eq_mul_inv, div_le_iff₀ h1e, Real.exp_neg]
                have hinv : (Real.exp 1)⁻¹ ≤ 10 / 27 := by
                  rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
                nlinarith
              have := mul_le_mul_of_nonneg_right h24 (Real.exp_pos (-(((X : ℝ) - 1 - T) ^ 2) / 16)).le
              linarith
          _ ≤ ε / 8 := hX_exp
      calc _ ≤ ∑ i ∈ F_hi, (if X ≤ Nat.floor (xCoord i) then
              wt i * (4 * Real.exp (-(((Nat.floor (xCoord i) : ℝ) - T) ^ 2) / 8)) else 0) :=
            Finset.sum_le_sum hterm_le
        _ = ∑ i ∈ F_hi.filter (fun i => X ≤ Nat.floor (xCoord i)),
              wt i * (4 * Real.exp (-(((Nat.floor (xCoord i) : ℝ) - T) ^ 2) / 8)) := by
            exact (Finset.sum_filter _ _).symm
        _ = ∑ j ∈ Finset.Ico X J_max,
              ∑ i ∈ (F_hi.filter (fun i => X ≤ Nat.floor (xCoord i))).filter (fun i => Nat.floor (xCoord i) = j),
                wt i * (4 * Real.exp (-(((Nat.floor (xCoord i) : ℝ) - T) ^ 2) / 8)) := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => by
              have := Finset.mem_filter.mp hi; exact hfib_maps i this.1 this.2)]
        _ ≤ ∑ j ∈ Finset.Ico X J_max, (6 * Real.exp 1) * (4 * Real.exp (-(((j : ℝ) - T) ^ 2) / 8)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hset_eq : (F_hi.filter (fun i => X ≤ Nat.floor (xCoord i))).filter (fun i => Nat.floor (xCoord i) = j) =
                F_hi.filter (fun i => Nat.floor (xCoord i) = j) := by
              ext i; simp only [Finset.mem_filter]
              exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ (Finset.mem_Ico.mp hj).1⟩, h2⟩⟩
            have hcongr : ∑ i ∈ (F_hi.filter (fun i => X ≤ Nat.floor (xCoord i))).filter (fun i => Nat.floor (xCoord i) = j),
                wt i * (4 * Real.exp (-(((Nat.floor (xCoord i) : ℝ) - T) ^ 2) / 8)) =
                (∑ i ∈ F_hi.filter (fun i => Nat.floor (xCoord i) = j), wt i) *
                  (4 * Real.exp (-(((j : ℝ) - T) ^ 2) / 8)) := by
              rw [hset_eq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
            rw [hcongr]
            exact mul_le_mul_of_nonneg_right (hcell_hi j) (by positivity)
        _ ≤ ε / 8 := htail_sum
    linarith
  -- Piece 2: Replace `√B * poissonPmf (u_i) y` by `gaussPdf (t_y - xCoord i)` on `tentFn 0 X 1 > 0` (so `xCoord i ∈ [0, X + 1]`):
  have hpiece2 : |∑ i : Fin optn.k, wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) -
      ∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂truncPeakMeasure optn| ≤ ε / 8 := by
    rw [htrunc_int]
    -- Every `i` with `tentFn 0 X 1 (xCoord i) ≠ 0` has `xCoord i < X + 1 ≤ N_tr`!
    have hsum_eq : ∑ i : Fin optn.k, wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => xCoord i < (N_tr : ℝ)),
          wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin optn.k => xCoord i < (N_tr : ℝ))]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => ¬ xCoord i < (N_tr : ℝ)),
          wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hge : (N_tr : ℝ) ≤ xCoord i := not_lt.mp (Finset.mem_filter.mp hi).2
        have hnot : xCoord i ∉ Ioo (0 - 1 : ℝ) ((X : ℝ) + 1) := fun h => by linarith [h.2]
        rw [tentFn_eq_zero_of_notMem zero_lt_one hnot, zero_mul, mul_zero]
      rw [h0, add_zero]
    rw [hsum_eq, ← Finset.sum_sub_distrib]
    have hmass_X : ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => xCoord i < (X : ℝ) + 1), wt i ≤ M_X := by
      have hsub : Finset.univ.filter (fun i : Fin optn.k => xCoord i < (X : ℝ) + 1) ⊆
          (Finset.range (X + 1)).biUnion fun j =>
            Finset.univ.filter (fun i : Fin optn.k => xCoord i ∈ Ico (j : ℝ) ((j : ℝ) + 1)) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_biUnion]
        have hx_nn : 0 ≤ xCoord i := div_nonneg (by dsimp [B]; linarith [(optn.pts_mem i).2]) hrtB_pos.le
        refine ⟨Nat.floor (xCoord i), Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          Nat.floor_le hx_nn, Nat.lt_floor_add_one _⟩⟩
        have : (Nat.floor (xCoord i) : ℝ) < (X : ℝ) + 1 := (Nat.floor_le hx_nn).trans_lt hi.2
        exact_mod_cast this
      calc _ ≤ ∑ i ∈ (Finset.range (X + 1)).biUnion (fun j =>
              Finset.univ.filter (fun i : Fin optn.k => xCoord i ∈ Ico (j : ℝ) ((j : ℝ) + 1))), wt i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hwt_nn i
        _ = ∑ j ∈ Finset.range (X + 1),
              ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => xCoord i ∈ Ico (j : ℝ) ((j : ℝ) + 1)), wt i := by
            refine Finset.sum_biUnion fun j₁ _ j₂ _ hne => ?_
            rw [Function.onFun, Finset.disjoint_left]
            intro i hi1 hi2
            have h1 := (Finset.mem_filter.mp hi1).2
            have h2 := (Finset.mem_filter.mp hi2).2
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
              linarith [h1.2, h2.1]
            · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
              linarith [h2.2, h1.1]
        _ ≤ ∑ _j ∈ Finset.range (X + 1), (3 * Real.exp 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj1 : (j : ℝ) + 1 ≤ Real.sqrt B / 2 := by
              have : j < X + 1 := Finset.mem_range.mp hj
              have : (j : ℝ) + 1 ≤ (X : ℝ) + 1 := by exact_mod_cast this
              linarith
            have h1 := peakMeasure_Ico_le (hlam (φ n)) (hA (φ n)) optn (Nat.cast_nonneg j) hj1
            rw [peakMeasure_apply_set optn measurableSet_Ico] at h1
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (optn.w.nonneg i))] at h1
            have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
            refine le_trans (le_of_eq ?_) h2
            exact Finset.sum_congr (by ext i; simp [xCoord, B]) (fun _ _ => rfl)
        _ = ((X + 1 : ℕ) : ℝ) * (3 * Real.exp 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ M_X := by dsimp [M_X]; push_cast; nlinarith [Real.exp_pos 1]
    calc |∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => xCoord i < (N_tr : ℝ)),
            (wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) -
             wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * gaussPdf (t_y - xCoord i)))|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => xCoord i < (N_tr : ℝ)),
            |wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) -
             wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * gaussPdf (t_y - xCoord i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => xCoord i < (N_tr : ℝ)),
            if xCoord i < (X : ℝ) + 1 then wt i * (ε / (8 * M_X)) else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hxX : xCoord i < (X : ℝ) + 1
          · rw [if_pos hxX]
            have hx_nn : 0 ≤ xCoord i := div_nonneg (by dsimp [B]; linarith [(optn.pts_mem i).2]) hrtB_pos.le
            have hx_abs : |xCoord i| ≤ (X : ℝ) + 1 := by rw [abs_of_nonneg hx_nn]; exact hxX.le
            have hu_eq : B - xCoord i * Real.sqrt B = optn.pts i + lam₀ (φ n) := by
              dsimp [xCoord, peakCoord]; field_simp [hrtB_pos.ne']; ring
            have hst_i := (hst hB_st hx_abs y hty).2
            rw [hu_eq] at hst_i
            have hrew : wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)) -
                wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * gaussPdf (t_y - xCoord i)) =
                wt i * tentFn 0 (X : ℝ) 1 (xCoord i) *
                  (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y - gaussPdf (t_y - xCoord i)) := by ring
            rw [hrew, abs_mul, abs_mul, abs_of_nonneg (hwt_nn i), abs_of_nonneg (tentFn_nonneg _ _ _ _)]
            calc wt i * tentFn 0 (X : ℝ) 1 (xCoord i) * |Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y - gaussPdf (t_y - xCoord i)|
                ≤ wt i * 1 * (ε / (8 * M_X)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (tentFn_le_one _ _ _ _) (hwt_nn i)) hst_i
                    (abs_nonneg _) (mul_nonneg (hwt_nn i) zero_le_one)
              _ = wt i * (ε / (8 * M_X)) := by ring
          · rw [if_neg hxX]
            have hnot : xCoord i ∉ Ioo (0 - 1 : ℝ) ((X : ℝ) + 1) := fun h => hxX h.2
            rw [tentFn_eq_zero_of_notMem zero_lt_one hnot]; simp
      _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin optn.k => xCoord i < (X : ℝ) + 1), wt i) * (ε / (8 * M_X)) := by
          rw [← Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
            rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ i, hi.2⟩)
            (fun i _ _ => mul_nonneg (hwt_nn i) (by positivity))
      _ ≤ M_X * (ε / (8 * M_X)) := mul_le_mul_of_nonneg_right hmass_X (by positivity)
      _ = ε / 8 := by field_simp [hMX_pos.ne']
  -- Piece 3: Compare `∫ tentFn 0 X 1 * gaussPdf (t_y - x) ∂truncPeakMeasure` with `∂μ` via nearest grid point `k₀`:
  have hpiece3 : |∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂truncPeakMeasure optn -
      ∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂μ| ≤ ε / 4 := by
    set k_nat : ℕ := Nat.floor ((t_y + T) / δ_grid)
    have hk_lt : k_nat < K_grid := by
      have h1 : (t_y + T) / δ_grid ≤ 2 * T / δ_grid :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp hty).2]) hδg_pos.le
      have h2 : k_nat ≤ Nat.ceil (2 * T / δ_grid) := Nat.floor_le_of_le (h1.trans (Nat.le_ceil _))
      dsimp [K_grid]; omega
    let k₀ : Fin K_grid := ⟨k_nat, hk_lt⟩
    have hdist_k0 : |t_y - gridPt k₀| ≤ δ_grid := by
      have hnn : 0 ≤ (t_y + T) / δ_grid := div_nonneg (by linarith [(abs_le.mp hty).1]) hδg_pos.le
      have hfl1 : (k_nat : ℝ) ≤ (t_y + T) / δ_grid := Nat.floor_le hnn
      have hfl2 : (t_y + T) / δ_grid < (k_nat : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp [gridPt, k₀]
      rw [abs_le]; constructor
      · have h1 := (le_div_iff₀ hδg_pos).mp hfl1; nlinarith
      · have h2 := (div_lt_iff₀ hδg_pos).mp hfl2; nlinarith
    -- Lipschitz shift error for any measure `σ` on `[0, ∞)` with `∀ j, σ [j, j+1) ≤ 9 e`:
    have hshift_err : ∀ (σ : Measure ℝ), σ (Iio 0) = 0 →
        (∀ j : ℕ, σ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal (9 * Real.exp 1)) →
        |∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂σ -
         ∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k₀ - x) ∂σ| ≤ ε / 16 := by
      intro σ hσ0 hσcell
      set S_X : Set ℝ := ⋃ j ∈ Finset.range (X + 1), Ico (j : ℝ) ((j : ℝ) + 1)
      have hSX_meas : MeasurableSet S_X := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
      have hSX_le : σ S_X ≤ ENNReal.ofReal M_X := by
        calc σ S_X ≤ ∑ j ∈ Finset.range (X + 1), σ (Ico (j : ℝ) ((j : ℝ) + 1)) := measure_biUnion_finset_le _ _
          _ ≤ ∑ _j ∈ Finset.range (X + 1), ENNReal.ofReal (9 * Real.exp 1) := Finset.sum_le_sum fun j _ => hσcell j
          _ = ENNReal.ofReal (((X + 1 : ℕ) : ℝ) * (9 * Real.exp 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal M_X := ENNReal.ofReal_le_ofReal (by dsimp [M_X]; push_cast; nlinarith [Real.exp_pos 1])
      have hSX_fin : σ S_X ≠ ⊤ := (hSX_le.trans_lt ENNReal.ofReal_lt_top).ne
      have hint_s : ∀ t : ℝ, Integrable (fun x => tentFn 0 (X : ℝ) 1 x * gaussPdf (t - x)) σ := by
        intro t
        refine ((integrableOn_const (C := (1 : ℝ)) (hs := hSX_fin)).integrable_indicator hSX_meas).mono'
          ((continuous_tentFn _ _ _).mul (continuous_gaussPdf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable ?_
        have hae : ∀ᵐ x ∂σ, 0 ≤ x := by rw [ae_iff]; convert hσ0 using 2; ext x; simp
        filter_upwards [hae] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (tentFn_nonneg _ _ _ x) (gaussPdf_pos _).le)]
        by_cases hxS : x ∈ S_X
        · rw [Set.indicator_of_mem hxS]
          have hφ1 : gaussPdf (t - x) ≤ 1 :=
            (gaussPdf_le_exp _).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t - x)]))
          exact (mul_le_mul (tentFn_le_one _ _ _ x) hφ1 (gaussPdf_pos _).le zero_le_one).trans_eq (mul_one 1)
        · rw [Set.indicator_of_notMem hxS]
          have hnot : x ∉ Ioo (0 - 1 : ℝ) ((X : ℝ) + 1) := by
            intro hmem; apply hxS; dsimp [S_X]; simp only [mem_iUnion, Finset.mem_range]
            refine ⟨Nat.floor x, ?_, Nat.floor_le hx, Nat.lt_floor_add_one x⟩
            have : (Nat.floor x : ℝ) < (X : ℝ) + 1 := (Nat.floor_le hx).trans_lt hmem.2
            exact_mod_cast this
          rw [tentFn_eq_zero_of_notMem zero_lt_one hnot, zero_mul]
      rw [← integral_sub (hint_s t_y) (hint_s (gridPt k₀))]
      have h1 : |∫ x, (tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) -
          tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k₀ - x)) ∂σ| ≤
          ∫ x, |tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) -
            tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k₀ - x)| ∂σ := abs_integral_le_integral_abs
      have h2 : ∫ x, |tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) -
            tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k₀ - x)| ∂σ ≤
          ∫ x, S_X.indicator (fun _ => δ_grid) x ∂σ := by
        refine integral_mono_ae ((hint_s t_y).sub (hint_s (gridPt k₀))).abs
          ((integrableOn_const (hs := hSX_fin)).integrable_indicator hSX_meas) ?_
        have hae : ∀ᵐ x ∂σ, 0 ≤ x := by rw [ae_iff]; convert hσ0 using 2; ext x; simp
        filter_upwards [hae] with x hx
        by_cases hxS : x ∈ S_X
        · rw [Set.indicator_of_mem hxS, ← mul_sub, abs_mul, abs_of_nonneg (tentFn_nonneg _ _ _ x)]
          exact (mul_le_mul (tentFn_le_one _ _ _ x) ((hφ_lip t_y (gridPt k₀) x).trans hdist_k0)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [Set.indicator_of_notMem hxS]
          have hnot : x ∉ Ioo (0 - 1 : ℝ) ((X : ℝ) + 1) := by
            intro hmem; apply hxS; dsimp [S_X]; simp only [mem_iUnion, Finset.mem_range]
            refine ⟨Nat.floor x, ?_, Nat.floor_le hx, Nat.lt_floor_add_one x⟩
            have : (Nat.floor x : ℝ) < (X : ℝ) + 1 := (Nat.floor_le hx).trans_lt hmem.2
            exact_mod_cast this
          rw [tentFn_eq_zero_of_notMem zero_lt_one hnot]; simp
      have h3 : ∫ x, S_X.indicator (fun _ => δ_grid) x ∂σ ≤ M_X * δ_grid := by
        rw [integral_indicator hSX_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
        exact mul_le_mul_of_nonneg_right
          ((ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hSX_le).trans_eq (ENNReal.toReal_ofReal hMX_pos.le))
          hδg_pos.le
      have h4 : M_X * δ_grid = ε / 16 := by dsimp [δ_grid]; field_simp [hMX_pos.ne']
      linarith
    have hsh1 := hshift_err (truncPeakMeasure optn) (truncPeakMeasure_Iio_zero optn)
      (fun j => (truncPeakMeasure_Ico_le (hlam (φ n)) (hA (φ n)) (by linarith) optn j).trans
        (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos 1])))
    have hsh2 := hshift_err μ hsupp hcell
    have hgk := hgrid k₀
    have htri := abs_sub_le
      (∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂truncPeakMeasure optn)
      (∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k₀ - x) ∂truncPeakMeasure optn)
      (∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂μ)
    have htri2 := abs_sub_le
      (∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k₀ - x) ∂truncPeakMeasure optn)
      (∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k₀ - x) ∂μ)
      (∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂μ)
    rw [abs_sub_comm (∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (gridPt k₀ - x) ∂μ)] at htri2
    linarith
  -- Piece 4: Tail `∫ (1 - tentFn 0 X 1) * gaussPdf (t_y - x) ∂μ ≤ ε / 8`:
  have hpiece4 : |∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂μ -
      ∫ x, gaussPdf (t_y - x) ∂μ| ≤ ε / 8 := by
    obtain ⟨_, _, hKμ⟩ := integral_exp_neg_sq_le_of_cell_bound (by positivity : 0 ≤ 9 * Real.exp 1)
      (show (0 : ℝ) < 1 / 2 by norm_num) hsupp hcell
    have hint_φ : Integrable (fun x : ℝ => gaussPdf (t_y - x)) μ :=
      (hKμ t_y).1.mono' (continuous_gaussPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (gaussPdf_pos _).le]; exact gaussPdf_le_exp (t_y - x))
    have hint_tφ : Integrable (fun x : ℝ => tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x)) μ :=
      hint_φ.mono' ((continuous_tentFn _ _ _).mul (continuous_gaussPdf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (mul_nonneg (tentFn_nonneg _ _ _ x) (gaussPdf_pos _).le)]
          nlinarith [tentFn_le_one 0 (X : ℝ) 1 x, gaussPdf_pos (t_y - x)])
    rw [abs_sub_comm, ← integral_sub hint_φ hint_tφ]
    have hrew : (fun x : ℝ => gaussPdf (t_y - x) - tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x)) =
        fun x => (1 - tentFn 0 (X : ℝ) 1 x) * gaussPdf (t_y - x) := by ext x; ring
    rw [hrew, abs_of_nonneg (integral_nonneg fun x =>
      mul_nonneg (by linarith [tentFn_le_one 0 (X : ℝ) 1 x]) (gaussPdf_pos _).le)]
    have haesm_tail : AEStronglyMeasurable (fun x : ℝ => (1 - tentFn 0 (X : ℝ) 1 x) * gaussPdf (t_y - x)) μ :=
      hrew ▸ (hint_φ.sub hint_tφ).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg (by linarith [tentFn_le_one 0 (X : ℝ) 1 x]) (gaussPdf_pos _).le)
      haesm_tail]
    have hcell_tail : ∀ j : ℕ, ∀ x ∈ Ico (j : ℝ) ((j : ℝ) + 1),
        (1 - tentFn 0 (X : ℝ) 1 x) * gaussPdf (t_y - x) ≤
        if X ≤ j then Real.exp (-(((j : ℝ) - T) ^ 2) / 2) else 0 := by
      intro j x hx
      by_cases hjX : X ≤ j
      · rw [if_pos hjX]
        have h1t : 1 - tentFn 0 (X : ℝ) 1 x ≤ 1 := by linarith [tentFn_nonneg 0 (X : ℝ) 1 x]
        have hjT : 0 ≤ (j : ℝ) - T := by
          have : (X : ℝ) ≤ (j : ℝ) := (by exact_mod_cast hjX)
          linarith
        have hsq : ((j : ℝ) - T) ^ 2 ≤ (t_y - x) ^ 2 := by
          have h1 : (j : ℝ) - T ≤ x - t_y := by linarith [hx.1, (abs_le.mp hty).2]
          have h2 := pow_le_pow_left₀ hjT h1 2
          rwa [show (x - t_y) ^ 2 = (t_y - x) ^ 2 by ring] at h2
        have hφ : gaussPdf (t_y - x) ≤ Real.exp (-(((j : ℝ) - T) ^ 2) / 2) :=
          (gaussPdf_le_exp (t_y - x)).trans (Real.exp_le_exp.mpr (by linarith))
        exact (mul_le_mul h1t hφ (gaussPdf_pos _).le zero_le_one).trans_eq (one_mul _)
      · rw [if_neg hjX]
        have hx_le : x ≤ (X : ℝ) := by
          have hlt : j < X := Nat.lt_of_not_ge hjX
          have : (j : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast hlt
          linarith [hx.2]
        rw [tentFn_eq_one_of_mem zero_lt_one ⟨(Nat.cast_nonneg j).trans hx.1, hx_le⟩, sub_self, zero_mul]
    have hlint := lintegral_le_tsum_cells (by positivity : 0 ≤ 9 * Real.exp 1) hsupp hcell hcell_tail
    have hsum_b : Summable (fun j : ℕ => if X ≤ j then Real.exp (-(((j : ℝ) - T) ^ 2) / 2) else 0) := by
      refine Summable.of_nonneg_of_le (fun j => by split_ifs; exact (Real.exp_pos _).le; rfl) (fun j => ?_)
        ((summable_geometric_of_lt_one (Real.exp_pos (-1 : ℝ)).le
          (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))).mul_left (Real.exp (2 * T)))
      split_ifs with hjX
      · rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (X : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjX
        nlinarith [hX_ge_T4]
      · positivity
    have htsum_le : (9 * Real.exp 1) * ∑' j : ℕ, (if X ≤ j then Real.exp (-(((j : ℝ) - T) ^ 2) / 2) else 0) ≤
        ε / 8 := by
      have hshift : ∑' j : ℕ, (if X ≤ j then Real.exp (-(((j : ℝ) - T) ^ 2) / 2) else 0) =
          ∑' m : ℕ, Real.exp (-((((X + m : ℕ) : ℝ) - T) ^ 2) / 2) := by
        rw [← hsum_b.sum_add_tsum_nat_add X]
        have h0 : ∑ j ∈ Finset.range X, (if X ≤ j then Real.exp (-(((j : ℝ) - T) ^ 2) / 2) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => if_neg (not_le.mpr (Finset.mem_range.mp hj))
        rw [h0, zero_add]
        refine tsum_congr fun m => by rw [if_pos (by omega), add_comm m X]
      rw [hshift]
      have hsum_m : Summable (fun m : ℕ => Real.exp (-((((X + m : ℕ) : ℝ) - T) ^ 2) / 2)) := by
        have h1 := (summable_nat_add_iff X).mpr hsum_b
        refine h1.congr fun m => by rw [if_pos (by omega), add_comm m X]
      have hgeo_m : Summable (fun m : ℕ => Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) * (Real.exp (-1)) ^ m) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
      have hle_m : ∑' m : ℕ, Real.exp (-((((X + m : ℕ) : ℝ) - T) ^ 2) / 2) ≤
          Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) * (1 - Real.exp (-1))⁻¹ := by
        rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)), ← tsum_mul_left]
        refine hsum_m.tsum_le_tsum (fun m => ?_) hgeo_m
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [sq_nonneg ((X : ℝ) + (m : ℝ) - T - ((X : ℝ) - 1 - T)), hX_ge_T4]
      have h9e : 9 * Real.exp 1 * (1 - Real.exp (-1))⁻¹ ≤ 1000 := by
        have he_lo : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he_hi : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
        have h1e : 0 < 1 - Real.exp (-1) := by
          rw [Real.exp_neg, sub_pos, inv_lt_one_iff₀]; right; linarith
        rw [← div_eq_mul_inv, div_le_iff₀ h1e, Real.exp_neg]
        have hinv : (Real.exp 1)⁻¹ ≤ 10 / 27 := by
          rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
        nlinarith
      calc (9 * Real.exp 1) * ∑' m : ℕ, Real.exp (-((((X + m : ℕ) : ℝ) - T) ^ 2) / 2)
          ≤ (9 * Real.exp 1) * (Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) * (1 - Real.exp (-1))⁻¹) :=
            mul_le_mul_of_nonneg_left hle_m (by positivity)
        _ = (9 * Real.exp 1 * (1 - Real.exp (-1))⁻¹) * Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) := by ring
        _ ≤ 1000 * Real.exp (-(((X : ℝ) - 1 - T) ^ 2) / 16) :=
            mul_le_mul_of_nonneg_right h9e (Real.exp_pos _).le
        _ ≤ ε / 8 := hX_exp
    have hlint_fin : ∫⁻ x, ENNReal.ofReal ((1 - tentFn 0 (X : ℝ) 1 x) * gaussPdf (t_y - x)) ∂μ ≤
        ENNReal.ofReal (ε / 8) := by
      calc _ ≤ ENNReal.ofReal (9 * Real.exp 1) *
              ∑' j : ℕ, ENNReal.ofReal (if X ≤ j then Real.exp (-(((j : ℝ) - T) ^ 2) / 2) else 0) := hlint
        _ = ENNReal.ofReal (9 * Real.exp 1) *
              ENNReal.ofReal (∑' j : ℕ, if X ≤ j then Real.exp (-(((j : ℝ) - T) ^ 2) / 2) else 0) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by split_ifs; exact (Real.exp_pos _).le; rfl) hsum_b]
        _ = ENNReal.ofReal ((9 * Real.exp 1) * ∑' j : ℕ, if X ≤ j then Real.exp (-(((j : ℝ) - T) ^ 2) / 2) else 0) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (ε / 8) := ENNReal.ofReal_le_ofReal htsum_le
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hlint_fin).trans_eq (ENNReal.toReal_ofReal (by positivity))
  -- Combine all 4 pieces via triangle inequality (`ε/4 + ε/8 + ε/4 + ε/8 = 3ε/4 ≤ ε`)!
  have ht1 := abs_sub_le (peakScaledQ optn y)
    (∑ i : Fin optn.k, wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)))
    (∫ x, gaussPdf (t_y - x) ∂μ)
  have ht2 := abs_sub_le
    (∑ i : Fin optn.k, wt i * (tentFn 0 (X : ℝ) 1 (xCoord i) * (Real.sqrt B * poissonPmf (optn.pts i + lam₀ (φ n)) y)))
    (∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂truncPeakMeasure optn)
    (∫ x, gaussPdf (t_y - x) ∂μ)
  have ht3 := abs_sub_le
    (∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂truncPeakMeasure optn)
    (∫ x, tentFn 0 (X : ℝ) 1 x * gaussPdf (t_y - x) ∂μ)
    (∫ x, gaussPdf (t_y - x) ∂μ)
  linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
