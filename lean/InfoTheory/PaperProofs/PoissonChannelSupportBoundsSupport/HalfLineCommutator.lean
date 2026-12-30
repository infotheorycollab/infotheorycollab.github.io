/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GaussianEdgeFull

/-!
# Theorem 4 (Appendix C): Unconditional Uniqueness of the Half-Line Gaussian KKT Solution

Proves `halfline_kkt_uniqueness_unconditional : ∀ μ₁ μ₂ : HalfLineKKTSol, μ₁.μ = μ₂.μ`,
completely discharging the cutoff-commutator hypotheses `hcomm` and `hcomm_tend` of
`halfline_kkt_uniqueness` (`GaussianEdgeFull.lean`) following Appendix C (eq. (38)) of
`paper/poisson-channel-support-bounds/main.tex`:

1. Cell-bounded measure estimates on `[0, ∞)`: Gaussian convolution upper/lower bounds,
   quadratic log envelope `|log q_μ(t)| ≤ C (1 + t^2)`, and uniform unit-interval `L¹` bound
   `sup_{j ≥ 0} ∫_j^{j+1} |log q_μ(t)| dt < ∞`.
2. Cutoff-commutator estimate `|E_{σ, R}(t)| ≤ (C_σ / R) exp(-dist(t, [R, 2R])^2 / 4)` and
   Fubini identity (eq. (38)) for `χ_R = halflineCutoff R`.
3. Comparison against `ρ_G = e^{-h_0} 1_{[0, ∞)} dt` yielding `∫_0^∞ symKL(q_μ, q_0) dt < ∞`
   and `∫_0^{3R} |log(q_μ / q_0)| dt ≤ C (1 + √R)`.
4. Application to `σ = μ₁ - μ₂` and `f = log(q_1 / q_2)` yielding
   `∫_{Iic R} symKL(q_1, q_2) dt ≤ C / √R → 0`, hence `μ₁.μ = μ₂.μ`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Elementary Gaussian & Cell-Bounded Measure Helpers -/

lemma continuous_gaussPdf : Continuous gaussPdf := by
  unfold gaussPdf; fun_prop

lemma gaussPdf_pos (z : ℝ) : 0 < gaussPdf z := by
  unfold gaussPdf; positivity

lemma gaussPdf_le_exp (z : ℝ) : gaussPdf z ≤ Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
  unfold gaussPdf
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  rw [show -(z ^ 2) / 2 = -(1 / 2 : ℝ) * z ^ 2 by ring]
  nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * z ^ 2)]

lemma integrable_gaussPdf_shift (x : ℝ) : Integrable (fun t : ℝ => gaussPdf (t - x)) volume := by
  have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹)
  refine (h.comp_sub_right x).congr (Eventually.of_forall fun t => ?_)
  dsimp only; unfold gaussPdf; ring_nf

lemma integrable_gaussPdf_sub_left (t : ℝ) : Integrable (fun x : ℝ => gaussPdf (t - x)) volume := by
  have h : (fun x : ℝ => gaussPdf (t - x)) = fun x => gaussPdf (x - t) := by
    ext x; unfold gaussPdf; congr 2; ring
  rw [h]; exact integrable_gaussPdf_shift t

lemma integrable_gaussPdf_mul_quad (x C : ℝ) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bd : ∀ t : ℝ, |f t| ≤ C * (1 + t ^ 2)) :
    Integrable (fun t : ℝ => gaussPdf (t - x) * f t) volume := by
  have hdom : Integrable (fun t : ℝ => C * (1 + 2 * x ^ 2 + 2 * (t - x) ^ 2) *
      Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2)) volume := by
    have h0 := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).comp_sub_right x
    have h2 := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (-1 : ℝ) < 2 by norm_num)).comp_sub_right x
    refine ((h0.const_mul (C * (1 + 2 * x ^ 2))).add (h2.const_mul (2 * C))).congr
      (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, Real.rpow_two]; ring
  refine hdom.mono' ((continuous_gaussPdf.measurable.comp (measurable_id.sub measurable_const)).mul
    hf_meas).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos (t - x))]
  have ht2 : t ^ 2 ≤ 2 * x ^ 2 + 2 * (t - x) ^ 2 := by nlinarith [sq_nonneg (t - 2 * x)]
  have h1 := gaussPdf_le_exp (t - x)
  have h2 := hf_bd t
  have h3 : gaussPdf (t - x) * |f t| ≤ Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2) * (C * (1 + t ^ 2)) :=
    mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
  calc gaussPdf (t - x) * |f t|
      ≤ (C * (1 + t ^ 2)) * Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2) := by linarith
    _ ≤ (C * (1 + 2 * x ^ 2 + 2 * (t - x) ^ 2)) * Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

lemma sigmaFinite_of_cell_bound {σ : Measure ℝ} {M : ℝ}
    (hsupp : σ (Iio 0) = 0)
    (hcell : ∀ j : ℕ, σ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M) :
    SigmaFinite σ := ⟨⟨{
  set := fun n => if n = 0 then Iio 0 else Ico ((n - 1 : ℕ) : ℝ) (((n - 1 : ℕ) : ℝ) + 1)
  set_mem := fun _ => trivial
  finite := fun n => by
    split_ifs
    · rw [hsupp]; exact ENNReal.zero_lt_top
    · exact (hcell (n - 1)).trans_lt ENNReal.ofReal_lt_top
  spanning := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : x < 0
    · exact ⟨0, by simp [hx]⟩
    · push_neg at hx
      refine ⟨Nat.floor x + 1, ?_⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩
}⟩⟩

/-- A positive Borel measure `σ` on `[0, ∞)` with uniformly bounded unit-cell masses
    `σ [j, j+1) ≤ M` integrates any nonneg function bounded by `b j` on `[j, j+1)`. -/
lemma lintegral_le_tsum_cells {σ : Measure ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsupp : σ (Iio 0) = 0)
    (hcell : ∀ j : ℕ, σ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M)
    {f : ℝ → ℝ} {b : ℕ → ℝ}
    (hfb : ∀ j : ℕ, ∀ x ∈ Ico (j : ℝ) ((j : ℝ) + 1), f x ≤ b j) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂σ ≤ ENNReal.ofReal M * ∑' j : ℕ, ENNReal.ofReal (b j) := by
  have hunion : Ici (0 : ℝ) = ⋃ j : ℕ, Ico (j : ℝ) ((j : ℝ) + 1) := by
    ext x; simp only [mem_Ici, mem_iUnion, mem_Ico]
    exact ⟨fun hx => ⟨Nat.floor x, Nat.floor_le hx, Nat.lt_floor_add_one x⟩,
      fun ⟨j, hj, _⟩ => (Nat.cast_nonneg j).trans hj⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ => Ico (j : ℝ) ((j : ℝ) + 1)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith [hi.2, hj.1]
    · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
      linarith [hi.1, hj.2]
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂σ = ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (f x) ∂σ := by
    have hcompl : (Ici (0 : ℝ))ᶜ = Iio 0 := compl_Ici
    rw [← setLIntegral_univ, ← union_compl_self (Ici (0 : ℝ)),
      lintegral_union measurableSet_Ici.compl disjoint_compl_right,
      hcompl, setLIntegral_measure_zero _ _ hsupp, add_zero]
  rw [h1, hunion, lintegral_iUnion (fun _ => measurableSet_Ico) hdisj, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  calc ∫⁻ x in Ico (j : ℝ) ((j : ℝ) + 1), ENNReal.ofReal (f x) ∂σ
      ≤ ∫⁻ _x in Ico (j : ℝ) ((j : ℝ) + 1), ENNReal.ofReal (b j) ∂σ :=
        setLIntegral_mono' measurableSet_Ico fun x hx => ENNReal.ofReal_le_ofReal (hfb j x hx)
    _ = ENNReal.ofReal (b j) * σ (Ico (j : ℝ) ((j : ℝ) + 1)) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (b j) * ENNReal.ofReal M := mul_le_mul_right (hcell j) _
    _ = ENNReal.ofReal M * ENNReal.ofReal (b j) := mul_comm _ _

/-- Summability of `j ↦ exp(-c * (j - t)^2)` over `j : ℕ` for `c > 0`, with a bound independent of `t`. -/
lemma tsum_exp_neg_sq_shift_le {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, Summable (fun j : ℕ => Real.exp (-c * ((j : ℝ) - t) ^ 2)) ∧
      ∑' j : ℕ, Real.exp (-c * ((j : ℝ) - t) ^ 2) ≤ K := by
  have hsum_nat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    have h1 : (fun n : ℕ => Real.exp (-c * (n : ℝ))) = fun n : ℕ => (Real.exp (-c)) ^ n := by
      ext n; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨2 * (1 + ∑' n : ℕ, Real.exp (-c * (n : ℝ))), by positivity, fun t => ?_⟩
  set k₀ : ℕ := Nat.floor (max t 0)
  have hsum_right : Summable (fun n : ℕ => Real.exp (-c * ((n + (k₀ + 1) : ℕ) - t) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hsum_nat
    apply Real.exp_le_exp.mpr
    have ht_le : t ≤ (k₀ : ℝ) + 1 := (le_max_left t 0).trans (Nat.lt_floor_add_one (max t 0)).le
    have hn : (n : ℝ) ≤ ((n + (k₀ + 1) : ℕ) : ℝ) - t := by push_cast; linarith
    have hsq : (n : ℝ) ≤ (((n + (k₀ + 1) : ℕ) : ℝ) - t) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hne
      · simp [sq_nonneg]
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        nlinarith
    nlinarith
  have hsum_all : Summable (fun j : ℕ => Real.exp (-c * ((j : ℝ) - t) ^ 2)) :=
    (summable_nat_add_iff (k₀ + 1)).mp hsum_right
  refine ⟨hsum_all, ?_⟩
  rw [← hsum_all.sum_add_tsum_nat_add (k₀ + 1)]
  have htail_le : ∑' n : ℕ, Real.exp (-c * ((n + (k₀ + 1) : ℕ) - t) ^ 2) ≤
      ∑' n : ℕ, Real.exp (-c * (n : ℝ)) := by
    refine hsum_right.tsum_le_tsum (fun n => ?_) hsum_nat
    apply Real.exp_le_exp.mpr
    have ht_le : t ≤ (k₀ : ℝ) + 1 := (le_max_left t 0).trans (Nat.lt_floor_add_one (max t 0)).le
    have hn : (n : ℝ) ≤ ((n + (k₀ + 1) : ℕ) : ℝ) - t := by push_cast; linarith
    have hsq : (n : ℝ) ≤ (((n + (k₀ + 1) : ℕ) : ℝ) - t) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hne
      · simp [sq_nonneg]
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        nlinarith
    nlinarith
  have hhead_le : ∑ j ∈ Finset.range (k₀ + 1), Real.exp (-c * ((j : ℝ) - t) ^ 2) ≤
      1 + ∑' n : ℕ, Real.exp (-c * (n : ℝ)) := by
    by_cases ht0 : t ≤ 0
    · have hk0 : k₀ = 0 := by dsimp [k₀]; rw [max_eq_right ht0]; simp
      rw [hk0, Finset.range_one, Finset.sum_singleton, Nat.cast_zero]
      have h1 : Real.exp (-c * ((0 : ℝ) - t) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((0 : ℝ) - t)])
      have h2 : 0 ≤ ∑' n : ℕ, Real.exp (-c * (n : ℝ)) := tsum_nonneg fun _ => (Real.exp_pos _).le
      linarith
    · push_neg at ht0
      have hk_le : (k₀ : ℝ) ≤ t := by
        dsimp [k₀]; rw [max_eq_left ht0.le]; exact Nat.floor_le ht0.le
      have hsum_le : ∑ j ∈ Finset.range (k₀ + 1), Real.exp (-c * ((j : ℝ) - t) ^ 2) ≤
          ∑ j ∈ Finset.range (k₀ + 1), Real.exp (-c * ((k₀ - j : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        apply Real.exp_le_exp.mpr
        have hdiff : ((k₀ - j : ℕ) : ℝ) ≤ t - (j : ℝ) := by rw [Nat.cast_sub hjk]; linarith
        have hsq : ((k₀ - j : ℕ) : ℝ) ≤ ((j : ℝ) - t) ^ 2 := by
          rcases eq_or_ne (k₀ - j) 0 with h0 | hne
          · rw [h0]; simp [sq_nonneg]
          · have h1 : (1 : ℝ) ≤ ((k₀ - j : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
            nlinarith
        nlinarith
      have hbij : ∑ j ∈ Finset.range (k₀ + 1), Real.exp (-c * ((k₀ - j : ℕ) : ℝ)) =
          ∑ n ∈ Finset.range (k₀ + 1), Real.exp (-c * (n : ℝ)) := by
        refine Finset.sum_bij (fun j _ => k₀ - j) (fun j hj => Finset.mem_range.mpr (by omega))
          (fun j₁ hj₁ j₂ hj₂ h => by
            have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
          (fun n hn => ⟨k₀ - n, Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega),
            by have := Finset.mem_range.mp hn; omega⟩) (fun _ _ => rfl)
      have hpart : ∑ n ∈ Finset.range (k₀ + 1), Real.exp (-c * (n : ℝ)) ≤
          ∑' n : ℕ, Real.exp (-c * (n : ℝ)) :=
        hsum_nat.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)
      linarith
  linarith

/-- Uniform bound on `∫ x, exp(-c * (t - x)^2) ∂σ` for any cell-bounded measure `σ` on `[0, ∞)`. -/
lemma integral_exp_neg_sq_le_of_cell_bound {σ : Measure ℝ} {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hsupp : σ (Iio 0) = 0)
    (hcell : ∀ j : ℕ, σ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      Integrable (fun x : ℝ => Real.exp (-c * (t - x) ^ 2)) σ ∧
      ∫ x, Real.exp (-c * (t - x) ^ 2) ∂σ ≤ K := by
  obtain ⟨K₀, hK0_pos, hK0⟩ := tsum_exp_neg_sq_shift_le (c := c / 2) (half_pos hc)
  refine ⟨(M + 1) * Real.exp c * K₀, by positivity, fun t => ?_⟩
  have hcell_bd : ∀ j : ℕ, ∀ x ∈ Ico (j : ℝ) ((j : ℝ) + 1),
      Real.exp (-c * (t - x) ^ 2) ≤ Real.exp c * Real.exp (-(c / 2) * ((j : ℝ) - t) ^ 2) := by
    intro j x hx
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h2 : ((j : ℝ) - t) ^ 2 ≤ 2 * (t - x) ^ 2 + 2 * (x - (j : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((t - x) - (x - (j : ℝ)))]
    have h3 : (x - (j : ℝ)) ^ 2 ≤ 1 := by
      have hlo : 0 ≤ x - (j : ℝ) := by linarith [hx.1]
      have hhi : x - (j : ℝ) ≤ 1 := by linarith [hx.2]
      nlinarith
    nlinarith
  have hsum_b : Summable (fun j : ℕ => Real.exp c * Real.exp (-(c / 2) * ((j : ℝ) - t) ^ 2)) :=
    (hK0 t).1.mul_left _
  have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp (-c * (t - x) ^ 2)) ∂σ ≤
      ENNReal.ofReal (M * (Real.exp c * K₀)) := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (-c * (t - x) ^ 2)) ∂σ
        ≤ ENNReal.ofReal M * ∑' j : ℕ, ENNReal.ofReal (Real.exp c * Real.exp (-(c / 2) * ((j : ℝ) - t) ^ 2)) :=
          lintegral_le_tsum_cells hM hsupp hcell hcell_bd
      _ = ENNReal.ofReal M * ENNReal.ofReal (∑' j : ℕ, Real.exp c * Real.exp (-(c / 2) * ((j : ℝ) - t) ^ 2)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_b]
      _ = ENNReal.ofReal (M * ∑' j : ℕ, Real.exp c * Real.exp (-(c / 2) * ((j : ℝ) - t) ^ 2)) := by
          rw [ENNReal.ofReal_mul hM]
      _ ≤ ENNReal.ofReal (M * (Real.exp c * K₀)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK0 t).2 (Real.exp_pos _).le) hM
  have hint : Integrable (fun x : ℝ => Real.exp (-c * (t - x) ^ 2)) σ := by
    refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hle : ∫ x, Real.exp (-c * (t - x) ^ 2) ∂σ ≤ M * (Real.exp c * K₀) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hint.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hlint).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  nlinarith [mul_pos (Real.exp_pos c) hK0_pos]

/-! ## 2. Global Upper/Lower Bounds and Unit-Interval `L¹` Bound for `HalfLineKKTSol` -/

lemma halfline_q_upper_bound (μ : HalfLineKKTSol) :
    ∃ M_q : ℝ, 1 < M_q ∧ 0 < Real.log M_q + gaussEntropyH0 ∧ ∀ t : ℝ, μ.q t ≤ M_q := by
  obtain ⟨M, hM_pos, hcell⟩ := μ.cell_bound
  obtain ⟨K, hK_pos, hK⟩ := integral_exp_neg_sq_le_of_cell_bound hM_pos.le
    (show (0 : ℝ) < 1 / 2 by norm_num) μ.supp_nonneg hcell
  set M_q : ℝ := max (2 + K) (Real.exp (|gaussEntropyH0| + 1))
  have hMq1 : 1 < M_q := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlog : 0 < Real.log M_q + gaussEntropyH0 := by
    have h1 : |gaussEntropyH0| + 1 ≤ Real.log M_q := by
      rw [← Real.log_exp (|gaussEntropyH0| + 1)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    linarith [neg_abs_le gaussEntropyH0]
  refine ⟨M_q, hMq1, hlog, fun t => ?_⟩
  rw [μ.q_eq t]
  have hint_φ : Integrable (fun x : ℝ => gaussPdf (t - x)) μ.μ :=
    (hK t).1.mono' (continuous_gaussPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (gaussPdf_pos _).le]; exact gaussPdf_le_exp (t - x))
  have hle : ∫ x, gaussPdf (t - x) ∂μ.μ ≤ ∫ x, Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2) ∂μ.μ :=
    integral_mono hint_φ (hK t).1 fun x => gaussPdf_le_exp (t - x)
  exact hle.trans ((hK t).2.trans (by dsimp [M_q]; linarith [le_max_left (2 + K) (Real.exp (|gaussEntropyH0| + 1))]))

lemma halfline_q_lower_bound (μ : HalfLineKKTSol) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ t : ℝ, c * Real.exp (-C * (1 + t ^ 2)) ≤ μ.q t := by
  have hex : ∃ j₀ : ℕ, 0 < μ.μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1)) := by
    by_contra hall; push_neg at hall
    have hzero : μ.μ (Ici (0 : ℝ)) = 0 := by
      have hunion : Ici (0 : ℝ) = ⋃ j : ℕ, Ico (j : ℝ) ((j : ℝ) + 1) := by
        ext x; simp only [mem_Ici, mem_iUnion, mem_Ico]
        exact ⟨fun hx => ⟨Nat.floor x, Nat.floor_le hx, Nat.lt_floor_add_one x⟩,
          fun ⟨j, hj, _⟩ => (Nat.cast_nonneg j).trans hj⟩
      rw [hunion]; exact measure_iUnion_null fun j => le_antisymm (hall j) (bot_le)
    exact μ.nonzero (by rw [← Iio_union_Ici (a := (0 : ℝ))]; exact measure_union_null μ.supp_nonneg hzero)
  obtain ⟨j₀, hj₀_pos⟩ := hex
  obtain ⟨M, hM_pos, hcell⟩ := μ.cell_bound
  have hj₀_fin : μ.μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1)) ≠ ⊤ :=
    ((hcell j₀).trans_lt ENNReal.ofReal_lt_top).ne
  set m₀ : ℝ := (μ.μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1))).toReal
  have hm₀_pos : 0 < m₀ := ENNReal.toReal_pos hj₀_pos.ne' hj₀_fin
  set C : ℝ := ((j₀ : ℝ) + 1) ^ 2 + 1
  set c : ℝ := m₀ * (Real.sqrt (2 * Real.pi))⁻¹
  refine ⟨c, C, by positivity, by positivity, fun t => ?_⟩
  rw [μ.q_eq t]
  obtain ⟨_, _, hK⟩ := integral_exp_neg_sq_le_of_cell_bound hM_pos.le
    (show (0 : ℝ) < 1 / 2 by norm_num) μ.supp_nonneg hcell
  have hint_q : Integrable (fun x : ℝ => gaussPdf (t - x)) μ.μ :=
    (hK t).1.mono' (continuous_gaussPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (gaussPdf_pos _).le]; exact gaussPdf_le_exp (t - x))
  have hset : ∫ x in Ico (j₀ : ℝ) ((j₀ : ℝ) + 1), gaussPdf (t - x) ∂μ.μ ≤
      ∫ x, gaussPdf (t - x) ∂μ.μ :=
    setIntegral_le_integral hint_q (Eventually.of_forall fun x => (gaussPdf_pos _).le)
  have hlow : c * Real.exp (-C * (1 + t ^ 2)) ≤
      ∫ x in Ico (j₀ : ℝ) ((j₀ : ℝ) + 1), gaussPdf (t - x) ∂μ.μ := by
    have hconst : ∫ _x in Ico (j₀ : ℝ) ((j₀ : ℝ) + 1),
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-C * (1 + t ^ 2))) ∂μ.μ =
        c * Real.exp (-C * (1 + t ^ 2)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      dsimp [c, m₀]; ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := hj₀_fin)) hint_q.integrableOn
      measurableSet_Ico fun x hx => ?_
    unfold gaussPdf
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hx_le : x ^ 2 ≤ ((j₀ : ℝ) + 1) ^ 2 := by
      have hnn : 0 ≤ x := (Nat.cast_nonneg j₀).trans hx.1
      nlinarith [hx.2]
    have hsq : (t - x) ^ 2 ≤ 2 * t ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (t + x)]
    dsimp [C]; nlinarith
  exact hlow.trans hset

/-- Quadratic log envelope `|log (μ.q t)| ≤ C_log * (1 + t^2)` for every `μ : HalfLineKKTSol`. -/
lemma halfline_log_q_quad_bound (μ : HalfLineKKTSol) :
    ∃ C_log : ℝ, 0 < C_log ∧ ∀ t : ℝ, |Real.log (μ.q t)| ≤ C_log * (1 + t ^ 2) := by
  obtain ⟨M_q, hMq1, _, hMq⟩ := halfline_q_upper_bound μ
  obtain ⟨c, C, hc, hC, hlow⟩ := halfline_q_lower_bound μ
  set C_log : ℝ := Real.log M_q + |Real.log c| + C + 1
  refine ⟨C_log, by positivity [Real.log_pos hMq1], fun t => ?_⟩
  rw [abs_le]
  constructor
  · have h1 := Real.log_le_log (by positivity) (hlow t)
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    dsimp [C_log]
    have hlogM : 0 < Real.log M_q := Real.log_pos hMq1
    have h2 : 0 ≤ (Real.log M_q + |Real.log c| + 1) * t ^ 2 := by positivity
    nlinarith [neg_abs_le (Real.log c), sq_nonneg t]
  · have h1 := Real.log_le_log (μ.q_pos t) (hMq t)
    dsimp [C_log]
    nlinarith [abs_nonneg (Real.log c), Real.log_pos hMq1, sq_nonneg t]

/-- Uniform unit-interval `L¹` bound `sup_{j ≥ 0} ∫_j^{j+1} |log (μ.q t)| dt ≤ C_unit` (Appendix C). -/
lemma halfline_unit_cell_log_bound (μ : HalfLineKKTSol) :
    ∃ C_unit : ℝ, 0 < C_unit ∧ ∀ j : ℕ,
      ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), |Real.log (μ.q t)| ≤ C_unit := by
  obtain ⟨M_q, hMq1, hlog_pos, hMq⟩ := halfline_q_upper_bound μ
  obtain ⟨C_log, hClog_pos, hquad⟩ := halfline_log_q_quad_bound μ
  set C_unit : ℝ := Real.log M_q + (Real.log M_q + gaussEntropyH0) / gaussPdf (1 / 2) + 1
  have hφ_half : 0 < gaussPdf (1 / 2) := gaussPdf_pos _
  refine ⟨C_unit, by positivity [Real.log_pos hMq1], fun j => ?_⟩
  set x₀ : ℝ := (j : ℝ) + 1 / 2
  have hx0_nn : 0 ≤ x₀ := by dsimp [x₀]; positivity
  have hint_φ : Integrable (fun t : ℝ => gaussPdf (t - x₀)) volume := integrable_gaussPdf_shift x₀
  have hint_logq : Integrable (fun t : ℝ => gaussPdf (t - x₀) * Real.log (μ.q t)) volume :=
    integrable_gaussPdf_mul_quad x₀ C_log hClog_pos.le (μ.q_cont.measurable.log) hquad
  have hint_ratio : Integrable (fun t : ℝ => gaussPdf (t - x₀) * Real.log (M_q / μ.q t)) volume := by
    refine ((hint_φ.mul_const (Real.log M_q)).sub hint_logq).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply]; rw [Real.log_div (by linarith) (μ.q_pos t).ne']; ring
  have hkkt : ∫ t, gaussPdf (t - x₀) * Real.log (M_q / μ.q t) ≤ Real.log M_q + gaussEntropyH0 := by
    have h1 := μ.kkt_le x₀ hx0_nn
    have h2 : ∫ t, gaussPdf (t - x₀) * Real.log (M_q / μ.q t) =
        (∫ t, gaussPdf (t - x₀)) * Real.log M_q - ∫ t, gaussPdf (t - x₀) * Real.log (μ.q t) := by
      rw [← integral_mul_const, ← integral_sub (hint_φ.mul_const _) hint_logq]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [Pi.sub_apply]; rw [Real.log_div (by linarith) (μ.q_pos t).ne']; ring
    have hφ_int : ∫ t, gaussPdf (t - x₀) = 1 := by
      rw [integral_sub_right_eq_self]; exact integral_gaussPdf_eq_one
    rw [h2, hφ_int, one_mul]; linarith
  have hcont_r : Continuous (fun t : ℝ => Real.log (M_q / μ.q t)) :=
    (continuous_const.div μ.q_cont fun t => (μ.q_pos t).ne').log
      fun t => (div_pos (by linarith) (μ.q_pos t)).ne'
  have hcell_ratio : gaussPdf (1 / 2) * ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), Real.log (M_q / μ.q t) ≤
      Real.log M_q + gaussEntropyH0 := by
    have hle1 : ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), gaussPdf (1 / 2) * Real.log (M_q / μ.q t) ≤
        ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), gaussPdf (t - x₀) * Real.log (M_q / μ.q t) := by
      refine setIntegral_mono_on ((continuous_const.mul hcont_r).continuousOn.integrableOn_Icc)
        hint_ratio.integrableOn measurableSet_Icc fun t ht => ?_
      have hr_nn : 0 ≤ Real.log (M_q / μ.q t) :=
        Real.log_nonneg ((one_le_div (μ.q_pos t)).mpr (hMq t))
      refine mul_le_mul_of_nonneg_right ?_ hr_nn
      unfold gaussPdf
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have habs : |t - x₀| ≤ 1 / 2 := by
        rw [abs_le]; dsimp [x₀]; constructor <;> linarith [ht.1, ht.2]
      have hsq : (t - x₀) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs (t - x₀)]; nlinarith [abs_nonneg (t - x₀)]
      linarith
    have hle2 : ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), gaussPdf (t - x₀) * Real.log (M_q / μ.q t) ≤
        ∫ t, gaussPdf (t - x₀) * Real.log (M_q / μ.q t) :=
      setIntegral_le_integral hint_ratio (Eventually.of_forall fun t =>
        mul_nonneg (gaussPdf_pos _).le (Real.log_nonneg ((one_le_div (μ.q_pos t)).mpr (hMq t))))
    rw [integral_const_mul] at hle1
    exact hle1.trans (hle2.trans hkkt)
  have hcell_div : ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), Real.log (M_q / μ.q t) ≤
      (Real.log M_q + gaussEntropyH0) / gaussPdf (1 / 2) := by
    rw [le_div_iff₀ hφ_half]; linarith
  have habs_le : ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), |Real.log (μ.q t)| ≤
      ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), (Real.log M_q + Real.log (M_q / μ.q t)) := by
    have hcont_abs : Continuous (fun t : ℝ => |Real.log (μ.q t)|) :=
      (μ.q_cont.log fun t => (μ.q_pos t).ne').abs
    refine setIntegral_mono_on hcont_abs.continuousOn.integrableOn_Icc
      (continuous_const.add hcont_r).continuousOn.integrableOn_Icc measurableSet_Icc fun t _ => ?_
    rw [Real.log_div (by linarith) (μ.q_pos t).ne', abs_le]
    have h1 := Real.log_le_log (μ.q_pos t) (hMq t)
    have h2 : 0 ≤ Real.log M_q := (Real.log_pos hMq1).le
    constructor <;> linarith
  rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hcont_r.continuousOn.integrableOn_Icc,
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at habs_le
  have hlen : ((j : ℝ) + 1) - (j : ℝ) = 1 := by ring
  rw [hlen, one_mul] at habs_le
  dsimp [C_unit]; linarith

/-! ## 3. Cutoff-Commutator Bound & Fubini Identity (Appendix C, eq. (38)) -/

/-- Distance from `t` to `[R, 2R]`. -/
noncomputable def distToCutoffZone (R t : ℝ) : ℝ :=
  if t < R then R - t else if 2 * R < t then t - 2 * R else 0

lemma distToCutoffZone_nonneg (R t : ℝ) : 0 ≤ distToCutoffZone R t := by
  unfold distToCutoffZone; split_ifs <;> linarith

lemma halflineCutoff_lipschitz {R : ℝ} (hR : 0 < R) (x t : ℝ) :
    |halflineCutoff R x - halflineCutoff R t| ≤ |x - t| / R := by
  have haux : ∀ a : ℝ, |a| ≤ |x - t| / R ↔ -|x - t| ≤ a * R ∧ a * R ≤ |x - t| := by
    intro a
    rw [abs_le, neg_le, le_div_iff₀ hR, le_div_iff₀ hR]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [haux]
  unfold halflineCutoff
  split_ifs with h1 h2 h3 h4 h5 h6
  · constructor <;> linarith [abs_nonneg (x - t)]
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ hR.ne']
    constructor <;> nlinarith [le_abs_self (x - t), neg_le_abs (x - t)]
  · rw [sub_zero, one_mul]
    constructor <;> nlinarith [le_abs_self (x - t), neg_le_abs (x - t)]
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ hR.ne']
    constructor <;> nlinarith [le_abs_self (x - t), neg_le_abs (x - t)]
  · rw [sub_mul, div_mul_cancel₀ _ hR.ne', div_mul_cancel₀ _ hR.ne']
    constructor <;> nlinarith [le_abs_self (x - t), neg_le_abs (x - t)]
  · rw [sub_zero, div_mul_cancel₀ _ hR.ne']
    constructor <;> nlinarith [le_abs_self (x - t), neg_le_abs (x - t)]
  · rw [zero_sub, neg_mul, one_mul]
    constructor <;> nlinarith [le_abs_self (x - t), neg_le_abs (x - t)]
  · rw [zero_sub, neg_mul, div_mul_cancel₀ _ hR.ne']
    constructor <;> nlinarith [le_abs_self (x - t), neg_le_abs (x - t)]
  · constructor <;> linarith [abs_nonneg (x - t)]

/-- Commutator kernel `E_{σ, R}(t) = ∫ (χ_R(x) - χ_R(t)) φ(t - x) dσ(x)` (Appendix C, eq. (38)). -/
noncomputable def halflineCommutator (σ : Measure ℝ) (R t : ℝ) : ℝ :=
  ∫ x, (halflineCutoff R x - halflineCutoff R t) * gaussPdf (t - x) ∂σ

/-- Pointwise bound `|E_{σ, R}(t)| ≤ (C_σ / R) * exp(-dist(t, [R, 2R])^2 / 4)` for any cell-bounded `σ`. -/
lemma halflineCommutator_abs_le {σ : Measure ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsupp : σ (Iio 0) = 0)
    (hcell : ∀ j : ℕ, σ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M) :
    ∃ C_σ : ℝ, 0 < C_σ ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ t : ℝ,
      |halflineCommutator σ R t| ≤
        (C_σ / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4) := by
  obtain ⟨K, hK_pos, hK⟩ := integral_exp_neg_sq_le_of_cell_bound hM
    (show (0 : ℝ) < 1 / 8 by norm_num) hsupp hcell
  refine ⟨8 * K, by positivity, fun {R} hR t => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hpt : ∀ x : ℝ, |(halflineCutoff R x - halflineCutoff R t) * gaussPdf (t - x)| ≤
      (8 / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4) * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) := by
    intro x
    by_cases hzero : halflineCutoff R x - halflineCutoff R t = 0
    · rw [hzero, zero_mul, abs_zero]; positivity
    · have hdist_le : distToCutoffZone R t ≤ |x - t| := by
        unfold distToCutoffZone
        split_ifs with h1 h2
        · have hx_gt : R < x := by
            by_contra hle; push_neg at hle
            exact hzero (by rw [halflineCutoff_eq_one_of_le hle, halflineCutoff_eq_one_of_le h1.le, sub_self])
          rw [abs_of_pos (by linarith)]; linarith
        · have hx_lt : x < 2 * R := by
            by_contra hge; push_neg at hge
            have h1' : halflineCutoff R x = 0 := by
              unfold halflineCutoff
              split_ifs with ha hb
              · linarith
              · have hx_eq : x = 2 * R := le_antisymm hb hge
                rw [hx_eq]; ring
              · rfl
            have h2' : halflineCutoff R t = 0 := by
              unfold halflineCutoff; rw [if_neg (by linarith), if_neg (by linarith)]
            exact hzero (by rw [h1', h2', sub_self])
          rw [abs_of_neg (by linarith)]; linarith
        · exact abs_nonneg _
      rw [abs_mul, abs_of_pos (gaussPdf_pos (t - x))]
      have hlip := halflineCutoff_lipschitz hR_pos x t
      have hxe : |x - t| * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) ≤ 8 := by
        have h1 : |x - t| / 4 ≤ Real.exp (|x - t| / 4) := by linarith [Real.add_one_le_exp (|x - t| / 4)]
        have h2 : |x - t| / 4 - (1 / 8 : ℝ) * (t - x) ^ 2 ≤ 1 / 8 := by
          have : (t - x) ^ 2 = |x - t| ^ 2 := by rw [← sq_abs, abs_sub_comm]
          rw [this]; nlinarith [sq_nonneg (|x - t| - 1)]
        have h3 : (|x - t| / 4) * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) ≤ Real.exp (1 / 8) := by
          calc (|x - t| / 4) * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2)
              ≤ Real.exp (|x - t| / 4) * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = Real.exp (|x - t| / 4 - (1 / 8 : ℝ) * (t - x) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (1 / 8) := Real.exp_le_exp.mpr h2
        have h4 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
          have h6 := Real.add_one_le_exp (-(1 / 8 : ℝ))
          rw [Real.exp_neg] at h6
          have h7 : (7 / 8 : ℝ) ≤ (Real.exp (1 / 8))⁻¹ := by linarith
          have h8 : Real.exp (1 / 8) ≤ (7 / 8 : ℝ)⁻¹ := (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h7
          linarith
        linarith
      have hsq_dist : (distToCutoffZone R t) ^ 2 ≤ (t - x) ^ 2 := by
        have h1 : (distToCutoffZone R t) ^ 2 ≤ |x - t| ^ 2 :=
          pow_le_pow_left₀ (distToCutoffZone_nonneg R t) hdist_le 2
        rwa [sq_abs, show (x - t) ^ 2 = (t - x) ^ 2 by ring] at h1
      have hsplit : gaussPdf (t - x) ≤ Real.exp (-(distToCutoffZone R t) ^ 2 / 4) *
          Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) := by
        refine (gaussPdf_le_exp (t - x)).trans ?_
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc |halflineCutoff R x - halflineCutoff R t| * gaussPdf (t - x)
          ≤ (|x - t| / R) * (Real.exp (-(distToCutoffZone R t) ^ 2 / 4) *
              Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2)) :=
            mul_le_mul hlip hsplit (gaussPdf_pos _).le (div_nonneg (abs_nonneg _) hR_pos.le)
        _ = (|x - t| * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2)) / R *
              Real.exp (-(distToCutoffZone R t) ^ 2 / 4) * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) := by ring
        _ ≤ (8 / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4) * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) := by
            have hdiv : |x - t| * Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) / R ≤ 8 / R :=
              div_le_div_of_nonneg_right hxe hR_pos.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) (Real.exp_pos _).le
  have h1 : |halflineCommutator σ R t| ≤ ∫ x, |(halflineCutoff R x - halflineCutoff R t) * gaussPdf (t - x)| ∂σ :=
    abs_integral_le_integral_abs
  have hdom_int : Integrable (fun x : ℝ => (8 / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4) *
      Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2)) σ := (hK t).1.const_mul _
  have hmeas_c : Measurable (halflineCutoff R) := by
    unfold halflineCutoff
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)
  have hint_abs : Integrable (fun x : ℝ => |(halflineCutoff R x - halflineCutoff R t) * gaussPdf (t - x)|) σ := by
    refine hdom_int.mono' (continuous_abs.measurable.comp ((hmeas_c.sub measurable_const).mul
      (continuous_gaussPdf.measurable.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt x
  calc |halflineCommutator σ R t|
      ≤ ∫ x, |(halflineCutoff R x - halflineCutoff R t) * gaussPdf (t - x)| ∂σ := h1
    _ ≤ ∫ x, (8 / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4) *
          Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) ∂σ := integral_mono hint_abs hdom_int hpt
    _ = (8 / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4) *
          ∫ x, Real.exp (-(1 / 8 : ℝ) * (t - x) ^ 2) ∂σ := integral_const_mul _ _
    _ ≤ (8 / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4) * K :=
        mul_le_mul_of_nonneg_left (hK t).2 (by positivity)
    _ = (8 * K / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4) := by ring

/-- Cutoff-commutator Fubini identity (Appendix C, eq. (38)) for a single cell-bounded measure `σ`
    and any measurable `f` with quadratic growth `|f t| ≤ C_f * (1 + t^2)`. -/
lemma halfline_cutoff_commutator_single {σ : Measure ℝ} {M C_f R : ℝ}
    (hM : 0 ≤ M) (hCf : 0 ≤ C_f) (hR : 1 ≤ R)
    (hsupp : σ (Iio 0) = 0)
    (hcell : ∀ j : ℕ, σ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bd : ∀ t : ℝ, |f t| ≤ C_f * (1 + t ^ 2)) :
    Integrable (fun t : ℝ => halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂σ) * f t) volume ∧
    Integrable (fun t : ℝ => halflineCommutator σ R t * f t) volume ∧
    ∫ x, halflineCutoff R x * (∫ t, gaussPdf (t - x) * f t) ∂σ =
      (∫ t, halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂σ) * f t) +
      (∫ t, halflineCommutator σ R t * f t) := by
  have hR_pos : 0 < R := by linarith
  have hmeas_c : Measurable (halflineCutoff R) := by
    unfold halflineCutoff
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)
  haveI : SigmaFinite σ := sigmaFinite_of_cell_bound hsupp hcell
  have hσ_2R_fin : σ (Icc (0 : ℝ) (2 * R)) < ⊤ := by
    have hsub : Icc (0 : ℝ) (2 * R) ⊆ ⋃ j ∈ Finset.range (Nat.ceil (2 * R) + 1), Ico (j : ℝ) ((j : ℝ) + 1) := by
      intro x hx
      simp only [mem_iUnion, Finset.mem_range]
      refine ⟨Nat.floor x, ?_, Nat.floor_le hx.1, Nat.lt_floor_add_one x⟩
      have h1 : Nat.floor x ≤ Nat.ceil (2 * R) := Nat.floor_le_of_le (hx.2.trans (Nat.le_ceil _))
      omega
    calc σ (Icc (0 : ℝ) (2 * R))
        ≤ σ (⋃ j ∈ Finset.range (Nat.ceil (2 * R) + 1), Ico (j : ℝ) ((j : ℝ) + 1)) := measure_mono hsub
      _ ≤ ∑ j ∈ Finset.range (Nat.ceil (2 * R) + 1), σ (Ico (j : ℝ) ((j : ℝ) + 1)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range (Nat.ceil (2 * R) + 1), ENNReal.ofReal M := Finset.sum_le_sum fun j _ => hcell j
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  have hG1_meas : Measurable (fun p : ℝ × ℝ => halflineCutoff R p.1 * gaussPdf (p.2 - p.1) * f p.2) :=
    ((hmeas_c.comp measurable_fst).mul
      (continuous_gaussPdf.measurable.comp (measurable_snd.sub measurable_fst))).mul
      (hf_meas.comp measurable_snd)
  have hG1_int : Integrable (fun p : ℝ × ℝ => halflineCutoff R p.1 * gaussPdf (p.2 - p.1) * f p.2)
      (σ.prod volume) := by
    rw [integrable_prod_iff hG1_meas.aestronglyMeasurable]
    have hint_t : ∀ x : ℝ, Integrable (fun t : ℝ => halflineCutoff R x * gaussPdf (t - x) * f t) volume := by
      intro x
      refine ((integrable_gaussPdf_mul_quad x C_f hCf hf_meas hf_bd).const_mul (halflineCutoff R x)).congr
        (Eventually.of_forall fun t => ?_)
      dsimp only; ring
    refine ⟨Eventually.of_forall hint_t, ?_⟩
    set B_x : ℝ := C_f * (1 + 8 * R ^ 2 + 2) * (∫ u, (1 + u ^ 2) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) + 1
    have hdom_x : Integrable (Set.indicator (Icc (0 : ℝ) (2 * R)) (fun _ => B_x)) σ :=
      (integrableOn_const (hs := hσ_2R_fin.ne)).integrable_indicator measurableSet_Icc
    have hsm_int : StronglyMeasurable (fun x : ℝ => ∫ t, ‖halflineCutoff R x * gaussPdf (t - x) * f t‖) :=
      hG1_meas.norm.stronglyMeasurable.integral_prod_right'
    refine hdom_x.mono' hsm_int.aestronglyMeasurable ?_
    have hae_nn : ∀ᵐ x ∂σ, 0 ≤ x := by
      rw [ae_iff]; convert hsupp using 2; ext x; simp
    filter_upwards [hae_nn] with x hx_nn
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    by_cases hx_le : x ≤ 2 * R
    · rw [Set.indicator_of_mem (show x ∈ Icc (0 : ℝ) (2 * R) from ⟨hx_nn, hx_le⟩)]
      have hint_u : Integrable (fun u : ℝ => (1 + u ^ 2) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
        have h0 := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
        have h2 := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
          (show (-1 : ℝ) < 2 by norm_num)
        refine (h0.add h2).congr (Eventually.of_forall fun u => ?_)
        simp only [Pi.add_apply, Real.rpow_two]; ring
      have h1 : ∫ t, ‖halflineCutoff R x * gaussPdf (t - x) * f t‖ ≤
          ∫ t, C_f * (1 + 8 * R ^ 2 + 2) * ((1 + (t - x) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2)) := by
        refine integral_mono (hint_t x).norm ((hint_u.comp_sub_right x).const_mul _) fun t => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (halflineCutoff_nonneg hR_pos x),
          abs_of_pos (gaussPdf_pos (t - x))]
        have hc1 : halflineCutoff R x ≤ 1 := halflineCutoff_le_one hR_pos x
        have hx2 : x ^ 2 ≤ 4 * R ^ 2 := by nlinarith
        have ht2 : t ^ 2 ≤ 2 * x ^ 2 + 2 * (t - x) ^ 2 := by nlinarith [sq_nonneg (t - 2 * x)]
        have h3 : halflineCutoff R x * gaussPdf (t - x) ≤ Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2) := by
          have := gaussPdf_le_exp (t - x)
          nlinarith [halflineCutoff_nonneg hR_pos x, gaussPdf_pos (t - x)]
        have h5 : 1 + t ^ 2 ≤ (1 + 8 * R ^ 2 + 2) * (1 + (t - x) ^ 2) := by
          nlinarith [sq_nonneg (t - x), sq_nonneg R]
        have h6 : halflineCutoff R x * gaussPdf (t - x) * |f t| ≤
            Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2) * (C_f * (1 + t ^ 2)) :=
          mul_le_mul h3 (hf_bd t) (abs_nonneg _) (Real.exp_pos _).le
        calc halflineCutoff R x * gaussPdf (t - x) * |f t|
            ≤ (C_f * (1 + t ^ 2)) * Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2) := by linarith
          _ ≤ (C_f * ((1 + 8 * R ^ 2 + 2) * (1 + (t - x) ^ 2))) * Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hCf) (Real.exp_pos _).le
          _ = C_f * (1 + 8 * R ^ 2 + 2) * ((1 + (t - x) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2)) := by ring
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun u : ℝ => (1 + u ^ 2) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) x] at h1
      exact h1.trans (by dsimp [B_x]; linarith)
    · push_neg at hx_le
      rw [Set.indicator_of_notMem (fun h => by linarith [h.2])]
      have h0 : halflineCutoff R x = 0 := by
        unfold halflineCutoff; rw [if_neg (by linarith), if_neg (by linarith)]
      simp [h0]
  obtain ⟨C_σ, hCσ_pos, hcomm_bd⟩ := halflineCommutator_abs_le hM hsupp hcell
  have hint_comm : Integrable (fun t : ℝ => halflineCommutator σ R t * f t) volume := by
    have hm_dist : Measurable (distToCutoffZone R) := by
      unfold distToCutoffZone
      exact Measurable.ite measurableSet_Iio (by fun_prop)
        (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)
    have hdom_meas : Measurable (fun t : ℝ => (C_σ / R) * C_f * (1 + t ^ 2) *
        Real.exp (-(distToCutoffZone R t) ^ 2 / 4)) :=
      (measurable_const.mul (measurable_const.add (measurable_id.pow_const 2))).mul
        ((hm_dist.pow_const 2).neg.div_const 4).exp
    have hdom : Integrable (fun t : ℝ => (C_σ / R) * C_f * (1 + t ^ 2) *
        Real.exp (-(distToCutoffZone R t) ^ 2 / 4)) volume := by
      have h1 : IntegrableOn (fun t : ℝ => (C_σ / R) * C_f * (1 + t ^ 2) *
          Real.exp (-(distToCutoffZone R t) ^ 2 / 4)) (Iio R) volume := by
        have hdom1 : Integrable (fun t : ℝ => (C_σ / R) * C_f * (1 + 2 * R ^ 2 + 2 * (R - t) ^ 2) *
            Real.exp (-(1 / 4 : ℝ) * (t - R) ^ 2)) volume := by
          have ha := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)).comp_sub_right R
          have hb := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
            (show (-1 : ℝ) < 2 by norm_num)).comp_sub_right R
          refine ((ha.const_mul ((C_σ / R) * C_f * (1 + 2 * R ^ 2))).add
            (hb.const_mul (2 * (C_σ / R) * C_f))).congr (Eventually.of_forall fun t => ?_)
          simp only [Pi.add_apply, Real.rpow_two]; ring
        refine hdom1.integrableOn.mono' hdom_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
        rw [Real.norm_of_nonneg (by positivity)]
        unfold distToCutoffZone; rw [if_pos (mem_Iio.mp ht)]
        rw [show -((R - t) ^ 2) / 4 = -(1 / 4 : ℝ) * (t - R) ^ 2 by ring]
        have ht2 : t ^ 2 ≤ 2 * R ^ 2 + 2 * (R - t) ^ 2 := by nlinarith [sq_nonneg (2 * R - t)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (Real.exp_pos _).le
      have h2 : IntegrableOn (fun t : ℝ => (C_σ / R) * C_f * (1 + t ^ 2) *
          Real.exp (-(distToCutoffZone R t) ^ 2 / 4)) (Icc R (2 * R)) volume := by
        have hcont : ContinuousOn (fun t : ℝ => (C_σ / R) * C_f * (1 + t ^ 2) * (1 : ℝ)) (Icc R (2 * R)) :=
          by fun_prop
        refine hcont.integrableOn_Icc.congr_fun (fun t ht => ?_) measurableSet_Icc
        dsimp only; unfold distToCutoffZone
        rw [if_neg (not_lt.mpr ht.1), if_neg (not_lt.mpr ht.2)]; simp
      have h3 : IntegrableOn (fun t : ℝ => (C_σ / R) * C_f * (1 + t ^ 2) *
          Real.exp (-(distToCutoffZone R t) ^ 2 / 4)) (Ioi (2 * R)) volume := by
        have hdom3 : Integrable (fun t : ℝ => (C_σ / R) * C_f * (1 + 8 * R ^ 2 + 2 * (t - 2 * R) ^ 2) *
            Real.exp (-(1 / 4 : ℝ) * (t - 2 * R) ^ 2)) volume := by
          have ha := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)).comp_sub_right (2 * R)
          have hb := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
            (show (-1 : ℝ) < 2 by norm_num)).comp_sub_right (2 * R)
          refine ((ha.const_mul ((C_σ / R) * C_f * (1 + 8 * R ^ 2))).add
            (hb.const_mul (2 * (C_σ / R) * C_f))).congr (Eventually.of_forall fun t => ?_)
          simp only [Pi.add_apply, Real.rpow_two]; ring
        refine hdom3.integrableOn.mono' hdom_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (by positivity)]
        unfold distToCutoffZone; rw [if_neg (by linarith [mem_Ioi.mp ht]), if_pos (mem_Ioi.mp ht)]
        rw [show -((t - 2 * R) ^ 2) / 4 = -(1 / 4 : ℝ) * (t - 2 * R) ^ 2 by ring]
        have ht2 : t ^ 2 ≤ 8 * R ^ 2 + 2 * (t - 2 * R) ^ 2 := by nlinarith [sq_nonneg (4 * R - t)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (Real.exp_pos _).le
      have hunion : (univ : Set ℝ) = Iio R ∪ (Icc R (2 * R) ∪ Ioi (2 * R)) := by
        ext t; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
        rcases lt_or_ge t R with hlt | hge
        · exact Or.inl hlt
        · rcases le_or_gt t (2 * R) with hle | hgt
          · exact Or.inr (Or.inl ⟨hge, hle⟩)
          · exact Or.inr (Or.inr hgt)
      rw [← integrableOn_univ, hunion]
      exact h1.union (h2.union h3)
    have hsm_comm : StronglyMeasurable (halflineCommutator σ R) := by
      unfold halflineCommutator
      exact ((((hmeas_c.comp measurable_fst).sub (hmeas_c.comp measurable_snd)).mul
        (continuous_gaussPdf.measurable.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable).integral_prod_left'
    refine hdom.mono' (hsm_comm.measurable.mul hf_meas).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h3 : |halflineCommutator σ R t| * |f t| ≤
        ((C_σ / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4)) * (C_f * (1 + t ^ 2)) :=
      mul_le_mul (hcomm_bd hR t) (hf_bd t) (abs_nonneg _) (by positivity)
    linarith
  have hfub := integral_integral_swap (f := fun x t => halflineCutoff R x * gaussPdf (t - x) * f t) hG1_int
  have hint_swap : Integrable (fun t : ℝ => ∫ x, halflineCutoff R x * gaussPdf (t - x) * f t ∂σ) volume :=
    hG1_int.integral_prod_right
  have hpt_id : ∀ t : ℝ, (∫ x, halflineCutoff R x * gaussPdf (t - x) * f t ∂σ) =
      halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂σ) * f t + halflineCommutator σ R t * f t := by
    intro t
    obtain ⟨_, _, hK⟩ := integral_exp_neg_sq_le_of_cell_bound hM (show (0 : ℝ) < 1 / 2 by norm_num) hsupp hcell
    have hint_φ : Integrable (fun x : ℝ => gaussPdf (t - x)) σ :=
      (hK t).1.mono' (continuous_gaussPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (gaussPdf_pos _).le]; exact gaussPdf_le_exp (t - x))
    have hint_χφ : Integrable (fun x : ℝ => halflineCutoff R x * gaussPdf (t - x)) σ := by
      refine hint_φ.mono' (hmeas_c.mul (continuous_gaussPdf.measurable.comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halflineCutoff_nonneg hR_pos x),
        abs_of_pos (gaussPdf_pos (t - x))]
      nlinarith [halflineCutoff_le_one hR_pos x, gaussPdf_pos (t - x)]
    have hsub : halflineCommutator σ R t =
        (∫ x, halflineCutoff R x * gaussPdf (t - x) ∂σ) -
        halflineCutoff R t * ∫ x, gaussPdf (t - x) ∂σ := by
      unfold halflineCommutator
      rw [← integral_const_mul, ← integral_sub hint_χφ (hint_φ.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
    rw [integral_mul_const, hsub]; ring
  have hint_main : Integrable (fun t : ℝ => halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂σ) * f t) volume := by
    refine (hint_swap.sub hint_comm).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply]; rw [hpt_id t]; ring
  refine ⟨hint_main, hint_comm, ?_⟩
  have hlhs : ∫ x, halflineCutoff R x * (∫ t, gaussPdf (t - x) * f t) ∂σ =
      ∫ x, ∫ t, halflineCutoff R x * gaussPdf (t - x) * f t ∂volume ∂σ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_); ring
  rw [hlhs, hfub, ← integral_add hint_main hint_comm]
  exact integral_congr_ae (Eventually.of_forall hpt_id)

/-! ## 4. Comparison Against `ρ_G = e^{-h_0} 1_{[0, ∞)} dt` and `O(1 + √R)` Log-Ratio Bound -/

/-- Standard Gaussian CDF `Φ(t) = ∫_{x ≥ 0} φ(t - x) dx`. -/
noncomputable def stdGaussCdf (t : ℝ) : ℝ := ∫ x in Ici (0 : ℝ), gaussPdf (t - x)

lemma measurable_stdGaussCdf : Measurable stdGaussCdf := by
  unfold stdGaussCdf
  exact ((continuous_gaussPdf.measurable.comp
    (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ici (0 : ℝ)))).measurable

lemma stdGaussCdf_pos (t : ℝ) : 0 < stdGaussCdf t := by
  unfold stdGaussCdf
  have hint : Integrable (fun x : ℝ => gaussPdf (t - x)) volume := integrable_gaussPdf_sub_left t
  have hlow : ∫ x in Icc (0 : ℝ) 1, gaussPdf (t - x) ≤ ∫ x in Ici (0 : ℝ), gaussPdf (t - x) :=
    setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun _ => (gaussPdf_pos _).le)
      (Eventually.of_forall fun _ hx => hx.1)
  have hmin : 0 < ∫ x in Icc (0 : ℝ) 1, gaussPdf (t - x) := by
    set m : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 + 1))
    have hm_pos : 0 < m := by positivity
    have h1 : ∫ _x in Icc (0 : ℝ) 1, m ≤ ∫ x in Icc (0 : ℝ) 1, gaussPdf (t - x) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint.integrableOn
        measurableSet_Icc fun x hx => ?_
      unfold gaussPdf
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hsq : (t - x) ^ 2 ≤ 2 * t ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (t + x)]
      linarith
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)] at h1
    linarith
  linarith

lemma stdGaussCdf_le_one (t : ℝ) : stdGaussCdf t ≤ 1 := by
  unfold stdGaussCdf
  have hint : Integrable (fun x : ℝ => gaussPdf (t - x)) volume := integrable_gaussPdf_sub_left t
  have h1 : ∫ x in Ici (0 : ℝ), gaussPdf (t - x) ≤ ∫ x, gaussPdf (t - x) :=
    setIntegral_le_integral hint (Eventually.of_forall fun _ => (gaussPdf_pos _).le)
  have h2 : ∫ x, gaussPdf (t - x) = 1 := by
    have h3 : (fun x : ℝ => gaussPdf (t - x)) = fun x => gaussPdf (x - t) := by
      ext x; unfold gaussPdf; congr 2; ring
    rw [h3, integral_sub_right_eq_self]
    exact integral_gaussPdf_eq_one
  linarith

lemma stdGaussCdf_ge_half_of_nonneg {t : ℝ} (ht : 0 ≤ t) : (1 / 2 : ℝ) ≤ stdGaussCdf t := by
  unfold stdGaussCdf
  have hint : Integrable (fun x : ℝ => gaussPdf (t - x)) volume := integrable_gaussPdf_sub_left t
  have h1 : ∫ x in Ici t, gaussPdf (t - x) ≤ ∫ x in Ici (0 : ℝ), gaussPdf (t - x) :=
    setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun _ => (gaussPdf_pos _).le)
      (Eventually.of_forall fun _ hx => ht.trans hx)
  have hhalf : ∫ x in Ici t, gaussPdf (t - x) = 1 / 2 := by
    have hshift : ∫ x in Ici t, gaussPdf (t - x) = ∫ u in Ici (0 : ℝ), gaussPdf u := by
      have hsub_eq : ∫ x in Ici t, gaussPdf (t - x) = ∫ x in Ici t, gaussPdf (x - t) :=
        setIntegral_congr_fun measurableSet_Ici fun x _ => by unfold gaussPdf; congr 2; ring
      rw [hsub_eq, ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
      rw [← integral_sub_right_eq_self (fun u => (Ici (0 : ℝ)).indicator gaussPdf u) t]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : t ≤ x
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x - t ∈ Ici (0 : ℝ) by exact sub_nonneg.mpr hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x - t ∉ Ici (0 : ℝ) by simp [sub_nonneg]; exact lt_of_not_ge hx)]
    rw [hshift]
    have hsym : ∫ u in Iic (0 : ℝ), gaussPdf u = ∫ u in Ici (0 : ℝ), gaussPdf u := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← integral_neg_eq_self (fun u => (Ici (0 : ℝ)).indicator gaussPdf u)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      by_cases hu : u ≤ 0
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show -u ∈ Ici (0 : ℝ) by simp [hu])]
        unfold gaussPdf; congr 2; ring
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show -u ∉ Ici (0 : ℝ) by simp; exact lt_of_not_ge hu)]
    have hint0 : Integrable gaussPdf volume := by
      simpa using integrable_gaussPdf_shift 0
    have hsum : (∫ u in Iic (0 : ℝ), gaussPdf u) + (∫ u in Ici (0 : ℝ), gaussPdf u) = 1 := by
      have hioi : ∫ u in Ioi (0 : ℝ), gaussPdf u = ∫ u in Ici (0 : ℝ), gaussPdf u :=
        setIntegral_congr_set Ioi_ae_eq_Ici
      rw [← hioi, ← setIntegral_union (disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1 h2) measurableSet_Ioi
        hint0.integrableOn hint0.integrableOn, Iic_union_Ioi, setIntegral_univ]
      exact integral_gaussPdf_eq_one
    linarith
  linarith

lemma stdGaussCdf_tail_bound {t : ℝ} (ht : 0 ≤ t) :
    1 - stdGaussCdf t ≤ Real.exp (-(t ^ 2) / 2) := by
  have hint : Integrable (fun x : ℝ => gaussPdf (t - x)) volume := integrable_gaussPdf_sub_left t
  have h1 : 1 - stdGaussCdf t = ∫ x in Iio (0 : ℝ), gaussPdf (t - x) := by
    unfold stdGaussCdf
    have htot : (∫ x in Iio (0 : ℝ), gaussPdf (t - x)) + (∫ x in Ici (0 : ℝ), gaussPdf (t - x)) = 1 := by
      rw [← setIntegral_union (disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2 h1) measurableSet_Ici
        hint.integrableOn hint.integrableOn, Iio_union_Ici, setIntegral_univ]
      have h3 : (fun x : ℝ => gaussPdf (t - x)) = fun x => gaussPdf (x - t) := by
        ext x; unfold gaussPdf; congr 2; ring
      rw [h3, integral_sub_right_eq_self]
      exact integral_gaussPdf_eq_one
    linarith
  rw [h1]
  have hint0 : Integrable gaussPdf volume := by simpa using integrable_gaussPdf_shift 0
  have hle : ∫ x in Iio (0 : ℝ), gaussPdf (t - x) ≤
      ∫ x in Iio (0 : ℝ), Real.exp (-(t ^ 2) / 2) * gaussPdf x := by
    refine setIntegral_mono_on hint.integrableOn (hint0.const_mul _).integrableOn
      measurableSet_Iio fun x hx => ?_
    unfold gaussPdf
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have htx : 0 ≤ -2 * t * x := by nlinarith [mem_Iio.mp hx]
    linarith [show (t - x) ^ 2 = t ^ 2 - 2 * t * x + x ^ 2 by ring]
  rw [integral_const_mul] at hle
  have hhalf : ∫ x in Iio (0 : ℝ), gaussPdf x ≤ 1 :=
    (setIntegral_le_integral hint0 (Eventually.of_forall fun _ => (gaussPdf_pos _).le)).trans_eq
      integral_gaussPdf_eq_one
  nlinarith [Real.exp_pos (-(t ^ 2) / 2)]

lemma neg_log_stdGaussCdf_bounds :
    ∃ C_Φ : ℝ, 0 < C_Φ ∧
      (∀ t : ℝ, 0 ≤ -Real.log (stdGaussCdf t)) ∧
      (∀ t : ℝ, -Real.log (stdGaussCdf t) ≤ C_Φ * (1 + t ^ 2)) ∧
      (∀ t : ℝ, 0 ≤ t → -Real.log (stdGaussCdf t) ≤ C_Φ * Real.exp (-(t ^ 2) / 2)) := by
  refine ⟨4, by norm_num, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · exact neg_nonneg.mpr (Real.log_nonpos (stdGaussCdf_pos t).le (stdGaussCdf_le_one t))
  · have hlow : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 + 1)) ≤ stdGaussCdf t := by
      unfold stdGaussCdf
      have hint : Integrable (fun x : ℝ => gaussPdf (t - x)) volume := integrable_gaussPdf_sub_left t
      have h1 : ∫ _x in Icc (0 : ℝ) 1, ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 + 1))) ≤
          ∫ x in Icc (0 : ℝ) 1, gaussPdf (t - x) := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint.integrableOn
          measurableSet_Icc fun x hx => ?_
        unfold gaussPdf
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        nlinarith [sq_nonneg (t + x)]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)] at h1
      have h2 : ∫ x in Icc (0 : ℝ) 1, gaussPdf (t - x) ≤ ∫ x in Ici (0 : ℝ), gaussPdf (t - x) :=
        setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun _ => (gaussPdf_pos _).le)
          (Eventually.of_forall fun _ hx => hx.1)
      linarith
    have hlog := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog
    have hlogpi : Real.log (Real.sqrt (2 * Real.pi)) ≤ 2 := by
      have h1 : Real.sqrt (2 * Real.pi) ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
      have h2 : Real.log (Real.sqrt (2 * Real.pi)) ≤ Real.log 3 := Real.log_le_log (by positivity) h1
      have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
      linarith
    nlinarith [sq_nonneg t]
  · set u : ℝ := 1 - stdGaussCdf t
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith [stdGaussCdf_le_one t]
    have hu_half : u ≤ 1 / 2 := by dsimp [u]; linarith [stdGaussCdf_ge_half_of_nonneg ht]
    have hlog_u : -Real.log (1 - u) ≤ 2 * u := by
      rw [← Real.log_inv]
      have h3 : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
      have h4 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [show (1 : ℝ) - u ≠ 0 by linarith]; ring
      have h5 : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hu_eq : 1 - u = stdGaussCdf t := by dsimp [u]; ring
    rw [hu_eq] at hlog_u
    have htail := stdGaussCdf_tail_bound ht
    have hle : -Real.log (stdGaussCdf t) ≤ 2 * Real.exp (-(t ^ 2) / 2) := by
      dsimp [u] at hlog_u; linarith
    nlinarith [Real.exp_pos (-(t ^ 2) / 2)]

/-- Elementary pointwise bound `|log(a/b)| ≤ (2/√c₀) √(symKL a b) + (2/c₀) symKL a b`
    for all `a > 0` and `b ≥ c₀ > 0`. -/
lemma abs_log_div_le_symKL {a b c₀ : ℝ} (ha : 0 < a) (hc₀ : 0 < c₀) (hb : c₀ ≤ b) :
    |Real.log (a / b)| ≤ (2 / Real.sqrt c₀) * Real.sqrt (symKL a b) + (2 / c₀) * symKL a b := by
  have hb_pos : 0 < b := lt_of_lt_of_le hc₀ hb
  have hsym_nn : 0 ≤ symKL a b := symKL_nonneg ha hb_pos
  by_cases hhalf : b / 2 ≤ a
  · have hquad : (c₀ / 4) * (Real.log (a / b)) ^ 2 ≤ symKL a b := by
      unfold symKL
      by_cases hab : b ≤ a
      · have hlog_nn : 0 ≤ Real.log (a / b) := Real.log_nonneg ((one_le_div hb_pos).mpr hab)
        have hdiff : b * Real.log (a / b) ≤ a - b := by
          have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb_pos)
          have h2 := mul_le_mul_of_nonneg_left h1 hb_pos.le
          field_simp [hb_pos.ne'] at h2; linarith
        nlinarith [sq_nonneg (Real.log (a / b))]
      · push_neg at hab
        have hlog_np : Real.log (a / b) ≤ 0 := Real.log_nonpos (div_pos ha hb_pos).le ((div_le_one hb_pos).mpr hab.le)
        have hdiff : a * (-Real.log (a / b)) ≤ b - a := by
          have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha)
          have h2 : Real.log (b / a) = -Real.log (a / b) := by
            rw [Real.log_div hb_pos.ne' ha.ne', Real.log_div ha.ne' hb_pos.ne']; ring
          rw [h2] at h1
          have h3 := mul_le_mul_of_nonneg_left h1 ha.le
          field_simp [ha.ne'] at h3; linarith
        have ha_ge : c₀ / 2 ≤ a := by linarith
        nlinarith [sq_nonneg (Real.log (a / b))]
    have hrt := Real.sqrt_le_sqrt hquad
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div hc₀.le, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_sq_eq_abs] at hrt
    have h1 : |Real.log (a / b)| ≤ (2 / Real.sqrt c₀) * Real.sqrt (symKL a b) := by
      have hsc : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
      rw [div_mul_eq_mul_div, le_div_iff₀ hsc]
      have h2 := mul_le_mul_of_nonneg_left hrt (show (0 : ℝ) ≤ 2 by norm_num)
      field_simp at h2; linarith
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hc₀.le]
  · push_neg at hhalf
    have hlog_neg : Real.log (a / b) < 0 := Real.log_neg (div_pos ha hb_pos) ((div_lt_one hb_pos).mpr (by linarith))
    have hlin : (c₀ / 2) * |Real.log (a / b)| ≤ symKL a b := by
      unfold symKL; rw [abs_of_neg hlog_neg]; nlinarith
    have h1 : |Real.log (a / b)| ≤ (2 / c₀) * symKL a b := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith
    nlinarith [Real.sqrt_nonneg (symKL a b), div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (Real.sqrt_nonneg c₀)]

/-- Reusable tail bound for the cutoff commutator on `Iio 0` and `Ioi (3 * R)` with explicit `1 / R` decay. -/
lemma halfline_commutator_tails_le {σ : Measure ℝ} {C_σ C_f R : ℝ}
    (hCσ : 0 < C_σ) (hCf : 0 ≤ C_f) (hR : 1 ≤ R)
    (hE : ∀ t : ℝ, |halflineCommutator σ R t| ≤ (C_σ / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4))
    {f : ℝ → ℝ} (hf_bd : ∀ t : ℝ, |f t| ≤ C_f * (1 + t ^ 2))
    (hint_E : Integrable (fun t : ℝ => halflineCommutator σ R t * f t) volume) :
    let I_tail : ℝ := ∫ u, (73 + 2 * u ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)
    (∫ t in Iio (0 : ℝ), |halflineCommutator σ R t * f t|) ≤ (C_σ / R) * C_f * I_tail ∧
    (∫ t in Ioi (3 * R), |halflineCommutator σ R t * f t|) ≤ (C_σ / R) * C_f * I_tail := by
  intro I_tail
  have hR_pos : 0 < R := by linarith
  have hint_u : Integrable (fun u : ℝ => (73 + 2 * u ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume := by
    have ha := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
    have hb := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (-1 : ℝ) < 2 by norm_num)
    refine ((ha.const_mul 73).add (hb.const_mul 2)).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply, Real.rpow_two]; ring
  constructor
  · have h1 : ∫ t in Iio (0 : ℝ), |halflineCommutator σ R t * f t| ≤
        ∫ t in Iio (0 : ℝ), ((C_σ / R) * C_f) * ((73 + 2 * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
      refine setIntegral_mono_on hint_E.abs.integrableOn (hint_u.const_mul _).integrableOn
        measurableSet_Iio fun t ht => ?_
      rw [abs_mul]
      have hE' := hE t
      unfold distToCutoffZone at hE'
      rw [if_pos (lt_trans (mem_Iio.mp ht) hR_pos)] at hE'
      have hsq : -((R - t) ^ 2) / 4 ≤ -(1 / 4 : ℝ) * t ^ 2 := by
        have : 0 ≤ -2 * R * t := by nlinarith [mem_Iio.mp ht]
        nlinarith [sq_nonneg R]
      have hE2 : |halflineCommutator σ R t| ≤ (C_σ / R) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
        hE'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity))
      have h2 := mul_le_mul hE2 (hf_bd t) (abs_nonneg _) (by positivity)
      have h3 : 1 + t ^ 2 ≤ 73 + 2 * t ^ 2 := by nlinarith [sq_nonneg t]
      calc |halflineCommutator σ R t| * |f t|
          ≤ ((C_σ / R) * C_f) * ((1 + t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by linarith
        _ ≤ ((C_σ / R) * C_f) * ((73 + 2 * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) (by positivity)
    rw [integral_const_mul] at h1
    have h2 : ∫ t in Iio (0 : ℝ), (73 + 2 * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) ≤ I_tail :=
      setIntegral_le_integral hint_u (Eventually.of_forall fun _ => by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  · have h1 : ∫ t in Ioi (3 * R), |halflineCommutator σ R t * f t| ≤
        ∫ t in Ioi (3 * R), ((C_σ / R) * C_f) * ((73 + 2 * (t - 3 * R) ^ 2) *
          Real.exp (-(1 / 4 : ℝ) * (t - 3 * R) ^ 2)) := by
      refine setIntegral_mono_on hint_E.abs.integrableOn ((hint_u.comp_sub_right (3 * R)).const_mul _).integrableOn
        measurableSet_Ioi fun t ht => ?_
      rw [abs_mul]
      have hE' := hE t
      unfold distToCutoffZone at hE'
      have ht3 : 3 * R < t := mem_Ioi.mp ht
      rw [if_neg (by linarith), if_pos (by linarith)] at hE'
      set u : ℝ := t - 3 * R
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hdist : t - 2 * R = R + u := by dsimp [u]; ring
      rw [hdist] at hE'
      have hsq : -((R + u) ^ 2) / 4 ≤ -(R ^ 2) / 4 + -(1 / 4 : ℝ) * u ^ 2 := by nlinarith
      have hE2 : |halflineCommutator σ R t| ≤
          (C_σ / R) * Real.exp (-(R ^ 2) / 4) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
        calc |halflineCommutator σ R t|
            ≤ (C_σ / R) * Real.exp (-((R + u) ^ 2) / 4) := hE'
          _ ≤ (C_σ / R) * Real.exp (-(R ^ 2) / 4 + -(1 / 4 : ℝ) * u ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity)
          _ = (C_σ / R) * Real.exp (-(R ^ 2) / 4) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
              rw [Real.exp_add]; ring
      have hR2_exp : (18 * R ^ 2) * Real.exp (-(R ^ 2) / 4) ≤ 72 := by
        have h2 : R ^ 2 / 4 ≤ Real.exp (R ^ 2 / 4) := by linarith [Real.add_one_le_exp (R ^ 2 / 4)]
        have h3 : Real.exp (-(R ^ 2) / 4) ≤ 4 / R ^ 2 := by
          rw [show -(R ^ 2) / 4 = -(R ^ 2 / 4) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(R ^ 2 / 4))).le
          rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
          nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 18 * R ^ 2 by positivity)
        have h5 : 18 * R ^ 2 * (4 / R ^ 2) = 72 := by field_simp [hR_pos.ne']; ring
        linarith
      have ht2 : t ^ 2 ≤ 18 * R ^ 2 + 2 * u ^ 2 := by
        have ht_eq : t = 3 * R + u := by dsimp [u]; ring
        rw [ht_eq]; nlinarith [sq_nonneg (3 * R - u)]
      have hcomb : (1 + t ^ 2) * Real.exp (-(R ^ 2) / 4) ≤ 73 + 2 * u ^ 2 := by
        have hexp1 : Real.exp (-(R ^ 2) / 4) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg R])
        have h1' : (1 + t ^ 2) * Real.exp (-(R ^ 2) / 4) ≤
            (1 + 2 * u ^ 2) * Real.exp (-(R ^ 2) / 4) + (18 * R ^ 2) * Real.exp (-(R ^ 2) / 4) := by
          nlinarith [Real.exp_pos (-(R ^ 2) / 4)]
        nlinarith [sq_nonneg u]
      have h2 := mul_le_mul hE2 (hf_bd t) (abs_nonneg _) (by positivity)
      calc |halflineCommutator σ R t| * |f t|
          ≤ ((C_σ / R) * Real.exp (-(R ^ 2) / 4) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) * (C_f * (1 + t ^ 2)) := h2
        _ = ((C_σ / R) * C_f) * (((1 + t ^ 2) * Real.exp (-(R ^ 2) / 4)) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) := by ring
        _ ≤ ((C_σ / R) * C_f) * ((73 + 2 * u ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le) (by positivity)
    rw [integral_const_mul] at h1
    have h2 : ∫ t in Ioi (3 * R), (73 + 2 * (t - 3 * R) ^ 2) * Real.exp (-(1 / 4 : ℝ) * (t - 3 * R) ^ 2) ≤ I_tail := by
      have hsub := setIntegral_le_integral (s := Ioi (3 * R)) (hint_u.comp_sub_right (3 * R))
        (Eventually.of_forall fun _ => by positivity)
      exact hsub.trans_eq
        (integral_sub_right_eq_self (fun u : ℝ => (73 + 2 * u ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) (3 * R))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

set_option maxHeartbeats 800000 in
/-- Comparison with `ρ_G = e^{-h_0} 1_{[0, ∞)} dt` yields `∫_0^{3R} |log(q_μ / q_0)| dt ≤ C (1 + √R)`
    for every `μ : HalfLineKKTSol` (Appendix C). -/
lemma halfline_log_ratio_to_ref_bound (μ : HalfLineKKTSol) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∫ t in Icc (0 : ℝ) (3 * R), |Real.log (μ.q t / (Real.exp (-gaussEntropyH0) * stdGaussCdf t))| ≤
        C_g * (1 + Real.sqrt R) := by
  let q₀ : ℝ → ℝ := fun t => Real.exp (-gaussEntropyH0) * stdGaussCdf t
  let g : ℝ → ℝ := fun t => Real.log (μ.q t / q₀ t)
  have hq0_pos : ∀ t : ℝ, 0 < q₀ t := fun t => mul_pos (Real.exp_pos _) (stdGaussCdf_pos t)
  let ρ_G : Measure ℝ := ENNReal.ofReal (Real.exp (-gaussEntropyH0)) • volume.restrict (Ici (0 : ℝ))
  have hρ_supp : ρ_G (Iio 0) = 0 := by
    dsimp [ρ_G]
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Iio,
      show Iio (0 : ℝ) ∩ Ici (0 : ℝ) = ∅ by ext x; simp, measure_empty, smul_zero]
  have hρ_cell : ∀ j : ℕ, ρ_G (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal (Real.exp (-gaussEntropyH0)) := by
    intro j; dsimp [ρ_G]
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ico, smul_eq_mul]
    have hsub : Ico (j : ℝ) ((j : ℝ) + 1) ∩ Ici (0 : ℝ) ⊆ Ico (j : ℝ) ((j : ℝ) + 1) := inter_subset_left
    have hv : volume (Ico (j : ℝ) ((j : ℝ) + 1)) = 1 := by rw [Real.volume_Ico]; norm_num
    calc ENNReal.ofReal (Real.exp (-gaussEntropyH0)) * volume (Ico (j : ℝ) ((j : ℝ) + 1) ∩ Ici 0)
        ≤ ENNReal.ofReal (Real.exp (-gaussEntropyH0)) * volume (Ico (j : ℝ) ((j : ℝ) + 1)) :=
          mul_le_mul_right (measure_mono hsub) _
      _ = ENNReal.ofReal (Real.exp (-gaussEntropyH0)) := by rw [hv, mul_one]
  have hρ_conv : ∀ t : ℝ, ∫ x, gaussPdf (t - x) ∂ρ_G = q₀ t := by
    intro t; dsimp [ρ_G, q₀, stdGaussCdf]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  obtain ⟨C_log, hClog_pos, hquad_μ⟩ := halfline_log_q_quad_bound μ
  obtain ⟨C_Φ, hCΦ_pos, hΦ_nn, hΦ_quad, hΦ_tail⟩ := neg_log_stdGaussCdf_bounds
  have hg_meas : Measurable g := (μ.q_cont.measurable.div (measurable_const.mul measurable_stdGaussCdf)).log
  set C_f : ℝ := C_log + |gaussEntropyH0| + C_Φ
  have hCf_nn : 0 ≤ C_f := by dsimp [C_f]; positivity
  have hg_quad : ∀ t : ℝ, |g t| ≤ C_f * (1 + t ^ 2) := by
    intro t; dsimp [g, q₀]
    rw [Real.log_div (μ.q_pos t).ne' (hq0_pos t).ne',
      Real.log_mul (Real.exp_pos _).ne' (stdGaussCdf_pos t).ne', Real.log_exp]
    have h1 : |Real.log (μ.q t) - (-gaussEntropyH0 + Real.log (stdGaussCdf t))| ≤
        |Real.log (μ.q t)| + |gaussEntropyH0| + |-Real.log (stdGaussCdf t)| := by
      calc |Real.log (μ.q t) - (-gaussEntropyH0 + Real.log (stdGaussCdf t))|
          = |Real.log (μ.q t) + gaussEntropyH0 + (-Real.log (stdGaussCdf t))| := by congr 1; ring
        _ ≤ |Real.log (μ.q t) + gaussEntropyH0| + |-Real.log (stdGaussCdf t)| := abs_add_le _ _
        _ ≤ |Real.log (μ.q t)| + |gaussEntropyH0| + |-Real.log (stdGaussCdf t)| := by linarith [abs_add_le (Real.log (μ.q t)) gaussEntropyH0]
    rw [abs_of_nonneg (hΦ_nn t)] at h1
    dsimp [C_f]; nlinarith [hquad_μ t, hΦ_quad t, abs_nonneg gaussEntropyH0, sq_nonneg t]
  let d_G : ℝ → ℝ := fun x => ∫ t, gaussPdf (t - x) * (-Real.log (stdGaussCdf t))
  have hdG_bound : ∃ C_d : ℝ, 0 < C_d ∧ ∀ x : ℝ, 0 ≤ x →
      0 ≤ d_G x ∧ d_G x ≤ C_d * Real.exp (-(x ^ 2) / 6) := by
    set I_neg : ℝ := ∫ t, C_Φ * (1 + t ^ 2) * gaussPdf t
    have hIneg_nn : 0 ≤ I_neg := integral_nonneg fun t => by positivity [gaussPdf_pos t]
    set I_pos : ℝ := ∫ t, C_Φ * Real.exp (-(t ^ 2) / 6)
    have hIpos_nn : 0 ≤ I_pos := integral_nonneg fun _ => by positivity
    refine ⟨I_neg + I_pos + 1, by linarith, fun x hx => ?_⟩
    constructor
    · exact integral_nonneg fun t => mul_nonneg (gaussPdf_pos _).le (hΦ_nn t)
    · have hint_dG : Integrable (fun t : ℝ => gaussPdf (t - x) * (-Real.log (stdGaussCdf t))) volume :=
        integrable_gaussPdf_mul_quad x C_Φ hCΦ_pos.le measurable_stdGaussCdf.log.neg
          (fun t => by rw [abs_of_nonneg (hΦ_nn t)]; exact hΦ_quad t)
      have hsplit : d_G x = (∫ t in Iio (0 : ℝ), gaussPdf (t - x) * (-Real.log (stdGaussCdf t))) +
          (∫ t in Ici (0 : ℝ), gaussPdf (t - x) * (-Real.log (stdGaussCdf t))) := by
        dsimp [d_G]
        rw [← setIntegral_union (disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2 h1) measurableSet_Ici
          hint_dG.integrableOn hint_dG.integrableOn, Iio_union_Ici, setIntegral_univ]
      rw [hsplit]
      have hneg_le : ∫ t in Iio (0 : ℝ), gaussPdf (t - x) * (-Real.log (stdGaussCdf t)) ≤
          I_neg * Real.exp (-(x ^ 2) / 6) := by
        have hint_neg_dom : Integrable (fun t : ℝ => C_Φ * (1 + t ^ 2) * gaussPdf t) volume := by
          have ha := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
          have hb := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
            (show (-1 : ℝ) < 2 by norm_num)
          refine ((ha.const_mul (C_Φ * (Real.sqrt (2 * Real.pi))⁻¹)).add
            (hb.const_mul (C_Φ * (Real.sqrt (2 * Real.pi))⁻¹))).congr (Eventually.of_forall fun t => ?_)
          simp only [Pi.add_apply, Real.rpow_two]; unfold gaussPdf; ring_nf
        have h1 : ∫ t in Iio (0 : ℝ), gaussPdf (t - x) * (-Real.log (stdGaussCdf t)) ≤
            ∫ t in Iio (0 : ℝ), (C_Φ * (1 + t ^ 2) * gaussPdf t) * Real.exp (-(x ^ 2) / 6) := by
          refine setIntegral_mono_on hint_dG.integrableOn (hint_neg_dom.mul_const _).integrableOn
            measurableSet_Iio fun t ht => ?_
          have hφ : gaussPdf (t - x) ≤ gaussPdf t * Real.exp (-(x ^ 2) / 6) := by
            unfold gaussPdf; rw [mul_assoc, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have htx : 0 ≤ -2 * t * x := by nlinarith [mem_Iio.mp ht]
            nlinarith [sq_nonneg x]
          calc gaussPdf (t - x) * (-Real.log (stdGaussCdf t))
              ≤ (gaussPdf t * Real.exp (-(x ^ 2) / 6)) * (C_Φ * (1 + t ^ 2)) :=
                mul_le_mul hφ (hΦ_quad t) (hΦ_nn t) (by positivity [gaussPdf_pos t])
            _ = (C_Φ * (1 + t ^ 2) * gaussPdf t) * Real.exp (-(x ^ 2) / 6) := by ring
        rw [integral_mul_const] at h1
        have h2 : ∫ t in Iio (0 : ℝ), C_Φ * (1 + t ^ 2) * gaussPdf t ≤ I_neg :=
          setIntegral_le_integral hint_neg_dom (Eventually.of_forall fun t => by positivity [gaussPdf_pos t])
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      have hpos_le : ∫ t in Ici (0 : ℝ), gaussPdf (t - x) * (-Real.log (stdGaussCdf t)) ≤
          I_pos * Real.exp (-(x ^ 2) / 6) := by
        have hint_pos_dom : Integrable (fun t : ℝ => C_Φ * Real.exp (-(t ^ 2) / 6)) volume := by
          have ha := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 6 by norm_num)).const_mul C_Φ
          refine ha.congr (Eventually.of_forall fun t => ?_); dsimp only; congr 2; ring
        have h1 : ∫ t in Ici (0 : ℝ), gaussPdf (t - x) * (-Real.log (stdGaussCdf t)) ≤
            ∫ t in Ici (0 : ℝ), (C_Φ * Real.exp (-(t ^ 2) / 6)) * Real.exp (-(x ^ 2) / 6) := by
          refine setIntegral_mono_on hint_dG.integrableOn (hint_pos_dom.mul_const _).integrableOn
            measurableSet_Ici fun t ht => ?_
          have hφ : gaussPdf (t - x) ≤ Real.exp (-(t - x) ^ 2 / 2) := by
            have := gaussPdf_le_exp (t - x)
            rwa [show -(1 / 2 : ℝ) * (t - x) ^ 2 = -(t - x) ^ 2 / 2 by ring] at this
          have h2 := mul_le_mul hφ (hΦ_tail t ht) (hΦ_nn t) (Real.exp_pos _).le
          calc gaussPdf (t - x) * (-Real.log (stdGaussCdf t))
              ≤ Real.exp (-(t - x) ^ 2 / 2) * (C_Φ * Real.exp (-(t ^ 2) / 2)) := h2
            _ = C_Φ * Real.exp (-(t - x) ^ 2 / 2 + -(t ^ 2) / 2) := by
                rw [mul_left_comm, ← Real.exp_add]
            _ ≤ C_Φ * Real.exp (-(t ^ 2) / 6 + -(x ^ 2) / 6) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCΦ_pos.le
                nlinarith [sq_nonneg (2 * t - x), sq_nonneg (t - x)]
            _ = (C_Φ * Real.exp (-(t ^ 2) / 6)) * Real.exp (-(x ^ 2) / 6) := by rw [Real.exp_add]; ring
        rw [integral_mul_const] at h1
        have h2 : ∫ t in Ici (0 : ℝ), C_Φ * Real.exp (-(t ^ 2) / 6) ≤ I_pos :=
          setIntegral_le_integral hint_pos_dom (Eventually.of_forall fun _ => by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      nlinarith [Real.exp_pos (-(x ^ 2) / 6)]
  obtain ⟨M, hM_pos, hcell⟩ := μ.cell_bound
  obtain ⟨C_d, hCd_pos, hdG⟩ := hdG_bound
  obtain ⟨K_d, hKd_pos, hKd⟩ := integral_exp_neg_sq_le_of_cell_bound hM_pos.le
    (show (0 : ℝ) < 1 / 6 by norm_num) μ.supp_nonneg hcell
  obtain ⟨C_μ, hCμ_pos, hcomm_μ⟩ := halflineCommutator_abs_le hM_pos.le μ.supp_nonneg hcell
  obtain ⟨C_ρ, hCρ_pos, hcomm_ρ⟩ := halflineCommutator_abs_le (Real.exp_pos _).le hρ_supp hρ_cell
  obtain ⟨C_unit, hCunit_pos, hunit⟩ := halfline_unit_cell_log_bound μ
  set I_tail : ℝ := ∫ u, (73 + 2 * u ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)
  have hItail_nn : 0 ≤ I_tail := integral_nonneg fun _ => by positivity
  set B_KL : ℝ := C_d * K_d + (C_μ + C_ρ) * (4 * (C_unit + |gaussEntropyH0| + Real.log 2) + 2 * C_f * I_tail + 1)
  have hBKL_nn : 0 ≤ B_KL := by
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    dsimp [B_KL]; positivity
  have hKL_unif : ∀ {R : ℝ}, 1 ≤ R → ∫ t in Icc (0 : ℝ) R, symKL (μ.q t) (q₀ t) ≤ B_KL := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    obtain ⟨hm1, hc1, hfub1⟩ := halfline_cutoff_commutator_single hM_pos.le (by positivity : 0 ≤ C_f)
      hR μ.supp_nonneg hcell hg_meas hg_quad
    obtain ⟨hm2, hc2, hfub2⟩ := halfline_cutoff_commutator_single (Real.exp_pos _).le (by positivity : 0 ≤ C_f)
      hR hρ_supp hρ_cell hg_meas hg_quad
    have hKg_eq : ∀ x : ℝ, ∫ t, gaussPdf (t - x) * g t =
        (∫ t, gaussPdf (t - x) * Real.log (μ.q t)) + gaussEntropyH0 + d_G x := by
      intro x
      have hint_φ : Integrable (fun t : ℝ => gaussPdf (t - x)) volume := integrable_gaussPdf_shift x
      have hint_q : Integrable (fun t : ℝ => gaussPdf (t - x) * Real.log (μ.q t)) volume :=
        integrable_gaussPdf_mul_quad x C_log hClog_pos.le μ.q_cont.measurable.log hquad_μ
      have hint_Φ : Integrable (fun t : ℝ => gaussPdf (t - x) * (-Real.log (stdGaussCdf t))) volume :=
        integrable_gaussPdf_mul_quad x C_Φ hCΦ_pos.le measurable_stdGaussCdf.log.neg
          (fun t => by rw [abs_of_nonneg (hΦ_nn t)]; exact hΦ_quad t)
      have hrew : (fun t : ℝ => gaussPdf (t - x) * g t) =
          fun t => (gaussPdf (t - x) * Real.log (μ.q t) + gaussPdf (t - x) * gaussEntropyH0) +
            gaussPdf (t - x) * (-Real.log (stdGaussCdf t)) := by
        ext t; dsimp [g, q₀]
        rw [Real.log_div (μ.q_pos t).ne' (hq0_pos t).ne',
          Real.log_mul (Real.exp_pos _).ne' (stdGaussCdf_pos t).ne', Real.log_exp]; ring
      have hadd1 : Integrable (fun t : ℝ => gaussPdf (t - x) * Real.log (μ.q t) + gaussPdf (t - x) * gaussEntropyH0) volume :=
        hint_q.add (hint_φ.mul_const _)
      rw [hrew, integral_add hadd1 hint_Φ, integral_add hint_q (hint_φ.mul_const _), integral_mul_const]
      have hφ1 : ∫ t, gaussPdf (t - x) = 1 := by
        rw [integral_sub_right_eq_self]; exact integral_gaussPdf_eq_one
      rw [hφ1, one_mul]
    have hlhs1 : ∫ x, halflineCutoff R x * (∫ t, gaussPdf (t - x) * g t) ∂μ.μ ≤ C_d * K_d := by
      have hae : ∀ᵐ x ∂μ.μ, halflineCutoff R x * (∫ t, gaussPdf (t - x) * g t) =
          halflineCutoff R x * d_G x := by
        filter_upwards [μ.kkt_ae_eq] with x hx
        rw [hKg_eq x]
        have : (∫ t, gaussPdf (t - x) * Real.log (μ.q t)) + gaussEntropyH0 = 0 := by linarith
        rw [this, zero_add]
      rw [integral_congr_ae hae]
      have hae_nn : ∀ᵐ x ∂μ.μ, 0 ≤ x := by
        rw [ae_iff]; convert μ.supp_nonneg using 2; ext x; simp
      have hdom : Integrable (fun x : ℝ => C_d * Real.exp (-(1 / 6 : ℝ) * (0 - x) ^ 2)) μ.μ :=
        (hKd 0).1.const_mul C_d
      have hsm_dG : StronglyMeasurable d_G := by
        unfold d_G
        exact (((continuous_gaussPdf.measurable.comp (measurable_snd.sub measurable_fst)).mul
          (measurable_stdGaussCdf.log.neg.comp measurable_snd)).stronglyMeasurable).integral_prod_right'
      have hmeas_c : Measurable (halflineCutoff R) := by
        unfold halflineCutoff
        exact Measurable.ite measurableSet_Iic measurable_const
          (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)
      have hint_lhs : Integrable (fun x : ℝ => halflineCutoff R x * d_G x) μ.μ := by
        refine hdom.mono' (hmeas_c.mul hsm_dG.measurable).aestronglyMeasurable ?_
        filter_upwards [hae_nn] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (halflineCutoff_nonneg hR_pos x) (hdG x hx).1)]
        have h1 := (hdG x hx).2
        rw [show -(x ^ 2) / 6 = -(1 / 6 : ℝ) * (0 - x) ^ 2 by ring] at h1
        nlinarith [halflineCutoff_le_one hR_pos x, halflineCutoff_nonneg hR_pos x, (hdG x hx).1]
      calc ∫ x, halflineCutoff R x * d_G x ∂μ.μ
          ≤ ∫ x, C_d * Real.exp (-(1 / 6 : ℝ) * (0 - x) ^ 2) ∂μ.μ := by
            refine integral_mono_ae hint_lhs hdom ?_
            filter_upwards [hae_nn] with x hx
            have h1 := (hdG x hx).2
            rw [show -(x ^ 2) / 6 = -(1 / 6 : ℝ) * (0 - x) ^ 2 by ring] at h1
            nlinarith [halflineCutoff_le_one hR_pos x, halflineCutoff_nonneg hR_pos x, (hdG x hx).1]
        _ = C_d * ∫ x, Real.exp (-(1 / 6 : ℝ) * (0 - x) ^ 2) ∂μ.μ := integral_const_mul _ _
        _ ≤ C_d * K_d := mul_le_mul_of_nonneg_left (hKd 0).2 hCd_pos.le
    have hlhs2 : 0 ≤ ∫ x, halflineCutoff R x * (∫ t, gaussPdf (t - x) * g t) ∂ρ_G := by
      refine integral_nonneg_of_ae ?_
      have hae_nn : ∀ᵐ x ∂ρ_G, 0 ≤ x := by
        rw [ae_iff]; convert hρ_supp using 2; ext x; simp
      filter_upwards [hae_nn] with x hx
      rw [hKg_eq x]
      have hkkt := μ.kkt_le x hx
      exact mul_nonneg (halflineCutoff_nonneg hR_pos x) (by linarith [(hdG x hx).1])
    have hmain_ge : ∫ t in Icc (0 : ℝ) R, symKL (μ.q t) (q₀ t) ≤
        (∫ t, halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂μ.μ) * g t) -
        (∫ t, halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂ρ_G) * g t) := by
      rw [← integral_sub hm1 hm2]
      have hcongr : (fun t : ℝ => halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂μ.μ) * g t -
          halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂ρ_G) * g t) =
          fun t => halflineCutoff R t * symKL (μ.q t) (q₀ t) := by
        ext t; rw [← μ.q_eq t, hρ_conv t]; unfold symKL; dsimp [g]; ring
      rw [hcongr]
      have hint_sym : Integrable (fun t : ℝ => halflineCutoff R t * symKL (μ.q t) (q₀ t)) volume := by
        rw [← hcongr]; exact hm1.sub hm2
      have h1 : ∫ t in Icc (0 : ℝ) R, symKL (μ.q t) (q₀ t) =
          ∫ t in Icc (0 : ℝ) R, halflineCutoff R t * symKL (μ.q t) (q₀ t) :=
        setIntegral_congr_fun measurableSet_Icc fun t ht => by
          rw [halflineCutoff_eq_one_of_le ht.2, one_mul]
      rw [h1]
      exact setIntegral_le_integral hint_sym (Eventually.of_forall fun t =>
        mul_nonneg (halflineCutoff_nonneg hR_pos t) (symKL_nonneg (μ.q_pos t) (hq0_pos t)))
    have hcomm_le : ∀ (σ : Measure ℝ) (C_σ : ℝ), 0 < C_σ →
        (∀ t : ℝ, |halflineCommutator σ R t| ≤ (C_σ / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4)) →
        Integrable (fun t : ℝ => halflineCommutator σ R t * g t) volume →
        |∫ t, halflineCommutator σ R t * g t| ≤
          C_σ * (4 * (C_unit + |gaussEntropyH0| + Real.log 2) + 2 * C_f * I_tail) := by
      intro σ C_σ hCσ hE hint_E
      have h1 : |∫ t, halflineCommutator σ R t * g t| ≤ ∫ t, |halflineCommutator σ R t * g t| :=
        abs_integral_le_integral_abs
      have hsplit : ∫ t, |halflineCommutator σ R t * g t| =
          (∫ t in Iio (0 : ℝ), |halflineCommutator σ R t * g t|) +
          (∫ t in Icc (0 : ℝ) (3 * R), |halflineCommutator σ R t * g t|) +
          (∫ t in Ioi (3 * R), |halflineCommutator σ R t * g t|) := by
        have hA : (Iio (0 : ℝ)) ∪ (Icc (0 : ℝ) (3 * R)) = Iic (3 * R) := by
          ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
          constructor
          · rintro (h | ⟨_, h⟩) <;> linarith
          · intro h; rcases lt_or_ge t 0 with hlt | hge; exact Or.inl hlt; exact Or.inr ⟨hge, h⟩
        rw [← setIntegral_union (disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (mem_Icc.mp h2).1 (mem_Iio.mp h1)) measurableSet_Icc
          hint_E.abs.integrableOn hint_E.abs.integrableOn, hA,
          ← setIntegral_union (disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (mem_Iic.mp h1) (mem_Ioi.mp h2)) measurableSet_Ioi
          hint_E.abs.integrableOn hint_E.abs.integrableOn, Iic_union_Ioi, setIntegral_univ]
      have hmid : ∫ t in Icc (0 : ℝ) (3 * R), |halflineCommutator σ R t * g t| ≤
          C_σ * (4 * (C_unit + |gaussEntropyH0| + Real.log 2)) := by
        set N : ℕ := Nat.ceil (3 * R)
        have hN_le : (N : ℝ) ≤ 4 * R := by
          have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * R by linarith)
          linarith
        have hcell_g : ∀ j : ℕ, ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), |g t| ≤
            C_unit + |gaussEntropyH0| + Real.log 2 := by
          intro j
          have hq_int : IntegrableOn (fun t => |Real.log (μ.q t)|) (Icc (j : ℝ) ((j : ℝ) + 1)) volume :=
            (μ.q_cont.log fun t => (μ.q_pos t).ne').abs.continuousOn.integrableOn_Icc
          have hsub : ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), |g t| ≤
              ∫ t in Icc (j : ℝ) ((j : ℝ) + 1), (|Real.log (μ.q t)| + (|gaussEntropyH0| + Real.log 2)) := by
            have hg_int : IntegrableOn (fun t => |g t|) (Icc (j : ℝ) ((j : ℝ) + 1)) volume := by
              refine (integrableOn_const (C := C_f * (1 + ((j : ℝ) + 1) ^ 2)) (hs := measure_Icc_lt_top.ne)).mono'
                (continuous_abs.measurable.comp hg_meas).aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              have ht2 : t ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
                have hnn : 0 ≤ t := (Nat.cast_nonneg j).trans ht.1
                nlinarith [ht.2]
              nlinarith [hg_quad t]
            refine setIntegral_mono_on hg_int (hq_int.add (integrableOn_const (hs := measure_Icc_lt_top.ne)))
              measurableSet_Icc fun t ht => ?_
            dsimp [g, q₀]
            rw [Real.log_div (μ.q_pos t).ne' (hq0_pos t).ne',
              Real.log_mul (Real.exp_pos _).ne' (stdGaussCdf_pos t).ne', Real.log_exp]
            have hnn : 0 ≤ t := (Nat.cast_nonneg j).trans ht.1
            have hΦ_le : -Real.log (stdGaussCdf t) ≤ Real.log 2 := by
              have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (stdGaussCdf_ge_half_of_nonneg hnn)
              rw [one_div, Real.log_inv] at h1; linarith
            have h2 : |Real.log (μ.q t) - (-gaussEntropyH0 + Real.log (stdGaussCdf t))| ≤
                |Real.log (μ.q t)| + |gaussEntropyH0| + |-Real.log (stdGaussCdf t)| := by
              calc |Real.log (μ.q t) - (-gaussEntropyH0 + Real.log (stdGaussCdf t))|
                  = |Real.log (μ.q t) + gaussEntropyH0 + (-Real.log (stdGaussCdf t))| := by congr 1; ring
                _ ≤ |Real.log (μ.q t) + gaussEntropyH0| + |-Real.log (stdGaussCdf t)| := abs_add_le _ _
                _ ≤ |Real.log (μ.q t)| + |gaussEntropyH0| + |-Real.log (stdGaussCdf t)| := by
                    linarith [abs_add_le (Real.log (μ.q t)) gaussEntropyH0]
            rw [abs_of_nonneg (hΦ_nn t)] at h2; linarith
          rw [integral_add hq_int (integrableOn_const (hs := measure_Icc_lt_top.ne)), setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith)] at hsub
          have hlen : ((j : ℝ) + 1) - (j : ℝ) = 1 := by ring
          rw [hlen, one_mul] at hsub
          linarith [hunit j]
        have hg_03R_int : IntegrableOn (fun t => |g t|) (Icc (0 : ℝ) (3 * R)) volume := by
          refine (integrableOn_const (C := C_f * (1 + (3 * R) ^ 2)) (hs := measure_Icc_lt_top.ne)).mono'
            (continuous_abs.measurable.comp hg_meas).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          have ht2 : t ^ 2 ≤ (3 * R) ^ 2 := by nlinarith [ht.1, ht.2]
          nlinarith [hg_quad t]
        have hstep1 : ∫ t in Icc (0 : ℝ) (3 * R), |halflineCommutator σ R t * g t| ≤
            (C_σ / R) * ∫ t in Icc (0 : ℝ) (3 * R), |g t| := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on hint_E.abs.integrableOn (hg_03R_int.const_mul _)
            measurableSet_Icc fun t _ => ?_
          rw [abs_mul]
          have h2 : |halflineCommutator σ R t| ≤ C_σ / R := by
            have h3 := hE t
            have h4 : Real.exp (-(distToCutoffZone R t) ^ 2 / 4) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (distToCutoffZone R t)])
            nlinarith [div_nonneg hCσ.le hR_pos.le]
          exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        have hstep2 : ∫ t in Icc (0 : ℝ) (3 * R), |g t| ≤
            (N : ℝ) * (C_unit + |gaussEntropyH0| + Real.log 2) := by
          have hg_0N_int : IntegrableOn (fun t => |g t|) (Icc (0 : ℝ) (N : ℝ)) volume := by
            refine (integrableOn_const (C := C_f * (1 + (N : ℝ) ^ 2)) (hs := measure_Icc_lt_top.ne)).mono'
              (continuous_abs.measurable.comp hg_meas).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            have ht2 : t ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
            nlinarith [hg_quad t]
          have hsub_0N : ∫ t in Icc (0 : ℝ) (3 * R), |g t| ≤ ∫ t in Icc (0 : ℝ) (N : ℝ), |g t| :=
            setIntegral_mono_set hg_0N_int (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall fun _ ht => ⟨ht.1, ht.2.trans (Nat.le_ceil _)⟩)
          have hind : ∀ k : ℕ, ∫ t in Icc (0 : ℝ) (k : ℝ), |g t| ≤
              (k : ℝ) * (C_unit + |gaussEntropyH0| + Real.log 2) := by
            intro k; induction k with
            | zero => simp
            | succ k ih =>
              have hg_k1 : IntegrableOn (fun t => |g t|) (Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ)) volume := by
                refine (integrableOn_const (C := C_f * (1 + ((k + 1 : ℕ) : ℝ) ^ 2)) (hs := measure_Icc_lt_top.ne)).mono'
                  (continuous_abs.measurable.comp hg_meas).aestronglyMeasurable ?_
                filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
                rw [Real.norm_of_nonneg (abs_nonneg _)]
                have ht2 : t ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
                nlinarith [hg_quad t]
              have hsplit_k : ∫ t in Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ), |g t| =
                  (∫ t in Icc (0 : ℝ) (k : ℝ), |g t|) + (∫ t in Icc (k : ℝ) ((k : ℝ) + 1), |g t|) := by
                have hioc : ∫ t in Icc (k : ℝ) ((k : ℝ) + 1), |g t| = ∫ t in Ioc (k : ℝ) ((k : ℝ) + 1), |g t| :=
                  setIntegral_congr_set Ioc_ae_eq_Icc.symm
                rw [hioc]
                have hun : Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) = Icc (0 : ℝ) (k : ℝ) ∪ Ioc (k : ℝ) ((k : ℝ) + 1) := by
                  ext t; simp only [mem_Icc, mem_union, mem_Ioc, Nat.cast_add, Nat.cast_one]
                  constructor
                  · rintro ⟨h1, h2⟩
                    rcases le_or_gt t (k : ℝ) with hle | hgt
                    · exact Or.inl ⟨h1, hle⟩
                    · exact Or.inr ⟨hgt, h2⟩
                  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
                rw [hun, setIntegral_union
                  (disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (mem_Icc.mp h1).2 (mem_Ioc.mp h2).1)
                  measurableSet_Ioc
                  (hg_k1.mono_set fun _ h => ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans (by push_cast; linarith)⟩)
                  (hg_k1.mono_set fun _ h => ⟨(Nat.cast_nonneg k).trans (mem_Ioc.mp h).1.le, by push_cast; exact (mem_Ioc.mp h).2⟩)]
              rw [hsplit_k]; push_cast; linarith [ih, hcell_g k]
          exact hsub_0N.trans (hind N)
        calc ∫ t in Icc (0 : ℝ) (3 * R), |halflineCommutator σ R t * g t|
            ≤ (C_σ / R) * ((N : ℝ) * (C_unit + |gaussEntropyH0| + Real.log 2)) :=
              hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
          _ ≤ (C_σ / R) * ((4 * R) * (C_unit + |gaussEntropyH0| + Real.log 2)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN_le ?_) (by positivity)
              have : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le; positivity
          _ = C_σ * (4 * (C_unit + |gaussEntropyH0| + Real.log 2)) := by field_simp [hR_pos.ne']
      obtain ⟨hleft, hright⟩ := halfline_commutator_tails_le hCσ (by positivity : 0 ≤ C_f) hR hE hg_quad hint_E
      have hdiv_le : C_σ / R ≤ C_σ := div_le_self hCσ.le hR
      have hL : (C_σ / R) * C_f * I_tail ≤ C_σ * C_f * I_tail :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_le (by positivity)) hItail_nn
      linarith
    have hc_μ := hcomm_le μ.μ C_μ hCμ_pos (hcomm_μ hR) hc1
    have hc_ρ := hcomm_le ρ_G C_ρ hCρ_pos (hcomm_ρ hR) hc2
    have h1 : (∫ t, halflineCommutator μ.μ R t * g t) ≥ -|∫ t, halflineCommutator μ.μ R t * g t| := neg_abs_le _
    have h2 : (∫ t, halflineCommutator ρ_G R t * g t) ≤ |∫ t, halflineCommutator ρ_G R t * g t| := le_abs_self _
    dsimp [B_KL]
    linarith [hfub1, hfub2, hlhs1, hlhs2, hmain_ge, hc_μ, hc_ρ]
  set c₀ : ℝ := Real.exp (-gaussEntropyH0) / 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  set C_g : ℝ := (2 / Real.sqrt c₀) * ((3 + B_KL) / 2) + (2 / c₀) * B_KL + 1
  refine ⟨C_g, by positivity, fun {R} hR => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hKL3R := hKL_unif (show 1 ≤ 3 * R by linarith)
  have hsym_int : IntegrableOn (fun t : ℝ => symKL (μ.q t) (q₀ t)) (Icc (0 : ℝ) (3 * R)) volume := by
    obtain ⟨M_q, hMq1, _, hMq⟩ := halfline_q_upper_bound μ
    refine (integrableOn_const (C := (M_q + Real.exp (-gaussEntropyH0)) * (C_f * (1 + (3 * R) ^ 2)))
      (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
    · unfold symKL
      exact ((μ.q_cont.measurable.sub (measurable_const.mul measurable_stdGaussCdf)).mul hg_meas).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (symKL_nonneg (μ.q_pos t) (hq0_pos t))]
      unfold symKL
      have hdiff : |μ.q t - q₀ t| ≤ M_q + Real.exp (-gaussEntropyH0) := by
        have h1 : q₀ t ≤ Real.exp (-gaussEntropyH0) := by
          dsimp [q₀]; nlinarith [stdGaussCdf_le_one t, Real.exp_pos (-gaussEntropyH0)]
        rw [abs_le]; constructor <;> linarith [μ.q_pos t, hq0_pos t, hMq t]
      have hCf_nn : 0 ≤ C_f := by dsimp [C_f]; positivity
      have ht2 : t ^ 2 ≤ (3 * R) ^ 2 := by nlinarith [ht.1, ht.2]
      have hlog : |Real.log (μ.q t / q₀ t)| ≤ C_f * (1 + (3 * R) ^ 2) := by
        have h1 := hg_quad t; dsimp [g] at h1; nlinarith
      calc (μ.q t - q₀ t) * Real.log (μ.q t / q₀ t)
          ≤ |(μ.q t - q₀ t) * Real.log (μ.q t / q₀ t)| := le_abs_self _
        _ = |μ.q t - q₀ t| * |Real.log (μ.q t / q₀ t)| := abs_mul _ _
        _ ≤ (M_q + Real.exp (-gaussEntropyH0)) * (C_f * (1 + (3 * R) ^ 2)) :=
            mul_le_mul hdiff hlog (abs_nonneg _) (by positivity)
  have hg_int : IntegrableOn (fun t : ℝ => |g t|) (Icc (0 : ℝ) (3 * R)) volume := by
    refine (integrableOn_const (C := C_f * (1 + (3 * R) ^ 2)) (hs := measure_Icc_lt_top.ne)).mono'
      (continuous_abs.measurable.comp hg_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hCf_nn : 0 ≤ C_f := by dsimp [C_f]; positivity
    have ht2 : t ^ 2 ≤ (3 * R) ^ 2 := by nlinarith [ht.1, ht.2]
    nlinarith [hg_quad t]
  have hpt : ∀ t ∈ Icc (0 : ℝ) (3 * R), |g t| ≤
      (1 / Real.sqrt c₀) * (1 / Real.sqrt R) + ((1 / Real.sqrt c₀) * Real.sqrt R + 2 / c₀) * symKL (μ.q t) (q₀ t) := by
    intro t ht
    have hq0_ge : c₀ ≤ q₀ t := by
      dsimp [c₀, q₀]; nlinarith [stdGaussCdf_ge_half_of_nonneg ht.1, Real.exp_pos (-gaussEntropyH0)]
    have h1 := abs_log_div_le_symKL (μ.q_pos t) hc₀_pos hq0_ge
    have hamgm : 2 * Real.sqrt (symKL (μ.q t) (q₀ t)) ≤ 1 / Real.sqrt R + Real.sqrt R * symKL (μ.q t) (q₀ t) := by
      have hsq : 0 ≤ (1 / Real.sqrt (Real.sqrt R) - Real.sqrt (Real.sqrt R) * Real.sqrt (symKL (μ.q t) (q₀ t))) ^ 2 :=
        sq_nonneg _
      have hrt4_pos : 0 < Real.sqrt (Real.sqrt R) := Real.sqrt_pos.mpr hrtR_pos
      have hsq1 : (1 / Real.sqrt (Real.sqrt R)) ^ 2 = 1 / Real.sqrt R := by
        rw [div_pow, one_pow, Real.sq_sqrt hrtR_pos.le]
      have hsq2 : (Real.sqrt (Real.sqrt R) * Real.sqrt (symKL (μ.q t) (q₀ t))) ^ 2 =
          Real.sqrt R * symKL (μ.q t) (q₀ t) := by
        rw [mul_pow, Real.sq_sqrt hrtR_pos.le, Real.sq_sqrt (symKL_nonneg (μ.q_pos t) (hq0_pos t))]
      have hcross : (1 / Real.sqrt (Real.sqrt R)) * (Real.sqrt (Real.sqrt R) * Real.sqrt (symKL (μ.q t) (q₀ t))) =
          Real.sqrt (symKL (μ.q t) (q₀ t)) := by field_simp [hrt4_pos.ne']
      nlinarith
    have h2 : (2 / Real.sqrt c₀) * Real.sqrt (symKL (μ.q t) (q₀ t)) ≤
        (1 / Real.sqrt c₀) * (1 / Real.sqrt R + Real.sqrt R * symKL (μ.q t) (q₀ t)) := by
      rw [show (2 / Real.sqrt c₀) * Real.sqrt (symKL (μ.q t) (q₀ t)) =
          (1 / Real.sqrt c₀) * (2 * Real.sqrt (symKL (μ.q t) (q₀ t))) by ring]
      exact mul_le_mul_of_nonneg_left hamgm (by positivity)
    dsimp [g]; linarith
  have hint_rhs : IntegrableOn (fun t : ℝ => (1 / Real.sqrt c₀) * (1 / Real.sqrt R) +
      ((1 / Real.sqrt c₀) * Real.sqrt R + 2 / c₀) * symKL (μ.q t) (q₀ t)) (Icc (0 : ℝ) (3 * R)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hsym_int.const_mul _)
  have hint_le := setIntegral_mono_on hg_int hint_rhs measurableSet_Icc hpt
  rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hsym_int.const_mul _),
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith), sub_zero,
    integral_const_mul] at hint_le
  have h3R_div : 3 * R * ((1 / Real.sqrt c₀) * (1 / Real.sqrt R)) = (3 / Real.sqrt c₀) * Real.sqrt R := by
    calc 3 * R * ((1 / Real.sqrt c₀) * (1 / Real.sqrt R))
        = 3 * (Real.sqrt R * Real.sqrt R) * ((1 / Real.sqrt c₀) * (1 / Real.sqrt R)) := by
          rw [Real.mul_self_sqrt hR_pos.le]
      _ = (3 / Real.sqrt c₀) * Real.sqrt R := by field_simp [hrtR_pos.ne']
  rw [h3R_div] at hint_le
  have hbound : (3 / Real.sqrt c₀) * Real.sqrt R +
      ((1 / Real.sqrt c₀) * Real.sqrt R + 2 / c₀) * ∫ t in Icc (0 : ℝ) (3 * R), symKL (μ.q t) (q₀ t) ≤
      (3 / Real.sqrt c₀) * Real.sqrt R + ((1 / Real.sqrt c₀) * Real.sqrt R + 2 / c₀) * B_KL := by gcongr
  have hsimp : (3 / Real.sqrt c₀) * Real.sqrt R + ((1 / Real.sqrt c₀) * Real.sqrt R + 2 / c₀) * B_KL ≤
      C_g * (1 + Real.sqrt R) := by
    dsimp [C_g]
    have hrt1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
    have h1 : (2 / Real.sqrt c₀) * ((3 + B_KL) / 2) = (3 + B_KL) / Real.sqrt c₀ := by ring
    have h2 : (3 + B_KL) / Real.sqrt c₀ * Real.sqrt R =
        (3 / Real.sqrt c₀) * Real.sqrt R + (1 / Real.sqrt c₀) * Real.sqrt R * B_KL := by ring
    rw [h1]
    have h3 : 0 ≤ (3 + B_KL) / Real.sqrt c₀ := div_nonneg (by linarith) (Real.sqrt_nonneg c₀)
    have h4 : 0 ≤ (2 / c₀) * B_KL := mul_nonneg (div_nonneg (by norm_num) hc₀_pos.le) hBKL_nn
    nlinarith
  exact hint_le.trans (hbound.trans hsimp)

/-! ## 5. Unconditional Uniqueness of `HalfLineKKTSol` (Appendix C) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (Unconditional Half-Line KKT Uniqueness, Appendix C):**
    Any two `HalfLineKKTSol`s `μ₁, μ₂` are equal: `μ₁.μ = μ₂.μ`. -/
theorem halfline_kkt_uniqueness_unconditional (μ₁ μ₂ : HalfLineKKTSol) : μ₁.μ = μ₂.μ := by
  let f : ℝ → ℝ := fun t => Real.log (μ₁.q t / μ₂.q t)
  have hf_meas : Measurable f := (μ₁.q_cont.measurable.div μ₂.q_cont.measurable).log
  obtain ⟨M₁, hM1_pos, hcell₁⟩ := μ₁.cell_bound
  obtain ⟨M₂, hM2_pos, hcell₂⟩ := μ₂.cell_bound
  obtain ⟨C_log1, hClog1_pos, hquad₁⟩ := halfline_log_q_quad_bound μ₁
  obtain ⟨C_log2, hClog2_pos, hquad₂⟩ := halfline_log_q_quad_bound μ₂
  set C_f : ℝ := C_log1 + C_log2
  have hf_quad : ∀ t : ℝ, |f t| ≤ C_f * (1 + t ^ 2) := by
    intro t; dsimp [f]
    rw [Real.log_div (μ₁.q_pos t).ne' (μ₂.q_pos t).ne']
    have h1 : |Real.log (μ₁.q t) - Real.log (μ₂.q t)| ≤ |Real.log (μ₁.q t)| + |Real.log (μ₂.q t)| :=
      abs_sub _ _
    dsimp [C_f]; nlinarith [hquad₁ t, hquad₂ t]
  obtain ⟨C_g1, hCg1_pos, hg1⟩ := halfline_log_ratio_to_ref_bound μ₁
  obtain ⟨C_g2, hCg2_pos, hg2⟩ := halfline_log_ratio_to_ref_bound μ₂
  obtain ⟨C_σ1, hCσ1_pos, hcomm₁⟩ := halflineCommutator_abs_le hM1_pos.le μ₁.supp_nonneg hcell₁
  obtain ⟨C_σ2, hCσ2_pos, hcomm₂⟩ := halflineCommutator_abs_le hM2_pos.le μ₂.supp_nonneg hcell₂
  set I_tail : ℝ := ∫ u, (73 + 2 * u ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)
  have hItail_nn : 0 ≤ I_tail := integral_nonneg fun _ => by positivity
  set K_tot : ℝ := (C_σ1 + C_σ2) * (2 * (C_g1 + C_g2) + 2 * C_f * I_tail + 1)
  have hKtot_pos : 0 < K_tot := by dsimp [K_tot]; positivity
  have hmain_est : ∀ {R : ℝ}, 1 ≤ R →
      IntegrableOn (fun t : ℝ => symKL (μ₁.q t) (μ₂.q t)) (Iic R) volume ∧
      ∫ t in Iic R, symKL (μ₁.q t) (μ₂.q t) ≤ K_tot / Real.sqrt R := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    have hrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
    obtain ⟨hm1, hc1, hfub1⟩ := halfline_cutoff_commutator_single hM1_pos.le (by positivity : 0 ≤ C_f)
      hR μ₁.supp_nonneg hcell₁ hf_meas hf_quad
    obtain ⟨hm2, hc2, hfub2⟩ := halfline_cutoff_commutator_single hM2_pos.le (by positivity : 0 ≤ C_f)
      hR μ₂.supp_nonneg hcell₂ hf_meas hf_quad
    have hKf_eq : ∀ x : ℝ, ∫ t, gaussPdf (t - x) * f t =
        (∫ t, gaussPdf (t - x) * Real.log (μ₁.q t)) - (∫ t, gaussPdf (t - x) * Real.log (μ₂.q t)) := by
      intro x
      have h1 := integrable_gaussPdf_mul_quad x C_log1 hClog1_pos.le μ₁.q_cont.measurable.log hquad₁
      have h2 := integrable_gaussPdf_mul_quad x C_log2 hClog2_pos.le μ₂.q_cont.measurable.log hquad₂
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp [f]; rw [Real.log_div (μ₁.q_pos t).ne' (μ₂.q_pos t).ne']; ring
    have hlhs1 : ∫ x, halflineCutoff R x * (∫ t, gaussPdf (t - x) * f t) ∂μ₁.μ ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      have hae_nn : ∀ᵐ x ∂μ₁.μ, 0 ≤ x := by
        rw [ae_iff]; convert μ₁.supp_nonneg using 2; ext x; simp
      filter_upwards [hae_nn, μ₁.kkt_ae_eq] with x hx h1
      rw [hKf_eq x]
      have h2 := μ₂.kkt_le x hx
      exact mul_nonpos_of_nonneg_of_nonpos (halflineCutoff_nonneg hR_pos x) (by linarith)
    have hlhs2 : 0 ≤ ∫ x, halflineCutoff R x * (∫ t, gaussPdf (t - x) * f t) ∂μ₂.μ := by
      refine integral_nonneg_of_ae ?_
      have hae_nn : ∀ᵐ x ∂μ₂.μ, 0 ≤ x := by
        rw [ae_iff]; convert μ₂.supp_nonneg using 2; ext x; simp
      filter_upwards [hae_nn, μ₂.kkt_ae_eq] with x hx h2
      rw [hKf_eq x]
      have h1 := μ₁.kkt_le x hx
      exact mul_nonneg (halflineCutoff_nonneg hR_pos x) (by linarith)
    have hcongr : (fun t : ℝ => halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂μ₁.μ) * f t -
        halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂μ₂.μ) * f t) =
        fun t => halflineCutoff R t * symKL (μ₁.q t) (μ₂.q t) := by
      ext t; rw [← μ₁.q_eq t, ← μ₂.q_eq t]; unfold symKL; dsimp [f]; ring
    have hint_sym : Integrable (fun t : ℝ => halflineCutoff R t * symKL (μ₁.q t) (μ₂.q t)) volume := by
      rw [← hcongr]; exact hm1.sub hm2
    have hint_Iic : IntegrableOn (fun t : ℝ => symKL (μ₁.q t) (μ₂.q t)) (Iic R) volume := by
      refine hint_sym.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Iic
      dsimp only; rw [halflineCutoff_eq_one_of_le ht, one_mul]
    have hmain_ge : ∫ t in Iic R, symKL (μ₁.q t) (μ₂.q t) ≤
        (∫ t, halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂μ₁.μ) * f t) -
        (∫ t, halflineCutoff R t * (∫ x, gaussPdf (t - x) ∂μ₂.μ) * f t) := by
      rw [← integral_sub hm1 hm2, hcongr]
      have h1 : ∫ t in Iic R, symKL (μ₁.q t) (μ₂.q t) =
          ∫ t in Iic R, halflineCutoff R t * symKL (μ₁.q t) (μ₂.q t) :=
        setIntegral_congr_fun measurableSet_Iic fun t ht => by
          rw [halflineCutoff_eq_one_of_le ht, one_mul]
      rw [h1]
      exact setIntegral_le_integral hint_sym (Eventually.of_forall fun t =>
        mul_nonneg (halflineCutoff_nonneg hR_pos t) (symKL_nonneg (μ₁.q_pos t) (μ₂.q_pos t)))
    have hf_03R : ∫ t in Icc (0 : ℝ) (3 * R), |f t| ≤ 2 * (C_g1 + C_g2) * Real.sqrt R := by
      let q₀ : ℝ → ℝ := fun t => Real.exp (-gaussEntropyH0) * stdGaussCdf t
      have hq0_pos : ∀ t : ℝ, 0 < q₀ t := fun t => mul_pos (Real.exp_pos _) (stdGaussCdf_pos t)
      have hint_gi : ∀ (μ : HalfLineKKTSol) (C_l : ℝ), 0 < C_l → (∀ t, |Real.log (μ.q t)| ≤ C_l * (1 + t ^ 2)) →
          IntegrableOn (fun t : ℝ => |Real.log (μ.q t / q₀ t)|) (Icc (0 : ℝ) (3 * R)) volume := by
        intro μ C_l hCl hq
        obtain ⟨C_Φ, _, hΦ_nn, hΦ_quad, _⟩ := neg_log_stdGaussCdf_bounds
        refine (integrableOn_const (C := (C_l + |gaussEntropyH0| + C_Φ) * (1 + (3 * R) ^ 2))
          (hs := measure_Icc_lt_top.ne)).mono'
          (continuous_abs.measurable.comp
            ((μ.q_cont.measurable.div (measurable_const.mul measurable_stdGaussCdf)).log)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        dsimp [q₀]
        rw [Real.log_div (μ.q_pos t).ne' (mul_pos (Real.exp_pos _) (stdGaussCdf_pos t)).ne',
          Real.log_mul (Real.exp_pos _).ne' (stdGaussCdf_pos t).ne', Real.log_exp]
        have h1 : |Real.log (μ.q t) - (-gaussEntropyH0 + Real.log (stdGaussCdf t))| ≤
            |Real.log (μ.q t)| + |gaussEntropyH0| + |-Real.log (stdGaussCdf t)| := by
          calc |Real.log (μ.q t) - (-gaussEntropyH0 + Real.log (stdGaussCdf t))|
              = |Real.log (μ.q t) + gaussEntropyH0 + (-Real.log (stdGaussCdf t))| := by congr 1; ring
            _ ≤ |Real.log (μ.q t) + gaussEntropyH0| + |-Real.log (stdGaussCdf t)| := abs_add_le _ _
            _ ≤ |Real.log (μ.q t)| + |gaussEntropyH0| + |-Real.log (stdGaussCdf t)| := by
                linarith [abs_add_le (Real.log (μ.q t)) gaussEntropyH0]
        rw [abs_of_nonneg (hΦ_nn t)] at h1
        have ht2 : t ^ 2 ≤ (3 * R) ^ 2 := by nlinarith [ht.1, ht.2]
        nlinarith [hq t, hΦ_quad t, abs_nonneg gaussEntropyH0]
      have hf_int : IntegrableOn (fun t : ℝ => |f t|) (Icc (0 : ℝ) (3 * R)) volume := by
        refine (integrableOn_const (C := C_f * (1 + (3 * R) ^ 2)) (hs := measure_Icc_lt_top.ne)).mono'
          (continuous_abs.measurable.comp hf_meas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have ht2 : t ^ 2 ≤ (3 * R) ^ 2 := by nlinarith [ht.1, ht.2]
        nlinarith [hf_quad t]
      have h1 : ∫ t in Icc (0 : ℝ) (3 * R), |f t| ≤
          ∫ t in Icc (0 : ℝ) (3 * R), (|Real.log (μ₁.q t / q₀ t)| + |Real.log (μ₂.q t / q₀ t)|) := by
        refine setIntegral_mono_on hf_int ((hint_gi μ₁ C_log1 hClog1_pos hquad₁).add
          (hint_gi μ₂ C_log2 hClog2_pos hquad₂)) measurableSet_Icc fun t _ => ?_
        dsimp [f]
        have hrew : Real.log (μ₁.q t / μ₂.q t) = Real.log (μ₁.q t / q₀ t) - Real.log (μ₂.q t / q₀ t) := by
          rw [Real.log_div (μ₁.q_pos t).ne' (μ₂.q_pos t).ne',
            Real.log_div (μ₁.q_pos t).ne' (hq0_pos t).ne',
            Real.log_div (μ₂.q_pos t).ne' (hq0_pos t).ne']; ring
        rw [hrew]; exact abs_sub _ _
      rw [integral_add (hint_gi μ₁ C_log1 hClog1_pos hquad₁) (hint_gi μ₂ C_log2 hClog2_pos hquad₂)] at h1
      have hrt1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
      linarith [hg1 hR, hg2 hR, mul_le_mul_of_nonneg_left hrt1 (add_nonneg hCg1_pos.le hCg2_pos.le)]
    have hcomm_bd : ∀ (σ : Measure ℝ) (C_σ : ℝ), 0 < C_σ →
        (∀ t : ℝ, |halflineCommutator σ R t| ≤ (C_σ / R) * Real.exp (-(distToCutoffZone R t) ^ 2 / 4)) →
        Integrable (fun t : ℝ => halflineCommutator σ R t * f t) volume →
        |∫ t, halflineCommutator σ R t * f t| ≤
          (C_σ / Real.sqrt R) * (2 * (C_g1 + C_g2) + 2 * C_f * I_tail) := by
      intro σ C_σ hCσ hE hint_E
      have h1 : |∫ t, halflineCommutator σ R t * f t| ≤ ∫ t, |halflineCommutator σ R t * f t| :=
        abs_integral_le_integral_abs
      have hsplit : ∫ t, |halflineCommutator σ R t * f t| =
          (∫ t in Iio (0 : ℝ), |halflineCommutator σ R t * f t|) +
          (∫ t in Icc (0 : ℝ) (3 * R), |halflineCommutator σ R t * f t|) +
          (∫ t in Ioi (3 * R), |halflineCommutator σ R t * f t|) := by
        have hA : (Iio (0 : ℝ)) ∪ (Icc (0 : ℝ) (3 * R)) = Iic (3 * R) := by
          ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
          constructor
          · rintro (h | ⟨_, h⟩) <;> linarith
          · intro h; rcases lt_or_ge t 0 with hlt | hge; exact Or.inl hlt; exact Or.inr ⟨hge, h⟩
        rw [← setIntegral_union (disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (mem_Icc.mp h2).1 (mem_Iio.mp h1)) measurableSet_Icc
          hint_E.abs.integrableOn hint_E.abs.integrableOn, hA,
          ← setIntegral_union (disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (mem_Iic.mp h1) (mem_Ioi.mp h2)) measurableSet_Ioi
          hint_E.abs.integrableOn hint_E.abs.integrableOn, Iic_union_Ioi, setIntegral_univ]
      obtain ⟨hleft, hright⟩ := halfline_commutator_tails_le hCσ (by positivity : 0 ≤ C_f) hR hE hf_quad hint_E
      have hf_03R_int : IntegrableOn (fun t : ℝ => |f t|) (Icc (0 : ℝ) (3 * R)) volume := by
        refine (integrableOn_const (C := C_f * (1 + (3 * R) ^ 2)) (hs := measure_Icc_lt_top.ne)).mono'
          (continuous_abs.measurable.comp hf_meas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have ht2 : t ^ 2 ≤ (3 * R) ^ 2 := by nlinarith [ht.1, ht.2]
        nlinarith [hf_quad t]
      have hmid : ∫ t in Icc (0 : ℝ) (3 * R), |halflineCommutator σ R t * f t| ≤
          (C_σ / Real.sqrt R) * (2 * (C_g1 + C_g2)) := by
        have hstep1 : ∫ t in Icc (0 : ℝ) (3 * R), |halflineCommutator σ R t * f t| ≤
            (C_σ / R) * ∫ t in Icc (0 : ℝ) (3 * R), |f t| := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on hint_E.abs.integrableOn (hf_03R_int.const_mul _)
            measurableSet_Icc fun t _ => ?_
          rw [abs_mul]
          have h2 : |halflineCommutator σ R t| ≤ C_σ / R := by
            have h3 := hE t
            have h4 : Real.exp (-(distToCutoffZone R t) ^ 2 / 4) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (distToCutoffZone R t)])
            nlinarith [div_nonneg hCσ.le hR_pos.le]
          exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        calc ∫ t in Icc (0 : ℝ) (3 * R), |halflineCommutator σ R t * f t|
            ≤ (C_σ / R) * (2 * (C_g1 + C_g2) * Real.sqrt R) :=
              hstep1.trans (mul_le_mul_of_nonneg_left hf_03R (by positivity))
          _ = (C_σ / Real.sqrt R) * (2 * (C_g1 + C_g2)) := by
              calc (C_σ / R) * (2 * (C_g1 + C_g2) * Real.sqrt R)
                  = (C_σ / (Real.sqrt R * Real.sqrt R)) * (2 * (C_g1 + C_g2) * Real.sqrt R) := by
                    rw [Real.mul_self_sqrt hR_pos.le]
                _ = (C_σ / Real.sqrt R) * (2 * (C_g1 + C_g2)) := by field_simp [hrtR_pos.ne']
      have hinv_le : C_σ / R ≤ C_σ / Real.sqrt R := by
        refine div_le_div_of_nonneg_left hCσ.le hrtR_pos ?_
        have hrt1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
        nlinarith [Real.mul_self_sqrt hR_pos.le]
      have hT : (C_σ / R) * C_f * I_tail ≤ (C_σ / Real.sqrt R) * C_f * I_tail :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le (by positivity)) hItail_nn
      linarith
    have hc_1 := hcomm_bd μ₁.μ C_σ1 hCσ1_pos (hcomm₁ hR) hc1
    have hc_2 := hcomm_bd μ₂.μ C_σ2 hCσ2_pos (hcomm₂ hR) hc2
    have h1 : (∫ t, halflineCommutator μ₁.μ R t * f t) ≥ -|∫ t, halflineCommutator μ₁.μ R t * f t| := neg_abs_le _
    have h2 : (∫ t, halflineCommutator μ₂.μ R t * f t) ≤ |∫ t, halflineCommutator μ₂.μ R t * f t| := le_abs_self _
    refine ⟨hint_Iic, ?_⟩
    have hsum_bd : (C_σ1 / Real.sqrt R) * (2 * (C_g1 + C_g2) + 2 * C_f * I_tail) +
        (C_σ2 / Real.sqrt R) * (2 * (C_g1 + C_g2) + 2 * C_f * I_tail) ≤ K_tot / Real.sqrt R := by
      rw [show (C_σ1 / Real.sqrt R) * (2 * (C_g1 + C_g2) + 2 * C_f * I_tail) +
          (C_σ2 / Real.sqrt R) * (2 * (C_g1 + C_g2) + 2 * C_f * I_tail) =
          ((C_σ1 + C_σ2) * (2 * (C_g1 + C_g2) + 2 * C_f * I_tail)) / Real.sqrt R by ring]
      exact div_le_div_of_nonneg_right (by dsimp [K_tot]; linarith) hrtR_pos.le
    linarith [hfub1, hfub2, hlhs1, hlhs2, hmain_ge, hc_1, hc_2, hsum_bd]
  refine halfline_kkt_uniqueness μ₁ μ₂ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact ⟨(hmain_est hR).1, K_tot / Real.sqrt R, (hmain_est hR).2⟩
  · intro ε hε
    filter_upwards [eventually_ge_atTop (max 1 ((K_tot / ε) ^ (2 : ℕ)))] with R hR
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR2 : (K_tot / ε) ^ (2 : ℕ) ≤ R := (le_max_right _ _).trans hR
    have hrt : K_tot / ε ≤ Real.sqrt R := by
      have h := Real.sqrt_le_sqrt hR2
      rwa [Real.sqrt_sq (by positivity)] at h
    have hdiv : K_tot / Real.sqrt R ≤ ε := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      rw [div_le_iff₀ hε] at hrt; linarith
    exact (hmain_est hR1).2.trans hdiv

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
