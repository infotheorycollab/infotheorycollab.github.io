import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.LindebergReplace2
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.GaussianInterp
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Comparison Tools for Lemma 1 (`lem:compare`, Step 3a)

This module provides the supporting infrastructure for Step 3 of Lemma 1:
1. Combined smooth comparison bound (`smooth_comparison_bound`, Steps 1 + 2).
2. Hermitian angle-grid projections `rotHerm θ B = (e^{iθ} B + e^{-iθ} Bᴴ)/2` and
   trace / contraction properties for `shiftMat` and `modShiftMat`.
3. Uniform angle-grid approximation (`angle_grid_approx`).
4. Exponential tail bounds for `normPeakSq` and `gaussPeakSq` (`prob_normPeakSq_gt_le`,
   `prob_ZField_sq_gt_le_two`, `prob_gaussPeakSq_gt_le`).
5. Layercake expectation identity (`expect_eq_integral_tail`) and continuity/integrability
   of `normPeakSq` and `gaussPeakSq`.
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 0. Small Finset / Measure Helpers -/

lemma zero_le_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

lemma le_fold_max_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∈ s) (f : α → ℝ) :
    f a ≤ s.fold max (0 : ℝ) f := by
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hmem)

lemma sum_union_le_sum {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_sum hf).trans (add_le_add (le_refl _) ih)

/-- Continuity of `normPeakSq` on `Fin N → ℂ`. -/
lemma continuous_normPeakSq (kind : SearchKind) (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (normPeakSq kind N U) := by
  unfold normPeakSq
  refine Continuous.div_const ?_ _
  have hterm : ∀ z : Fin N × Fin N, Continuous (fun s : Fin N → ℂ => ‖ambiguityVal kind N U z s‖ ^ 2) := by
    intro z
    have hq : Continuous (fun s : Fin N → ℂ => ambiguityVal kind N U z s) := by
      simp_rw [ambiguityVal_eq_quadForm]
      change Continuous (fun s : Fin N → ℂ => ∑ i : Fin N, star (s i) * ∑ j : Fin N, modShiftMat kind N U z i j * s j)
      have hsum : ∀ (S : Finset (Fin N)) (g : Fin N → (Fin N → ℂ) → ℂ),
          (∀ i ∈ S, Continuous (g i)) → Continuous (fun s => ∑ i ∈ S, g i s) := by
        intro S g hg; classical
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hg a (Finset.mem_insert_self a S)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
      exact hsum Finset.univ _ fun i _ =>
        (continuous_star.comp (continuous_apply i)).mul
          (hsum Finset.univ _ fun j _ => continuous_const.mul (continuous_apply j))
    exact (hq.norm).pow 2
  have : ∀ S : Finset (Fin N × Fin N),
      Continuous (fun s : Fin N → ℂ => S.fold max (0 : ℝ) fun z => ‖ambiguityVal kind N U z s‖ ^ 2) := by
    intro S; induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a S ha ih =>
      have heq : (fun s : Fin N → ℂ => (insert a S).fold max (0 : ℝ) fun z => ‖ambiguityVal kind N U z s‖ ^ 2) =
          fun s => max (‖ambiguityVal kind N U a s‖ ^ 2) (S.fold max (0 : ℝ) fun z => ‖ambiguityVal kind N U z s‖ ^ 2) :=
        funext fun s => Finset.fold_insert ha
      rw [heq]; exact (hterm a).max ih
  exact this (searchShifts kind N)

lemma payloadMeasure_real_eq_sum (μ : SymbolLaw) (N : ℕ)
    {S : Set (Fin N → ℂ)} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    (μ.payloadMeasure N).real S =
      ∑ s ∈ (μ.payloadSupp N).filter (fun s => s ∈ S), μ.payloadWeight N s := by
  rw [← integral_indicator_one hS, integral_payloadMeasure, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ S <;> simp [Set.indicator, hs]

lemma integrable_of_payloadMeasure (μ : SymbolLaw) (N : ℕ) {f : (Fin N → ℂ) → ℝ}
    (hf : Measurable f) : Integrable f (μ.payloadMeasure N) := by
  let M : ℝ := (μ.payloadSupp N).fold max (0 : ℝ) fun s => |f s|
  refine (integrable_const M).mono' hf.aestronglyMeasurable ?_
  have hmeas_supp : MeasurableSet (μ.payloadSupp N : Set (Fin N → ℂ)) := (μ.payloadSupp N).measurableSet
  have hsum_w : ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s = 1 := by
    have h := integral_payloadMeasure (μ := μ) (N := N) (fun _ => (1 : ℝ))
    simp only [integral_const, probReal_univ, one_smul, mul_one] at h
    exact h.symm
  have hprob : (μ.payloadMeasure N).real (μ.payloadSupp N : Set (Fin N → ℂ)) = 1 := by
    classical
    rw [payloadMeasure_real_eq_sum μ N hmeas_supp]
    have hfilt : (μ.payloadSupp N).filter (fun s => s ∈ (μ.payloadSupp N : Set (Fin N → ℂ))) = μ.payloadSupp N := by
      ext s; simp
    rw [hfilt]; exact hsum_w
  have hcompl_zero : (μ.payloadMeasure N) ((μ.payloadSupp N : Set (Fin N → ℂ))ᶜ) = 0 := by
    have h1 : (μ.payloadMeasure N).real ((μ.payloadSupp N : Set (Fin N → ℂ))ᶜ) = 0 := by
      rw [probReal_compl_eq_one_sub hmeas_supp, hprob, sub_self]
    have hfin := measure_ne_top (μ.payloadMeasure N) ((μ.payloadSupp N : Set (Fin N → ℂ))ᶜ)
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h1
    exact h1.resolve_right hfin
  have hae : ∀ᵐ s ∂(μ.payloadMeasure N), s ∈ (μ.payloadSupp N : Set (Fin N → ℂ)) :=
    ae_iff.mpr hcompl_zero
  filter_upwards [hae] with s hs
  rw [Real.norm_eq_abs]
  exact le_fold_max_of_mem (Finset.mem_coe.mp hs) (fun s => |f s|)

/-! ### 1. Combined Smooth Comparison Bound (Steps 1 + 2) -/

theorem smooth_comparison_bound {μ : SymbolLaw} {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (hH_herm : ∀ j, (H j).IsHermitian)
    (hH_tr : ∀ j, Matrix.trace (H j) = 0)
    (hH_op : ∀ j (v : Fin N → ℂ), ∑ i : Fin N, ‖((H j).mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    (u : ℝ) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    |(∫ s, psiCutoff u δ β
        (fun j => (Real.sqrt (N : ℝ))⁻¹ * (dotProduct (star s) ((H j).mulVec s)).re)
        ∂(μ.payloadMeasure N)) -
      (∫ ξ, psiCutoff u δ β (fun j => (ZField μ.energyVar N (H j) ξ).re) ∂(gaussMeasure N))| ≤
      lindebergConst μ * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) *
        (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) / Real.sqrt (N : ℝ) +
      (5 * (5040 / δ ^ 2 + 8 * β / δ) + 4) *
        Real.sqrt ((Real.log (2 * ((m : ℝ) ^ 2)) + 1) / (N : ℝ)) := by
  have h1 := lindeberg_smooth_diff (μ := μ) hN hm H hH_herm hH_tr hH_op u hδ hβ
  have h2 := gaussian_interp_smooth_diff hN hm μ.energyVar H hH_herm hH_op u hδ hβ
  calc |(∫ s, psiCutoff u δ β
            (fun j => (Real.sqrt (N : ℝ))⁻¹ * (dotProduct (star s) ((H j).mulVec s)).re)
            ∂(μ.payloadMeasure N)) -
          (∫ ξ, psiCutoff u δ β (fun j => (ZField μ.energyVar N (H j) ξ).re) ∂(gaussMeasure N))|
      = |((∫ s, psiCutoff u δ β
            (fun j => (Real.sqrt (N : ℝ))⁻¹ * (dotProduct (star s) ((H j).mulVec s)).re)
            ∂(μ.payloadMeasure N)) -
          (∫ ω, psiCutoff u δ β (gaussQuadForm μ.energyVar H ω) ∂(stdGaussPi (Fin N × Fin 3)))) +
         ((∫ ω, psiCutoff u δ β (gaussQuadForm μ.energyVar H ω) ∂(stdGaussPi (Fin N × Fin 3))) -
          (∫ ξ, psiCutoff u δ β (fun j => (ZField μ.energyVar N (H j) ξ).re) ∂(gaussMeasure N)))| := by
        ring_nf
    _ ≤ |(∫ s, psiCutoff u δ β
            (fun j => (Real.sqrt (N : ℝ))⁻¹ * (dotProduct (star s) ((H j).mulVec s)).re)
            ∂(μ.payloadMeasure N)) -
          (∫ ω, psiCutoff u δ β (gaussQuadForm μ.energyVar H ω) ∂(stdGaussPi (Fin N × Fin 3)))| +
        |(∫ ω, psiCutoff u δ β (gaussQuadForm μ.energyVar H ω) ∂(stdGaussPi (Fin N × Fin 3))) -
          (∫ ξ, psiCutoff u δ β (fun j => (ZField μ.energyVar N (H j) ξ).re) ∂(gaussMeasure N))| :=
        abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

/-! ### 2. Hermitian Angle-Grid Projections and Contraction Properties -/

/-- Hermitian projection `rotHerm θ B = (e^{iθ} B + e^{-iθ} Bᴴ) / 2`. -/
def rotHerm {N : ℕ} (θ : ℝ) (B : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (Complex.exp ((θ : ℂ) * Complex.I) • B + Complex.exp (-((θ : ℂ) * Complex.I)) • Bᴴ)

lemma rotHerm_isHermitian {N : ℕ} (θ : ℝ) (B : Matrix (Fin N) (Fin N) ℂ) :
    (rotHerm θ B).IsHermitian := by
  unfold rotHerm
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hexp1 : star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [mul_neg]
  have hexp2 : star (Complex.exp (-((θ : ℂ) * Complex.I))) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  rw [hhalf, hexp1, hexp2, add_comm]

lemma rotHerm_trace {N : ℕ} (θ : ℝ) {B : Matrix (Fin N) (Fin N) ℂ} (hB : Matrix.trace B = 0) :
    Matrix.trace (rotHerm θ B) = 0 := by
  unfold rotHerm
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_conjTranspose, hB, star_zero, smul_zero, smul_zero, add_zero, smul_zero]

lemma rotHerm_opNorm {N : ℕ} (θ : ℝ) {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : ∀ v : Fin N → ℂ, ∑ i : Fin N, ‖(B.mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    (hB' : ∀ v : Fin N → ℂ, ∑ i : Fin N, ‖(Bᴴ.mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖((rotHerm θ B).mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := by
  have hnorm1 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hnorm2 : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
    rw [show -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hpt : ∀ i : Fin N, ‖((rotHerm θ B).mulVec v) i‖ ^ 2 ≤
      (‖(B.mulVec v) i‖ ^ 2 + ‖(Bᴴ.mulVec v) i‖ ^ 2) / 2 := by
    intro i
    have hval : ((rotHerm θ B).mulVec v) i =
        (1 / 2 : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * (B.mulVec v) i +
          Complex.exp (-((θ : ℂ) * Complex.I)) * (Bᴴ.mulVec v) i) := by
      unfold rotHerm
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      simp [Pi.smul_apply, Pi.add_apply]
    rw [hval, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    have htri : ‖Complex.exp ((θ : ℂ) * Complex.I) * (B.mulVec v) i +
        Complex.exp (-((θ : ℂ) * Complex.I)) * (Bᴴ.mulVec v) i‖ ≤
        ‖(B.mulVec v) i‖ + ‖(Bᴴ.mulVec v) i‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hnorm1, hnorm2, one_mul, one_mul]
    have hnn1 : 0 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * (B.mulVec v) i +
        Complex.exp (-((θ : ℂ) * Complex.I)) * (Bᴴ.mulVec v) i‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖(B.mulVec v) i‖ := norm_nonneg _
    have hnn3 : 0 ≤ ‖(Bᴴ.mulVec v) i‖ := norm_nonneg _
    have hsq := sq_le_sq' (by linarith) htri
    nlinarith [sq_nonneg (‖(B.mulVec v) i‖ - ‖(Bᴴ.mulVec v) i‖)]
  calc ∑ i : Fin N, ‖((rotHerm θ B).mulVec v) i‖ ^ 2
      ≤ ∑ i : Fin N, (‖(B.mulVec v) i‖ ^ 2 + ‖(Bᴴ.mulVec v) i‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = ((∑ i : Fin N, ‖(B.mulVec v) i‖ ^ 2) + (∑ i : Fin N, ‖(Bᴴ.mulVec v) i‖ ^ 2)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ ((∑ i : Fin N, ‖v i‖ ^ 2) + (∑ i : Fin N, ‖v i‖ ^ 2)) / 2 := by
        linarith [hB v, hB' v]
    _ = ∑ i : Fin N, ‖v i‖ ^ 2 := by ring

lemma rotHerm_quadForm_re {N : ℕ} (θ : ℝ) (B : Matrix (Fin N) (Fin N) ℂ) (s : Fin N → ℂ) :
    (dotProduct (star s) ((rotHerm θ B).mulVec s)).re =
      (Complex.exp ((θ : ℂ) * Complex.I) * dotProduct (star s) (B.mulVec s)).re := by
  have hconj : dotProduct (star s) (Bᴴ.mulVec s) = star (dotProduct (star s) (B.mulVec s)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul',
      Pi.star_apply, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hexp : Complex.exp (-((θ : ℂ) * Complex.I)) = star (Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [mul_neg]
  unfold rotHerm
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, hconj, hexp]
  simp only [smul_eq_mul, Complex.star_def, Complex.mul_re, Complex.add_re,
    Complex.conj_re, Complex.conj_im]
  norm_num; ring

lemma rotHerm_ZField_re {N : ℕ} (v : ℝ) (θ : ℝ) (B : Matrix (Fin N) (Fin N) ℂ) (ξ : GaussOmega N) :
    (ZField v N (rotHerm θ B) ξ).re =
      (Complex.exp ((θ : ℂ) * Complex.I) * ZField v N B ξ).re := by
  have hZ_conj : ZField v N Bᴴ ξ = star (ZField v N B ξ) := by
    unfold ZField
    rw [Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    congr 1
    congr 1
    · have hgH : (gOffMatrix N ξ)ᴴ = gOffMatrix N ξ := by
        ext i j
        simp only [Matrix.conjTranspose_apply, gOffMatrix, Matrix.of_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hne : ¬ j < i := not_lt.mpr hij.le
          have hne' : j ≠ i := hij.ne'
          simp only [hij, hne, hne', ↓reduceIte, Complex.star_def, map_div₀, map_sub, map_mul,
            Complex.conj_ofReal, Complex.conj_I]
          ring
        · simp
        · have hne : ¬ i < j := not_lt.mpr hji.le
          have hne' : i ≠ j := hji.ne'
          simp only [hji, hne, hne', ↓reduceIte, Complex.star_def, map_div₀, map_add, map_mul,
            Complex.conj_ofReal, Complex.conj_I]
          ring
      have htr : Matrix.trace (gOffMatrix N ξ * Bᴴ) = star (Matrix.trace (gOffMatrix N ξ * B)) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hgH, Matrix.trace_mul_comm]
      simpa [Complex.star_def] using htr
    · rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Matrix.conjTranspose_apply, Complex.conj_ofReal, Complex.star_def]
  have hZ_lin : ∀ (c₁ c₂ : ℂ) (A₁ A₂ : Matrix (Fin N) (Fin N) ℂ),
      ZField v N (c₁ • A₁ + c₂ • A₂) ξ = c₁ * ZField v N A₁ ξ + c₂ * ZField v N A₂ ξ := by
    intro c₁ c₂ A₁ A₂
    unfold ZField
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul]
    have hdiag : ∑ i : Fin N, (ξ (Sum.inr (Sum.inr (Sum.inl i))) : ℂ) * (c₁ • A₁ + c₂ • A₂) i i =
        c₁ * (∑ i : Fin N, (ξ (Sum.inr (Sum.inr (Sum.inl i))) : ℂ) * A₁ i i) +
        c₂ * (∑ i : Fin N, (ξ (Sum.inr (Sum.inr (Sum.inl i))) : ℂ) * A₂ i i) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiag]; simp only [smul_eq_mul]; ring
  have hexp : Complex.exp (-((θ : ℂ) * Complex.I)) = star (Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [mul_neg]
  unfold rotHerm
  have h1 : ZField v N ((1 / 2 : ℂ) • (Complex.exp ((θ : ℂ) * Complex.I) • B +
      Complex.exp (-((θ : ℂ) * Complex.I)) • Bᴴ)) ξ =
      (1 / 2 : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * ZField v N B ξ +
        star (Complex.exp ((θ : ℂ) * Complex.I)) * star (ZField v N B ξ)) := by
    have hadd := hZ_lin (1 / 2 : ℂ) 0 (Complex.exp ((θ : ℂ) * Complex.I) • B +
      Complex.exp (-((θ : ℂ) * Complex.I)) • Bᴴ) 0
    simp only [zero_smul, add_zero, zero_mul] at hadd
    rw [hadd, hZ_lin, hZ_conj, hexp]
  rw [h1]
  simp only [Complex.star_def, Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.conj_im]
  norm_num; ring

/-! ### 3. Shift Matrix Trace and Contraction Properties -/

lemma shiftMat_trace_zero {N : ℕ} (kind : SearchKind) {z : Fin N × Fin N}
    (hz : z ∈ searchShifts kind N) :
    Matrix.trace (shiftMat kind N z) = 0 := by
  cases kind with
  | periodicRanging =>
    have h1 : z.1.val ≠ 0 := (Finset.mem_filter.mp hz).2.1
    simp only [shiftMat, cyclicShiftMat, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : (i.val + z.1.val) % N ≠ i.val := by
      intro heq
      have h1lt : z.1.val < N := z.1.isLt
      have hilt : i.val < N := i.isLt
      by_cases hlt : i.val + z.1.val < N
      · rw [Nat.mod_eq_of_lt hlt] at heq; omega
      · have hsub : (i.val + z.1.val) % N = i.val + z.1.val - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    simp [hne]
  | aperiodicRanging =>
    have h1 : z.1.val ≠ 0 := (Finset.mem_filter.mp hz).2.1
    simp only [shiftMat, aperiodicShiftMat, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : i.val + z.1.val ≠ i.val := by omega
    simp [hne, h1]
  | jointPeriodic =>
    have h12 : z.1.val ≠ 0 ∨ z.2.val ≠ 0 := (Finset.mem_filter.mp hz).2
    by_cases hk : z.1.val ≠ 0
    · simp only [shiftMat, cyclicShiftMat, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (i.val + z.1.val) % N ≠ i.val := by
        intro heq
        have h1lt : z.1.val < N := z.1.isLt
        have hilt : i.val < N := i.isLt
        by_cases hlt : i.val + z.1.val < N
        · rw [Nat.mod_eq_of_lt hlt] at heq; omega
        · have hsub : (i.val + z.1.val) % N = i.val + z.1.val - N := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      simp [hne]
    · push Not at hk
      have hl : z.2.val ≠ 0 := h12.resolve_left (by simp [hk])
      have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) z.2.isLt
      simp only [shiftMat, cyclicShiftMat, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, hk,
        add_zero]
      have hmod : ∀ i : Fin N, i.val % N = i.val := fun i => Nat.mod_eq_of_lt i.isLt
      simp only [hmod, ↓reduceIte]
      let ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (z.2.val : ℂ) / (N : ℂ))
      have hω_pow : ∀ i : Fin N,
          Complex.exp (-2 * Real.pi * Complex.I * (z.2.val : ℂ) * (i.val : ℂ) / (N : ℂ)) =
          ω ^ i.val := by
        intro i
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      simp_rw [hω_pow]
      have hsum : ∑ i : Fin N, ω ^ i.val = ∑ i ∈ Finset.range N, ω ^ i := Fin.sum_univ_eq_sum_range _ N
      rw [hsum]
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk_eq⟩ := h1
        have hre : -((z.2.val : ℝ) / (N : ℝ)) = (k : ℝ) := by
          have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have heq : -((z.2.val : ℂ) / (N : ℂ)) = (k : ℂ) := by
            apply mul_left_cancel₀ h2pi
            calc 2 * Real.pi * Complex.I * -((z.2.val : ℂ) / (N : ℂ))
                = -2 * Real.pi * Complex.I * (z.2.val : ℂ) / (N : ℂ) := by ring
              _ = k * (2 * Real.pi * Complex.I) := hk_eq
              _ = 2 * Real.pi * Complex.I * k := by ring
          have := congrArg Complex.re heq
          simpa [Complex.div_ofReal_re] using this
        have hlt1 : (z.2.val : ℝ) / (N : ℝ) < 1 :=
          (div_lt_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_lt.mpr z.2.isLt)
        have hgt0 : 0 < (z.2.val : ℝ) / (N : ℝ) :=
          div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)) (Nat.cast_pos.mpr hN)
        have hk0 : (k : ℝ) < 0 := by linarith
        have hk1 : (-1 : ℝ) < (k : ℝ) := by linarith
        have hk_neg : k < (0 : ℤ) := by exact_mod_cast hk0
        have hk_gt : (-1 : ℤ) < k := by exact_mod_cast hk1
        omega
      have hωN : ω ^ N = 1 := by
        rw [← Complex.exp_nat_mul]
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have heq : (N : ℂ) * (-2 * Real.pi * Complex.I * (z.2.val : ℂ) / (N : ℂ)) =
            ((-z.2.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hNne]
        rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I (-z.2.val : ℤ)
      have hgeom := geom_sum_mul ω N
      rw [hωN, sub_self] at hgeom
      exact mul_right_cancel₀ (sub_ne_zero.mpr hω_ne1) (by simpa using hgeom)

lemma modShiftMat_trace_zero {N : ℕ} (kind : SearchKind) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {z : Fin N × Fin N} (hz : z ∈ searchShifts kind N) :
    Matrix.trace (modShiftMat kind N U z) = 0 := by
  have hUU : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU; rwa [Matrix.star_eq_conjTranspose] at h
  unfold modShiftMat
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  exact shiftMat_trace_zero kind hz

lemma shiftMat_opNorm_le {N : ℕ} (kind : SearchKind) (z : Fin N × Fin N) (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖((shiftMat kind N z).mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := by
  cases kind with
  | periodicRanging | jointPeriodic =>
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) z.1.isLt
    let e : Fin N ≃ Fin N :=
      { toFun := fun i => ⟨(i.val + z.1.val) % N, Nat.mod_lt _ hN⟩
        invFun := fun j => ⟨(j.val + (N - z.1.val)) % N, Nat.mod_lt _ hN⟩
        left_inv := fun i => Fin.ext <| by
          dsimp
          rw [Nat.mod_add_mod, show i.val + z.1.val + (N - z.1.val) = i.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun j => Fin.ext <| by
          dsimp
          rw [Nat.mod_add_mod, show j.val + (N - z.1.val) + z.1.val = j.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
    have hrow : ∀ i : Fin N, ‖((cyclicShiftMat N z.1 z.2).mulVec v) i‖ ^ 2 = ‖v (e i)‖ ^ 2 := by
      intro i
      simp only [Matrix.mulVec, dotProduct, cyclicShiftMat, Matrix.of_apply]
      rw [Finset.sum_eq_single (e i)]
      · have hval : (i.val + z.1.val) % N = (e i).val := rfl
        simp only [hval, ↓reduceIte, norm_mul]
        have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (z.2.val : ℂ) * ((e i).val : ℂ) / (N : ℂ))‖ = 1 := by
          rw [show -2 * Real.pi * Complex.I * (z.2.val : ℂ) * ((e i).val : ℂ) / (N : ℂ) =
            ((-2 * Real.pi * (z.2.val : ℝ) * ((e i).val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp, one_mul]
      · intro j _ hje
        have hne : (i.val + z.1.val) % N ≠ j.val := fun h => hje (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [shiftMat]
    simp_rw [hrow]
    exact le_of_eq (Equiv.sum_comp e fun j => ‖v j‖ ^ 2)
  | aperiodicRanging =>
    have hrow : ∀ i : Fin N, ‖((aperiodicShiftMat N z.1).mulVec v) i‖ ^ 2 =
        if h : i.val + z.1.val < N then ‖v ⟨i.val + z.1.val, h⟩‖ ^ 2 else 0 := by
      intro i
      simp only [Matrix.mulVec, dotProduct, aperiodicShiftMat, Matrix.of_apply]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨i.val + z.1.val, h⟩]
        · simp
        · intro j _ hje
          have hne : i.val + z.1.val ≠ j.val := fun heq => hje (Fin.ext heq.symm)
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hzero : ∀ j : Fin N, (if i.val + z.1.val = j.val then (1 : ℂ) else 0) * v j = 0 := by
          intro j; have hne : i.val + z.1.val ≠ j.val := by omega
          simp [hne]
        simp only [hzero, Finset.sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
    simp only [shiftMat]
    simp_rw [hrow]
    let f : Fin N → Fin N := fun i => if h : i.val + z.1.val < N then ⟨i.val + z.1.val, h⟩ else i
    have hinj : Set.InjOn f (Finset.univ.filter (fun i : Fin N => i.val + z.1.val < N) : Set (Fin N)) := by
      intro a ha b hb hab
      have ha' : a.val + z.1.val < N := (Finset.mem_filter.mp ha).2
      have hb' : b.val + z.1.val < N := (Finset.mem_filter.mp hb).2
      simp only [f, dite_eq_left_iff, not_lt] at hab
      have hfa : (if h : a.val + z.1.val < N then (⟨a.val + z.1.val, h⟩ : Fin N) else a) = ⟨a.val + z.1.val, ha'⟩ :=
        dif_pos ha'
      have hfb : (if h : b.val + z.1.val < N then (⟨b.val + z.1.val, h⟩ : Fin N) else b) = ⟨b.val + z.1.val, hb'⟩ :=
        dif_pos hb'
      -- Direct Fin.ext:
      have hval : (f a).val = (f b).val := congrArg Fin.val hab
      have hva : (f a).val = a.val + z.1.val := by simp [f, ha']
      have hvb : (f b).val = b.val + z.1.val := by simp [f, hb']
      exact Fin.ext (by omega)
    have hsum : ∑ i : Fin N, (if h : i.val + z.1.val < N then ‖v ⟨i.val + z.1.val, h⟩‖ ^ 2 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val + z.1.val < N), ‖v (f i)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h <;> simp [f, h]
    rw [hsum]
    have himg : ∑ j ∈ (Finset.univ.filter (fun i : Fin N => i.val + z.1.val < N)).image f, ‖v j‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val + z.1.val < N), ‖v (f i)‖ ^ 2 :=
      Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

lemma shiftMat_conjTranspose_opNorm_le {N : ℕ} (kind : SearchKind) (z : Fin N × Fin N)
    (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖((shiftMat kind N z)ᴴ.mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := by
  cases kind with
  | periodicRanging | jointPeriodic =>
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) z.1.isLt
    let e : Fin N ≃ Fin N :=
      { toFun := fun i => ⟨(i.val + (N - z.1.val)) % N, Nat.mod_lt _ hN⟩
        invFun := fun j => ⟨(j.val + z.1.val) % N, Nat.mod_lt _ hN⟩
        left_inv := fun i => Fin.ext <| by
          dsimp
          rw [Nat.mod_add_mod, show i.val + (N - z.1.val) + z.1.val = i.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun j => Fin.ext <| by
          dsimp
          rw [Nat.mod_add_mod, show j.val + z.1.val + (N - z.1.val) = j.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
    have hrow : ∀ i : Fin N, ‖((cyclicShiftMat N z.1 z.2)ᴴ.mulVec v) i‖ ^ 2 = ‖v (e i)‖ ^ 2 := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, cyclicShiftMat, Matrix.of_apply]
      rw [Finset.sum_eq_single (e i)]
      · have hval : ((e i).val + z.1.val) % N = i.val := by
          have := e.left_inv i
          exact congrArg Fin.val this
        simp only [hval, ↓reduceIte, norm_mul, norm_star]
        have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (z.2.val : ℂ) * (i.val : ℂ) / (N : ℂ))‖ = 1 := by
          rw [show -2 * Real.pi * Complex.I * (z.2.val : ℂ) * (i.val : ℂ) / (N : ℂ) =
            ((-2 * Real.pi * (z.2.val : ℝ) * (i.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp, one_mul]
      · intro j _ hje
        have hne : (j.val + z.1.val) % N ≠ i.val := by
          intro heq
          apply hje
          have : e.symm j = i := Fin.ext heq
          exact (e.symm_apply_eq.mp this)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [shiftMat]
    simp_rw [hrow]
    exact le_of_eq (Equiv.sum_comp e fun j => ‖v j‖ ^ 2)
  | aperiodicRanging =>
    have hrow : ∀ i : Fin N, ‖((aperiodicShiftMat N z.1)ᴴ.mulVec v) i‖ ^ 2 =
        if h : z.1.val ≤ i.val then ‖v ⟨i.val - z.1.val, by omega⟩‖ ^ 2 else 0 := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, aperiodicShiftMat, Matrix.of_apply]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨i.val - z.1.val, by omega⟩]
        · have heq : i.val - z.1.val + z.1.val = i.val := Nat.sub_add_cancel h
          simp [heq]
        · intro j _ hje
          have hne : j.val + z.1.val ≠ i.val := fun heq =>
            hje (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hzero : ∀ j : Fin N, star (if j.val + z.1.val = i.val then (1 : ℂ) else 0) * v j = 0 := by
          intro j; have hne : j.val + z.1.val ≠ i.val := by omega
          simp [hne]
        simp only [hzero, Finset.sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
    simp only [shiftMat]
    simp_rw [hrow]
    let f : Fin N → Fin N := fun i => if h : z.1.val ≤ i.val then ⟨i.val - z.1.val, by omega⟩ else i
    have hinj : Set.InjOn f (Finset.univ.filter (fun i : Fin N => z.1.val ≤ i.val) : Set (Fin N)) := by
      intro a ha b hb hab
      have ha' : z.1.val ≤ a.val := (Finset.mem_filter.mp ha).2
      have hb' : z.1.val ≤ b.val := (Finset.mem_filter.mp hb).2
      have hval : (f a).val = (f b).val := congrArg Fin.val hab
      have hva : (f a).val = a.val - z.1.val := by dsimp [f]; rw [dif_pos ha']
      have hvb : (f b).val = b.val - z.1.val := by dsimp [f]; rw [dif_pos hb']
      exact Fin.ext (by omega)
    have hsum : ∑ i : Fin N, (if h : z.1.val ≤ i.val then ‖v ⟨i.val - z.1.val, by omega⟩‖ ^ 2 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => z.1.val ≤ i.val), ‖v (f i)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · have hfi : f i = ⟨i.val - z.1.val, by omega⟩ := by dsimp [f]; rw [dif_pos h]
        rw [hfi]
      · rfl
    rw [hsum]
    have himg : ∑ j ∈ (Finset.univ.filter (fun i : Fin N => z.1.val ≤ i.val)).image f, ‖v j‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => z.1.val ≤ i.val), ‖v (f i)‖ ^ 2 :=
      Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

lemma unitary_preserves_l2 {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖(U.mulVec v) i‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  have hU_mul : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU; rwa [Matrix.star_eq_conjTranspose] at h
  have hre : (dotProduct (star (U.mulVec v)) (U.mulVec v)).re =
      (dotProduct (star v) v).re := by
    have heq : dotProduct (star (U.mulVec v)) (U.mulVec v) = dotProduct (star v) v := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_mul, Matrix.vecMul_one]
    rw [heq]
  have hnorm : ∀ w : Fin N → ℂ, (dotProduct (star w) w).re = ∑ i : Fin N, ‖w i‖ ^ 2 := by
    intro w
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hnorm (U.mulVec v), ← hnorm v, hre]

lemma modShiftMat_opNorm_le {N : ℕ} (kind : SearchKind) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (z : Fin N × Fin N) (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖((modShiftMat kind N U z).mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      have h := Matrix.mem_unitaryGroup_iff'.mp hU; rwa [Matrix.star_eq_conjTranspose] at h)
  unfold modShiftMat
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, unitary_preserves_l2 hU', ← Matrix.mulVec_mulVec]
  calc ∑ i : Fin N, ‖((shiftMat kind N z).mulVec (U.mulVec v)) i‖ ^ 2
      ≤ ∑ i : Fin N, ‖(U.mulVec v) i‖ ^ 2 := shiftMat_opNorm_le kind z (U.mulVec v)
    _ = ∑ i : Fin N, ‖v i‖ ^ 2 := unitary_preserves_l2 hU v

lemma modShiftMat_conjTranspose_opNorm_le {N : ℕ} (kind : SearchKind) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (z : Fin N × Fin N) (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖((modShiftMat kind N U z)ᴴ.mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      have h := Matrix.mem_unitaryGroup_iff'.mp hU; rwa [Matrix.star_eq_conjTranspose] at h)
  unfold modShiftMat
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mulVec_mulVec, unitary_preserves_l2 hU', ← Matrix.mulVec_mulVec]
  calc ∑ i : Fin N, ‖((shiftMat kind N z)ᴴ.mulVec (U.mulVec v)) i‖ ^ 2
      ≤ ∑ i : Fin N, ‖(U.mulVec v) i‖ ^ 2 := shiftMat_conjTranspose_opNorm_le kind z (U.mulVec v)
    _ = ∑ i : Fin N, ‖v i‖ ^ 2 := unitary_preserves_l2 hU v

/-! ### 4. Uniform Angle-Grid Approximation -/

/-- Uniform angle grid of `K` angles approximates `‖w‖` within a factor `cos(π / K)`. -/
lemma angle_grid_approx {K : ℕ} (hK : 0 < K) (w : ℂ) :
    ∃ r : Fin K,
      Real.cos (Real.pi / (K : ℝ)) * ‖w‖ ≤
        (Complex.exp ((((2 * Real.pi * (r.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I)) * w).re := by
  by_cases hw : w = 0
  · subst hw; exact ⟨⟨0, hK⟩, by simp⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let φ : ℝ := -Complex.arg w
  let x : ℝ := (K : ℝ) * φ / (2 * Real.pi)
  let m : ℤ := round x
  have hxm : |x - (m : ℝ)| ≤ 1 / 2 := abs_sub_round x
  let rNat : ℕ := (m % (K : ℤ)).toNat
  have hr_lt : rNat < K := by
    have hKposZ : (0 : ℤ) < (K : ℤ) := Int.natCast_pos.mpr hK
    have hnn : 0 ≤ m % (K : ℤ) := Int.emod_nonneg m hKposZ.ne'
    have hlt : m % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos m hKposZ
    omega
  refine ⟨⟨rNat, hr_lt⟩, ?_⟩
  let θ : ℝ := 2 * Real.pi * (rNat : ℝ) / (K : ℝ)
  have hre : (Complex.exp (((θ : ℂ) * Complex.I)) * w).re =
      ‖w‖ * Real.cos (θ + Complex.arg w) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    have hmul : Complex.exp ((θ : ℂ) * Complex.I) * (↑‖w‖ * Complex.exp (↑(Complex.arg w) * Complex.I)) =
        ↑‖w‖ * Complex.exp (↑(θ + Complex.arg w) * Complex.I) := by
      rw [← mul_assoc, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)) (↑‖w‖), mul_assoc,
          ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hre, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
  let q : ℤ := m / (K : ℤ)
  have hm_eq : (m : ℝ) = (rNat : ℝ) + (q : ℝ) * (K : ℝ) := by
    have hKposZ : (0 : ℤ) < (K : ℤ) := Int.natCast_pos.mpr hK
    have hnn : 0 ≤ m % (K : ℤ) := Int.emod_nonneg m hKposZ.ne'
    have heqZ : m = m % (K : ℤ) + (m / (K : ℤ)) * (K : ℤ) := by
      have := Int.emod_add_mul_ediv m (K : ℤ); linarith
    have hrZ : (rNat : ℤ) = m % (K : ℤ) := Int.toNat_of_nonneg hnn
    have : (m : ℝ) = ((rNat : ℤ) : ℝ) + ((q : ℤ) : ℝ) * ((K : ℤ) : ℝ) := by
      exact_mod_cast (by rw [hrZ]; exact heqZ : m = (rNat : ℤ) + q * (K : ℤ))
    simpa using this
  have hshift : θ + Complex.arg w = 2 * Real.pi * ((m : ℝ) - x) / (K : ℝ) - (q : ℝ) * (2 * Real.pi) := by
    dsimp [θ, x, φ]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [hm_eq]
    field_simp [hKpos.ne', h2pi]
    ring
  rw [hshift, Real.cos_sub_int_mul_two_pi]
  let δ : ℝ := 2 * Real.pi * ((m : ℝ) - x) / (K : ℝ)
  have hδ_abs : |δ| ≤ Real.pi / (K : ℝ) := by
    dsimp [δ]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hKpos,
        abs_sub_comm]
    calc 2 * Real.pi * |x - (m : ℝ)| / (K : ℝ)
        ≤ 2 * Real.pi * (1 / 2) / (K : ℝ) := by gcongr
      _ = Real.pi / (K : ℝ) := by ring
  rw [← Real.cos_abs δ]
  refine Real.antitoneOn_cos ?_ ?_ hδ_abs
  · exact ⟨abs_nonneg δ, hδ_abs.trans (div_le_self Real.pi_pos.le (Nat.one_le_cast.mpr hK))⟩
  · exact ⟨by positivity, div_le_self Real.pi_pos.le (Nat.one_le_cast.mpr hK)⟩

lemma rotHerm_re_le_norm (θ : ℝ) (w : ℂ) :
    (Complex.exp ((θ : ℂ) * Complex.I) * w).re ≤ ‖w‖ := by
  calc (Complex.exp ((θ : ℂ) * Complex.I) * w).re
      ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * w‖ := Complex.re_le_norm _
    _ = ‖w‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith

/-! ### 5. Exponential Tail Bounds for `M` and `M_Z` -/

lemma prob_normPeakSq_gt_le {μ : SymbolLaw} {N : ℕ} (hN : 0 < N)
    (kind : SearchKind) {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {u : ℝ} (hu : 0 ≤ u) :
    (μ.payloadMeasure N).real {s | normPeakSq kind N U s > u} ≤
      8 * ((N : ℝ) ^ 2) * Real.exp (-u / (256 * (μ.maxModulus ^ 2 + 1) ^ 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  classical
  have hms_gt : MeasurableSet {s : Fin N → ℂ | normPeakSq kind N U s > u} :=
    isOpen_lt continuous_const (continuous_normPeakSq kind N U) |>.measurableSet
  rw [payloadMeasure_real_eq_sum μ N hms_gt]
  let t : ℝ := Real.sqrt (u / 2)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hsub : (μ.payloadSupp N).filter (fun s => normPeakSq kind N U s > u) ⊆
      (searchShifts kind N).biUnion fun z =>
        ((μ.payloadSupp N).filter (fun s =>
          |(dotProduct (star s) ((rotHerm 0 (modShiftMat kind N U z)).mulVec s)).re| /
            Real.sqrt (N : ℝ) > t)) ∪
        ((μ.payloadSupp N).filter (fun s =>
          |(dotProduct (star s) ((rotHerm (-Real.pi / 2) (modShiftMat kind N U z)).mulVec s)).re| /
            Real.sqrt (N : ℝ) > t)) := by
    intro s hs
    have ⟨hs_supp, hs_gt⟩ := Finset.mem_filter.mp hs
    have hfold_gt : (searchShifts kind N).fold max (0 : ℝ) (fun z => ‖ambiguityVal kind N U z s‖ ^ 2) >
        u * (N : ℝ) := by
      unfold normPeakSq at hs_gt
      exact (lt_div_iff₀ hNpos).mp hs_gt
    have hex : ∃ z ∈ searchShifts kind N, ‖ambiguityVal kind N U z s‖ ^ 2 > u * (N : ℝ) := by
      by_contra hno
      push Not at hno
      have hle : (searchShifts kind N).fold max (0 : ℝ) (fun z => ‖ambiguityVal kind N U z s‖ ^ 2) ≤
          u * (N : ℝ) :=
        (Finset.fold_max_le _).mpr ⟨mul_nonneg hu hNpos.le, hno⟩
      linarith
    obtain ⟨z, hz, hz_gt⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨z, hz, ?_⟩
    have hsq : ‖ambiguityVal kind N U z s‖ ^ 2 =
        (ambiguityVal kind N U z s).re ^ 2 + (ambiguityVal kind N U z s).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hre_eq : (dotProduct (star s) ((rotHerm 0 (modShiftMat kind N U z)).mulVec s)).re =
        (ambiguityVal kind N U z s).re := by
      rw [rotHerm_quadForm_re, ambiguityVal_eq_quadForm]; simp
    have him_eq : (dotProduct (star s) ((rotHerm (-Real.pi / 2) (modShiftMat kind N U z)).mulVec s)).re =
        (ambiguityVal kind N U z s).im := by
      rw [rotHerm_quadForm_re, ambiguityVal_eq_quadForm]
      have hexp : Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
        rw [Complex.exp_mul_I]
        have h1 : ((-Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.cos_neg, Complex.sin_neg]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [hexp]; simp
    have hor : (ambiguityVal kind N U z s).re ^ 2 > (u / 2) * (N : ℝ) ∨
        (ambiguityVal kind N U z s).im ^ 2 > (u / 2) * (N : ℝ) := by
      by_contra hboth; push Not at hboth; linarith
    rcases hor with hre_gt | him_gt
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs_supp, ?_⟩)
      rw [hre_eq, gt_iff_lt, lt_div_iff₀ hsqrtN_pos]
      have h1 : t * Real.sqrt (N : ℝ) = Real.sqrt ((u / 2) * (N : ℝ)) :=
        (Real.sqrt_mul (by positivity) (N : ℝ)).symm
      rw [h1]
      have habs_pos : 0 < |(ambiguityVal kind N U z s).re| := by
        have hpos : 0 < (ambiguityVal kind N U z s).re ^ 2 := lt_of_le_of_lt (by positivity) hre_gt
        exact abs_pos.mpr (sq_pos_iff.mp hpos)
      exact (Real.sqrt_lt' habs_pos).mpr (by simpa [sq_abs] using hre_gt)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs_supp, ?_⟩)
      rw [him_eq, gt_iff_lt, lt_div_iff₀ hsqrtN_pos]
      have h1 : t * Real.sqrt (N : ℝ) = Real.sqrt ((u / 2) * (N : ℝ)) :=
        (Real.sqrt_mul (by positivity) (N : ℝ)).symm
      rw [h1]
      have habs_pos : 0 < |(ambiguityVal kind N U z s).im| := by
        have hpos : 0 < (ambiguityVal kind N U z s).im ^ 2 := lt_of_le_of_lt (by positivity) him_gt
        exact abs_pos.mpr (sq_pos_iff.mp hpos)
      exact (Real.sqrt_lt' habs_pos).mpr (by simpa [sq_abs] using him_gt)
  have hw_nn : ∀ s, 0 ≤ μ.payloadWeight N s := fun s =>
    Finset.prod_nonneg fun i _ => μ.weight_nonneg _
  have hcard : ((searchShifts kind N).card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : (searchShifts kind N).card ≤ Fintype.card (Fin N × Fin N) :=
      Finset.card_le_univ _
    have h2 : Fintype.card (Fin N × Fin N) = N * N := by simp
    exact_mod_cast (by rw [sq]; exact h1.trans_eq h2 : (searchShifts kind N).card ≤ N ^ 2)
  calc ∑ s ∈ (μ.payloadSupp N).filter (fun s => normPeakSq kind N U s > u), μ.payloadWeight N s
      ≤ ∑ z ∈ searchShifts kind N,
          ((∑ s ∈ (μ.payloadSupp N).filter (fun s =>
              |(dotProduct (star s) ((rotHerm 0 (modShiftMat kind N U z)).mulVec s)).re| /
                Real.sqrt (N : ℝ) > t), μ.payloadWeight N s) +
           (∑ s ∈ (μ.payloadSupp N).filter (fun s =>
              |(dotProduct (star s) ((rotHerm (-Real.pi / 2) (modShiftMat kind N U z)).mulVec s)).re| /
                Real.sqrt (N : ℝ) > t), μ.payloadWeight N s)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw_nn _).trans ?_
        refine (sum_biUnion_le_sum hw_nn).trans ?_
        exact Finset.sum_le_sum fun z _ => sum_union_le_sum hw_nn
    _ ≤ ∑ z ∈ searchShifts kind N,
          (4 * Real.exp (-t ^ 2 / (128 * (μ.maxModulus ^ 2 + 1) ^ 2)) +
           4 * Real.exp (-t ^ 2 / (128 * (μ.maxModulus ^ 2 + 1) ^ 2))) := by
        refine Finset.sum_le_sum fun z hz => add_le_add ?_ ?_
        · exact appendixA_component_tail_le hN (rotHerm 0 (modShiftMat kind N U z))
            (rotHerm_trace 0 (modShiftMat_trace_zero kind hU hz))
            (rotHerm_opNorm 0 (modShiftMat_opNorm_le kind hU z) (modShiftMat_conjTranspose_opNorm_le kind hU z))
            ht_nn
        · exact appendixA_component_tail_le hN (rotHerm (-Real.pi / 2) (modShiftMat kind N U z))
            (rotHerm_trace (-Real.pi / 2) (modShiftMat_trace_zero kind hU hz))
            (rotHerm_opNorm (-Real.pi / 2) (modShiftMat_opNorm_le kind hU z) (modShiftMat_conjTranspose_opNorm_le kind hU z))
            ht_nn
    _ = ((searchShifts kind N).card : ℝ) *
          (8 * Real.exp (-u / (256 * (μ.maxModulus ^ 2 + 1) ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have htsq : t ^ 2 = u / 2 := Real.sq_sqrt (by positivity)
        have hexp_eq : -t ^ 2 / (128 * (μ.maxModulus ^ 2 + 1) ^ 2) =
            -u / (256 * (μ.maxModulus ^ 2 + 1) ^ 2) := by
          rw [htsq]
          have hden : (μ.maxModulus ^ 2 + 1) ^ 2 ≠ 0 := by positivity
          field_simp [hden]; ring
        rw [hexp_eq]; ring
    _ ≤ (N : ℝ) ^ 2 * (8 * Real.exp (-u / (256 * (μ.maxModulus ^ 2 + 1) ^ 2))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 8 * (N : ℝ) ^ 2 * Real.exp (-u / (256 * (μ.maxModulus ^ 2 + 1) ^ 2)) := by ring

/-- Tail bound `P(|Z(B_z)|² > u) ≤ exp(-u / 2)` for EVERY shift `z` (including exceptional shifts). -/
lemma prob_ZField_sq_gt_le_two {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {N : ℕ} (hN : 0 < N) (kind : SearchKind) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (z : Fin N × Fin N) {u : ℝ} (hu : 0 ≤ u) :
    (gaussMeasure N).real {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > u} ≤
      Real.exp (-u / 2) := by
  refine prob_ZField_sq_gt_le hv0 hv1 hN (w := 2) (by norm_num) ?_ hu
  intro c₁ c₂ hc
  let α : ℂ := (c₁ : ℂ) - (c₂ : ℂ) * Complex.I
  have hα_norm : ‖α‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : α.re = c₁ := by simp [α]
    have him : α.im = -c₂ := by simp [α]
    rw [hre, him, neg_sq, hc, Real.sqrt_one]
  let B := modShiftMat kind N U z
  let H : Matrix (Fin N) (Fin N) ℂ := (1 / 2 : ℂ) • (α • B + star α • Bᴴ)
  have hH_herm : H.IsHermitian := by
    unfold H
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
        star_star]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf, add_comm]
  have hlin : ∀ idx : GaussIdx N,
      c₁ * coeffZRe v N B idx + c₂ * coeffZIm v N B idx = coeffZRe v N H idx := by
    intro idx
    rcases idx with ⟨i, j⟩ | ⟨i, j⟩ | i | i
    · simp only [coeffZRe, coeffZIm]
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, H, α, Matrix.smul_apply, Matrix.add_apply,
          Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.div_ofReal_re, Complex.div_ofReal_im]
        norm_num; ring
      · simp [hij]
    · simp only [coeffZRe, coeffZIm]
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, H, α, Matrix.smul_apply, Matrix.add_apply,
          Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.div_ofReal_re, Complex.div_ofReal_im]
        norm_num; ring
      · simp [hij]
    · simp only [coeffZRe, coeffZIm, H, α, Matrix.smul_apply, Matrix.add_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im]
      norm_num; ring
    · simp [coeffZRe, coeffZIm]
  change ∑ idx : GaussIdx N, (c₁ * coeffZRe v N B idx + c₂ * coeffZIm v N B idx) ^ 2 ≤ 2 / 2
  simp_rw [hlin]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [coeffZRe, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2N : (Real.sqrt (2 * (N : ℝ))) ^ 2 = 2 * (N : ℝ) := Real.sq_sqrt (by positivity)
  have hNsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
  have hvsq : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv0
  have hoff : (∑ p : Fin N × Fin N,
        (if p.1 < p.2 then (H p.2 p.1 + H p.1 p.2).re / Real.sqrt (2 * (N : ℝ)) else 0) ^ 2) +
      (∑ p : Fin N × Fin N,
        (if p.1 < p.2 then (Complex.I * (H p.2 p.1 - H p.1 p.2)).re / Real.sqrt (2 * (N : ℝ)) else 0) ^ 2) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖H i j‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ p : Fin N × Fin N,
        (if p.1 < p.2 then (H p.2 p.1 + H p.1 p.2).re / Real.sqrt (2 * (N : ℝ)) else 0) ^ 2 +
        (if p.1 < p.2 then (Complex.I * (H p.2 p.1 - H p.1 p.2)).re / Real.sqrt (2 * (N : ℝ)) else 0) ^ 2 =
        if p.1 < p.2 then (2 / (N : ℝ)) * ‖H p.1 p.2‖ ^ 2 else 0 := by
      intro ⟨i, j⟩
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        have hji : H j i = star (H i j) := by
          have h := congrFun (congrFun hH_herm j) i; simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hji, div_pow, div_pow, h2N, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.star_def, Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.sub_im, Complex.conj_im, zero_mul, one_mul, zero_sub]
        field_simp [hNpos.ne']; ring
      · simp [hij]
    simp_rw [hpt]
    rw [Fintype.sum_prod_type]
    have hnorm_sym : ∀ i j : Fin N, ‖H j i‖ ^ 2 = ‖H i j‖ ^ 2 := fun i j => by
      have hji : H j i = star (H i j) := by
        have h := congrFun (congrFun hH_herm j) i; simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hji, norm_star]
    have hsplit : (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else ‖H i j‖ ^ 2) =
        (∑ i : Fin N, ∑ j : Fin N, if i < j then (N : ℝ)⁻¹ * ‖H i j‖ ^ 2 else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if j < i then (N : ℝ)⁻¹ * ‖H i j‖ ^ 2 else 0) := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt.ne, hlt, not_lt.mpr hlt.le]
      · simp
      · simp [hgt.ne', hgt, not_lt.mpr hgt.le]
    rw [hsplit]
    have hswap : ∑ i : Fin N, ∑ j : Fin N, (if j < i then (N : ℝ)⁻¹ * ‖H i j‖ ^ 2 else 0) =
        ∑ i : Fin N, ∑ j : Fin N, (if i < j then (N : ℝ)⁻¹ * ‖H i j‖ ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, hnorm_sym i j]
      · simp [hij]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]; ring
    · simp [hij]
  have hdiag : ∑ i : Fin N, (Real.sqrt v * (H i i).re / Real.sqrt (N : ℝ)) ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖H i i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [div_pow, mul_pow, hvsq, hNsq]
    have hre_le : (H i i).re ^ 2 ≤ ‖H i i‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg (H i i).im]
    calc v * (H i i).re ^ 2 / (N : ℝ)
        ≤ 1 * ‖H i i‖ ^ 2 / (N : ℝ) := by gcongr
      _ = (N : ℝ)⁻¹ * ‖H i i‖ ^ 2 := by ring
  have hfrob : ∑ i : Fin N, ∑ j : Fin N, ‖H i j‖ ^ 2 ≤ (N : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin N, ∑ i : Fin N, ‖H i j‖ ^ 2
        ≤ ∑ _j : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          let e : Fin N → ℂ := fun k => if k = j then 1 else 0
          have hcol : ∀ i : Fin N, (H.mulVec e) i = H i j := fun i => by
            simp [Matrix.mulVec, dotProduct, e]
          have he_norm : ∑ k : Fin N, ‖e k‖ ^ 2 = 1 := by
            have hpt : ∀ k : Fin N, ‖e k‖ ^ 2 = if k = j then (1 : ℝ) else 0 := fun k => by
              by_cases hkj : k = j <;> simp [e, hkj]
            simp_rw [hpt]; simp
          have hH_op : ∑ i : Fin N, ‖(H.mulVec e) i‖ ^ 2 ≤ ∑ k : Fin N, ‖e k‖ ^ 2 := by
            have hpt : ∀ i : Fin N, ‖(H.mulVec e) i‖ ^ 2 ≤
                (‖(B.mulVec e) i‖ ^ 2 + ‖(Bᴴ.mulVec e) i‖ ^ 2) / 2 := by
              intro i
              have hval : (H.mulVec e) i = (1 / 2 : ℂ) * (α * (B.mulVec e) i + star α * (Bᴴ.mulVec e) i) := by
                unfold H; rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
                simp [Pi.smul_apply, Pi.add_apply]
              rw [hval, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
              have htri : ‖α * (B.mulVec e) i + star α * (Bᴴ.mulVec e) i‖ ≤
                  ‖(B.mulVec e) i‖ + ‖(Bᴴ.mulVec e) i‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_mul, norm_mul, norm_star, hα_norm, one_mul, one_mul]
              have hnn1 : 0 ≤ ‖α * (B.mulVec e) i + star α * (Bᴴ.mulVec e) i‖ := norm_nonneg _
              have hnn2 : 0 ≤ ‖(B.mulVec e) i‖ := norm_nonneg _
              have hnn3 : 0 ≤ ‖(Bᴴ.mulVec e) i‖ := norm_nonneg _
              have hsq := sq_le_sq' (by linarith) htri
              nlinarith [sq_nonneg (‖(B.mulVec e) i‖ - ‖(Bᴴ.mulVec e) i‖)]
            calc ∑ i : Fin N, ‖(H.mulVec e) i‖ ^ 2
                ≤ ∑ i : Fin N, (‖(B.mulVec e) i‖ ^ 2 + ‖(Bᴴ.mulVec e) i‖ ^ 2) / 2 :=
                  Finset.sum_le_sum fun i _ => hpt i
              _ = ((∑ i, ‖(B.mulVec e) i‖ ^ 2) + (∑ i, ‖(Bᴴ.mulVec e) i‖ ^ 2)) / 2 := by
                  rw [← Finset.sum_add_distrib, Finset.sum_div]
              _ ≤ ((∑ k, ‖e k‖ ^ 2) + (∑ k, ‖e k‖ ^ 2)) / 2 := by
                  linarith [modShiftMat_opNorm_le kind hU z e,
                    modShiftMat_conjTranspose_opNorm_le kind hU z e]
              _ = ∑ k : Fin N, ‖e k‖ ^ 2 := by ring
          simp_rw [hcol] at hH_op
          rwa [he_norm] at hH_op
      _ = (N : ℝ) := by simp
  have hsum_all : (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖H i j‖ ^ 2) +
      (N : ℝ)⁻¹ * (∑ i : Fin N, ‖H i i‖ ^ 2) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ‖H i j‖ ^ 2 := by
    rw [← mul_add]; congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    have hrest : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else ‖H i j‖ ^ 2) =
        ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [hrest, add_comm]
  rw [← add_assoc]
  calc (∑ x : Fin N × Fin N,
          (if x.1 < x.2 then (H x.2 x.1 + H x.1 x.2).re / Real.sqrt (2 * (N : ℝ)) else 0) ^ 2) +
        (∑ x : Fin N × Fin N,
          (if x.1 < x.2 then (Complex.I * (H x.2 x.1 - H x.1 x.2)).re / Real.sqrt (2 * (N : ℝ)) else 0) ^ 2) +
        ∑ i : Fin N, (Real.sqrt v * (H i i).re / Real.sqrt (N : ℝ)) ^ 2
      ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖H i j‖ ^ 2) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖H i i‖ ^ 2 := by rw [hoff]; exact add_le_add (le_refl _) hdiag
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ‖H i j‖ ^ 2 := hsum_all
    _ ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hfrob (by positivity)
    _ = 1 := inv_mul_cancel₀ hNpos.ne'
    _ = 2 / 2 := by norm_num

lemma prob_gaussPeakSq_gt_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {N : ℕ} (hN : 0 < N)
    (kind : SearchKind) {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {u : ℝ} (hu : 0 ≤ u) :
    (gaussMeasure N).real {ω | gaussPeakSq kind v N U ω > u} ≤
      ((N : ℝ) ^ 2) * Real.exp (-u / 2) := by
  have hsub : {ω : GaussOmega N | gaussPeakSq kind v N U ω > u} ⊆
      ⋃ z ∈ searchShifts kind N, {ω : GaussOmega N | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > u} := by
    intro ω hω
    change gaussPeakSq kind v N U ω > u at hω
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hno
    have hle : gaussPeakSq kind v N U ω ≤ u :=
      (Finset.fold_max_le _).mpr ⟨hu, hno⟩
    linarith
  have hcard : ((searchShifts kind N).card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : (searchShifts kind N).card ≤ Fintype.card (Fin N × Fin N) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin N × Fin N) = N * N := by simp
    exact_mod_cast (by rw [sq]; exact h1.trans_eq h2 : (searchShifts kind N).card ≤ N ^ 2)
  have hbi : (gaussMeasure N).real
      (⋃ z ∈ searchShifts kind N, {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > u}) ≤
      ∑ z ∈ searchShifts kind N,
        (gaussMeasure N).real {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > u} := by
    simp_rw [Measure.real]
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
      (measure_biUnion_finset_le _ _)
  calc (gaussMeasure N).real {ω | gaussPeakSq kind v N U ω > u}
      ≤ (gaussMeasure N).real
          (⋃ z ∈ searchShifts kind N, {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > u}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ z ∈ searchShifts kind N,
          (gaussMeasure N).real {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > u} := hbi
    _ ≤ ∑ _z ∈ searchShifts kind N, Real.exp (-u / 2) :=
        Finset.sum_le_sum fun z _ => prob_ZField_sq_gt_le_two hv0 hv1 hN kind hU z hu
    _ = ((searchShifts kind N).card : ℝ) * Real.exp (-u / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * Real.exp (-u / 2) := mul_le_mul_of_nonneg_right hcard (by positivity)

/-! ### 6. Layercake Identity and Continuity/Integrability of `gaussPeakSq` -/

lemma expect_eq_integral_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P) :
    ∫ ω, X ω ∂P = ∫ u in Set.Ioi (0 : ℝ), P.real {ω | u < X ω} := by
  have h := MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part hX_int
  have hneg : (∫⁻ ω, ENNReal.ofReal (-X ω) ∂P) = 0 := by
    simp [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hX_nn _))]
  rw [hneg, ENNReal.toReal_zero, sub_zero] at h
  rw [h]
  have hlc := MeasureTheory.lintegral_eq_lintegral_meas_lt P (ae_of_all P hX_nn) hX_int.aemeasurable
  have hX_fin : (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) ≠ ⊤ := by
    have heq : (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) = ∫⁻ ω, ‖X ω‖ₑ ∂P :=
      lintegral_congr fun ω => (Real.eNorm_eq_ofReal (hX_nn ω)).symm
    rw [heq]; exact hX_int.2.ne
  rw [hlc]
  have hmeas_lt : ∀ u : ℝ, ENNReal.ofReal (P.real {ω | u < X ω}) = P {ω | u < X ω} := fun u =>
    ENNReal.ofReal_toReal (measure_ne_top P _)
  have htail_int : Integrable (fun u : ℝ => P.real {ω | u < X ω}) (volume.restrict (Set.Ioi 0)) := by
    refine ⟨?_, ?_⟩
    · have hanti : Antitone (fun u : ℝ => P.real {ω | u < X ω}) := fun a b hab =>
        measureReal_mono fun ω hω => lt_of_le_of_lt hab hω
      exact hanti.measurable.aestronglyMeasurable
    · rw [HasFiniteIntegral]
      have heq : ∫⁻ u in Set.Ioi (0 : ℝ), ‖P.real {ω | u < X ω}‖ₑ =
          ∫⁻ u in Set.Ioi (0 : ℝ), P {ω | u < X ω} := by
        refine lintegral_congr fun u => ?_
        rw [Real.eNorm_eq_ofReal (measureReal_nonneg), hmeas_lt u]
      rw [heq, ← hlc]
      exact hX_fin.lt_top
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => measureReal_nonneg)
      htail_int.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun u => (hmeas_lt u).symm

/-- Continuity of `gaussPeakSq` on `GaussOmega N`. -/
lemma continuous_gaussPeakSq (v : ℝ) (N : ℕ) (kind : SearchKind)
    (U : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (gaussPeakSq kind v N U) := by
  unfold gaussPeakSq
  have hterm : ∀ z : Fin N × Fin N, Continuous (fun ω : GaussOmega N =>
      ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2) := fun z => by
    have hre : Continuous (fun ω : GaussOmega N => (ZField v N (modShiftMat kind N U z) ω).re) := by
      simp_rw [ZField_re_eq_sum]
      have : ∀ (s : Finset (GaussIdx N)),
          Continuous (fun ω : GaussOmega N => ∑ idx ∈ s, coeffZRe v N (modShiftMat kind N U z) idx * ω idx) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (continuous_apply a)).add ih
      exact this Finset.univ
    have him : Continuous (fun ω : GaussOmega N => (ZField v N (modShiftMat kind N U z) ω).im) := by
      simp_rw [ZField_im_eq_sum]
      have : ∀ (s : Finset (GaussIdx N)),
          Continuous (fun ω : GaussOmega N => ∑ idx ∈ s, coeffZIm v N (modShiftMat kind N U z) idx * ω idx) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (continuous_apply a)).add ih
      exact this Finset.univ
    have hsq : ∀ ω : GaussOmega N, ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 =
        (ZField v N (modShiftMat kind N U z) ω).re ^ 2 +
          (ZField v N (modShiftMat kind N U z) ω).im ^ 2 := fun ω => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp_rw [hsq]
    exact (hre.pow 2).add (him.pow 2)
  have : ∀ s : Finset (Fin N × Fin N),
      Continuous (fun ω : GaussOmega N => s.fold max (0 : ℝ) fun z => ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun ω : GaussOmega N => (insert a s).fold max (0 : ℝ) fun z =>
          ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2) =
          fun ω => max (‖ZField v N (modShiftMat kind N U a) ω‖ ^ 2)
            (s.fold max (0 : ℝ) fun z => ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2) :=
        funext fun ω => Finset.fold_insert ha
      rw [heq]; exact (hterm a).max ih
  exact this (searchShifts kind N)

/-- Integrability of `gaussPeakSq` under `gaussMeasure N`. -/
lemma integrable_gaussPeakSq {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {N : ℕ} (hN : 0 < N)
    (kind : SearchKind) {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    Integrable (gaussPeakSq kind v N U) (gaussMeasure N) := by
  have hcont : Continuous (gaussPeakSq kind v N U) := continuous_gaussPeakSq v N kind U
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnn : ∀ ω, 0 ≤ gaussPeakSq kind v N U ω := fun ω => by
    unfold gaussPeakSq; exact zero_le_fold_max _ _
  have hrew : (∫⁻ ω, ‖gaussPeakSq kind v N U ω‖ₑ ∂(gaussMeasure N)) =
      ∫⁻ ω, ENNReal.ofReal (gaussPeakSq kind v N U ω) ∂(gaussMeasure N) :=
    lintegral_congr fun ω => Real.eNorm_eq_ofReal (hnn ω)
  rw [hrew, MeasureTheory.lintegral_eq_lintegral_meas_lt (gaussMeasure N) (ae_of_all _ hnn)
      hcont.measurable.aemeasurable]
  calc ∫⁻ u in Set.Ioi (0 : ℝ), (gaussMeasure N) {ω | u < gaussPeakSq kind v N U ω}
      ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((N : ℝ) ^ 2 * Real.exp (-u / 2)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hle := prob_gaussPeakSq_gt_le hv0 hv1 hN kind hU (le_of_lt hu)
        rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussMeasure N) _)]
        exact ENNReal.ofReal_le_ofReal hle
    _ < ⊤ := by
        have hint : IntegrableOn (fun u : ℝ => (N : ℝ) ^ 2 * Real.exp (-u / 2)) (Set.Ioi 0) volume := by
          have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 0) volume :=
            integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
          have h2 : (fun u : ℝ => (N : ℝ) ^ 2 * Real.exp (-u / 2)) =
              fun u => (N : ℝ) ^ 2 * Real.exp (-(1 / 2 : ℝ) * u) := funext fun u => by ring_nf
          rw [h2]; exact h1.const_mul _
        have hrew2 : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((N : ℝ) ^ 2 * Real.exp (-u / 2))) =
            ∫⁻ u in Set.Ioi (0 : ℝ), ‖(N : ℝ) ^ 2 * Real.exp (-u / 2)‖ₑ :=
          lintegral_congr fun u => (Real.eNorm_eq_ofReal (by positivity)).symm
        rw [hrew2]; exact hint.2

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
