import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.ChernoffElimination
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.CubeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-! Proposition 2 (remaining analytical parts):
- Existence, uniqueness, and certified rational bounds for `θ* ∈ (0, 1/2)` solving
  `H₂(θ*) + θ* = 1`, and Legendre duality with `α(x)` at `x* = θ* / (2(1 - θ*))`.
- Asymptotic Hall-table volume frontier `η + H₂(θ) + θ ≤ 1` and `b = 0` barrier `θ ≤ θ*`.
- Architecture-independent lower bound `k(C_b) ≥ θ* b > 0.227 b` on the shattered Boolean cube. -/

namespace InfoTheory.PaperProofs.SampleCompressionSideBits

open Finset Filter Topology
open scoped BigOperators

/-- `negPLogP p = -(p * Real.log p) / Real.log 2` for `0 ≤ p`. -/
lemma negPLogP_eq_of_nonneg {p : ℝ} (hp : 0 ≤ p) :
    negPLogP p = -(p * Real.log p) / Real.log 2 := by
  unfold negPLogP log2
  by_cases h0 : p ≤ 0
  · have hp0 : p = 0 := le_antisymm h0 hp
    simp [hp0]
  · simp only [h0, ↓reduceIte]
    ring

lemma continuousOn_binaryEntropy : ContinuousOn binaryEntropy (Set.Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun p : ℝ => -(p * Real.log p) / Real.log 2 +
      -((1 - p) * Real.log (1 - p)) / Real.log 2) (Set.Icc 0 1) := by
    have hc1 : Continuous (fun p : ℝ => -(p * Real.log p) / Real.log 2) :=
      (Real.continuous_mul_log.neg).div_const _
    have hc2 : Continuous (fun p : ℝ => -((1 - p) * Real.log (1 - p)) / Real.log 2) :=
      ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg).div_const _
    exact (hc1.add hc2).continuousOn
  refine h1.congr fun p hp => ?_
  unfold binaryEntropy
  rw [negPLogP_eq_of_nonneg hp.1, negPLogP_eq_of_nonneg (by linarith [hp.2])]

lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold binaryEntropy
  rw [negPLogP_eq_of_nonneg (by norm_num), negPLogP_eq_of_nonneg (by norm_num)]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
  field_simp
  ring

lemma hasDerivAt_binaryEntropy_add_id {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    HasDerivAt (fun t => binaryEntropy t + t)
      (Real.log (2 * (1 - θ) / θ) / Real.log 2) θ := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h1θ : 0 < 1 - θ := by linarith
  have heq : (fun t => binaryEntropy t + t) =ᶠ[𝓝 θ]
      fun t => -(t * Real.log t) / Real.log 2 + -((1 - t) * Real.log (1 - t)) / Real.log 2 + t := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    unfold binaryEntropy
    rw [negPLogP_eq_of_nonneg ht.1.le, negPLogP_eq_of_nonneg (by linarith [ht.2])]
  have hd1 : HasDerivAt (fun t => t * Real.log t) (Real.log θ + 1) θ := by
    have h := (hasDerivAt_id' θ).mul (Real.hasDerivAt_log (ne_of_gt h0))
    have hval : 1 * Real.log θ + θ * θ⁻¹ = Real.log θ + 1 := by
      field_simp [ne_of_gt h0]
    rwa [hval] at h
  have hd2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - θ) + 1)) θ := by
    have hsub : HasDerivAt (fun t => 1 - t) (-1) θ := (hasDerivAt_id' θ).const_sub (1 : ℝ)
    have hlogsub : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - θ)) θ :=
      hsub.log (ne_of_gt h1θ)
    have h := hsub.mul hlogsub
    have hval : -1 * Real.log (1 - θ) + (1 - θ) * (-1 / (1 - θ)) = -(Real.log (1 - θ) + 1) := by
      field_simp [ne_of_gt h1θ]
      ring
    rwa [hval] at h
  have hcomb : HasDerivAt
      (fun t => -(t * Real.log t) / Real.log 2 + -((1 - t) * Real.log (1 - t)) / Real.log 2 + t)
      (-(Real.log θ + 1) / Real.log 2 + -(-(Real.log (1 - θ) + 1)) / Real.log 2 + 1) θ :=
    (((hd1.neg.div_const _).add (hd2.neg.div_const _)).add (hasDerivAt_id θ))
  have hval : -(Real.log θ + 1) / Real.log 2 + -(-(Real.log (1 - θ) + 1)) / Real.log 2 + 1 =
      Real.log (2 * (1 - θ) / θ) / Real.log 2 := by
    rw [Real.log_div (by positivity) (ne_of_gt h0), Real.log_mul (by norm_num) (ne_of_gt h1θ)]
    field_simp
    ring
  rw [hval] at hcomb
  exact hcomb.congr_of_eventuallyEq heq

/-- `θ ↦ H₂(θ) + θ` is strictly increasing on `[0, 2/3]`. -/
theorem strictMonoOn_entropyPlusId :
    StrictMonoOn (fun θ : ℝ => binaryEntropy θ + θ) (Set.Icc 0 (2 / 3)) := by
  have hcont : ContinuousOn (fun θ : ℝ => binaryEntropy θ + θ) (Set.Icc 0 (2 / 3)) :=
    (continuousOn_binaryEntropy.mono (Set.Icc_subset_Icc_right (by norm_num))).add continuousOn_id
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (2 / 3)) hcont
  intro θ hθ
  rw [interior_Icc] at hθ
  have hd := hasDerivAt_binaryEntropy_add_id hθ.1 (lt_trans hθ.2 (by norm_num))
  rw [hd.deriv]
  apply div_pos _ (Real.log_pos (by norm_num))
  apply Real.log_pos
  rw [one_lt_div hθ.1]
  linarith [hθ.2]

/-- Existence and uniqueness of `θ* ∈ (0, 1/2)` solving `H₂(θ*) + θ* = 1`. -/
theorem exists_unique_thetaStar :
    ∃! θ : ℝ, θ ∈ Set.Icc (0 : ℝ) (2 / 3) ∧ binaryEntropy θ + θ = 1 := by
  have hcont : ContinuousOn (fun θ : ℝ => binaryEntropy θ + θ) (Set.Icc 0 (1 / 2)) :=
    (continuousOn_binaryEntropy.mono (Set.Icc_subset_Icc_right (by norm_num))).add continuousOn_id
  have h0 : binaryEntropy 0 + 0 = 0 := by rw [binaryEntropy_zero]; ring
  have hhalf : binaryEntropy (1 / 2) + 1 / 2 = 3 / 2 := by rw [binaryEntropy_half]; ring
  have h1mem : (1 : ℝ) ∈ Set.Icc (binaryEntropy 0 + 0) (binaryEntropy (1 / 2) + 1 / 2) := by
    rw [h0, hhalf]; constructor <;> norm_num
  obtain ⟨θ, hθmem, hθeq⟩ := intermediate_value_Icc (by norm_num) hcont h1mem
  refine ⟨θ, ⟨⟨hθmem.1, hθmem.2.trans (by norm_num)⟩, hθeq⟩, ?_⟩
  intro θ' ⟨hθ'mem, hθ'eq⟩
  exact strictMonoOn_entropyPlusId.injOn hθ'mem ⟨hθmem.1, hθmem.2.trans (by norm_num)⟩
    (hθ'eq.trans hθeq.symm)

/-- The unique root `θ* ∈ (0, 1/2)` of `H₂(θ*) + θ* = 1`. -/
noncomputable def thetaStar : ℝ := Classical.choose exists_unique_thetaStar

/-- The Legendre-dual tilt `x* = θ* / (2(1 - θ*))`. -/
noncomputable def xStar : ℝ := thetaStar / (2 * (1 - thetaStar))

theorem thetaStar_mem_Icc : thetaStar ∈ Set.Icc (0 : ℝ) (2 / 3) :=
  (Classical.choose_spec exists_unique_thetaStar).1.1

theorem thetaStar_eq : binaryEntropy thetaStar + thetaStar = 1 :=
  (Classical.choose_spec exists_unique_thetaStar).1.2

theorem thetaStar_unique {θ : ℝ} (hmem : θ ∈ Set.Icc (0 : ℝ) (2 / 3))
    (heq : binaryEntropy θ + θ = 1) : θ = thetaStar :=
  (Classical.choose_spec exists_unique_thetaStar).2 θ ⟨hmem, heq⟩

/-- Appendix A.3 (Legendre duality inequality): for all `θ ∈ (0, 1)` and `x > 0`,
`H₂(θ) + θ ≤ -θ log₂ x + log₂(1 + 2x)`, with equality iff `x = θ / (2(1 - θ))`. -/
theorem entropyPlusId_le_legendre {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 < x) :
    binaryEntropy θ + θ ≤ -θ * log2 x + log2 (1 + 2 * x) := by
  have h1θ : 0 < 1 - θ := by linarith
  have h12x : 0 < 1 + 2 * x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let q := 2 * x / (1 + 2 * x)
  have hq0 : 0 < q := by positivity
  have h1q : 1 - q = 1 / (1 + 2 * x) := by dsimp only [q]; field_simp; ring
  have h1q0 : 0 < 1 - q := by rw [h1q]; positivity
  -- Gibbs inequality: θ log(q/θ) + (1-θ) log((1-q)/(1-θ)) ≤ 0
  have h1 : Real.log (q / θ) ≤ q / θ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((1 - q) / (1 - θ)) ≤ (1 - q) / (1 - θ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hgibbs : θ * Real.log (q / θ) + (1 - θ) * Real.log ((1 - q) / (1 - θ)) ≤ 0 := by
    have hm1 := mul_le_mul_of_nonneg_left h1 hθ0.le
    have hm2 := mul_le_mul_of_nonneg_left h2 h1θ.le
    have hr1 : θ * (q / θ - 1) = q - θ := by field_simp
    have hr2 : (1 - θ) * ((1 - q) / (1 - θ) - 1) = (1 - q) - (1 - θ) := by field_simp
    linarith
  rw [Real.log_div (ne_of_gt hq0) (ne_of_gt hθ0),
    Real.log_div (ne_of_gt h1q0) (ne_of_gt h1θ)] at hgibbs
  have hlogq : Real.log q = Real.log 2 + Real.log x - Real.log (1 + 2 * x) := by
    dsimp only [q]
    rw [Real.log_div (by positivity) (ne_of_gt h12x), Real.log_mul (by norm_num) (ne_of_gt hx)]
  have hlog1q : Real.log (1 - q) = -Real.log (1 + 2 * x) := by
    rw [h1q, one_div, Real.log_inv]
  rw [hlogq, hlog1q] at hgibbs
  -- Divide by -log 2 < 0
  unfold binaryEntropy log2
  rw [negPLogP_eq_of_nonneg hθ0.le, negPLogP_eq_of_nonneg h1θ.le]
  have hdiv : (-(θ * Real.log θ) - (1 - θ) * Real.log (1 - θ) + θ * Real.log 2) / Real.log 2 ≤
      (-θ * Real.log x + Real.log (1 + 2 * x)) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hlog2.le
    linarith
  have hlhs : -(θ * Real.log θ) / Real.log 2 + -((1 - θ) * Real.log (1 - θ)) / Real.log 2 + θ =
      (-(θ * Real.log θ) - (1 - θ) * Real.log (1 - θ) + θ * Real.log 2) / Real.log 2 := by
    field_simp
    ring
  have hrhs : -θ * (Real.log x / Real.log 2) + Real.log (1 + 2 * x) / Real.log 2 =
      (-θ * Real.log x + Real.log (1 + 2 * x)) / Real.log 2 := by
    field_simp
  rw [hlhs, hrhs]
  exact hdiv

/-- Equality in Legendre duality at `x = θ / (2(1 - θ))`. -/
theorem entropyPlusId_eq_legendre {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    binaryEntropy θ + θ =
      -θ * log2 (θ / (2 * (1 - θ))) + log2 (1 + 2 * (θ / (2 * (1 - θ)))) := by
  have h1θ : 0 < 1 - θ := by linarith
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h12 : 1 + 2 * (θ / (2 * (1 - θ))) = 1 / (1 - θ) := by field_simp; ring
  rw [h12]
  unfold binaryEntropy log2
  rw [negPLogP_eq_of_nonneg hθ0.le, negPLogP_eq_of_nonneg h1θ.le,
    Real.log_div (ne_of_gt hθ0) (by positivity),
    Real.log_mul (by norm_num) (ne_of_gt h1θ),
    one_div, Real.log_inv]
  field_simp
  ring

/-- Helper: `log((1+u)/(1-u)) ≥ 2(u + u^3/3)` for `u ∈ [0, 1)`. -/
private lemma log_one_add_div_one_sub_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3) ≤ Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3)
  have hcont : ContinuousOn g (Set.Icc 0 u) := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hdiv : ContinuousAt (fun s => (1 + s) / (1 - s)) t :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (ne_of_gt h2)
    have hlog : ContinuousAt (fun s => Real.log ((1 + s) / (1 - s))) t :=
      (Real.continuousAt_log (by positivity)).comp hdiv
    have hpoly : ContinuousAt (fun s => 2 * (s + s ^ 3 / 3)) t := by fun_prop
    exact (hlog.sub hpoly).continuousWithinAt
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log (ne_of_gt h1)
      have hd2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log (ne_of_gt h2)
      have heq : (fun s => Real.log ((1 + s) / (1 - s))) =ᶠ[𝓝 t]
          fun s => Real.log (1 + s) - Real.log (1 - s) := by
        filter_upwards [Ioo_mem_nhds (show -1 < t by linarith) (show t < 1 by linarith)] with s hs
        exact Real.log_div (ne_of_gt (by linarith [hs.1])) (ne_of_gt (by linarith [hs.2]))
      have hdlog : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s)))
          (1 / (1 + t) - (-1 / (1 - t))) t := (hd1.sub hd2).congr_of_eventuallyEq heq
      have hdpoly : HasDerivAt (fun s => 2 * (s + s ^ 3 / 3)) (2 * (1 + t ^ 2)) t := by
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        have := ((hasDerivAt_id t).add (h3.div_const 3)).const_mul 2
        rw [show 2 * (1 + 3 * t ^ 2 / 3) = 2 * (1 + t ^ 2) by ring] at this
        exact this
      exact (hdlog.sub hdpoly).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log (ne_of_gt h1)
      have hd2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log (ne_of_gt h2)
      have heq : (fun s => Real.log ((1 + s) / (1 - s))) =ᶠ[𝓝 t]
          fun s => Real.log (1 + s) - Real.log (1 - s) := by
        filter_upwards [Ioo_mem_nhds (show -1 < t by linarith) (show t < 1 by linarith)] with s hs
        exact Real.log_div (ne_of_gt (by linarith [hs.1])) (ne_of_gt (by linarith [hs.2]))
      have hdlog : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s)))
          (1 / (1 + t) - (-1 / (1 - t))) t := (hd1.sub hd2).congr_of_eventuallyEq heq
      have hdpoly : HasDerivAt (fun s => 2 * (s + s ^ 3 / 3)) (2 * (1 + t ^ 2)) t := by
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        have := ((hasDerivAt_id t).add (h3.div_const 3)).const_mul 2
        rw [show 2 * (1 + 3 * t ^ 2 / 3) = 2 * (1 + t ^ 2) by ring] at this
        exact this
      have hdg : HasDerivAt g (1 / (1 + t) - -1 / (1 - t) - 2 * (1 + t ^ 2)) t := hdlog.sub hdpoly
      change 0 ≤ deriv g t
      rw [hdg.deriv]
      have hpos : 0 < (1 + t) * (1 - t) := by positivity
      have hval : 1 / (1 + t) - -1 / (1 - t) - 2 * (1 + t ^ 2) =
          2 * t ^ 4 / ((1 + t) * (1 - t)) := by
        field_simp [ne_of_gt h1, ne_of_gt h2]
        ring
      rw [hval]
      positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

/-- Helper: `log((1+u)/(1-u)) ≤ 2(u + u^3/3 + u^5/5 + u^7/7 + u^9/(9(1-u^2)))` for `u ∈ [0, 1)`. -/
private lemma log_one_add_div_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / (9 * (1 - u ^ 2))) := by
  let c := 1 - u ^ 2
  have hc : 0 < c := by nlinarith
  let g : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * c)) -
      Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t ∈ Set.Icc 0 u,
      HasDerivAt g (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 / c) -
        (1 / (1 + t) - (-1 / (1 - t)))) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log (ne_of_gt h1)
    have hd2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log (ne_of_gt h2)
    have heq : (fun s => Real.log ((1 + s) / (1 - s))) =ᶠ[𝓝 t]
        fun s => Real.log (1 + s) - Real.log (1 - s) := by
      filter_upwards [Ioo_mem_nhds (show -1 < t by linarith) (show t < 1 by linarith)] with s hs
      exact Real.log_div (ne_of_gt (by linarith [hs.1])) (ne_of_gt (by linarith [hs.2]))
    have hdlog : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s)))
        (1 / (1 + t) - (-1 / (1 - t))) t := (hd1.sub hd2).congr_of_eventuallyEq heq
    have hdpoly : HasDerivAt
        (fun s => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7 + s ^ 9 / (9 * c)))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 / c)) t := by
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      have h5 : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
      have h7 : HasDerivAt (fun s : ℝ => s ^ 7) (7 * t ^ 6) t := by simpa using hasDerivAt_pow 7 t
      have h9 : HasDerivAt (fun s : ℝ => s ^ 9) (9 * t ^ 8) t := by simpa using hasDerivAt_pow 9 t
      have := (((((hasDerivAt_id t).add (h3.div_const 3)).add (h5.div_const 5)).add
        (h7.div_const 7)).add (h9.div_const (9 * c))).const_mul 2
      have hval : 2 * (1 + 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5 + 7 * t ^ 6 / 7 + 9 * t ^ 8 / (9 * c)) =
          2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 / c) := by
        field_simp [ne_of_gt hc]
      rw [hval] at this
      exact this
    exact hdpoly.sub hdlog
  have hcont : ContinuousOn g (Set.Icc 0 u) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont
    · intro t ht; exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have hct : c ≤ 1 - t ^ 2 := by dsimp only [c]; nlinarith [ht.1, ht.2]
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hval : 1 / (1 + t) - (-1 / (1 - t)) =
          2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 / (1 - t ^ 2)) := by
        field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h1t2]
        ring
      rw [hval]
      have hdiv_le : t ^ 8 / (1 - t ^ 2) ≤ t ^ 8 / c :=
        div_le_div_of_nonneg_left (by positivity) hc hct
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  rw [hg0] at hle
  dsimp only [g, c] at hle
  linarith

/-- Certified rational bounds on `θ*`: `0.227 < 57/251 < θ* < 227094/1000000 < 2/8.8069`. -/
theorem thetaStar_bounds :
    (227 / 1000 : ℝ) < thetaStar ∧ thetaStar < (227094 / 1000000 : ℝ) := by
  constructor
  · -- Lower bound: show H₂(227/1000) + 227/1000 < 1 using Legendre bound at x₀ = 1/7
    have hleg := entropyPlusId_le_legendre (θ := 227 / 1000) (x := 1 / 7)
      (by norm_num) (by norm_num) (by norm_num)
    have hlt1 : -(227 / 1000 : ℝ) * log2 (1 / 7) + log2 (1 + 2 * (1 / 7 : ℝ)) < 1 := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      -- Bound log(9/7) from above using u = 1/8
      have h97 := log_one_add_div_one_sub_le (u := 1 / 8) (by norm_num) (by norm_num)
      have h97_eq : (1 + (1 / 8 : ℝ)) / (1 - 1 / 8) = 9 / 7 := by norm_num
      rw [h97_eq] at h97
      -- Bound log(8/7) from below using u = 1/15
      have h87 := log_one_add_div_one_sub_ge (u := 1 / 15) (by norm_num) (by norm_num)
      have h87_eq : (1 + (1 / 15 : ℝ)) / (1 - 1 / 15) = 8 / 7 := by norm_num
      rw [h87_eq] at h87
      -- Express log 7 = 3 log 2 - log(8/7)
      have hlog7 : Real.log 7 = 3 * Real.log 2 - Real.log (8 / 7) := by
        have h : (8 / 7 : ℝ) = 2 ^ 3 / 7 := by norm_num
        rw [h, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      unfold log2
      rw [show 1 + 2 * (1 / 7 : ℝ) = 9 / 7 by norm_num, one_div, Real.log_inv]
      rw [show -(227 / 1000 : ℝ) * (-Real.log 7 / Real.log 2) + Real.log (9 / 7) / Real.log 2 =
          ((227 / 1000 : ℝ) * Real.log 7 + Real.log (9 / 7)) / Real.log 2 by ring]
      rw [div_lt_one hlog2_pos, hlog7]
      nlinarith
    have hval_lt : binaryEntropy (227 / 1000) + 227 / 1000 < binaryEntropy thetaStar + thetaStar := by
      rw [thetaStar_eq]; linarith
    by_contra hge
    push_neg at hge
    have := strictMonoOn_entropyPlusId.monotoneOn thetaStar_mem_Icc
      ⟨by norm_num, by norm_num⟩ hge
    linarith
  · -- Upper bound: show H₂(θ₁) + θ₁ > 1 at θ₁ = 113547 / 500000 = 0.227094
    let θ₁ : ℝ := 113547 / 500000
    have hgt1 : 1 < binaryEntropy θ₁ + θ₁ := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      -- u = 11453 / 238547 gives (1+u)/(1-u) = 125000 / 113547 = 1 / (4 * θ₁)
      have hu := log_one_add_div_one_sub_ge (u := 11453 / 238547) (by norm_num) (by norm_num)
      have hu_eq : (1 + (11453 / 238547 : ℝ)) / (1 - 11453 / 238547) = 125000 / 113547 := by
        norm_num
      rw [hu_eq] at hu
      have hlog_inv_θ1 : 2 * Real.log 2 + 2 * (11453 / 238547 + (11453 / 238547) ^ 3 / 3) ≤
          Real.log (1 / θ₁) := by
        have hsplit : (1 : ℝ) / θ₁ = 2 ^ 2 * (125000 / 113547) := by dsimp only [θ₁]; norm_num
        rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast
        linarith
      -- v = 136453 / 636453 gives (1+v)/(1-v) = 386453 / 250000 = 2 * (1 - θ₁)
      have hv := log_one_add_div_one_sub_le (u := 136453 / 636453) (by norm_num) (by norm_num)
      have hv_eq : (1 + (136453 / 636453 : ℝ)) / (1 - 136453 / 636453) = 2 * (1 - θ₁) := by
        dsimp only [θ₁]; norm_num
      rw [hv_eq] at hv
      -- Need θ₁ * log(1/θ₁) - (1-θ₁) * log(2*(1-θ₁)) > 0
      have hpos_diff : 0 < θ₁ * Real.log (1 / θ₁) - (1 - θ₁) * Real.log (2 * (1 - θ₁)) := by
        have h1 : (0.336641 : ℝ) < θ₁ * Real.log (1 / θ₁) := by
          dsimp only [θ₁] at hlog_inv_θ1 ⊢
          nlinarith
        have h2 : (1 - θ₁) * Real.log (2 * (1 - θ₁)) < (0.336640 : ℝ) := by
          dsimp only [θ₁] at hv ⊢
          nlinarith
        linarith
      unfold binaryEntropy
      rw [negPLogP_eq_of_nonneg (by dsimp only [θ₁]; norm_num),
        negPLogP_eq_of_nonneg (by dsimp only [θ₁]; norm_num)]
      have hlog_inv : Real.log (1 / θ₁) = -Real.log θ₁ := by rw [one_div, Real.log_inv]
      have hlog_2 : Real.log (2 * (1 - θ₁)) = Real.log 2 + Real.log (1 - θ₁) :=
        Real.log_mul (by norm_num) (by dsimp only [θ₁]; norm_num)
      rw [hlog_inv, hlog_2] at hpos_diff
      have hrew : -(θ₁ * Real.log θ₁) / Real.log 2 +
          -((1 - θ₁) * Real.log (1 - θ₁)) / Real.log 2 + θ₁ - 1 =
          (θ₁ * -Real.log θ₁ - (1 - θ₁) * (Real.log 2 + Real.log (1 - θ₁))) / Real.log 2 := by
        field_simp [ne_of_gt hlog2_pos]
        ring
      have hpos : 0 < (θ₁ * -Real.log θ₁ - (1 - θ₁) * (Real.log 2 + Real.log (1 - θ₁))) / Real.log 2 :=
        div_pos hpos_diff hlog2_pos
      linarith
    have hval_gt : binaryEntropy thetaStar + thetaStar < binaryEntropy θ₁ + θ₁ := by
      rw [thetaStar_eq]; exact hgt1
    by_contra hge
    push_neg at hge
    have hθ1_eq : (227094 / 1000000 : ℝ) = θ₁ := by dsimp only [θ₁]; norm_num
    have hmono := strictMonoOn_entropyPlusId.monotoneOn
      ⟨by norm_num, by norm_num⟩ thetaStar_mem_Icc hge
    rw [hθ1_eq] at hmono
    linarith

theorem thetaStar_mem_Ioo : thetaStar ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have ⟨h1, h2⟩ := thetaStar_bounds
  exact ⟨by linarith, by linarith⟩

theorem xStar_mem_Ioc : xStar ∈ Set.Ioc (0 : ℝ) (7 / 16) := by
  have ⟨h1, h2⟩ := thetaStar_bounds
  unfold xStar
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    linarith

theorem inv_thetaStar_gt : (44034 / 10000 : ℝ) < 1 / thetaStar := by
  have ⟨h1, h2⟩ := thetaStar_bounds
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem two_div_thetaStar_gt : (88069 / 10000 : ℝ) < 2 / thetaStar := by
  have ⟨h1, h2⟩ := thetaStar_bounds
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- Key identity from Appendix A.3: `(x*)^(-θ*) * (1 + 2 x*) = 2`. -/
theorem xStar_pow_thetaStar_eq :
    xStar ^ (-thetaStar) * (1 + 2 * xStar) = 2 := by
  have hθ := thetaStar_mem_Ioo
  have hx0 : 0 < xStar := xStar_mem_Ioc.1
  have h12x : 0 < 1 + 2 * xStar := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hleg := entropyPlusId_eq_legendre hθ.1 (lt_trans hθ.2 (by norm_num))
  rw [thetaStar_eq] at hleg
  change 1 = -thetaStar * log2 xStar + log2 (1 + 2 * xStar) at hleg
  unfold log2 at hleg
  have hlog_eq : Real.log (xStar ^ (-thetaStar) * (1 + 2 * xStar)) = Real.log 2 := by
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hx0 _)) (ne_of_gt h12x),
      Real.log_rpow hx0]
    have hmul := congrArg (· * Real.log 2) hleg
    field_simp [ne_of_gt hlog2] at hmul
    linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by norm_num)) hlog_eq

/-- Appendix A.3: `α(x*) = 1 / θ*` and `1 / θ* ≤ α(x)` for all `x ∈ (0, 1/2)`. -/
theorem alphaTilt_xStar : alphaTilt xStar = 1 / thetaStar := by
  have hθ := thetaStar_mem_Ioo
  have hx0 : 0 < xStar := xStar_mem_Ioc.1
  have hx1 : xStar < 1 / 2 := lt_of_le_of_lt xStar_mem_Ioc.2 (by norm_num)
  have hden : 0 < 1 - log2 (1 + 2 * xStar) := one_sub_log2_pos hx0 hx1
  have hleg := entropyPlusId_eq_legendre hθ.1 (lt_trans hθ.2 (by norm_num))
  rw [thetaStar_eq] at hleg
  change 1 = -thetaStar * log2 xStar + log2 (1 + 2 * xStar) at hleg
  have hlog_inv : log2 (1 / xStar) = -log2 xStar := by
    unfold log2; rw [one_div, Real.log_inv]; ring
  unfold alphaTilt
  rw [hlog_inv, div_eq_div_iff (ne_of_gt hden) (ne_of_gt hθ.1)]
  linarith

theorem alphaTilt_ge_inv_thetaStar {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    1 / thetaStar ≤ alphaTilt x := by
  have hθ := thetaStar_mem_Ioo
  have hden : 0 < 1 - log2 (1 + 2 * x) := one_sub_log2_pos hx0 hx1
  have hleg := entropyPlusId_le_legendre hθ.1 (lt_trans hθ.2 (by norm_num)) hx0
  rw [thetaStar_eq] at hleg
  have hlog_inv : log2 (1 / x) = -log2 x := by
    unfold log2; rw [one_div, Real.log_inv]; ring
  unfold alphaTilt
  rw [hlog_inv, div_le_div_iff₀ hθ.1 hden]
  linarith

/-- Standard binomial lower bound (Cover & Thomas): `C(n, k) ≥ (1 / (n + 1)) * 2^(n * H₂(k/n))`. -/
theorem choose_ge_inv_succ_mul_two_pow_binaryEntropy {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (1 / ((n : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) * binaryEntropy ((k : ℝ) / n)) ≤ (n.choose k : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_div, binaryEntropy_zero, mul_zero, Real.rpow_zero, mul_one,
      Nat.choose_zero_right, Nat.cast_one]
    rw [div_le_one (by positivity)]
    linarith
  · by_cases hkn : k = n
    · subst hkn
      have hne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [div_self hne, binaryEntropy_one, mul_zero, Real.rpow_zero, mul_one,
        Nat.choose_self, Nat.cast_one]
      rw [div_le_one (by positivity)]
      linarith
    · -- 0 < k < n
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hkn_lt : k < n := lt_of_le_of_ne hk hkn
      let p : ℝ := (k : ℝ) / n
      have hp0 : 0 < p := by positivity
      have hp1 : p < 1 := by dsimp only [p]; rw [div_lt_one (by positivity)]; exact_mod_cast hkn_lt
      have h1p0 : 0 < 1 - p := by linarith
      let term : ℕ → ℝ := fun j => (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
      -- Show term j ≤ term k for all j ≤ n via unimodality
      have hstep_up : ∀ j : ℕ, j < k → term j ≤ term (j + 1) := by
        intro j hj
        have hjn : j < n := lt_trans hj hkn_lt
        dsimp only [term]
        have hch : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) =
            ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by
          have hnat : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) :=
            Nat.choose_succ_right_eq n j
          have hreal : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
              (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hsub : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub, pow_succ (1 - p), pow_succ p]
        have hcoeff : ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n - j : ℕ) : ℝ) * p := by
          dsimp only [p]
          have hn_pos : (0 : ℝ) < n := by positivity
          rw [show 1 - (k : ℝ) / n = ((n : ℝ) - k) / n by field_simp]
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
          rw [Nat.cast_sub (le_of_lt hjn)]
          push_cast
          have hjk : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hj
          nlinarith
        have hpos_fac : 0 ≤ p ^ j * (1 - p) ^ (n - (j + 1)) := by positivity
        have hmul : (n.choose j : ℝ) * (((j + 1 : ℕ) : ℝ) * (1 - p)) ≤
            (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
        have hmul2 : ((j + 1 : ℕ) : ℝ) * ((n.choose j : ℝ) * p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p))) ≤
            ((j + 1 : ℕ) : ℝ) * ((n.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - (j + 1))) := by
          calc _ = ((n.choose j : ℝ) * (((j + 1 : ℕ) : ℝ) * (1 - p))) * (p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
            _ ≤ ((n.choose j : ℝ) * (((n - j : ℕ) : ℝ) * p)) * (p ^ j * (1 - p) ^ (n - (j + 1))) :=
                mul_le_mul_of_nonneg_right hmul hpos_fac
            _ = (((n - j : ℕ) : ℝ) * (n.choose j : ℝ)) * (p ^ j * p * (1 - p) ^ (n - (j + 1))) := by ring
            _ = (((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ)) * (p ^ j * p * (1 - p) ^ (n - (j + 1))) := by rw [← hch]
            _ = _ := by ring
        exact le_of_mul_le_mul_left hmul2 (by positivity)
      have hstep_down : ∀ j : ℕ, k ≤ j → j < n → term (j + 1) ≤ term j := by
        intro j hkj hjn
        dsimp only [term]
        have hch : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) =
            ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by
          have hnat : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) :=
            Nat.choose_succ_right_eq n j
          have hreal : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
              (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hsub : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub, pow_succ (1 - p), pow_succ p]
        have hcoeff : ((n - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * (1 - p) := by
          dsimp only [p]
          have hn_pos : (0 : ℝ) < n := by positivity
          rw [show 1 - (k : ℝ) / n = ((n : ℝ) - k) / n by field_simp]
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
          rw [Nat.cast_sub (le_of_lt hjn)]
          push_cast
          have hjk : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
          have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
          nlinarith
        have hpos_fac : 0 ≤ p ^ j * (1 - p) ^ (n - (j + 1)) := by positivity
        have hmul : (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) * p) ≤
            (n.choose j : ℝ) * (((j + 1 : ℕ) : ℝ) * (1 - p)) :=
          mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
        have hmul2 : ((j + 1 : ℕ) : ℝ) * ((n.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - (j + 1))) ≤
            ((j + 1 : ℕ) : ℝ) * ((n.choose j : ℝ) * p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p))) := by
          calc _ = (((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ)) * (p ^ j * p * (1 - p) ^ (n - (j + 1))) := by ring
            _ = (((n - j : ℕ) : ℝ) * (n.choose j : ℝ)) * (p ^ j * p * (1 - p) ^ (n - (j + 1))) := by rw [hch]
            _ = ((n.choose j : ℝ) * (((n - j : ℕ) : ℝ) * p)) * (p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
            _ ≤ ((n.choose j : ℝ) * (((j + 1 : ℕ) : ℝ) * (1 - p))) * (p ^ j * (1 - p) ^ (n - (j + 1))) :=
                mul_le_mul_of_nonneg_right hmul hpos_fac
            _ = _ := by ring
        exact le_of_mul_le_mul_left hmul2 (by positivity)
      have hmax : ∀ j : ℕ, j ≤ n → term j ≤ term k := by
        intro j hjn
        by_cases hjk : j ≤ k
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
          have hd' : k = j + d := hd
          clear hjk hd
          induction d generalizing j with
          | zero => simp [hd']
          | succ d ih =>
            have h1 : term j ≤ term (j + 1) := hstep_up j (by omega)
            exact h1.trans (ih (j + 1) (by omega) (by omega))
        · push_neg at hjk
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hjk)
          have hd' : j = k + d := hd
          clear hjk hd
          induction d generalizing j with
          | zero => simp [hd']
          | succ d ih =>
            have h1 : term (k + d + 1) ≤ term (k + d) := hstep_down (k + d) (by omega) (by omega)
            rw [hd']
            exact h1.trans (ih (k + d) (by omega) rfl)
      -- Sum of all terms equals 1
      have hsum1 : ∑ j ∈ Finset.range (n + 1), term j = 1 := by
        have h := add_pow p (1 - p) n
        rw [add_sub_cancel, one_pow] at h
        rw [h]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [term]
        ring
      have hle_sum : 1 ≤ ((n : ℝ) + 1) * term k := by
        calc (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), term j := hsum1.symm
          _ ≤ ∑ _j ∈ Finset.range (n + 1), term k :=
              Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          _ = ((n : ℝ) + 1) * term k := by simp [Finset.sum_const, nsmul_eq_mul]
      -- Identify p^k * (1 - p)^(n - k) = 2^(-n * H₂(p))
      have hpow_eq : p ^ k * (1 - p) ^ (n - k) =
          ((2 : ℝ) ^ ((n : ℝ) * binaryEntropy p))⁻¹ := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
        rw [Real.log_inv, Real.log_rpow (by norm_num),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        unfold binaryEntropy
        rw [negPLogP_eq_of_nonneg hp0.le, negPLogP_eq_of_nonneg h1p0.le]
        have hnp : (n : ℝ) * p = (k : ℝ) := by
          dsimp only [p]; field_simp
        have hn1p : (n : ℝ) * (1 - p) = ((n - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub hk]
          dsimp only [p]; field_simp
        have hrew : -((n : ℝ) * (-(p * Real.log p) / Real.log 2 +
            -((1 - p) * Real.log (1 - p)) / Real.log 2) * Real.log 2) =
            ((n : ℝ) * p) * Real.log p + ((n : ℝ) * (1 - p)) * Real.log (1 - p) := by
          field_simp [ne_of_gt hlog2]
          ring
        rw [hrew, hnp, hn1p]
      dsimp only [term] at hle_sum
      rw [mul_assoc, hpow_eq] at hle_sum
      have h2pos : 0 < (2 : ℝ) ^ ((n : ℝ) * binaryEntropy p) := Real.rpow_pos_of_pos (by norm_num) _
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hle_sum h2pos.le
      rw [one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pos), mul_one] at hmul
      linarith

/-- Proposition 2(a) asymptotic frontier: along any sequence with `n_m → ∞`, `k_m / n_m → θ ∈ [0, 2/3)`,
`b_m / n_m → η ≥ 0` admitting injective non-alternating Hall tables, we have `η + H₂(θ) + θ ≤ 1`.
In particular, at `η = 0` (`b = 0`), `θ ≤ θ*`. -/
theorem hall_table_entropy_frontier
    {n k b : ℕ → ℕ} {θ η : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 2 / 3)
    (hn_ge : ∀ m, 2 ≤ n m)
    (htable : ∀ m, ∃ τ : TableInput (n m) (k m) (b m) → {w : Word (n m) // ¬ Alternating w},
      Function.Injective τ)
    (hn_top : Tendsto (fun m => (n m : ℝ)) atTop atTop)
    (hk_lim : Tendsto (fun m => (k m : ℝ) / (n m : ℝ)) atTop (nhds θ))
    (hb_lim : Tendsto (fun m => (b m : ℝ) / (n m : ℝ)) atTop (nhds η)) :
    η + binaryEntropy θ + θ ≤ 1 ∧ (η = 0 → θ ≤ thetaStar) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For all sufficiently large m, k m ≤ n m and the single-term volume bound gives
  -- (b m + n m * H₂(k m / n m) + k m) / n m - log2 (n m + 1) / n m ≤ 1
  have hbound : ∀ᶠ m in atTop,
      (b m : ℝ) / (n m : ℝ) + binaryEntropy ((k m : ℝ) / (n m : ℝ)) + (k m : ℝ) / (n m : ℝ) -
        log2 ((n m : ℝ) + 1) / (n m : ℝ) ≤ 1 := by
    have hk_ev : ∀ᶠ m in atTop, (k m : ℝ) / (n m : ℝ) < 1 :=
      hk_lim.eventually (Iio_mem_nhds (lt_trans hθ1 (by norm_num)))
    filter_upwards [hk_ev] with m hkm_lt
    have hn_pos : 0 < n m := by have := hn_ge m; omega
    have hn_rpos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr hn_pos
    have hk_le : k m ≤ n m := by
      have : (k m : ℝ) < (n m : ℝ) := (div_lt_one hn_rpos).mp hkm_lt
      exact_mod_cast this.le
    obtain ⟨τ, hτ⟩ := htable m
    have hvol_nat := (hall_table_finite_volume (hn_ge m) τ hτ).1
    have hterm_nat : 2 ^ b m * ((n m).choose (k m) * 2 ^ k m) ≤ 2 ^ n m := by
      have hmem : k m ∈ Finset.range (k m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hsingle : (n m).choose (k m) * 2 ^ k m ≤
          ∑ i ∈ Finset.range (k m + 1), (n m).choose i * 2 ^ i :=
        Finset.single_le_sum (f := fun i => (n m).choose i * 2 ^ i) (fun _ _ => Nat.zero_le _) hmem
      calc 2 ^ b m * ((n m).choose (k m) * 2 ^ k m)
        _ ≤ 2 ^ b m * ∑ i ∈ Finset.range (k m + 1), (n m).choose i * 2 ^ i :=
            Nat.mul_le_mul_left _ hsingle
        _ ≤ 2 ^ n m - 2 := hvol_nat
        _ ≤ 2 ^ n m := Nat.sub_le _ _
    have hterm_real : (2 : ℝ) ^ b m * (((n m).choose (k m) : ℝ) * (2 : ℝ) ^ k m) ≤ (2 : ℝ) ^ n m := by
      exact_mod_cast hterm_nat
    have hch := choose_ge_inv_succ_mul_two_pow_binaryEntropy hn_pos hk_le
    have hcomb : (1 / ((n m : ℝ) + 1)) *
        (2 : ℝ) ^ ((b m : ℝ) + (n m : ℝ) * binaryEntropy ((k m : ℝ) / (n m : ℝ)) + (k m : ℝ)) ≤
        (2 : ℝ) ^ (n m : ℝ) := by
      have hrpow : (2 : ℝ) ^ ((b m : ℝ) + (n m : ℝ) * binaryEntropy ((k m : ℝ) / (n m : ℝ)) + (k m : ℝ)) =
          (2 : ℝ) ^ b m * ((2 : ℝ) ^ ((n m : ℝ) * binaryEntropy ((k m : ℝ) / (n m : ℝ))) * (2 : ℝ) ^ k m) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
        ring
      rw [hrpow]
      calc (1 / ((n m : ℝ) + 1)) * ((2 : ℝ) ^ b m *
            ((2 : ℝ) ^ ((n m : ℝ) * binaryEntropy ((k m : ℝ) / (n m : ℝ))) * (2 : ℝ) ^ k m))
        _ = (2 : ℝ) ^ b m * (((1 / ((n m : ℝ) + 1)) *
            (2 : ℝ) ^ ((n m : ℝ) * binaryEntropy ((k m : ℝ) / (n m : ℝ)))) * (2 : ℝ) ^ k m) := by ring
        _ ≤ (2 : ℝ) ^ b m * (((n m).choose (k m) : ℝ) * (2 : ℝ) ^ k m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hch (by positivity)
        _ ≤ (2 : ℝ) ^ n m := hterm_real
        _ = (2 : ℝ) ^ (n m : ℝ) := (Real.rpow_natCast 2 (n m)).symm
    have hlog := Real.log_le_log (by positivity) hcomb
    rw [Real.log_mul (by positivity) (by positivity), one_div, Real.log_inv,
      Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (by positivity : 0 ≤ (n m : ℝ) * Real.log 2)
    unfold log2
    have hlhs : (-Real.log ((n m : ℝ) + 1) +
        ((b m : ℝ) + (n m : ℝ) * binaryEntropy ((k m : ℝ) / (n m : ℝ)) + (k m : ℝ)) * Real.log 2) /
        ((n m : ℝ) * Real.log 2) =
        (b m : ℝ) / (n m : ℝ) + binaryEntropy ((k m : ℝ) / (n m : ℝ)) + (k m : ℝ) / (n m : ℝ) -
          (Real.log ((n m : ℝ) + 1) / Real.log 2) / (n m : ℝ) := by
      field_simp [ne_of_gt hn_rpos, ne_of_gt hlog2_pos]
      ring
    have hrhs : (n m : ℝ) * Real.log 2 / ((n m : ℝ) * Real.log 2) = 1 :=
      div_self (by positivity)
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  -- Show log2 (n m + 1) / n m → 0 as n m → ∞
  have hlog_zero : Tendsto (fun m => log2 ((n m : ℝ) + 1) / (n m : ℝ)) atTop (nhds 0) := by
    have hsq : Tendsto (fun m => (2 : ℝ) * Real.sqrt ((n m : ℝ) + 1) / ((n m : ℝ) * Real.log 2))
        atTop (nhds 0) := by
      have hinv : Tendsto (fun x : ℝ => 2 / Real.log 2 * Real.sqrt (1 / x + 1 / x ^ 2)) atTop (nhds 0) := by
        have h0 : Tendsto (fun x : ℝ => (1 : ℝ) / x + 1 / x ^ 2) atTop (nhds 0) := by
          have ha : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hb : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ 2) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
          simpa using ha.add hb
        have hsr : Tendsto (fun x : ℝ => Real.sqrt (1 / x + 1 / x ^ 2)) atTop (nhds 0) := by
          have h := (Real.continuous_sqrt.tendsto 0).comp h0
          simpa [Function.comp_def] using h
        simpa using hsr.const_mul (2 / Real.log 2)
      refine (hinv.comp hn_top).congr' ?_
      filter_upwards [hn_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hm
      dsimp only [Function.comp_apply]
      have hrew : (1 : ℝ) / (n m : ℝ) + 1 / (n m : ℝ) ^ 2 = ((n m : ℝ) + 1) / (n m : ℝ) ^ 2 := by
        field_simp [ne_of_gt hm]
      rw [hrew, Real.sqrt_div (by linarith), Real.sqrt_sq hm.le]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
    · filter_upwards [hn_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hm
      unfold log2
      have hlog_nn : 0 ≤ Real.log ((n m : ℝ) + 1) := Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [hn_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hm
      unfold log2
      rw [div_div, mul_comm (Real.log 2) (n m : ℝ)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsr_pos : 0 < Real.sqrt ((n m : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
      have hlog_sr : Real.log (Real.sqrt ((n m : ℝ) + 1)) ≤ Real.sqrt ((n m : ℝ) + 1) := by
        linarith [Real.log_le_sub_one_of_pos hsr_pos]
      have hlog_eq : Real.log ((n m : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n m : ℝ) + 1)) := by
        have hsq' : (Real.sqrt ((n m : ℝ) + 1)) ^ 2 = (n m : ℝ) + 1 := Real.sq_sqrt (by linarith)
        rw [← hsq', Real.log_pow]
        norm_num
      linarith
  -- Continuous composition for binaryEntropy (k m / n m) → binaryEntropy θ
  have hH_lim : Tendsto (fun m => binaryEntropy ((k m : ℝ) / (n m : ℝ))) atTop (nhds (binaryEntropy θ)) := by
    have hmem : ∀ᶠ m in atTop, (k m : ℝ) / (n m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hk_lim.eventually (Iio_mem_nhds (lt_trans hθ1 (by norm_num : (2 / 3 : ℝ) < 1)))] with m hm
      exact ⟨by positivity, hm.le⟩
    have hcont_at : ContinuousWithinAt binaryEntropy (Set.Icc 0 1) θ :=
      continuousOn_binaryEntropy θ ⟨hθ0, by linarith⟩
    exact hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_lim hmem)
  have htot_lim : Tendsto (fun m =>
      (b m : ℝ) / (n m : ℝ) + binaryEntropy ((k m : ℝ) / (n m : ℝ)) + (k m : ℝ) / (n m : ℝ) -
        log2 ((n m : ℝ) + 1) / (n m : ℝ)) atTop (nhds (η + binaryEntropy θ + θ - 0)) :=
    ((hb_lim.add hH_lim).add hk_lim).sub hlog_zero
  have hmain : η + binaryEntropy θ + θ ≤ 1 := by
    have := le_of_tendsto htot_lim hbound
    linarith
  refine ⟨hmain, fun hη => ?_⟩
  rw [hη, zero_add] at hmain
  by_contra hgt
  push_neg at hgt
  have hlt := strictMonoOn_entropyPlusId thetaStar_mem_Icc ⟨hθ0, hθ1.le⟩ hgt
  dsimp only at hlt
  rw [thetaStar_eq] at hlt
  linarith

/-- Proposition 2(b): architecture-independent lower bound `k(C_b) ≥ θ* b > 0.227 b`
for every `b ≥ 1` on the shattered Boolean cube `C_b = {0, 1}^{[b]}`. -/
theorem cube_zero_side_bits_lower_bound {b k' : ℕ} (hb : 1 ≤ b)
    (hcomp : AdmitsCompression (Set.univ : Set (Word b)) k' 0) :
    thetaStar * (b : ℝ) ≤ (k' : ℝ) ∧ (227 / 1000 : ℝ) * (b : ℝ) < (k' : ℝ) := by
  have hθ_lb := thetaStar_bounds.1
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices hmain : thetaStar * (b : ℝ) ≤ (k' : ℝ) by
    exact ⟨hmain, lt_of_lt_of_le (mul_lt_mul_of_pos_right hθ_lb hb_pos) hmain⟩
  by_cases hkb : b < k'
  · have hθ_lt : thetaStar < 1 := lt_trans thetaStar_mem_Ioo.2 (by norm_num)
    have hkb_r : (b : ℝ) < (k' : ℝ) := by exact_mod_cast hkb
    nlinarith
  · push_neg at hkb
    have hcnt_nat := cube_zero_side_bits_count hcomp
    have hcnt : (2 : ℝ) ^ b ≤ ∑ i ∈ Finset.range (k' + 1), (b.choose i : ℝ) * 2 ^ i := by
      exact_mod_cast hcnt_nat
    have hx0 : 0 < xStar := xStar_mem_Ioc.1
    have hx1 : xStar ≤ 1 := le_trans xStar_mem_Ioc.2 (by norm_num)
    have hx_lt1 : xStar < 1 := lt_of_le_of_lt xStar_mem_Ioc.2 (by norm_num)
    have hch := chernoff_binom_sum_le (n := b) (k := k') hx0 hx1 hkb
    have h12 : (1 + 2 * xStar) ^ b = (xStar ^ thetaStar * 2) ^ b := by
      congr 1
      have hid := xStar_pow_thetaStar_eq
      have hr : xStar ^ thetaStar * xStar ^ (-thetaStar) = 1 := by
        rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
      calc 1 + 2 * xStar = 1 * (1 + 2 * xStar) := (one_mul _).symm
        _ = (xStar ^ thetaStar * xStar ^ (-thetaStar)) * (1 + 2 * xStar) := by rw [hr]
        _ = xStar ^ thetaStar * (xStar ^ (-thetaStar) * (1 + 2 * xStar)) := by ring
        _ = xStar ^ thetaStar * 2 := by rw [hid]
    have hineq : (2 : ℝ) ^ b ≤ xStar ^ (thetaStar * (b : ℝ) - (k' : ℝ)) * (2 : ℝ) ^ b := by
      calc (2 : ℝ) ^ b
        _ ≤ ∑ i ∈ Finset.range (k' + 1), (b.choose i : ℝ) * 2 ^ i := hcnt
        _ ≤ xStar ^ (-(k' : ℤ)) * (1 + 2 * xStar) ^ b := hch
        _ = xStar ^ (-(k' : ℤ)) * (xStar ^ thetaStar * 2) ^ b := by rw [h12]
        _ = (xStar ^ (-(k' : ℝ)) * xStar ^ (thetaStar * (b : ℝ))) * (2 : ℝ) ^ b := by
            rw [mul_pow, ← Real.rpow_natCast (xStar ^ thetaStar) b,
              ← Real.rpow_mul hx0.le, ← Real.rpow_intCast xStar (-(k' : ℤ))]
            push_cast
            ring
        _ = xStar ^ (thetaStar * (b : ℝ) - (k' : ℝ)) * (2 : ℝ) ^ b := by
            rw [← Real.rpow_add hx0, neg_add_eq_sub]
    have h1le : (1 : ℝ) ≤ xStar ^ (thetaStar * (b : ℝ) - (k' : ℝ)) := by
      have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      nlinarith
    have hlog := Real.log_le_log (by norm_num) h1le
    rw [Real.log_one, Real.log_rpow hx0] at hlog
    have hlogx_neg : Real.log xStar < 0 := Real.log_neg hx0 hx_lt1
    nlinarith

end InfoTheory.PaperProofs.SampleCompressionSideBits
