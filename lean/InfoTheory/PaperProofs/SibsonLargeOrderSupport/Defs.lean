import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Core Definitions for Large-Order Sibson Capacity and Input Selection

This module defines:
* The geometric classes of peak-constrained input sets `ValidSet n` (centered closed Euclidean
  balls `B_A` and full-dimensional compact convex polytopes containing `0` in their interior).
* The Euclidean nearest-point projection `proj K`, envelope `envG K`, total mass `envJ K`,
  maximal leakage `maxLeakage K`, and projected envelope measure `tau K`.
* The Gaussian Sibson functional `fAlpha`, `FAlpha`, `IAlpha`, the power-constrained feasible
  set `feasibleSet K P`, and the Sibson capacity `capacity K P α`, together with attainment
  by a maximizer via weak compactness of `feasibleSet K P`.
-/

noncomputable section

open scoped Topology ENNReal NNReal
open MeasureTheory Filter Set

namespace InfoTheory.PaperProofs.SibsonLargeOrder

/-- The ambient `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- H-representation of a full-dimensional compact convex polytope in `ℝ^n` containing `0`
in its interior. -/
structure PolytopeData (n : ℕ) where
  m : ℕ
  a : Fin m → E n
  b : Fin m → ℝ
  isCompact : IsCompact {x : E n | ∀ i, inner ℝ (a i) x ≤ b i}
  zero_mem_interior : (0 : E n) ∈ interior {x : E n | ∀ i, inner ℝ (a i) x ≤ b i}

/-- The underlying set of a polytope. -/
def PolytopeData.toSet {n : ℕ} (P : PolytopeData n) : Set (E n) :=
  {x : E n | ∀ i, inner ℝ (P.a i) x ≤ P.b i}

lemma PolytopeData.isClosed {n : ℕ} (P : PolytopeData n) : IsClosed P.toSet :=
  P.isCompact.isClosed

lemma PolytopeData.convex {n : ℕ} (P : PolytopeData n) : Convex ℝ P.toSet := by
  intro x hx y hy c d hc hd hcd i
  calc
    inner ℝ (P.a i) (c • x + d • y)
        = c * inner ℝ (P.a i) x + d * inner ℝ (P.a i) y := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    _ ≤ c * P.b i + d * P.b i := by gcongr; exact hx i; exact hy i
    _ = P.b i := by rw [← add_mul, hcd, one_mul]

/-- The two geometric classes of input sets treated in the paper:
* `ball A hA hn2`: centered closed Euclidean ball `B_A` of radius `A > 0` in dimension `n ≥ 2`.
* `polytope P`: full-dimensional compact convex polytope containing `0` in its interior
  (which also covers the 1D ball `[-A, A]`). -/
inductive ValidSet (n : ℕ) where
  | ball (A : ℝ) (hA : 0 < A) (hn2 : 2 ≤ n)
  | polytope (P : PolytopeData n)

/-- The underlying subset `K ⊆ ℝ^n` of a `ValidSet`. -/
def ValidSet.toSet {n : ℕ} : ValidSet n → Set (E n)
  | .ball A _ _ => Metric.closedBall (0 : E n) A
  | .polytope P => P.toSet

private lemma interval_polytope_eq {n : ℕ} (hn : 1 ≤ n) (hn2 : ¬ 2 ≤ n) (A : ℝ) :
    {x : E n | ∀ i : Fin 2, inner ℝ (if i.1 = 0 then EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
      else -EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) x ≤ A} = Metric.closedBall (0 : E n) A := by
  ext x
  simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ = |x ⟨0, by omega⟩| := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ j : Fin n, ‖x j‖ ^ 2 = ‖x ⟨0, by omega⟩‖ ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · intro j _ hj; exfalso; apply hj; ext; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  rw [hnorm, abs_le]
  have h0_eq : inner ℝ (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) x = x ⟨0, by omega⟩ := by
    rw [EuclideanSpace.inner_single_left]; simp
  have h1_eq : inner ℝ (-EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) x = -x ⟨0, by omega⟩ := by
    rw [inner_neg_left, h0_eq]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Fin.val_zero, ↓reduceIte, h0_eq, Fin.val_one, one_ne_zero, h1_eq] at h0 h1
    exact ⟨by linarith, h0⟩
  · intro ⟨hl, hr⟩ i
    fin_cases i
    · simp only [↓reduceIte, h0_eq]; exact hr
    · simp only [one_ne_zero, ↓reduceIte, h1_eq]; linarith

/-- Construct a `ValidSet n` representing the centered closed ball `B_A` in any dimension `n ≥ 1`
(as a 1D polytope `[-A, A]` when `n = 1`, and as `.ball` when `n ≥ 2`). -/
def ValidSet.ofBall {n : ℕ} (hn : 1 ≤ n) (A : ℝ) (hA : 0 < A) : ValidSet n :=
  if h2 : 2 ≤ n then
    .ball A hA h2
  else
    .polytope {
      m := 2
      a := fun i => if i.1 = 0 then EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
                    else -EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
      b := fun _ => A
      isCompact := by
        rw [interval_polytope_eq hn h2 A]
        exact isCompact_closedBall (0 : E n) A
      zero_mem_interior := by
        rw [interval_polytope_eq hn h2 A, mem_interior_iff_mem_nhds]
        exact Metric.closedBall_mem_nhds (0 : E n) hA
    }

lemma ValidSet.ofBall_toSet {n : ℕ} (hn : 1 ≤ n) (A : ℝ) (hA : 0 < A) :
    (ValidSet.ofBall hn A hA).toSet = Metric.closedBall (0 : E n) A := by
  unfold ValidSet.ofBall
  split_ifs with h2
  · rfl
  · exact interval_polytope_eq hn h2 A

namespace ValidSet

variable {n : ℕ} (K : ValidSet n)

lemma isCompact : IsCompact K.toSet := by
  cases K with
  | ball A _ _ => exact isCompact_closedBall 0 A
  | polytope P => exact P.isCompact

lemma isClosed : IsClosed K.toSet := K.isCompact.isClosed

lemma isBounded : Bornology.IsBounded K.toSet := K.isCompact.isBounded

lemma convex : Convex ℝ K.toSet := by
  cases K with
  | ball A _ _ => exact convex_closedBall 0 A
  | polytope P => exact P.convex

lemma zero_mem_interior : (0 : E n) ∈ interior K.toSet := by
  cases K with
  | ball A hA _ =>
    rw [toSet, mem_interior_iff_mem_nhds]
    exact Metric.closedBall_mem_nhds 0 hA
  | polytope P => exact P.zero_mem_interior

lemma zero_mem : (0 : E n) ∈ K.toSet :=
  interior_subset K.zero_mem_interior

lemma nonempty : K.toSet.Nonempty := ⟨0, K.zero_mem⟩

instance instCompactSpace : CompactSpace K.toSet :=
  isCompact_iff_compactSpace.mp K.isCompact

instance instNonempty : Nonempty K.toSet := ⟨⟨0, K.zero_mem⟩⟩

lemma exists_ball_subset : ∃ r₀ > 0, Metric.ball (0 : E n) r₀ ⊆ K.toSet := by
  have h := mem_interior_iff_mem_nhds.mp K.zero_mem_interior
  rcases Metric.mem_nhds_iff.mp h with ⟨r₀, hr₀, hsub⟩
  exact ⟨r₀, hr₀, hsub⟩

lemma exists_subset_closedBall : ∃ R > 0, K.toSet ⊆ Metric.closedBall (0 : E n) R := by
  rcases K.isBounded.subset_closedBall (0 : E n) with ⟨R, hR⟩
  refine ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))⟩

/-! ### Nearest-Point Projection -/

private lemma exists_proj (y : E n) :
    ∃ v ∈ K.toSet, ‖y - v‖ = ⨅ w : K.toSet, ‖y - w.1‖ :=
  exists_norm_eq_iInf_of_complete_convex K.nonempty K.isClosed.isComplete K.convex y

/-- Nearest-point projection `π : ℝ^n → K` onto the compact convex set `K`. -/
def proj (y : E n) : E n := (K.exists_proj y).choose

lemma proj_mem (y : E n) : K.proj y ∈ K.toSet := (K.exists_proj y).choose_spec.1

/-- Nearest-point projection valued in the subtype `K.toSet`. -/
def projSub (y : E n) : K.toSet := ⟨K.proj y, K.proj_mem y⟩

lemma norm_sub_proj_eq_iInf (y : E n) :
    ‖y - K.proj y‖ = ⨅ x : K.toSet, ‖y - x.1‖ := (K.exists_proj y).choose_spec.2

lemma norm_sub_proj_le (y : E n) {x : E n} (hx : x ∈ K.toSet) :
    ‖y - K.proj y‖ ≤ ‖y - x‖ := by
  rw [K.norm_sub_proj_eq_iInf]
  exact ciInf_le (f := fun w : K.toSet => ‖y - w.1‖)
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx⟩

lemma inner_sub_proj_le_zero (y : E n) {x : E n} (hx : x ∈ K.toSet) :
    inner ℝ (y - K.proj y) (x - K.proj y) ≤ 0 := by
  have hiff := norm_eq_iInf_iff_real_inner_le_zero K.convex (K.proj_mem y)
    (u := y) (v := K.proj y)
  exact hiff.mp (K.norm_sub_proj_eq_iInf y) x hx

lemma proj_eq_iff (y z : E n) :
    K.proj y = z ↔ z ∈ K.toSet ∧ ∀ x ∈ K.toSet, inner ℝ (y - z) (x - z) ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨K.proj_mem y, fun x hx => K.inner_sub_proj_le_zero y hx⟩
  · rintro ⟨hz, hinner⟩
    have h1 := K.inner_sub_proj_le_zero y hz
    have h2 := hinner (K.proj y) (K.proj_mem y)
    have hsum : inner ℝ (K.proj y - z) (K.proj y - z) ≤ 0 := by
      have : inner ℝ (K.proj y - z) (K.proj y - z) =
          inner ℝ (y - K.proj y) (z - K.proj y) + inner ℝ (y - z) (K.proj y - z) := by
        simp only [inner_sub_left, inner_sub_right]
        rw [real_inner_comm z (K.proj y)]
        ring
      linarith
    have hnorm : ‖K.proj y - z‖ ^ 2 ≤ 0 := by
      rwa [real_inner_self_eq_norm_sq] at hsum
    have hzero : ‖K.proj y - z‖ = 0 := by nlinarith [norm_nonneg (K.proj y - z)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

lemma proj_eq_self {y : E n} (hy : y ∈ K.toSet) : K.proj y = y := by
  rw [K.proj_eq_iff]
  exact ⟨hy, fun x _ => by simp⟩

lemma proj_lipschitz : LipschitzWith 1 K.proj := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h1 := K.inner_sub_proj_le_zero y₁ (K.proj_mem y₂)
  have h2 := K.inner_sub_proj_le_zero y₂ (K.proj_mem y₁)
  have hsq : ‖K.proj y₁ - K.proj y₂‖ ^ 2 ≤ inner ℝ (y₁ - y₂) (K.proj y₁ - K.proj y₂) := by
    rw [← real_inner_self_eq_norm_sq]
    have : inner ℝ (y₁ - y₂) (K.proj y₁ - K.proj y₂) -
        inner ℝ (K.proj y₁ - K.proj y₂) (K.proj y₁ - K.proj y₂) =
        -(inner ℝ (y₁ - K.proj y₁) (K.proj y₂ - K.proj y₁) +
          inner ℝ (y₂ - K.proj y₂) (K.proj y₁ - K.proj y₂)) := by
      simp only [inner_sub_left, inner_sub_right]
      have c1 : inner ℝ (K.proj y₁) (K.proj y₂) = inner ℝ (K.proj y₂) (K.proj y₁) :=
        real_inner_comm _ _
      linarith
    linarith
  have hcs : inner ℝ (y₁ - y₂) (K.proj y₁ - K.proj y₂) ≤ ‖y₁ - y₂‖ * ‖K.proj y₁ - K.proj y₂‖ :=
    real_inner_le_norm _ _
  by_cases h0 : ‖K.proj y₁ - K.proj y₂‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖K.proj y₁ - K.proj y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

lemma continuous_proj : Continuous K.proj := K.proj_lipschitz.continuous

lemma measurable_proj : Measurable K.proj := K.continuous_proj.measurable

lemma continuous_projSub : Continuous K.projSub :=
  K.continuous_proj.subtype_mk K.proj_mem

lemma measurable_projSub : Measurable K.projSub := K.continuous_projSub.measurable

/-- Explicit formula for nearest-point projection onto a centered closed ball. -/
lemma proj_ball {A : ℝ} (hA : 0 < A) (hn2 : 2 ≤ n) (y : E n) :
    (ValidSet.ball A hA hn2).proj y = if ‖y‖ ≤ A then y else (A / ‖y‖) • y := by
  split_ifs with hy
  · exact (ValidSet.ball A hA hn2).proj_eq_self (by simpa [ValidSet.toSet] using hy)
  · push Not at hy
    have hypos : 0 < ‖y‖ := lt_trans hA hy
    rw [(ValidSet.ball A hA hn2).proj_eq_iff]
    refine ⟨?_, ?_⟩
    · simp only [ValidSet.toSet, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hA.le hypos.le)]
      rw [div_mul_cancel₀ _ hypos.ne']
    · intro x hx
      simp only [ValidSet.toSet, Metric.mem_closedBall, dist_zero_right] at hx
      have hfactor : y - (A / ‖y‖) • y = (1 - A / ‖y‖) • y := by
        rw [sub_smul, one_smul]
      rw [hfactor, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
      have h1 : 0 ≤ 1 - A / ‖y‖ := by
        rw [sub_nonneg, div_le_one hypos]; exact hy.le
      have h2 : inner ℝ y x - (A / ‖y‖) * ‖y‖ ^ 2 ≤ 0 := by
        have hcs : inner ℝ y x ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
        have hmul : (A / ‖y‖) * ‖y‖ ^ 2 = A * ‖y‖ := by field_simp
        rw [hmul]
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2

/-! ### Envelope, Total Mass, Maximal Leakage, and Projected Measure -/

/-- The maximal-leakage envelope `g(y) = exp(-dist(y, K)^2 / 2)`. -/
def envG (y : E n) : ℝ := Real.exp (-(‖y - K.proj y‖ ^ 2) / 2)

lemma envG_pos (y : E n) : 0 < K.envG y := Real.exp_pos _

lemma envG_le_one (y : E n) : K.envG y ≤ 1 := by
  unfold envG
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

lemma continuous_envG : Continuous K.envG := by
  unfold envG
  have hproj := K.continuous_proj
  fun_prop

lemma measurable_envG : Measurable K.envG := K.continuous_envG.measurable

lemma envG_eq_one_of_mem {y : E n} (hy : y ∈ K.toSet) : K.envG y = 1 := by
  simp [envG, K.proj_eq_self hy]

/-- Gaussian upper bound on `envG` outside a ball containing `K`. -/
lemma envG_le_exp_tail {R : ℝ} (hR : K.toSet ⊆ Metric.closedBall (0 : E n) R) (y : E n)
    (hy : 2 * R ≤ ‖y‖) :
    K.envG y ≤ Real.exp (-(‖y‖ ^ 2) / 8) := by
  unfold envG
  apply Real.exp_le_exp.mpr
  have hpi : ‖K.proj y‖ ≤ R := by
    have := hR (K.proj_mem y)
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have htri : ‖y‖ / 2 ≤ ‖y - K.proj y‖ := by
    have := norm_sub_norm_le y (K.proj y)
    linarith
  nlinarith [norm_nonneg y]

/-- `y ↦ exp(-c * ‖y‖^2)` is integrable on `ℝ^n` for every `c > 0`. -/
lemma integrable_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : E n => Real.exp (-c * ‖y‖ ^ 2)) (volume : Measure (E n)) := by
  by_cases hn : n = 0
  · subst hn
    exact Integrable.of_finite
  · have : Nontrivial (E n) := by
      refine ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, ?_⟩⟩
      intro h
      have := congr_arg (fun v : E n => v ⟨0, Nat.pos_of_ne_zero hn⟩) h
      simp at this
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure (E n)))
      (f := fun r : ℝ => Real.exp (-c * r ^ 2))]
    have h1 := integrableOn_rpow_mul_exp_neg_mul_sq hc (s := ((Module.finrank ℝ (E n) - 1 : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (E n) - 1)])
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, Real.rpow_natCast]

lemma integrable_envG : Integrable K.envG (volume : Measure (E n)) := by
  rcases K.exists_subset_closedBall with ⟨R, hRpos, hR⟩
  have hdom : Integrable (fun y : E n =>
      Real.exp (4 * R ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) (volume : Measure (E n)) :=
    (integrable_exp_neg_mul_norm_sq (n := n) (by positivity)).const_mul _
  refine hdom.mono' K.measurable_envG.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (K.envG_pos y).le]
  by_cases hy : 2 * R ≤ ‖y‖
  · calc K.envG y ≤ Real.exp (-(‖y‖ ^ 2) / 8) := K.envG_le_exp_tail hR y hy
      _ = 1 * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by ring_nf
      _ ≤ Real.exp (4 * R ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by
        gcongr; exact Real.one_le_exp (by positivity)
  · push Not at hy
    calc K.envG y ≤ 1 := K.envG_le_one y
      _ = Real.exp (4 * R ^ 2 / 8) * Real.exp (-(4 * R ^ 2 / 8)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp (4 * R ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by
        gcongr
        nlinarith [norm_nonneg y]

/-- Total envelope mass `J = ∫_{ℝ^n} g(y) dy`. -/
def envJ : ℝ := ∫ y : E n, K.envG y

lemma envJ_pos : 0 < K.envJ := by
  unfold envJ
  have h := integral_pos_iff_support_of_nonneg (fun y => (K.envG_pos y).le) K.integrable_envG
  rw [h]
  have hsupp : Function.support K.envG = Set.univ := by
    ext y; simp [(K.envG_pos y).ne']
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

/-- Maximal leakage `L = log (J / (2π)^{n/2})`. -/
def maxLeakage : ℝ := Real.log (K.envJ / (2 * Real.pi) ^ ((n : ℝ) / 2))

/-- The weighted Lebesgue measure `g(y) dy` on `ℝ^n`. -/
def envLeb : Measure (E n) :=
  volume.withDensity (fun y => ENNReal.ofReal (K.envG y))

/-- The projected envelope measure `τ = π_# (g(y) dy)` on `K`. -/
def tau : Measure K.toSet :=
  K.envLeb.map K.projSub

lemma envLeb_univ : K.envLeb Set.univ = ENNReal.ofReal K.envJ := by
  unfold envLeb envJ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal K.integrable_envG
        (Filter.Eventually.of_forall fun y => (K.envG_pos y).le)]

lemma tau_univ : K.tau Set.univ = ENNReal.ofReal K.envJ := by
  unfold tau
  rw [Measure.map_apply K.measurable_projSub MeasurableSet.univ, preimage_univ, K.envLeb_univ]

instance instIsFiniteMeasure_envLeb : IsFiniteMeasure K.envLeb := by
  refine ⟨?_⟩
  rw [K.envLeb_univ]
  exact ENNReal.ofReal_lt_top

instance instIsFiniteMeasure_tau : IsFiniteMeasure K.tau := by
  refine ⟨?_⟩
  rw [K.tau_univ]
  exact ENNReal.ofReal_lt_top

lemma tau_real_univ : K.tau.real Set.univ = K.envJ := by
  rw [Measure.real, K.tau_univ, ENNReal.toReal_ofReal K.envJ_pos.le]

lemma integral_tau_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : K.toSet → F} (hf : AEStronglyMeasurable f K.tau) :
    ∫ x : K.toSet, f x ∂K.tau = ∫ y : E n, K.envG y • f (K.projSub y) := by
  unfold tau
  rw [integral_map K.measurable_projSub.aemeasurable hf]
  unfold envLeb
  rw [integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun y => ENNReal.ofReal (K.envG y)) from
          ENNReal.measurable_ofReal.comp K.measurable_envG)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; ext y
  rw [ENNReal.toReal_ofReal (K.envG_pos y).le]

/-! ### Gaussian Sibson Functional and Feasible Set -/

/-- Inner Gaussian convolution `f_α(y; μ) = ∫_K exp(-α ‖y - x‖^2 / 2) dμ(x)`. -/
def fAlpha (α : ℝ) (y : E n) (μ : ProbabilityMeasure K.toSet) : ℝ :=
  ∫ x : K.toSet, Real.exp (-α * ‖y - x.1‖ ^ 2 / 2) ∂(μ : Measure K.toSet)

lemma fAlpha_pos (α : ℝ) (y : E n) (μ : ProbabilityMeasure K.toSet) :
    0 < K.fAlpha α y μ := by
  unfold fAlpha
  have hcont : Continuous (fun x : K.toSet => Real.exp (-α * ‖y - x.1‖ ^ 2 / 2)) := by fun_prop
  have hint : Integrable (fun x : K.toSet => Real.exp (-α * ‖y - x.1‖ ^ 2 / 2))
      (μ : Measure K.toSet) := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hint
  rw [h]
  have hsupp : Function.support (fun x : K.toSet => Real.exp (-α * ‖y - x.1‖ ^ 2 / 2)) = Set.univ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

lemma fAlpha_le_envG_rpow {α : ℝ} (hα : 0 < α) (y : E n) (μ : ProbabilityMeasure K.toSet) :
    K.fAlpha α y μ ≤ (K.envG y) ^ α := by
  unfold fAlpha envG
  rw [← Real.exp_mul]
  have hbound : ∀ x : K.toSet,
      Real.exp (-α * ‖y - x.1‖ ^ 2 / 2) ≤ Real.exp (-(‖y - K.proj y‖ ^ 2) / 2 * α) := by
    intro x
    apply Real.exp_le_exp.mpr
    have hle : ‖y - K.proj y‖ ≤ ‖y - x.1‖ := K.norm_sub_proj_le y x.2
    have hsq : ‖y - K.proj y‖ ^ 2 ≤ ‖y - x.1‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (y - K.proj y), norm_nonneg (y - x.1)]) hle
    nlinarith
  calc ∫ x : K.toSet, Real.exp (-α * ‖y - x.1‖ ^ 2 / 2) ∂(μ : Measure K.toSet)
      ≤ ∫ _x : K.toSet, Real.exp (-(‖y - K.proj y‖ ^ 2) / 2 * α) ∂(μ : Measure K.toSet) := by
        apply integral_mono
        · exact (by fun_prop : Continuous fun x : K.toSet => Real.exp (-α * ‖y - x.1‖ ^ 2 / 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact integrable_const _
        · exact hbound
    _ = Real.exp (-(‖y - K.proj y‖ ^ 2) / 2 * α) := by simp

lemma fAlpha_rpow_le_envG {α : ℝ} (hα : 0 < α) (y : E n) (μ : ProbabilityMeasure K.toSet) :
    (K.fAlpha α y μ) ^ (1 / α) ≤ K.envG y := by
  calc (K.fAlpha α y μ) ^ (1 / α)
      ≤ ((K.envG y) ^ α) ^ (1 / α) :=
        Real.rpow_le_rpow (K.fAlpha_pos α y μ).le (K.fAlpha_le_envG_rpow hα y μ) (by positivity)
    _ = K.envG y := by
        rw [← Real.rpow_mul (K.envG_pos y).le, mul_one_div_cancel hα.ne', Real.rpow_one]

lemma continuous_fAlpha (α : ℝ) (μ : ProbabilityMeasure K.toSet) :
    Continuous (fun y : E n => K.fAlpha α y μ) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have hcont : Continuous (fun p : E n × K.toSet => Real.exp (-α * ‖p.1 - p.2.1‖ ^ 2 / 2)) := by
    fun_prop
  refine continuousAt_of_dominated (bound := fun _ : K.toSet => Real.exp (|α| * (‖y₀‖ + 1 +
      (K.exists_subset_closedBall.choose)) ^ 2 / 2)) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun y =>
      (by fun_prop : Continuous fun x : K.toSet => Real.exp (-α * ‖y - x.1‖ ^ 2 / 2)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hR := K.exists_subset_closedBall.choose_spec.2 x.2
    simp only [Metric.mem_closedBall, dist_zero_right] at hR
    have hy1 : ‖y‖ ≤ ‖y₀‖ + 1 := by
      have := norm_sub_norm_le y y₀
      rw [Metric.mem_ball, dist_eq_norm] at hy
      linarith
    have hnx : ‖y - x.1‖ ≤ ‖y₀‖ + 1 + K.exists_subset_closedBall.choose := by
      calc ‖y - x.1‖ ≤ ‖y‖ + ‖x.1‖ := norm_sub_le _ _
        _ ≤ ‖y₀‖ + 1 + K.exists_subset_closedBall.choose := by linarith
    have hsq : ‖y - x.1‖ ^ 2 ≤ (‖y₀‖ + 1 + K.exists_subset_closedBall.choose) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (y - x.1), norm_nonneg y₀,
        K.exists_subset_closedBall.choose_spec.1]) hnx
    have habs : -α ≤ |α| := neg_le_abs α
    nlinarith [sq_nonneg ‖y - x.1‖, abs_nonneg α]
  · refine Filter.Eventually.of_forall fun x => ?_
    exact (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt

lemma integrable_fAlpha_rpow {α : ℝ} (hα : 0 < α) (μ : ProbabilityMeasure K.toSet) :
    Integrable (fun y : E n => (K.fAlpha α y μ) ^ (1 / α)) (volume : Measure (E n)) := by
  refine K.integrable_envG.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact ((K.continuous_fAlpha α μ).rpow_const (fun y => Or.inl (K.fAlpha_pos α y μ).ne')).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (K.fAlpha_pos α y μ).le _)]
    exact K.fAlpha_rpow_le_envG hα y μ

/-- Outer integral `F_α(μ) = ∫_{ℝ^n} f_α(y; μ)^{1/α} dy`. -/
def FAlpha (α : ℝ) (μ : ProbabilityMeasure K.toSet) : ℝ :=
  ∫ y : E n, (K.fAlpha α y μ) ^ (1 / α)

lemma FAlpha_pos {α : ℝ} (hα : 0 < α) (μ : ProbabilityMeasure K.toSet) :
    0 < K.FAlpha α μ := by
  unfold FAlpha
  have h := integral_pos_iff_support_of_nonneg
    (fun y => Real.rpow_nonneg (K.fAlpha_pos α y μ).le _) (K.integrable_fAlpha_rpow hα μ)
  rw [h]
  have hsupp : Function.support (fun y => (K.fAlpha α y μ) ^ (1 / α)) = Set.univ := by
    ext y; simp [(Real.rpow_pos_of_pos (K.fAlpha_pos α y μ) _).ne']
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

lemma FAlpha_le_envJ {α : ℝ} (hα : 0 < α) (μ : ProbabilityMeasure K.toSet) :
    K.FAlpha α μ ≤ K.envJ := by
  unfold FAlpha envJ
  exact integral_mono (K.integrable_fAlpha_rpow hα μ) K.integrable_envG
    (fun y => K.fAlpha_rpow_le_envG hα y μ)

/-- Sibson `α`-mutual information `I_α(μ) = (α / (α - 1)) log (F_α(μ) / (2π)^{n/2})`. -/
def IAlpha (α : ℝ) (μ : ProbabilityMeasure K.toSet) : ℝ :=
  (α / (α - 1)) * Real.log (K.FAlpha α μ / (2 * Real.pi) ^ ((n : ℝ) / 2))

/-- Feasible set `M(K, P) = {μ ∈ P(K) : ∫_K ‖x‖^2 dμ(x) ≤ P}` for `P ∈ (0, ∞]`. -/
def feasibleSet (P : ENNReal) : Set (ProbabilityMeasure K.toSet) :=
  {μ | ∫⁻ x : K.toSet, ENNReal.ofReal (‖x.1‖ ^ 2) ∂(μ : Measure K.toSet) ≤ P}

lemma dirac_zero_mem_feasibleSet {P : ENNReal} :
    (⟨Measure.dirac ⟨0, K.zero_mem⟩, Measure.dirac.isProbabilityMeasure⟩ :
      ProbabilityMeasure K.toSet) ∈ K.feasibleSet P := by
  show (∫⁻ x : K.toSet, ENNReal.ofReal (‖x.1‖ ^ 2) ∂Measure.dirac ⟨0, K.zero_mem⟩) ≤ P
  simp

lemma feasibleSet_nonempty (P : ENNReal) : (K.feasibleSet P).Nonempty :=
  ⟨⟨Measure.dirac ⟨0, K.zero_mem⟩, Measure.dirac.isProbabilityMeasure⟩, K.dirac_zero_mem_feasibleSet⟩

lemma isClosed_feasibleSet (P : ENNReal) : IsClosed (K.feasibleSet P) := by
  by_cases hP : P = ⊤
  · subst hP
    have : K.feasibleSet ⊤ = Set.univ := by ext μ; simp [feasibleSet]
    rw [this]; exact isClosed_univ
  · let g : BoundedContinuousFunction K.toSet ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun z : K.toSet => ‖z.1‖ ^ 2, by fun_prop⟩
    have hfn : Continuous (fun μ : ProbabilityMeasure K.toSet => ∫ x : K.toSet, g x ∂μ) := by
      rw [continuous_iff_continuousAt]
      intro μ
      exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id g
    have hset : K.feasibleSet P =
        (fun μ : ProbabilityMeasure K.toSet => ∫ x : K.toSet, g x ∂μ) ⁻¹' Set.Iic P.toReal := by
      ext μ
      simp only [feasibleSet, mem_ofPred_eq, mem_preimage, mem_Iic]
      have hint : Integrable (fun x : K.toSet => ‖x.1‖ ^ 2) (μ : Measure K.toSet) :=
        (by fun_prop : Continuous fun x : K.toSet => ‖x.1‖ ^ 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      rw [ENNReal.ofReal_le_iff_le_toReal hP]
      rfl
    rw [hset]
    exact isClosed_Iic.preimage hfn

lemma isCompact_feasibleSet (P : ENNReal) : IsCompact (K.feasibleSet P) :=
  (K.isClosed_feasibleSet P).isCompact

lemma continuous_FAlpha {α : ℝ} (hα : 0 < α) :
    Continuous (K.FAlpha α) := by
  -- Use sequential continuity on the metrizable space `ProbabilityMeasure K.toSet`
  -- Wait: `ProbabilityMeasure K.toSet` is a `PseudoMetricSpace` via `LevyProkhorov` or first-countable
  -- Let's use `continuous_iff_continuousAt` and dominated convergence along `nhds μ`!
  rw [continuous_iff_continuousAt]
  intro μ₀
  refine continuousAt_of_dominated (bound := K.envG) ?_ ?_ K.integrable_envG ?_
  · exact Filter.Eventually.of_forall fun μ =>
      ((K.continuous_fAlpha α μ).rpow_const (fun y => Or.inl (K.fAlpha_pos α y μ).ne')).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun μ => Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (K.fAlpha_pos α y μ).le _)]
      exact K.fAlpha_rpow_le_envG hα y μ
  · refine Filter.Eventually.of_forall fun y => ?_
    have hf : Continuous (fun μ : ProbabilityMeasure K.toSet => K.fAlpha α y μ) := by
      rw [continuous_iff_continuousAt]
      intro μ
      let g : BoundedContinuousFunction K.toSet ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨fun x : K.toSet => Real.exp (-α * ‖y - x.1‖ ^ 2 / 2), by fun_prop⟩
      exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id g
    exact ((hf.rpow_const (fun μ => Or.inl (K.fAlpha_pos α y μ).ne')).continuousAt)

lemma continuous_IAlpha {α : ℝ} (hα : 1 < α) :
    Continuous (K.IAlpha α) := by
  unfold IAlpha
  have hαpos : 0 < α := by linarith
  exact continuous_const.mul
    (((K.continuous_FAlpha hαpos).div_const _).log (fun μ => by
      exact div_ne_zero (K.FAlpha_pos hαpos μ).ne' (by positivity)))

/-- Sibson capacity `C_α = sup_{μ ∈ M(K, P)} I_α(μ)`. -/
def capacity (P : ENNReal) (α : ℝ) : ℝ :=
  sSup (K.IAlpha α '' K.feasibleSet P)

/-- Existence of a maximizer `μ_α^* ∈ M(K, P)` attaining `C_α`. -/
lemma exists_maximizer (P : ENNReal) {α : ℝ} (hα : 1 < α) :
    ∃ μ ∈ K.feasibleSet P, K.IAlpha α μ = K.capacity P α ∧
      ∀ ν ∈ K.feasibleSet P, K.IAlpha α ν ≤ K.IAlpha α μ := by
  obtain ⟨μ, hμ, hmax⟩ := (K.isCompact_feasibleSet P).exists_isMaxOn (K.feasibleSet_nonempty P)
    (K.continuous_IAlpha hα).continuousOn
  refine ⟨μ, hμ, ?_, fun ν hν => hmax hν⟩
  apply le_antisymm
  · exact le_csSup ((K.isCompact_feasibleSet P).image (K.continuous_IAlpha hα)).bddAbove
      ⟨μ, hμ, rfl⟩
  · exact csSup_le ((K.feasibleSet_nonempty P).image _) (by rintro _ ⟨ν, hν, rfl⟩; exact hmax hν)

end ValidSet

end InfoTheory.PaperProofs.SibsonLargeOrder
