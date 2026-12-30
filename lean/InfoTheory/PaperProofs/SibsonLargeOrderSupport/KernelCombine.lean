import InfoTheory.PaperProofs.SibsonLargeOrderSupport.FlatKernel
import InfoTheory.PaperProofs.SibsonLargeOrderSupport.SphereKernel

/-!
# Lemma 1: Combined Localized Kernel Estimates (`lem:kernel`)

Combines Lemma 2 (`FlatKernel.lean`) and Lemma 3 (`SphereKernel.lean`) across the finite
face partition `F : K.FaceIdx` of any valid set `K` (centered ball `B_A` or full-dimensional
compact convex polytope containing `0` in its interior):

1. `kernel_mass_bound`: uniform mass bound `∫_{E_F} g u_α ≤ C_F` for large `α`.
2. `kernel_weak_upper_bound`: weak upper bound \eqref{eq:weak} for every nonnegative
   `ψ ∈ C_c(F)`.
3. `kernel_sphere_tail_zero`: spherical tail vanishing `lim_{R→∞} limsup_{α→∞} ∫_{|y|>R} g u_α = 0`
   when `K = B_A` (`n ≥ 2`).
4. `kernel_lower_floor_muStar` and `kernel_lower_liminf_muStar`: uniform lower floor
   `u_α(y; μ_*) ≥ b₀ > 0` on all of `ℝ^n` for large `α`, and pointwise `liminf u_α(y; μ_*) ≥ 1/q(π y)`
   whenever `q(π y) > 0`.
-/

noncomputable section

open scoped Topology ENNReal NNReal
open MeasureTheory Filter Set

namespace InfoTheory.PaperProofs.SibsonLargeOrder

namespace ValidSet

variable {n : ℕ} (K : ValidSet n)

/-! ### Helper: `ball` fiber equality up to Lebesgue null set -/

private lemma fiber_ball_sphere_ae_eq {A : ℝ} (hA : 0 < A) (hn2 : 2 ≤ n) :
    ((ValidSet.ball A hA hn2).fiber true : Set (E n)) =ᵐ[volume] {y : E n | A < ‖y‖} := by
  haveI : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [ValidSet.fiber_ball_sphere hA hn2]
  have hdiff : ({y : E n | A ≤ ‖y‖} \ {y : E n | A < ‖y‖}) = Metric.sphere (0 : E n) A := by
    ext y
    simp only [Set.mem_diff, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
  have hsub : {y : E n | A < ‖y‖} ⊆ {y : E n | A ≤ ‖y‖} :=
    fun y (hy : A < ‖y‖) => show A ≤ ‖y‖ from le_of_lt hy
  rw [ae_eq_set]
  exact ⟨by rw [hdiff]; exact Measure.addHaar_sphere volume (0 : E n) A,
    by rw [Set.diff_eq_empty.mpr hsub, measure_empty]⟩

/-! ### Lemma 1, Part (1): Uniform Facewise Mass Bound -/

/-- **Lemma 1 (Part 1):** For every face `F : K.FaceIdx`, there exist `C_F > 0` and `α₀ > 0`
(depending only on `K, F`) such that for all `α ≥ α₀` and every `μ ∈ P(K)`,
`∫_{E_F} g(y) u_α(y; μ) dy ≤ C_F`. -/
theorem kernel_mass_bound (F : K.FaceIdx) :
    ∃ C_F > 0, ∃ α₀ > 0, ∀ α ≥ α₀, ∀ (μ : ProbabilityMeasure K.toSet),
      ∫ y in K.fiber F, K.envG y * K.uAlpha α y μ ≤ C_F := by
  cases K with
  | polytope P =>
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun α hα μ => ?_⟩
    exact (ValidSet.polytope P).flat_mass_bound (by trivial) (lt_of_lt_of_le zero_lt_one hα) μ
  | ball A hA hn2 =>
    cases F with
    | false =>
      refine ⟨1, zero_lt_one, 1, zero_lt_one, fun α hα μ => ?_⟩
      exact (ValidSet.ball A hA hn2).flat_mass_bound (by rfl) (lt_of_lt_of_le zero_lt_one hα) μ
    | true =>
      rcases sphere_tail_bound hn2 hA with ⟨M_sph, hM_pos, α₀, hα₀_pos, hbound⟩
      have hW_pos : 0 < ValidSet.sphereExtMass n A := ValidSet.sphereExtMass_pos hn2 hA
      refine ⟨M_sph * ValidSet.sphereExtMass n A, mul_pos hM_pos hW_pos, α₀, hα₀_pos, fun α hα μ => ?_⟩
      rw [setIntegral_congr_set (fiber_ball_sphere_ae_eq hA hn2)]
      calc ∫ y in {y : E n | A < ‖y‖},
              (ValidSet.ball A hA hn2).envG y * (ValidSet.ball A hA hn2).uAlpha α y μ
          ≤ M_sph * ∫ y in {y : E n | A < ‖y‖}, (ValidSet.ball A hA hn2).envG y :=
            hbound α hα μ A le_rfl
        _ = M_sph * ValidSet.sphereExtMass n A := by
            rw [integral_envG_norm_gt_eq_polar hn2 hA le_rfl, sphereExtMass_eq_polar hn2 hA]

/-! ### Lemma 1, Part (2): Facewise Weak Upper Bound \eqref{eq:weak} -/

/-- **Lemma 1 (Part 2):** If `μ_α ⇒ μ` in `P(K)` along `α → ∞`, then for every face
`F : K.FaceIdx` and every nonnegative continuous `ψ : E n → ℝ` with compact support
contained in `K.face F`,
`limsup_{α → ∞} ∫_{E_F} ψ(π y) g(y) u_α(y; μ_α) dy ≤ ∫_F ψ(x) dμ(x)`. -/
theorem kernel_weak_upper_bound (F : K.FaceIdx)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure K.toSet} {μ : ProbabilityMeasure K.toSet}
    (hconv : Tendsto μs l (nhds μ))
    {ψ : E n → ℝ} (hψ_cont : ContinuousOn ψ (K.face F)) (hψ_nn : ∀ z, 0 ≤ ψ z)
    {Cψ : Set (E n)} (hCψ_comp : IsCompact Cψ) (hCψ_sub : Cψ ⊆ K.face F)
    (hψ_zero : ∀ z ∉ Cψ, ψ z = 0) :
    limsup (fun i => ∫ y in K.fiber F, ψ (K.proj y) * K.envG y * K.uAlpha (α i) y (μs i)) l ≤
      ∫ x : K.toSet, (K.face F).indicator ψ x.1 ∂(μ : Measure K.toSet) := by
  cases K with
  | polytope P =>
    have hflat := (ValidSet.polytope P).flat_weak_upper_bound (F := F) (by trivial)
      hα_top hconv hψ_cont hψ_nn hCψ_comp hCψ_sub hψ_zero
    have hbd_below : IsCoboundedUnder (· ≤ ·) l
        (fun i => ∫ y in (ValidSet.polytope P).fiber F,
          ψ ((ValidSet.polytope P).proj y) * (ValidSet.polytope P).envG y *
            (ValidSet.polytope P).uAlpha (α i) y (μs i)) :=
      isCoboundedUnder_le_of_eventually_le l (x := 0) (by
        filter_upwards [hα_top.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
        exact setIntegral_nonneg ((ValidSet.polytope P).fiber_measurable F) fun y _ =>
          mul_nonneg (mul_nonneg (hψ_nn _) ((ValidSet.polytope P).envG_pos y).le)
            ((ValidSet.polytope P).uAlpha_pos hi y (μs i)).le)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact limsup_le_of_le hbd_below (hflat ε hε)
  | ball A hA hn2 =>
    cases F with
    | false =>
      have hflat := (ValidSet.ball A hA hn2).flat_weak_upper_bound (F := false) (by rfl)
        hα_top hconv hψ_cont hψ_nn hCψ_comp hCψ_sub hψ_zero
      have hbd_below : IsCoboundedUnder (· ≤ ·) l
          (fun i => ∫ y in (ValidSet.ball A hA hn2).fiber false,
            ψ ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).envG y *
              (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)) :=
        isCoboundedUnder_le_of_eventually_le l (x := 0) (by
          filter_upwards [hα_top.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
          exact setIntegral_nonneg ((ValidSet.ball A hA hn2).fiber_measurable false) fun y _ =>
            mul_nonneg (mul_nonneg (hψ_nn _) ((ValidSet.ball A hA hn2).envG_pos y).le)
              ((ValidSet.ball A hA hn2).uAlpha_pos hi y (μs i)).le)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      exact limsup_le_of_le hbd_below (hflat ε hε)
    | true =>
      exact sphere_weak_upper_bound hn2 hA hα_top hconv hψ_cont hψ_nn

/-! ### Lemma 1, Part (3): Spherical Tail Vanishing -/

/-- **Lemma 1 (Part 3):** When `K = B_A` (`n ≥ 2`), for any family `μ_α ∈ P(B_A)` along `α → ∞`,
`lim_{R → ∞} limsup_{α → ∞} ∫_{|y| > R} g(y) u_α(y; μ_α) dy = 0`. -/
theorem kernel_sphere_tail_zero {A : ℝ} (hA : 0 < A) (hn2 : 2 ≤ n)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    (μs : ι → ProbabilityMeasure (ValidSet.ball A hA hn2).toSet) :
    Tendsto (fun R : ℝ =>
      limsup (fun i =>
        ∫ y in {y : E n | R < ‖y‖},
          (ValidSet.ball A hA hn2).envG y * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)) l)
      atTop (nhds 0) := by
  let K := ValidSet.ball A hA hn2
  rcases sphere_tail_bound hn2 hA with ⟨M_sph, hM_pos, α₀, hα₀_pos, hbound⟩
  -- First show `∫_{|y| > R} g(y) dy → 0` as `R → ∞` by dominated convergence
  have htail_g : Tendsto (fun R : ℝ => ∫ y in {y : E n | R < ‖y‖}, K.envG y) atTop (nhds 0) := by
    have heq : ∀ R : ℝ, (∫ y in {y : E n | R < ‖y‖}, K.envG y) =
        ∫ y : E n, {y : E n | R < ‖y‖}.indicator K.envG y := fun R =>
      (integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet).symm
    simp_rw [heq]
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (F := fun R y => {y : E n | R < ‖y‖}.indicator K.envG y)
      (f := fun _ => (0 : ℝ)) (bound := K.envG) (l := atTop)
      (Filter.Eventually.of_forall fun R =>
        (K.measurable_envG.indicator (isOpen_lt continuous_const continuous_norm).measurableSet).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun y => by
        by_cases hy : R < ‖y‖
        · rw [indicator_of_mem (show y ∈ {y : E n | R < ‖y‖} from hy),
              Real.norm_of_nonneg (K.envG_pos y).le]
        · rw [indicator_of_notMem (show y ∉ {y : E n | R < ‖y‖} from hy), norm_zero]
          exact (K.envG_pos y).le)
      K.integrable_envG
      (Filter.Eventually.of_forall fun y => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ‖y‖] with R hR
        rw [indicator_of_notMem (show y ∉ {z : E n | R < ‖z‖} from not_lt.mpr hR)])
    simpa using hlim
  -- Sandwich `0 ≤ limsup ≤ M_sph * ∫_{|y| > R} g(y) dy` for `R ≥ A`
  have hupper_lim : Tendsto (fun R : ℝ => M_sph * ∫ y in {y : E n | R < ‖y‖}, K.envG y)
      atTop (nhds 0) := by
    simpa using htail_g.const_mul M_sph
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop A] with R hRA
    have hbd_above : IsBoundedUnder (· ≤ ·) l
        (fun i => ∫ y in {y : E n | R < ‖y‖}, K.envG y * K.uAlpha (α i) y (μs i)) := by
      refine isBoundedUnder_of_eventually_le (a := M_sph * ∫ y in {y : E n | R < ‖y‖}, K.envG y) ?_
      filter_upwards [hα_top.eventually (eventually_ge_atTop α₀)] with i hi
      exact hbound (α i) hi (μs i) R hRA
    refine le_limsup_of_le hbd_above fun b hb => ?_
    have hev : ∀ᶠ i in l, 0 ≤ ∫ y in {y : E n | R < ‖y‖}, K.envG y * K.uAlpha (α i) y (μs i) := by
      filter_upwards [hα_top.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
      exact setIntegral_nonneg (isOpen_lt continuous_const continuous_norm).measurableSet fun y _ =>
        mul_nonneg (K.envG_pos y).le (K.uAlpha_pos hi y (μs i)).le
    rcases (hev.and hb).exists with ⟨i, h0, hib⟩
    exact le_trans h0 hib
  · filter_upwards [eventually_ge_atTop A] with R hRA
    have hbd_below : IsCoboundedUnder (· ≤ ·) l
        (fun i => ∫ y in {y : E n | R < ‖y‖}, K.envG y * K.uAlpha (α i) y (μs i)) :=
      isCoboundedUnder_le_of_eventually_le l (x := 0) (by
        filter_upwards [hα_top.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
        exact setIntegral_nonneg (isOpen_lt continuous_const continuous_norm).measurableSet fun y _ =>
          mul_nonneg (K.envG_pos y).le (K.uAlpha_pos hi y (μs i)).le)
    refine limsup_le_of_le hbd_below ?_
    filter_upwards [hα_top.eventually (eventually_ge_atTop α₀)] with i hi
    exact hbound (α i) hi (μs i) R hRA

/-! ### Lemma 1, Part (4): Uniform Floor and Pointwise `liminf` Lower Bound for `μ_*` -/

/-- **Lemma 1 (Part 4a):** There exist `b₀ > 0` and `α₀ > 0` such that
`u_α(y; μ_*) ≥ b₀` for all `α ≥ α₀` and all `y ∈ ℝ^n`. -/
theorem kernel_lower_floor_muStar (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    ∃ b₀ > 0, ∃ α₀ > 0, ∀ α ≥ α₀, ∀ y : E n, b₀ ≤ K.uAlpha α y (K.muStar hn P hP) := by
  -- For each face `F : K.FaceIdx`, obtain `(b_F > 0, α_F > 0)`
  have hface : ∀ F : K.FaceIdx,
      ∃ bF > 0, ∃ αF > 0, ∀ α ≥ αF, ∀ y ∈ K.fiber F, bF ≤ K.uAlpha α y (K.muStar hn P hP) := by
    intro F
    cases K with
    | polytope P' =>
      rcases (ValidSet.polytope P').flat_lower_floor_muStar hn P hP (F := F) (by trivial) with ⟨bF, hbF, hle⟩
      exact ⟨bF, hbF, 1, zero_lt_one, hle⟩
    | ball A hA hn2 =>
      cases F with
      | false =>
        rcases (ValidSet.ball A hA hn2).flat_lower_floor_muStar hn P hP (F := false) (by rfl) with ⟨bF, hbF, hle⟩
        exact ⟨bF, hbF, 1, zero_lt_one, hle⟩
      | true =>
        exact sphere_lower_floor_muStar hn2 hA P hP
  choose bF hbF_pos αF hαF_pos hbound using hface
  -- Take the finite `inf` of `bF` and `sup` of `αF` over the nonempty finite type `K.FaceIdx`
  haveI : Nonempty K.FaceIdx := ⟨K.faceOf 0⟩
  have huniv : (Finset.univ : Finset K.FaceIdx).Nonempty := Finset.univ_nonempty
  set b₀ : ℝ := Finset.univ.inf' huniv bF
  set α₀ : ℝ := Finset.univ.sup' huniv αF
  have hb₀_pos : 0 < b₀ := (Finset.lt_inf'_iff huniv).mpr fun F _ => hbF_pos F
  have hα₀_pos : 0 < α₀ := by
    rcases huniv with ⟨F₀, hF₀⟩
    exact lt_of_lt_of_le (hαF_pos F₀) (Finset.le_sup' αF hF₀)
  refine ⟨b₀, hb₀_pos, α₀, hα₀_pos, fun α hα y => ?_⟩
  have hy_mem : y ∈ ⋃ F : K.FaceIdx, K.fiber F := by rw [K.iUnion_fiber]; trivial
  rcases mem_iUnion.mp hy_mem with ⟨F, hyF⟩
  have hαF : αF F ≤ α := le_trans (Finset.le_sup' αF (Finset.mem_univ F)) hα
  have hb₀F : b₀ ≤ bF F := Finset.inf'_le bF (Finset.mem_univ F)
  exact le_trans hb₀F (hbound F α hαF y hyF)

/-- **Lemma 1 (Part 4b):** At every `y ∈ ℝ^n` with `q(π y) > 0` (hence Lebesgue-a.e.),
`liminf_{α → ∞} u_α(y; μ_*) ≥ 1 / q(π y)`, stated in `ε`-eventually form. -/
theorem kernel_lower_liminf_muStar (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {y : E n} (hqpos : 0 < K.qFun hn P hP (K.proj y)) :
    ∀ ε > 0, ∀ᶠ α : ℝ in atTop,
      (K.qFun hn P hP (K.proj y))⁻¹ - ε ≤ K.uAlpha α y (K.muStar hn P hP) := by
  have hy_mem : y ∈ ⋃ F : K.FaceIdx, K.fiber F := by rw [K.iUnion_fiber]; trivial
  rcases mem_iUnion.mp hy_mem with ⟨F, hyF⟩
  cases K with
  | polytope P' =>
    exact (ValidSet.polytope P').flat_lower_liminf_muStar hn P hP (by trivial) hyF hqpos
  | ball A hA hn2 =>
    cases F with
    | false =>
      exact (ValidSet.ball A hA hn2).flat_lower_liminf_muStar hn P hP (by rfl) hyF hqpos
    | true =>
      exact sphere_lower_liminf_muStar hn2 hA P hP hyF

end ValidSet

end InfoTheory.PaperProofs.SibsonLargeOrder
