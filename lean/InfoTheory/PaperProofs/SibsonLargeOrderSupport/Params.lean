import InfoTheory.PaperProofs.SibsonLargeOrderSupport.Geometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Proposition 1: Parameter Selection and Origin-Atom Phase Transition

This module formalizes Section II-C (Proposition 1, `prop:params`) of the manuscript:
* `P0 = J⁻¹ ∫_K ‖x‖^2 dτ(x)` and `H = ∫_K ‖x‖⁻² dτ(x) ∈ (0, ∞]`.
* Part 1: `H < ∞ ↔ n ≥ 3` and `J / H < P0` strictly for every `n ≥ 1`.
* Part 2: For every `P ∈ (0, ∞]`, existence and uniqueness of `(c, λ, m) ∈ [0, ∞)^3` such that
  `q(x) = c + λ‖x‖^2` and `μ_* = τ/q + m δ_0` satisfy `μ_* ∈ M(K, P)`, `c m = 0`, and
  complementary slackness `λ(∫_K ‖x‖^2 dμ_* - P) = 0`, with explicit classification into the
  three regimes `P ≥ P0`, `J/H < P < P0`, and `0 < P ≤ J/H` (`n ≥ 3`).
* Part 3: `c + λ P = J`, `∫_K q dμ ≤ J` for all `μ ∈ M(K, P)` with equality at `μ_*`, and
  `log q ∈ L¹(τ)`.
-/

noncomputable section

open scoped Topology ENNReal NNReal
open MeasureTheory Filter Set

namespace InfoTheory.PaperProofs.SibsonLargeOrder

namespace ValidSet

variable {n : ℕ} (K : ValidSet n)

/-! ### Interior Ball Agreement of `τ` and Lebesgue Measure -/

/-- If `z ∈ interior K`, then `π(y) = z ↔ y = z`. -/
lemma proj_eq_of_mem_interior {y z : E n} (hz : z ∈ interior K.toSet) :
    K.proj y = z ↔ y = z := by
  constructor
  · intro hproj
    by_contra hne
    have hdiff : y - z ≠ 0 := sub_ne_zero.mpr hne
    have hnhds := mem_interior_iff_mem_nhds.mp hz
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨r, hr, hsub⟩
    set ε := r / (2 * ‖y - z‖)
    have hε : 0 < ε := by positivity
    have hnorm : ‖(z + ε • (y - z)) - z‖ < r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
      have : ε * ‖y - z‖ = r / 2 := by unfold ε; field_simp
      linarith
    have hxK : z + ε • (y - z) ∈ K.toSet := hsub (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)
    have hle := K.inner_sub_proj_le_zero y hxK
    rw [hproj, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < ε * ‖y - z‖ ^ 2 := mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hdiff))
    linarith
  · rintro rfl
    exact K.proj_eq_self (interior_subset hz)

/-- For any open ball `B_{r₀}(0) ⊆ interior K`, the preimage `π⁻¹(B_{r₀}(0))` is `B_{r₀}(0)`. -/
lemma preimage_proj_ball_interior {r₀ : ℝ} (hsub : Metric.ball (0 : E n) r₀ ⊆ interior K.toSet) :
    K.proj ⁻¹' Metric.ball (0 : E n) r₀ = Metric.ball (0 : E n) r₀ := by
  ext y
  simp only [mem_preimage]
  constructor
  · intro hy
    have h := (K.proj_eq_of_mem_interior (hsub hy)).mp rfl
    rwa [h]
  · intro hy
    rwa [K.proj_eq_self (interior_subset (hsub hy))]

lemma exists_ball_subset_interior : ∃ r₀ > 0, Metric.ball (0 : E n) r₀ ⊆ interior K.toSet := by
  rcases Metric.isOpen_iff.mp isOpen_interior (0 : E n) K.zero_mem_interior with ⟨r₀, hr₀, hsub⟩
  exact ⟨r₀, hr₀, hsub⟩

lemma norm_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

/-- On any subset `s ⊆ interior K`, `τ` coincides with Lebesgue measure. -/
lemma lintegral_tau_indicator_interior {s : Set (E n)} (hs : MeasurableSet s)
    (hsub : s ⊆ interior K.toSet) (f : E n → ENNReal) (hf : Measurable f) :
    ∫⁻ x : K.toSet, s.indicator f x.1 ∂K.tau = ∫⁻ y in s, f y := by
  unfold tau
  rw [lintegral_map (show Measurable (fun x : K.toSet => s.indicator f x.1) from
    (hf.indicator hs).comp measurable_subtype_coe) K.measurable_projSub]
  unfold envLeb
  rw [lintegral_withDensity_eq_lintegral_mul _
        (show Measurable (fun y => ENNReal.ofReal (K.envG y)) from
          ENNReal.measurable_ofReal.comp K.measurable_envG)
        (show Measurable (fun y => s.indicator f (K.projSub y).1) from
          (hf.indicator hs).comp K.measurable_proj)]
  rw [← lintegral_indicator hs]
  congr 1
  ext y
  by_cases hy : y ∈ s
  · have hpi : K.proj y = y := K.proj_eq_self (interior_subset (hsub hy))
    have hg : K.envG y = 1 := K.envG_eq_one_of_mem (interior_subset (hsub hy))
    simp [projSub, hpi, hg, hy]
  · have hpi_not : K.proj y ∉ s := by
      intro hmem
      exact hy ((K.proj_eq_of_mem_interior (hsub hmem)).mp rfl ▸ hmem)
    simp [projSub, hy, hpi_not]

lemma tau_singleton_zero (hn : 1 ≤ n) : K.tau {⟨0, K.zero_mem⟩} = 0 := by
  have h1 : K.tau {⟨0, K.zero_mem⟩} =
      ∫⁻ x : K.toSet, ({(0 : E n)} : Set (E n)).indicator (fun _ => 1) x.1 ∂K.tau := by
    rw [← lintegral_indicator_one (measurableSet_singleton (⟨0, K.zero_mem⟩ : K.toSet))]
    congr 1; ext x
    by_cases hx : x = ⟨0, K.zero_mem⟩
    · subst hx; simp
    · have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
      simp [hx, hx1]
  rw [h1, K.lintegral_tau_indicator_interior (measurableSet_singleton 0)
    (singleton_subset_iff.mpr K.zero_mem_interior) (fun _ => 1) measurable_const,
    setLIntegral_one]
  haveI : Nontrivial (E n) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h
    have := congr_arg (fun v : E n => v ⟨0, by omega⟩) h
    simp at this
  exact measure_singleton (0 : E n)

/-- For any nonempty open subset `U ⊆ interior K`, `τ(U) > 0`. -/
lemma tau_pos_of_open_subset_interior {U : Set (E n)} (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hsub : U ⊆ interior K.toSet) :
    0 < K.tau (Subtype.val ⁻¹' U) := by
  have h1 : K.tau (Subtype.val ⁻¹' U) =
      ∫⁻ x : K.toSet, U.indicator (fun _ => 1) x.1 ∂K.tau := by
    rw [← lintegral_indicator_one (hUopen.measurableSet.preimage measurable_subtype_coe)]
    rfl
  rw [h1, K.lintegral_tau_indicator_interior hUopen.measurableSet hsub (fun _ => 1) measurable_const,
      setLIntegral_one]
  exact hUopen.measure_pos volume hUne

/-! ### Moments `P_0` and `H` (Proposition 1, Part 1) -/

/-- Natural second moment `P_0 = J⁻¹ ∫_K ‖x‖^2 dτ(x)`. -/
def P0 : ℝ := K.envJ⁻¹ * ∫ x : K.toSet, ‖x.1‖ ^ 2 ∂K.tau

/-- Inverse second moment `H = ∫_K ‖x‖⁻² dτ(x) ∈ (0, ∞]`. -/
def H_enn : ENNReal := ∫⁻ x : K.toSet, ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹) ∂K.tau

/-- Threshold `J / H` (with the convention `J / ∞ = 0`). -/
def critP : ℝ := if K.H_enn = ⊤ then 0 else K.envJ / K.H_enn.toReal

lemma integrable_norm_sq_tau : Integrable (fun x : K.toSet => ‖x.1‖ ^ 2) K.tau :=
  (by fun_prop : Continuous fun x : K.toSet => ‖x.1‖ ^ 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma P0_pos (hn : 1 ≤ n) : 0 < K.P0 := by
  unfold P0
  refine mul_pos (inv_pos.mpr K.envJ_pos) ?_
  rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) K.integrable_norm_sq_tau]
  rcases K.exists_ball_subset_interior with ⟨r₀, hr₀, hsub⟩
  let U := Metric.ball (0 : E n) r₀ \ {(0 : E n)}
  have hUopen : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hUne : U.Nonempty := by
    refine ⟨(r₀ / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < r₀ / 2), norm_single_one, mul_one]
      linarith
    · intro h
      have := congr_arg (fun v : E n => v ⟨0, by omega⟩) h
      simp at this
      linarith
  have hUsub : Subtype.val ⁻¹' U ⊆ Function.support (fun x : K.toSet => ‖x.1‖ ^ 2) := by
    intro x hx
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero]
    exact hx.2
  exact lt_of_lt_of_le (K.tau_pos_of_open_subset_interior hUopen hUne (diff_subset.trans hsub))
    (measure_mono hUsub)

lemma H_enn_pos (hn : 1 ≤ n) : 0 < K.H_enn := by
  unfold H_enn
  rcases K.exists_subset_closedBall with ⟨R, hRpos, hR⟩
  have hle : ENNReal.ofReal ((R ^ 2)⁻¹) * K.tau (Subtype.val ⁻¹' (K.toSet \ {0})) ≤
      ∫⁻ x : K.toSet, ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹) ∂K.tau := by
    calc ENNReal.ofReal ((R ^ 2)⁻¹) * K.tau (Subtype.val ⁻¹' (K.toSet \ {0}))
        = ∫⁻ _ in Subtype.val ⁻¹' (K.toSet \ {0}), ENNReal.ofReal ((R ^ 2)⁻¹) ∂K.tau := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Subtype.val ⁻¹' (K.toSet \ {0}), ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹) ∂K.tau := by
          refine setLIntegral_mono' ((K.isClosed.measurableSet.diff (measurableSet_singleton 0)).preimage
            measurable_subtype_coe) fun x hx => ?_
          apply ENNReal.ofReal_le_ofReal
          have hpos : 0 < ‖x.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx.2)
          have hleR : ‖x.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR x.2
          exact inv_anti₀ hpos (sq_le_sq' (by linarith [norm_nonneg x.1]) hleR)
      _ ≤ ∫⁻ x : K.toSet, ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹) ∂K.tau := setLIntegral_le_lintegral _ _
  have hpos1 : 0 < ENNReal.ofReal ((R ^ 2)⁻¹) := ENNReal.ofReal_pos.mpr (by positivity)
  have hpos2 : 0 < K.tau (Subtype.val ⁻¹' (K.toSet \ {0})) := by
    have heq : Subtype.val ⁻¹' (K.toSet \ {0}) = (Set.univ : Set K.toSet) \ {⟨0, K.zero_mem⟩} := by
      ext x; simp [Subtype.ext_iff]
    rw [heq, measure_diff (subset_univ _) (measurableSet_singleton _).nullMeasurableSet
      (measure_ne_top _ _), K.tau_singleton_zero hn, tsub_zero, K.tau_univ]
    exact ENNReal.ofReal_pos.mpr K.envJ_pos
  exact lt_of_lt_of_le (ENNReal.mul_pos hpos1.ne' hpos2.ne') hle

/-- **Proposition 1 (Part 1a):** `H < ∞ ↔ n ≥ 3`. -/
theorem H_lt_top_iff (hn : 1 ≤ n) : K.H_enn < ⊤ ↔ 3 ≤ n := by
  rcases K.exists_ball_subset_interior with ⟨r₀, hr₀, hsub⟩
  have hNontriv : Nontrivial (E n) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h
    have := congr_arg (fun v : E n => v ⟨0, by omega⟩) h
    simp at this
  -- Split `H_enn` into `B_{r₀}(0)` and `K \ B_{r₀}(0)`
  let B : Set (E n) := Metric.ball (0 : E n) r₀
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hsplit : K.H_enn =
      (∫⁻ x : K.toSet, B.indicator (fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) x.1 ∂K.tau) +
      (∫⁻ x : K.toSet, Bᶜ.indicator (fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) x.1 ∂K.tau) := by
    unfold H_enn
    rw [← lintegral_add_left (show Measurable (fun x : K.toSet =>
      B.indicator (fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) x.1) from
      ((ENNReal.measurable_ofReal.comp (measurable_norm.pow_const 2).inv).indicator hBmeas).comp
        measurable_subtype_coe)]
    congr 1; ext x
    by_cases hx : x.1 ∈ B <;> simp [hx]
  have hout_lt : (∫⁻ x : K.toSet, Bᶜ.indicator (fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) x.1 ∂K.tau) < ⊤ := by
    have hle : (∫⁻ x : K.toSet, Bᶜ.indicator (fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) x.1 ∂K.tau) ≤
        ∫⁻ _ : K.toSet, ENNReal.ofReal ((r₀ ^ 2)⁻¹) ∂K.tau := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x.1 ∈ Bᶜ
      · simp only [indicator_of_mem hx]
        apply ENNReal.ofReal_le_ofReal
        have hge : r₀ ≤ ‖x.1‖ := by
          simp only [B, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
          exact hx
        exact inv_anti₀ (sq_pos_of_pos hr₀) (sq_le_sq' (by linarith) hge)
      · simp [hx]
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const, K.tau_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hin_eq : (∫⁻ x : K.toSet, B.indicator (fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) x.1 ∂K.tau) =
      ∫⁻ y in B, ENNReal.ofReal ((‖y‖ ^ 2)⁻¹) :=
    K.lintegral_tau_indicator_interior hBmeas hsub _
      (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const 2).inv)
  rw [hsplit, ENNReal.add_lt_top, and_iff_left hout_lt, hin_eq]
  -- Convert `lintegral < ⊤` on `B` to `IntegrableOn`
  have haesm : AEStronglyMeasurable (fun y : E n => (‖y‖ ^ 2)⁻¹) (volume.restrict B) :=
    (measurable_norm.pow_const 2).inv.aestronglyMeasurable
  have hint_iff : (∫⁻ y in B, ENNReal.ofReal ((‖y‖ ^ 2)⁻¹)) < ⊤ ↔
      IntegrableOn (fun y : E n => (‖y‖ ^ 2)⁻¹) B volume := by
    constructor
    · intro hlt
      refine ⟨haesm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => by positivity)]
      exact hlt
    · intro hint
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => by positivity)).mp
        hint.hasFiniteIntegral
  rw [hint_iff]
  -- Apply `integrableOn_fun_norm_addHaar`!
  rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure (E n))) (f := fun r : ℝ => (r ^ 2)⁻¹),
      finrank_euclideanSpace_fin]
  have hcongr : IntegrableOn (fun r : ℝ => r ^ (n - 1) • (r ^ 2)⁻¹) (Ioo 0 r₀) volume ↔
      IntegrableOn (fun r : ℝ => r ^ ((n : ℝ) - 3)) (Ioo 0 r₀) volume := by
    refine integrableOn_congr_fun (fun r hr => ?_) measurableSet_Ioo
    have hrpos : 0 < r := hr.1
    rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_natCast r 2, ← Real.rpow_neg hrpos.le,
        ← Real.rpow_add hrpos]
    congr 1
    rw [Nat.cast_sub hn]
    push_cast; ring
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff hr₀]
  constructor
  · intro h
    have : (2 : ℝ) < (n : ℝ) := by linarith
    have : 2 < n := by exact_mod_cast this
    omega
  · intro h
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith

lemma H_enn_ne_top_of_ge_three (hn3 : 3 ≤ n) : K.H_enn ≠ ⊤ :=
  ((K.H_lt_top_iff (by omega)).mpr hn3).ne

lemma H_enn_eq_top_of_lt_three (hn : 1 ≤ n) (hn3 : ¬ 3 ≤ n) : K.H_enn = ⊤ :=
  by_contra fun h => hn3 ((K.H_lt_top_iff hn).mp (lt_top_iff_ne_top.mpr h))

lemma critP_nonneg : 0 ≤ K.critP := by
  unfold critP
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg K.envJ_pos.le ENNReal.toReal_nonneg

lemma critP_pos_of_ge_three (hn3 : 3 ≤ n) : 0 < K.critP := by
  unfold critP
  have hne := K.H_enn_ne_top_of_ge_three hn3
  simp only [hne, ↓reduceIte]
  exact div_pos K.envJ_pos (ENNReal.toReal_pos (K.H_enn_pos (by omega)).ne' hne)

lemma integrable_inv_norm_sq_tau (hn3 : 3 ≤ n) :
    Integrable (fun x : K.toSet => (‖x.1‖ ^ 2)⁻¹) K.tau := by
  refine ⟨((measurable_norm.comp measurable_subtype_coe).pow_const 2).inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => by positivity)]
  exact (K.H_lt_top_iff (by omega)).mpr hn3

lemma integral_inv_norm_sq_tau (hn3 : 3 ≤ n) :
    ∫ x : K.toSet, (‖x.1‖ ^ 2)⁻¹ ∂K.tau = K.H_enn.toReal := by
  unfold H_enn
  rw [← ofReal_integral_eq_lintegral_ofReal (K.integrable_inv_norm_sq_tau hn3)
    (Filter.Eventually.of_forall fun _ => by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]

/-- **Proposition 1 (Part 1b):** `J / H < P_0` strictly for every `n ≥ 1`. -/
theorem critP_lt_P0 (hn : 1 ≤ n) : K.critP < K.P0 := by
  by_cases hn3 : 3 ≤ n
  · have hHne := K.H_enn_ne_top_of_ge_three hn3
    have hHpos : 0 < K.H_enn.toReal := ENNReal.toReal_pos (K.H_enn_pos hn).ne' hHne
    unfold critP
    simp only [hHne, ↓reduceIte]
    -- Show `∫ (‖x‖ - t * ‖x‖⁻¹)^2 dτ > 0` for `t = sqrt(J * P0 / H)`
    set t := Real.sqrt (K.envJ * K.P0 / K.H_enn.toReal)
    have htpos : 0 < t := Real.sqrt_pos.mpr (div_pos (mul_pos K.envJ_pos (K.P0_pos hn)) hHpos)
    have ht_sq : t ^ 2 = K.envJ * K.P0 / K.H_enn.toReal :=
      Real.sq_sqrt (div_nonneg (mul_nonneg K.envJ_pos.le (K.P0_pos hn).le) hHpos.le)
    have hdiff_int : Integrable (fun x : K.toSet => ‖x.1‖ ^ 2 - 2 * t + t ^ 2 * (‖x.1‖ ^ 2)⁻¹) K.tau :=
      (K.integrable_norm_sq_tau.sub (integrable_const _)).add
        ((K.integrable_inv_norm_sq_tau hn3).const_mul _)
    have hpos_int : 0 < ∫ x : K.toSet, (‖x.1‖ ^ 2 - 2 * t + t ^ 2 * (‖x.1‖ ^ 2)⁻¹) ∂K.tau := by
      have hnonneg : ∀ᵐ x ∂K.tau, 0 ≤ ‖x.1‖ ^ 2 - 2 * t + t ^ 2 * (‖x.1‖ ^ 2)⁻¹ := by
        have hzero : ∀ᵐ x ∂K.tau, x ≠ ⟨0, K.zero_mem⟩ := by
          rw [ae_iff]; simp [K.tau_singleton_zero hn]
        filter_upwards [hzero] with x hx
        have hnx : 0 < ‖x.1‖ := norm_pos_iff.mpr (fun h => hx (Subtype.ext h))
        have hsq : ‖x.1‖ ^ 2 - 2 * t + t ^ 2 * (‖x.1‖ ^ 2)⁻¹ = (‖x.1‖ - t * ‖x.1‖⁻¹) ^ 2 := by
          field_simp; ring
        rw [hsq]; exact sq_nonneg _
      rw [integral_pos_iff_support_of_nonneg_ae hnonneg hdiff_int]
      -- Find an open subset of `B_{r₀}(0)` where `‖x‖^2 < t` and `x ≠ 0`
      rcases K.exists_ball_subset_interior with ⟨r₀, hr₀, hsub⟩
      set r₁ := min r₀ (Real.sqrt t)
      have hr₁ : 0 < r₁ := lt_min hr₀ (Real.sqrt_pos.mpr htpos)
      let U := Metric.ball (0 : E n) r₁ \ {(0 : E n)}
      have hUopen : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
      have hUne : U.Nonempty := by
        refine ⟨(r₁ / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ?_, ?_⟩
        · simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity : 0 < r₁ / 2), norm_single_one, mul_one]
          linarith
        · intro h
          have := congr_arg (fun v : E n => v ⟨0, by omega⟩) h
          simp at this; linarith
      have hUsub_int : U ⊆ interior K.toSet :=
        (diff_subset.trans (Metric.ball_subset_ball (min_le_left _ _))).trans hsub
      have hUsub_supp : Subtype.val ⁻¹' U ⊆
          Function.support (fun x : K.toSet => ‖x.1‖ ^ 2 - 2 * t + t ^ 2 * (‖x.1‖ ^ 2)⁻¹) := by
        intro x hx
        simp only [Function.mem_support, ne_eq]
        have hnx : 0 < ‖x.1‖ := norm_pos_iff.mpr hx.2
        have hlt : ‖x.1‖ < Real.sqrt t := lt_of_lt_of_le
          (mem_ball_zero_iff.mp hx.1) (min_le_right _ _)
        have hsq_lt : ‖x.1‖ ^ 2 < t := by
          calc ‖x.1‖ ^ 2 < (Real.sqrt t) ^ 2 := sq_lt_sq' (by linarith) hlt
            _ = t := Real.sq_sqrt htpos.le
        have hsq : ‖x.1‖ ^ 2 - 2 * t + t ^ 2 * (‖x.1‖ ^ 2)⁻¹ = (‖x.1‖ - t * ‖x.1‖⁻¹) ^ 2 := by
          field_simp; ring
        rw [hsq]
        have hne : ‖x.1‖ - t * ‖x.1‖⁻¹ ≠ 0 := by
          intro h
          have : ‖x.1‖ ^ 2 = t := by
            have := congr_arg (· * ‖x.1‖) h
            field_simp at this
            linarith
          linarith
        exact pow_ne_zero 2 hne
      exact lt_of_lt_of_le (K.tau_pos_of_open_subset_interior hUopen hUne hUsub_int)
        (measure_mono hUsub_supp)
    -- Evaluate the integral
    have heval : ∫ x : K.toSet, (‖x.1‖ ^ 2 - 2 * t + t ^ 2 * (‖x.1‖ ^ 2)⁻¹) ∂K.tau =
        2 * K.envJ * K.P0 - 2 * t * K.envJ := by
      have h1 : Integrable (fun x : K.toSet => ‖x.1‖ ^ 2 - 2 * t) K.tau :=
        K.integrable_norm_sq_tau.sub (integrable_const _)
      have h2 : Integrable (fun x : K.toSet => t ^ 2 * (‖x.1‖ ^ 2)⁻¹) K.tau :=
        (K.integrable_inv_norm_sq_tau hn3).const_mul _
      rw [integral_add h1 h2, integral_sub K.integrable_norm_sq_tau (integrable_const _),
          integral_const, integral_const_mul, K.integral_inv_norm_sq_tau hn3,
          K.tau_real_univ, smul_eq_mul, ht_sq]
      have hP0 : ∫ x : K.toSet, ‖x.1‖ ^ 2 ∂K.tau = K.envJ * K.P0 := by
        unfold P0; rw [mul_inv_cancel_left₀ K.envJ_pos.ne']
      rw [hP0]
      field_simp
      ring
    rw [heval] at hpos_int
    have ht_lt : t < K.P0 := by nlinarith [K.envJ_pos]
    have hsq_lt : t ^ 2 < K.P0 ^ 2 := sq_lt_sq' (by linarith [K.P0_pos hn]) ht_lt
    rw [ht_sq] at hsq_lt
    have hmul : K.envJ * K.P0 < K.P0 ^ 2 * K.H_enn.toReal := (div_lt_iff₀ hHpos).mp hsq_lt
    rw [div_lt_iff₀ hHpos]
    nlinarith [K.P0_pos hn]
  · unfold critP
    rw [K.H_enn_eq_top_of_lt_three hn hn3, if_pos rfl]
    exact K.P0_pos hn

/-! ### Monotonicity and Limits of `Z(t)`, `N(t)`, and `Φ(t)` -/

/-- `Z(t) = ∫_K (1 + t ‖x‖^2)⁻¹ dτ(x)`. -/
def Zfun (t : ℝ) : ℝ := ∫ x : K.toSet, (1 + t * ‖x.1‖ ^ 2)⁻¹ ∂K.tau

/-- `N(t) = ∫_K ‖x‖^2 (1 + t ‖x‖^2)⁻¹ dτ(x)`. -/
def Nfun (t : ℝ) : ℝ := ∫ x : K.toSet, ‖x.1‖ ^ 2 * (1 + t * ‖x.1‖ ^ 2)⁻¹ ∂K.tau

/-- `Φ(t) = N(t) / Z(t)`. -/
def Phifun (t : ℝ) : ℝ := K.Nfun t / K.Zfun t

lemma continuous_one_add_mul_norm_sq (t : ℝ) :
    Continuous (fun x : K.toSet => 1 + t * ‖x.1‖ ^ 2) :=
  continuous_const.add (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2))

lemma one_add_mul_norm_sq_pos (_K : ValidSet n) {t : ℝ} (ht : 0 ≤ t) (x : E n) :
    0 < 1 + t * ‖x‖ ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (sq_nonneg _))

lemma continuous_inv_one_add_mul_norm_sq {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x : K.toSet => (1 + t * ‖x.1‖ ^ 2)⁻¹) :=
  (K.continuous_one_add_mul_norm_sq t).inv₀ fun x => (K.one_add_mul_norm_sq_pos ht x.1).ne'

lemma Zfun_pos {t : ℝ} (ht : 0 ≤ t) : 0 < K.Zfun t := by
  unfold Zfun
  rcases K.exists_subset_closedBall with ⟨R, hRpos, hR⟩
  have hdenR : 0 < 1 + t * R ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (sq_nonneg R))
  have hint : Integrable (fun x : K.toSet => (1 + t * ‖x.1‖ ^ 2)⁻¹) K.tau :=
    (K.continuous_inv_one_add_mul_norm_sq ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : ∫ _ : K.toSet, (1 + t * R ^ 2)⁻¹ ∂K.tau ≤ ∫ x : K.toSet, (1 + t * ‖x.1‖ ^ 2)⁻¹ ∂K.tau := by
    refine integral_mono (integrable_const _) hint fun x => ?_
    have hxR : ‖x.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR x.2
    have hsq : ‖x.1‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x.1]) hxR
    exact inv_anti₀ (K.one_add_mul_norm_sq_pos ht x.1) (by nlinarith)
  rw [integral_const, K.tau_real_univ, smul_eq_mul] at hle
  exact lt_of_lt_of_le (mul_pos K.envJ_pos (inv_pos.mpr hdenR)) hle

lemma Phifun_zero : K.Phifun 0 = K.P0 := by
  unfold Phifun Nfun Zfun P0
  simp [K.tau_real_univ, div_eq_inv_mul]

lemma continuousOn_Zfun : ContinuousOn K.Zfun (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_restrict]
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, ht₀⟩
  refine continuousAt_of_dominated (bound := fun _ : K.toSet => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · exact Filter.Eventually.of_forall fun ⟨t, ht⟩ =>
      (K.continuous_inv_one_add_mul_norm_sq ht).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ⟨t, ht⟩ => Filter.Eventually.of_forall fun x => ?_
    have ht' : 0 ≤ t := ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (K.one_add_mul_norm_sq_pos ht' x.1).le)]
    exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg ht' (sq_nonneg ‖x.1‖)])
  · refine Filter.Eventually.of_forall fun x => ?_
    have hcont : Continuous (fun t : Set.Ici (0 : ℝ) => (1 + (t : ℝ) * ‖x.1‖ ^ 2)⁻¹) :=
      (continuous_const.add (continuous_subtype_val.mul continuous_const)).inv₀
        fun ⟨t, ht⟩ => (K.one_add_mul_norm_sq_pos ht x.1).ne'
    exact hcont.continuousAt

lemma continuousOn_Nfun : ContinuousOn K.Nfun (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_restrict]
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, ht₀⟩
  refine continuousAt_of_dominated (bound := fun x : K.toSet => ‖x.1‖ ^ 2) ?_ ?_ K.integrable_norm_sq_tau ?_
  · exact Filter.Eventually.of_forall fun ⟨t, ht⟩ =>
      (((continuous_norm.comp continuous_subtype_val).pow 2).mul
        (K.continuous_inv_one_add_mul_norm_sq ht)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ⟨t, ht⟩ => Filter.Eventually.of_forall fun x => ?_
    have ht' : 0 ≤ t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (K.one_add_mul_norm_sq_pos ht' x.1).le))]
    calc ‖x.1‖ ^ 2 * (1 + t * ‖x.1‖ ^ 2)⁻¹
        ≤ ‖x.1‖ ^ 2 * 1 := by
          gcongr
          exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg ht' (sq_nonneg ‖x.1‖)])
      _ = ‖x.1‖ ^ 2 := mul_one _
  · refine Filter.Eventually.of_forall fun x => ?_
    have hcont : Continuous (fun t : Set.Ici (0 : ℝ) => ‖x.1‖ ^ 2 * (1 + (t : ℝ) * ‖x.1‖ ^ 2)⁻¹) :=
      continuous_const.mul ((continuous_const.add (continuous_subtype_val.mul continuous_const)).inv₀
        fun ⟨t, ht⟩ => (K.one_add_mul_norm_sq_pos ht x.1).ne')
    exact hcont.continuousAt

lemma continuousOn_Phifun : ContinuousOn K.Phifun (Set.Ici 0) :=
  K.continuousOn_Nfun.div K.continuousOn_Zfun fun t ht => (K.Zfun_pos ht).ne'

/-- Strict decrease of `Φ` on `[0, ∞)` proved directly by double-integral symmetrization. -/
lemma strictAntiOn_Phifun (hn : 1 ≤ n) : StrictAntiOn K.Phifun (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁' : 0 ≤ t₁ := ht₁
  have ht₂' : 0 ≤ t₂ := ht₂
  unfold Phifun
  rw [div_lt_div_iff₀ (K.Zfun_pos ht₂') (K.Zfun_pos ht₁')]
  suffices hpos : 0 < K.Nfun t₁ * K.Zfun t₂ - K.Nfun t₂ * K.Zfun t₁ by linarith
  let f : K.toSet × K.toSet → ℝ := fun p =>
    (‖p.1.1‖ ^ 2 - ‖p.2.1‖ ^ 2) ^ 2 /
      ((1 + t₁ * ‖p.1.1‖ ^ 2) * (1 + t₂ * ‖p.1.1‖ ^ 2) *
       (1 + t₁ * ‖p.2.1‖ ^ 2) * (1 + t₂ * ‖p.2.1‖ ^ 2))
  have hf_cont : Continuous f := by
    have hnum : Continuous (fun p : K.toSet × K.toSet => (‖p.1.1‖ ^ 2 - ‖p.2.1‖ ^ 2) ^ 2) :=
      ((((continuous_norm.comp continuous_subtype_val).comp continuous_fst).pow 2).sub
        (((continuous_norm.comp continuous_subtype_val).comp continuous_snd).pow 2)).pow 2
    have hden : Continuous (fun p : K.toSet × K.toSet =>
        (1 + t₁ * ‖p.1.1‖ ^ 2) * (1 + t₂ * ‖p.1.1‖ ^ 2) *
        (1 + t₁ * ‖p.2.1‖ ^ 2) * (1 + t₂ * ‖p.2.1‖ ^ 2)) :=
      (((K.continuous_one_add_mul_norm_sq t₁).comp continuous_fst).mul
       ((K.continuous_one_add_mul_norm_sq t₂).comp continuous_fst) |>.mul
       ((K.continuous_one_add_mul_norm_sq t₁).comp continuous_snd) |>.mul
       ((K.continuous_one_add_mul_norm_sq t₂).comp continuous_snd))
    refine hnum.div hden fun p => ?_
    have d1 := K.one_add_mul_norm_sq_pos ht₁' p.1.1
    have d2 := K.one_add_mul_norm_sq_pos ht₂' p.1.1
    have d3 := K.one_add_mul_norm_sq_pos ht₁' p.2.1
    have d4 := K.one_add_mul_norm_sq_pos ht₂' p.2.1
    positivity
  have hf_int : Integrable f (K.tau.prod K.tau) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod_eq : K.Nfun t₁ * K.Zfun t₂ - K.Nfun t₂ * K.Zfun t₁ =
      ((t₂ - t₁) / 2) * ∫ p : K.toSet × K.toSet, f p ∂(K.tau.prod K.tau) := by
    have h1 : K.Nfun t₁ * K.Zfun t₂ =
        ∫ p : K.toSet × K.toSet,
          (‖p.1.1‖ ^ 2 * (1 + t₁ * ‖p.1.1‖ ^ 2)⁻¹) * (1 + t₂ * ‖p.2.1‖ ^ 2)⁻¹ ∂(K.tau.prod K.tau) := by
      unfold Nfun Zfun
      rw [← integral_prod_mul]
    have h2 : K.Nfun t₂ * K.Zfun t₁ =
        ∫ p : K.toSet × K.toSet,
          (‖p.1.1‖ ^ 2 * (1 + t₂ * ‖p.1.1‖ ^ 2)⁻¹) * (1 + t₁ * ‖p.2.1‖ ^ 2)⁻¹ ∂(K.tau.prod K.tau) := by
      unfold Nfun Zfun
      rw [← integral_prod_mul]
    have hswap : ∀ g : K.toSet × K.toSet → ℝ,
        ∫ p : K.toSet × K.toSet, g p.swap ∂(K.tau.prod K.tau) =
        ∫ p : K.toSet × K.toSet, g p ∂(K.tau.prod K.tau) := by
      intro g
      exact (Measure.measurePreserving_swap (μ := K.tau) (ν := K.tau)).integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding g
    have h2_swap : K.Nfun t₂ * K.Zfun t₁ =
        ∫ p : K.toSet × K.toSet,
          (‖p.2.1‖ ^ 2 * (1 + t₂ * ‖p.2.1‖ ^ 2)⁻¹) * (1 + t₁ * ‖p.1.1‖ ^ 2)⁻¹ ∂(K.tau.prod K.tau) := by
      rw [h2]
      exact (hswap (fun p => (‖p.1.1‖ ^ 2 * (1 + t₂ * ‖p.1.1‖ ^ 2)⁻¹) * (1 + t₁ * ‖p.2.1‖ ^ 2)⁻¹)).symm
    have h1_swap : K.Nfun t₁ * K.Zfun t₂ =
        ∫ p : K.toSet × K.toSet,
          (‖p.2.1‖ ^ 2 * (1 + t₁ * ‖p.2.1‖ ^ 2)⁻¹) * (1 + t₂ * ‖p.1.1‖ ^ 2)⁻¹ ∂(K.tau.prod K.tau) := by
      rw [h1]
      exact (hswap (fun p => (‖p.1.1‖ ^ 2 * (1 + t₁ * ‖p.1.1‖ ^ 2)⁻¹) * (1 + t₂ * ‖p.2.1‖ ^ 2)⁻¹)).symm
    have hintA : Integrable (fun p : K.toSet × K.toSet =>
        (‖p.1.1‖ ^ 2 * (1 + t₁ * ‖p.1.1‖ ^ 2)⁻¹) * (1 + t₂ * ‖p.2.1‖ ^ 2)⁻¹) (K.tau.prod K.tau) :=
      ((((continuous_norm.comp continuous_subtype_val).pow 2).mul
          (K.continuous_inv_one_add_mul_norm_sq ht₁') |>.comp continuous_fst).mul
        ((K.continuous_inv_one_add_mul_norm_sq ht₂').comp continuous_snd)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hintB : Integrable (fun p : K.toSet × K.toSet =>
        (‖p.2.1‖ ^ 2 * (1 + t₁ * ‖p.2.1‖ ^ 2)⁻¹) * (1 + t₂ * ‖p.1.1‖ ^ 2)⁻¹) (K.tau.prod K.tau) :=
      ((((continuous_norm.comp continuous_subtype_val).pow 2).mul
          (K.continuous_inv_one_add_mul_norm_sq ht₁') |>.comp continuous_snd).mul
        ((K.continuous_inv_one_add_mul_norm_sq ht₂').comp continuous_fst)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hintC : Integrable (fun p : K.toSet × K.toSet =>
        (‖p.1.1‖ ^ 2 * (1 + t₂ * ‖p.1.1‖ ^ 2)⁻¹) * (1 + t₁ * ‖p.2.1‖ ^ 2)⁻¹) (K.tau.prod K.tau) :=
      ((((continuous_norm.comp continuous_subtype_val).pow 2).mul
          (K.continuous_inv_one_add_mul_norm_sq ht₂') |>.comp continuous_fst).mul
        ((K.continuous_inv_one_add_mul_norm_sq ht₁').comp continuous_snd)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hintD : Integrable (fun p : K.toSet × K.toSet =>
        (‖p.2.1‖ ^ 2 * (1 + t₂ * ‖p.2.1‖ ^ 2)⁻¹) * (1 + t₁ * ‖p.1.1‖ ^ 2)⁻¹) (K.tau.prod K.tau) :=
      ((((continuous_norm.comp continuous_subtype_val).pow 2).mul
          (K.continuous_inv_one_add_mul_norm_sq ht₂') |>.comp continuous_snd).mul
        ((K.continuous_inv_one_add_mul_norm_sq ht₁').comp continuous_fst)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hsum1 : K.Nfun t₁ * K.Zfun t₂ + K.Nfun t₁ * K.Zfun t₂ =
        ∫ p : K.toSet × K.toSet,
          ((‖p.1.1‖ ^ 2 * (1 + t₁ * ‖p.1.1‖ ^ 2)⁻¹) * (1 + t₂ * ‖p.2.1‖ ^ 2)⁻¹ +
           (‖p.2.1‖ ^ 2 * (1 + t₁ * ‖p.2.1‖ ^ 2)⁻¹) * (1 + t₂ * ‖p.1.1‖ ^ 2)⁻¹) ∂(K.tau.prod K.tau) := by
      rw [integral_add hintA hintB, ← h1, ← h1_swap]
    have hsum2 : K.Nfun t₂ * K.Zfun t₁ + K.Nfun t₂ * K.Zfun t₁ =
        ∫ p : K.toSet × K.toSet,
          ((‖p.1.1‖ ^ 2 * (1 + t₂ * ‖p.1.1‖ ^ 2)⁻¹) * (1 + t₁ * ‖p.2.1‖ ^ 2)⁻¹ +
           (‖p.2.1‖ ^ 2 * (1 + t₂ * ‖p.2.1‖ ^ 2)⁻¹) * (1 + t₁ * ‖p.1.1‖ ^ 2)⁻¹) ∂(K.tau.prod K.tau) := by
      rw [integral_add hintC hintD, ← h2, ← h2_swap]
    have hintAB : Integrable (fun p : K.toSet × K.toSet =>
        (‖p.1.1‖ ^ 2 * (1 + t₁ * ‖p.1.1‖ ^ 2)⁻¹) * (1 + t₂ * ‖p.2.1‖ ^ 2)⁻¹ +
        (‖p.2.1‖ ^ 2 * (1 + t₁ * ‖p.2.1‖ ^ 2)⁻¹) * (1 + t₂ * ‖p.1.1‖ ^ 2)⁻¹) (K.tau.prod K.tau) :=
      hintA.add hintB
    have hintCD : Integrable (fun p : K.toSet × K.toSet =>
        (‖p.1.1‖ ^ 2 * (1 + t₂ * ‖p.1.1‖ ^ 2)⁻¹) * (1 + t₁ * ‖p.2.1‖ ^ 2)⁻¹ +
        (‖p.2.1‖ ^ 2 * (1 + t₂ * ‖p.2.1‖ ^ 2)⁻¹) * (1 + t₁ * ‖p.1.1‖ ^ 2)⁻¹) (K.tau.prod K.tau) :=
      hintC.add hintD
    have hcombine : 2 * (K.Nfun t₁ * K.Zfun t₂ - K.Nfun t₂ * K.Zfun t₁) =
        (t₂ - t₁) * ∫ p : K.toSet × K.toSet, f p ∂(K.tau.prod K.tau) := by
      have h2lhs : 2 * (K.Nfun t₁ * K.Zfun t₂ - K.Nfun t₂ * K.Zfun t₁) =
          (K.Nfun t₁ * K.Zfun t₂ + K.Nfun t₁ * K.Zfun t₂) -
          (K.Nfun t₂ * K.Zfun t₁ + K.Nfun t₂ * K.Zfun t₁) := by ring
      rw [h2lhs, hsum1, hsum2, ← integral_sub hintAB hintCD, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      have d1 := K.one_add_mul_norm_sq_pos ht₁' p.1.1
      have d2 := K.one_add_mul_norm_sq_pos ht₂' p.1.1
      have d3 := K.one_add_mul_norm_sq_pos ht₁' p.2.1
      have d4 := K.one_add_mul_norm_sq_pos ht₂' p.2.1
      simp only [f]
      field_simp
      ring
    linarith
  rw [hprod_eq]
  refine mul_pos (by linarith) ?_
  rw [integral_pos_iff_support_of_nonneg (fun p => by
    have d1 := K.one_add_mul_norm_sq_pos ht₁' p.1.1
    have d2 := K.one_add_mul_norm_sq_pos ht₂' p.1.1
    have d3 := K.one_add_mul_norm_sq_pos ht₁' p.2.1
    have d4 := K.one_add_mul_norm_sq_pos ht₂' p.2.1
    simp only [f]; positivity) hf_int]
  rcases K.exists_ball_subset_interior with ⟨r₀, hr₀, hsub⟩
  let U₁ := Metric.ball (0 : E n) (r₀ / 3)
  let U₂ := {x : E n | 2 * r₀ / 3 < ‖x‖ ∧ ‖x‖ < r₀}
  have hU₁open : IsOpen U₁ := Metric.isOpen_ball
  have hU₁ne : U₁.Nonempty := ⟨0, by simp [U₁, hr₀]⟩
  have hU₁sub : U₁ ⊆ interior K.toSet :=
    (Metric.ball_subset_ball (by linarith)).trans hsub
  have hU₂open : IsOpen U₂ :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU₂ne : U₂.Nonempty := by
    refine ⟨(5 * r₀ / 6) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ?_, ?_⟩
    · simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 5 * r₀ / 6),
        norm_single_one, mul_one]; linarith
    · simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 5 * r₀ / 6),
        norm_single_one, mul_one]; linarith
  have hU₂sub : U₂ ⊆ interior K.toSet := by
    intro x hx; exact hsub (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)
  have hprod_sub : (Subtype.val ⁻¹' U₁) ×ˢ (Subtype.val ⁻¹' U₂) ⊆ Function.support f := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Function.mem_support, ne_eq, f]
    have h1 : ‖x.1‖ < r₀ / 3 := by simpa [U₁, Metric.mem_ball, dist_zero_right] using hx
    have h2 : 2 * r₀ / 3 < ‖y.1‖ := hy.1
    have hne : ‖x.1‖ ^ 2 - ‖y.1‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x.1, norm_nonneg y.1]
    have hd1 := K.one_add_mul_norm_sq_pos ht₁' x.1
    have hd2 := K.one_add_mul_norm_sq_pos ht₂' x.1
    have hd3 := K.one_add_mul_norm_sq_pos ht₁' y.1
    have hd4 := K.one_add_mul_norm_sq_pos ht₂' y.1
    exact div_ne_zero (pow_ne_zero 2 hne) (by positivity)
  have hpos1 := K.tau_pos_of_open_subset_interior hU₁open hU₁ne hU₁sub
  have hpos2 := K.tau_pos_of_open_subset_interior hU₂open hU₂ne hU₂sub
  calc (0 : ENNReal) < K.tau (Subtype.val ⁻¹' U₁) * K.tau (Subtype.val ⁻¹' U₂) :=
        ENNReal.mul_pos hpos1.ne' hpos2.ne'
    _ = (K.tau.prod K.tau) ((Subtype.val ⁻¹' U₁) ×ˢ (Subtype.val ⁻¹' U₂)) :=
        (Measure.prod_prod _ _).symm
    _ ≤ (K.tau.prod K.tau) (Function.support f) := measure_mono hprod_sub

/-- `lim_{t → ∞} Φ(t) = J / H` (with `J / ∞ = 0`). -/
lemma tendsto_Phifun_atTop (hn : 1 ≤ n) :
    Tendsto K.Phifun atTop (nhds K.critP) := by
  -- Write `Φ(t) = (t * N(t)) / (t * Z(t))` for `t > 0`
  have hnum : Tendsto (fun t : ℝ => t * K.Nfun t) atTop (nhds K.envJ) := by
    have heq : ∀ᶠ t : ℝ in atTop, t * K.Nfun t =
        ∫ x : K.toSet, (t * ‖x.1‖ ^ 2) / (1 + t * ‖x.1‖ ^ 2) ∂K.tau := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      unfold Nfun
      rw [← integral_const_mul]
      congr 1; ext x; ring
    rw [tendsto_congr' heq]
    have htarget : K.envJ = ∫ _ : K.toSet, (1 : ℝ) ∂K.tau := by
      simp [K.tau_real_univ]
    rw [htarget]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact ((continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2)).div
        (K.continuous_one_add_mul_norm_sq t)
        fun x => (K.one_add_mul_norm_sq_pos ht.le x.1).ne').aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      refine Filter.Eventually.of_forall fun x => ?_
      have hden := K.one_add_mul_norm_sq_pos ht.le x.1
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg ht.le (sq_nonneg _)) hden.le)]
      exact (div_le_one hden).mpr (by linarith)
    · have hzero : ∀ᵐ x ∂K.tau, x ≠ ⟨0, K.zero_mem⟩ := by
        rw [ae_iff]; simp [K.tau_singleton_zero hn]
      filter_upwards [hzero] with x hx
      have hnx : 0 < ‖x.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (Subtype.ext h)))
      have h1 : ∀ᶠ t : ℝ in atTop, (t * ‖x.1‖ ^ 2) / (1 + t * ‖x.1‖ ^ 2) =
          ((t * ‖x.1‖ ^ 2)⁻¹ + 1)⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hpos : 0 < t * ‖x.1‖ ^ 2 := mul_pos ht hnx
        have hden : 0 < 1 + t * ‖x.1‖ ^ 2 := by linarith
        have hden2 : 0 < (t * ‖x.1‖ ^ 2)⁻¹ + 1 := by positivity
        rw [div_eq_iff hden.ne', eq_inv_mul_iff_mul_eq₀ hden2.ne']
        field_simp [ht.ne', hnx.ne']
        rw [mul_add, mul_one_div_cancel hnx.ne']
        ring
      rw [tendsto_congr' h1]
      have hinv : Tendsto (fun t : ℝ => (t * ‖x.1‖ ^ 2)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const hnx)
      simpa using (hinv.add (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)
  by_cases hn3 : 3 ≤ n
  · -- Finite `H` case: `t * Z(t) → H`
    have hden : Tendsto (fun t : ℝ => t * K.Zfun t) atTop (nhds K.H_enn.toReal) := by
      have heq : ∀ᶠ t : ℝ in atTop, t * K.Zfun t =
          ∫ x : K.toSet, t / (1 + t * ‖x.1‖ ^ 2) ∂K.tau := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
        unfold Zfun
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [div_eq_mul_inv]
      rw [tendsto_congr' heq, ← K.integral_inv_norm_sq_tau hn3]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x : K.toSet => (‖x.1‖ ^ 2)⁻¹) ?_ ?_ (K.integrable_inv_norm_sq_tau hn3) ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact (continuous_const.div (K.continuous_one_add_mul_norm_sq t)
          fun x => (K.one_add_mul_norm_sq_pos ht.le x.1).ne').aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hzero : ∀ᵐ x ∂K.tau, x ≠ ⟨0, K.zero_mem⟩ := by
          rw [ae_iff]; simp [K.tau_singleton_zero hn]
        filter_upwards [hzero] with x hx
        have hnx : 0 < ‖x.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (Subtype.ext h)))
        have hden := K.one_add_mul_norm_sq_pos ht.le x.1
        rw [Real.norm_of_nonneg (div_nonneg ht.le hden.le), div_le_iff₀ hden]
        have : (‖x.1‖ ^ 2)⁻¹ * (1 + t * ‖x.1‖ ^ 2) = (‖x.1‖ ^ 2)⁻¹ + t := by
          rw [mul_add, mul_one, ← mul_assoc, mul_comm _ t, mul_assoc, inv_mul_cancel₀ hnx.ne', mul_one]
        rw [this]
        linarith [inv_pos.mpr hnx]
      · have hzero : ∀ᵐ x ∂K.tau, x ≠ ⟨0, K.zero_mem⟩ := by
          rw [ae_iff]; simp [K.tau_singleton_zero hn]
        filter_upwards [hzero] with x hx
        have hnx : 0 < ‖x.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (Subtype.ext h)))
        have h1 : ∀ᶠ t : ℝ in atTop, t / (1 + t * ‖x.1‖ ^ 2) = (t⁻¹ + ‖x.1‖ ^ 2)⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hden := K.one_add_mul_norm_sq_pos ht.le x.1
          have hden2 : 0 < t⁻¹ + ‖x.1‖ ^ 2 := by positivity
          rw [div_eq_iff hden.ne', eq_inv_mul_iff_mul_eq₀ hden2.ne']
          field_simp [ht.ne']
        rw [tendsto_congr' h1]
        have hinv := tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := ‖x.1‖ ^ 2))
        simpa using hinv.inv₀ (by linarith : (0 : ℝ) + ‖x.1‖ ^ 2 ≠ 0)
    have hHne := K.H_enn_ne_top_of_ge_three hn3
    have hHpos : 0 < K.H_enn.toReal := ENNReal.toReal_pos (K.H_enn_pos hn).ne' hHne
    unfold critP
    simp only [hHne, ↓reduceIte]
    have hdiv : ∀ᶠ t : ℝ in atTop, K.Phifun t = (t * K.Nfun t) / (t * K.Zfun t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      unfold Phifun
      rw [mul_div_mul_left _ _ ht.ne']
    rw [tendsto_congr' hdiv]
    exact hnum.div hden hHpos.ne'
  · -- Infinite `H` case (`n ≤ 2`): `t * Z(t) → ∞`, so `Φ(t) → 0`
    have hHeq := K.H_enn_eq_top_of_lt_three hn hn3
    unfold critP
    simp only [hHeq, ↓reduceIte]
    have hden_top : Tendsto (fun t : ℝ => t * K.Zfun t) atTop atTop := by
      rw [tendsto_atTop]
      intro M
      -- Since `H_enn = ⊤`, by monotone convergence on `min (‖x‖⁻²) k` we can pick `δ > 0`
      -- such that `∫_{‖x‖ ≥ δ} ‖x‖⁻² dτ > max M 0 + 1`
      have hsup : ⨆ k : ℕ, ∫⁻ x : K.toSet,
          (if (1 / ((k : ℝ) + 1)) ≤ ‖x.1‖ then ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹) else 0) ∂K.tau = ⊤ := by
        rw [← lintegral_iSup]
        · rw [← hHeq]; unfold H_enn
          refine lintegral_congr_ae ?_
          have hzero : ∀ᵐ x ∂K.tau, x ≠ ⟨0, K.zero_mem⟩ := by
            rw [ae_iff]; simp [K.tau_singleton_zero hn]
          filter_upwards [hzero] with x hx
          have hnx : 0 < ‖x.1‖ := norm_pos_iff.mpr (fun h => hx (Subtype.ext h))
          apply le_antisymm
          · exact iSup_le fun k => by split_ifs <;> simp
          · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hnx
            exact le_iSup_of_le k (by rw [if_pos hk.le])
        · intro k
          exact Measurable.ite (measurableSet_le measurable_const (measurable_norm.comp measurable_subtype_coe))
            (ENNReal.measurable_ofReal.comp ((measurable_norm.comp measurable_subtype_coe).pow_const 2).inv)
            measurable_const
        · intro k₁ k₂ hle x
          dsimp only
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            have hinv_le : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := by gcongr
            linarith
          · exact bot_le
          · exact le_rfl
      have hlt : ENNReal.ofReal (max M 0 + 2) <
          ⨆ k : ℕ, ∫⁻ x : K.toSet,
            (if (1 / ((k : ℝ) + 1)) ≤ ‖x.1‖ then ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹) else 0) ∂K.tau := by
        rw [hsup]; exact ENNReal.ofReal_lt_top
      rcases lt_iSup_iff.mp hlt with ⟨k, hk⟩
      set δ : ℝ := 1 / ((k : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      -- On `{‖x‖ ≥ δ}`, for `t ≥ 1 / δ^2`, `t / (1 + t ‖x‖^2) ≥ (1 / 2) ‖x‖⁻²`
      -- Even simpler: for `t ≥ 2 / δ^2`, `1 + t ‖x‖^2 ≤ (3/2) t ‖x‖^2` so `t / (1 + t ‖x‖^2) ≥ (2/3) ‖x‖⁻²`
      -- Or pick `M' = max M 0 + 2` and `t ≥ 1 / δ^2` gives `≥ (1/2) * (max M 0 + 2)` — use `2 * max M 0 + 2`!
      -- Wait: let's just use `t ≥ (max M 0 + 2) / δ^2` so `(1 + (t δ^2)⁻¹)⁻¹ ≥ (1 + 1 / 2)⁻¹ = 2/3` — wait,
      -- if we bound `M_target = 2 * (max M 0 + 1)` above, then `(1/2) * M_target ≥ M`!
      -- Wait: we already got `hk` with `max M 0 + 2`, let's just use `t ≥ 2 * (max M 0 + 2) / δ^2`
      -- so `1 / (1 + 1 / (t δ^2)) ≥ (max M 0 + 1) / (max M 0 + 2)`!
      filter_upwards [eventually_ge_atTop ((max M 0 + 2) / δ ^ 2)] with t ht
      have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
      have h1 : t * K.Zfun t = ∫ x : K.toSet, t / (1 + t * ‖x.1‖ ^ 2) ∂K.tau := by
        unfold Zfun; rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [div_eq_mul_inv]
      rw [h1]
      have hint_lhs : Integrable (fun x : K.toSet => t / (1 + t * ‖x.1‖ ^ 2)) K.tau :=
        (continuous_const.div (K.continuous_one_add_mul_norm_sq t)
          fun x => (K.one_add_mul_norm_sq_pos htpos.le x.1).ne').integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      let g : K.toSet → ℝ := fun x => if δ ≤ ‖x.1‖ then (‖x.1‖ ^ 2)⁻¹ else 0
      have hg_int : Integrable g K.tau := by
        refine (integrable_const ((δ ^ 2)⁻¹)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
        · exact (Measurable.ite (measurableSet_le measurable_const (measurable_norm.comp measurable_subtype_coe))
            ((measurable_norm.comp measurable_subtype_coe).pow_const 2).inv measurable_const).aestronglyMeasurable
        · simp only [g]
          split_ifs with hx
          · rw [Real.norm_of_nonneg (by positivity)]
            exact inv_anti₀ (sq_pos_of_pos hδ) (sq_le_sq' (by linarith) hx)
          · simp [inv_nonneg.mpr (sq_nonneg δ)]
      have hg_val : max M 0 + 2 < ∫ x : K.toSet, g x ∂K.tau := by
        have heq_l : ∫⁻ x : K.toSet, ENNReal.ofReal (g x) ∂K.tau =
            ∫⁻ x : K.toSet, (if δ ≤ ‖x.1‖ then ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹) else 0) ∂K.tau := by
          congr 1; ext x; simp only [g]; split_ifs <;> simp
        rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall fun x => by
          simp only [g]; split_ifs <;> positivity)] at heq_l
        rw [← heq_l] at hk
        exact (ENNReal.ofReal_lt_ofReal_iff (by
          by_contra hle; push Not at hle
          have : ∫ x : K.toSet, g x ∂K.tau = 0 := le_antisymm hle
            (integral_nonneg fun x => by simp only [g]; split_ifs <;> positivity)
          rw [this, ENNReal.ofReal_zero] at hk
          exact not_lt_zero' hk)).mp hk
      -- For `δ ≤ ‖x‖`, `t / (1 + t ‖x‖^2) ≥ ((max M 0 + 2) / (max M 0 + 3)) * ‖x‖⁻²`
      have hfactor : ∀ x : K.toSet,
          ((max M 0 + 2) / (max M 0 + 3)) * g x ≤ t / (1 + t * ‖x.1‖ ^ 2) := by
        intro x
        simp only [g]
        split_ifs with hx
        · have hnx2 : δ ^ 2 ≤ ‖x.1‖ ^ 2 := sq_le_sq' (by linarith) hx
          have ht_nx : max M 0 + 2 ≤ t * ‖x.1‖ ^ 2 := by
            calc max M 0 + 2 = ((max M 0 + 2) / δ ^ 2) * δ ^ 2 := by field_simp
              _ ≤ t * ‖x.1‖ ^ 2 := mul_le_mul ht hnx2 (sq_nonneg δ) htpos.le
          have hpos_d1 : 0 < max M 0 + 3 := by linarith [le_max_right M 0]
          have hpos_d2 : 0 < 1 + t * ‖x.1‖ ^ 2 := by positivity
          have hnx_pos : 0 < ‖x.1‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hδ) hnx2
          rw [div_eq_mul_inv (max M 0 + 2) (max M 0 + 3), mul_assoc, ← mul_inv,
              ← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hpos_d1 hnx_pos) hpos_d2]
          nlinarith
        · rw [mul_zero]; positivity
      have hmono := integral_mono (hg_int.const_mul _) hint_lhs hfactor
      rw [integral_const_mul] at hmono
      have hbound : M ≤ ((max M 0 + 2) / (max M 0 + 3)) * (max M 0 + 2) := by
        have hpos : 0 < max M 0 + 3 := by linarith [le_max_right M 0]
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        nlinarith [le_max_left M 0, le_max_right M 0]
      have hpos_c : 0 < (max M 0 + 2) / (max M 0 + 3) := by
        have : 0 ≤ max M 0 := le_max_right M 0
        positivity
      nlinarith
    have hdiv : ∀ᶠ t : ℝ in atTop, K.Phifun t = (t * K.Nfun t) / (t * K.Zfun t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      unfold Phifun
      rw [mul_div_mul_left _ _ ht.ne']
    rw [tendsto_congr' hdiv]
    exact hnum.div_atTop hden_top

/-! ### Existence and Uniqueness of `(c, λ, m)` and Definition of `q`, `μ_*` -/

/-- Existence and uniqueness of the root `t > 0` of `Φ(t) = P` for `P ∈ (critP, P0)`. -/
lemma existsUnique_Phi_eq (hn : 1 ≤ n) {P : ℝ} (hlo : K.critP < P) (hhi : P < K.P0) :
    ∃! t : ℝ, 0 < t ∧ K.Phifun t = P := by
  have hex : ∃ t : ℝ, 0 < t ∧ K.Phifun t = P := by
    have hlt := (K.tendsto_Phifun_atTop hn).eventually (gt_mem_nhds hlo)
    rcases (Filter.eventually_atTop.mp hlt) with ⟨T, hT⟩
    set T' := max T 1
    have hT'pos : 0 < T' := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
    have hT'lt : K.Phifun T' < P := hT T' (le_max_left T 1)
    have hcont : ContinuousOn K.Phifun (Icc 0 T') :=
      K.continuousOn_Phifun.mono Icc_subset_Ici_self
    have hmem : P ∈ Icc (K.Phifun T') (K.Phifun 0) := ⟨hT'lt.le, by rw [K.Phifun_zero]; exact hhi.le⟩
    rcases intermediate_value_Icc' hT'pos.le hcont hmem with ⟨t, htIcc, hteq⟩
    have htpos : 0 < t := by
      refine lt_of_le_of_ne htIcc.1 ?_
      rintro rfl
      rw [K.Phifun_zero] at hteq
      linarith
    exact ⟨t, htpos, hteq⟩
  rcases hex with ⟨t, htpos, hteq⟩
  refine ⟨t, ⟨htpos, hteq⟩, ?_⟩
  rintro t' ⟨ht'pos, ht'eq⟩
  exact (K.strictAntiOn_Phifun hn).injOn ht'pos.le htpos.le (ht'eq.trans hteq.symm)

/-- The unique parameter triple `(c, λ, m) ∈ [0, ∞)^3` from Proposition 1. -/
def optParams (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) : ℝ × ℝ × ℝ :=
  if hslack : ENNReal.ofReal K.P0 ≤ P then
    (K.envJ, 0, 0)
  else if hcrit : ENNReal.ofReal K.critP < P then
    have hPne : P ≠ ⊤ := by
      intro htop; subst htop; exact hslack le_top
    have hlo : K.critP < P.toReal := by
      rwa [ENNReal.ofReal_lt_iff_lt_toReal K.critP_nonneg hPne] at hcrit
    have hhi : P.toReal < K.P0 := by
      push Not at hslack
      exact (ENNReal.lt_ofReal_iff_toReal_lt hPne).mp hslack
    let t := (K.existsUnique_Phi_eq hn hlo hhi).choose
    (K.Zfun t, t * K.Zfun t, 0)
  else
    -- `0 < P ≤ critP` (only possible when `n ≥ 3`)
    (0, K.envJ / P.toReal, 1 - P.toReal * K.H_enn.toReal / K.envJ)

/-- The limiting quadratic `q(x) = c + λ ‖x‖^2`. -/
def qFun (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) (x : E n) : ℝ :=
  let p := K.optParams hn P hP
  p.1 + p.2.1 * ‖x‖ ^ 2

/-- Nonnegativity of `c, λ, m` and the exact characterization of `optParams`. -/
lemma optParams_props (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    let p := K.optParams hn P hP
    0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
    p.1 * p.2.2 = 0 ∧
    (∀ x : E n, x ≠ 0 → 0 < p.1 + p.2.1 * ‖x‖ ^ 2) ∧
    (∫⁻ x : K.toSet, ENNReal.ofReal ((p.1 + p.2.1 * ‖x.1‖ ^ 2)⁻¹) ∂K.tau) +
      ENNReal.ofReal p.2.2 = 1 ∧
    (∫⁻ x : K.toSet, ENNReal.ofReal (‖x.1‖ ^ 2 * (p.1 + p.2.1 * ‖x.1‖ ^ 2)⁻¹) ∂K.tau) ≤ P ∧
    (p.2.1 = 0 ∨
      ∫⁻ x : K.toSet, ENNReal.ofReal (‖x.1‖ ^ 2 * (p.1 + p.2.1 * ‖x.1‖ ^ 2)⁻¹) ∂K.tau = P) ∧
    (if P = ⊤ then p.1 = K.envJ ∧ p.2.1 = 0 else p.1 + p.2.1 * P.toReal = K.envJ) := by
  unfold optParams
  by_cases hslack : ENNReal.ofReal K.P0 ≤ P
  · simp only [hslack, ↓reduceDIte]
    refine ⟨K.envJ_pos.le, le_rfl, le_rfl, by ring, fun _ _ => by simpa using K.envJ_pos, ?_, ?_,
      Or.inl trivial, ?_⟩
    · simp only [zero_mul, add_zero, ENNReal.ofReal_zero]
      rw [lintegral_const, K.tau_univ, ← ENNReal.ofReal_mul (inv_nonneg.mpr K.envJ_pos.le),
          inv_mul_cancel₀ K.envJ_pos.ne', ENNReal.ofReal_one]
    · simp only [zero_mul, add_zero]
      have hint : Integrable (fun x : K.toSet => ‖x.1‖ ^ 2 * K.envJ⁻¹) K.tau :=
        K.integrable_norm_sq_tau.mul_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ =>
            mul_nonneg (sq_nonneg _) (inv_nonneg.mpr K.envJ_pos.le)),
          integral_mul_const, mul_comm _ K.envJ⁻¹]
      exact hslack
    · by_cases hPtop : P = ⊤
      · simp [hPtop]
      · simp [hPtop]
  · simp only [hslack, ↓reduceDIte]
    by_cases hcrit : ENNReal.ofReal K.critP < P
    · simp only [hcrit, ↓reduceDIte]
      have hPne : P ≠ ⊤ := fun htop => hslack (htop ▸ le_top)
      have hlo : K.critP < P.toReal := (ENNReal.ofReal_lt_iff_lt_toReal K.critP_nonneg hPne).mp hcrit
      have hhi : P.toReal < K.P0 := (ENNReal.lt_ofReal_iff_toReal_lt hPne).mp (not_le.mp hslack)
      set t := (K.existsUnique_Phi_eq hn hlo hhi).choose
      have htpos : 0 < t := (K.existsUnique_Phi_eq hn hlo hhi).choose_spec.1.1
      have hteq : K.Phifun t = P.toReal := (K.existsUnique_Phi_eq hn hlo hhi).choose_spec.1.2
      have hZpos : 0 < K.Zfun t := K.Zfun_pos htpos.le
      have hq_eq : ∀ x : E n, K.Zfun t + t * K.Zfun t * ‖x‖ ^ 2 = K.Zfun t * (1 + t * ‖x‖ ^ 2) := by
        intro x; ring
      have hq_pos : ∀ x : E n, 0 < K.Zfun t + t * K.Zfun t * ‖x‖ ^ 2 := fun x =>
        add_pos_of_pos_of_nonneg hZpos (mul_nonneg (mul_nonneg htpos.le hZpos.le) (sq_nonneg _))
      have hq_cont : Continuous (fun x : K.toSet => K.Zfun t + t * K.Zfun t * ‖x.1‖ ^ 2) :=
        continuous_const.add (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2))
      have hint1 : Integrable (fun x : K.toSet => (K.Zfun t + t * K.Zfun t * ‖x.1‖ ^ 2)⁻¹) K.tau :=
        (hq_cont.inv₀ fun x => (hq_pos x.1).ne').integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun x : K.toSet => ‖x.1‖ ^ 2 * (K.Zfun t + t * K.Zfun t * ‖x.1‖ ^ 2)⁻¹) K.tau :=
        (((continuous_norm.comp continuous_subtype_val).pow 2).mul
          (hq_cont.inv₀ fun x => (hq_pos x.1).ne')).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hmass : ∫ x : K.toSet, (K.Zfun t + t * K.Zfun t * ‖x.1‖ ^ 2)⁻¹ ∂K.tau = 1 := by
        have : ∀ x : K.toSet, (K.Zfun t + t * K.Zfun t * ‖x.1‖ ^ 2)⁻¹ =
            (K.Zfun t)⁻¹ * (1 + t * ‖x.1‖ ^ 2)⁻¹ := fun x => by rw [hq_eq, mul_inv]
        simp_rw [this]
        rw [integral_const_mul]
        exact inv_mul_cancel₀ hZpos.ne'
      have hpow : ∫ x : K.toSet, ‖x.1‖ ^ 2 * (K.Zfun t + t * K.Zfun t * ‖x.1‖ ^ 2)⁻¹ ∂K.tau = P.toReal := by
        have : ∀ x : K.toSet, ‖x.1‖ ^ 2 * (K.Zfun t + t * K.Zfun t * ‖x.1‖ ^ 2)⁻¹ =
            (K.Zfun t)⁻¹ * (‖x.1‖ ^ 2 * (1 + t * ‖x.1‖ ^ 2)⁻¹) := fun x => by rw [hq_eq, mul_inv]; ring
        simp_rw [this]
        rw [integral_const_mul, ← div_eq_inv_mul]
        exact hteq
      have hbudg : K.Zfun t + t * K.Zfun t * P.toReal = K.envJ := by
        have h1 : K.Zfun t + t * K.Zfun t * P.toReal = K.Zfun t + t * K.Nfun t := by
          rw [← hteq]; unfold Phifun; field_simp
        rw [h1]
        unfold Zfun Nfun
        have hintZ : Integrable (fun x : K.toSet => (1 + t * ‖x.1‖ ^ 2)⁻¹) K.tau :=
          (K.continuous_inv_one_add_mul_norm_sq htpos.le).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hinttN : Integrable (fun x : K.toSet => t * (‖x.1‖ ^ 2 * (1 + t * ‖x.1‖ ^ 2)⁻¹)) K.tau :=
          (continuous_const.mul (((continuous_norm.comp continuous_subtype_val).pow 2).mul
            (K.continuous_inv_one_add_mul_norm_sq htpos.le))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        rw [← integral_const_mul, ← integral_add hintZ hinttN]
        have : ∀ x : K.toSet, (1 + t * ‖x.1‖ ^ 2)⁻¹ + t * (‖x.1‖ ^ 2 * (1 + t * ‖x.1‖ ^ 2)⁻¹) = 1 := by
          intro x
          have hpos := K.one_add_mul_norm_sq_pos htpos.le x.1
          field_simp
        simp_rw [this]
        simp [K.tau_real_univ]
      have hpow_enn : ∫⁻ x : K.toSet,
          ENNReal.ofReal (‖x.1‖ ^ 2 * (K.Zfun t + t * K.Zfun t * ‖x.1‖ ^ 2)⁻¹) ∂K.tau = P := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint2
              (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hq_pos x.1).le)),
            hpow, ENNReal.ofReal_toReal hPne]
      refine ⟨hZpos.le, mul_nonneg htpos.le hZpos.le, le_rfl, by ring,
        fun x _ => hq_pos x, ?_, hpow_enn.le, Or.inr hpow_enn, ?_⟩
      · rw [ENNReal.ofReal_zero, add_zero,
            ← ofReal_integral_eq_lintegral_ofReal hint1
              (Filter.Eventually.of_forall fun x => inv_nonneg.mpr (hq_pos x.1).le),
            hmass, ENNReal.ofReal_one]
      · simp only [hPne, ↓reduceIte]
        exact hbudg
    · simp only [hcrit, ↓reduceDIte]
      have hPne : P ≠ ⊤ := fun htop => hslack (htop ▸ le_top)
      have hPpos : 0 < P.toReal := ENNReal.toReal_pos hP.ne' hPne
      have hPle : P.toReal ≤ K.critP := by
        push Not at hcrit
        exact (ENNReal.le_ofReal_iff_toReal_le hPne K.critP_nonneg).mp hcrit
      have hcrit_pos : 0 < K.critP := lt_of_lt_of_le hPpos hPle
      have hHne : K.H_enn ≠ ⊤ := by
        intro htop
        unfold critP at hcrit_pos
        simp [htop] at hcrit_pos
      have hHpos : 0 < K.H_enn.toReal := ENNReal.toReal_pos (K.H_enn_pos hn).ne' hHne
      have hcrit_eq : K.critP = K.envJ / K.H_enn.toReal := by
        unfold critP; simp [hHne]
      have hm_nonneg : 0 ≤ 1 - P.toReal * K.H_enn.toReal / K.envJ := by
        rw [hcrit_eq] at hPle
        have : P.toReal * K.H_enn.toReal ≤ K.envJ := (le_div_iff₀ hHpos).mp hPle
        rw [sub_nonneg, div_le_one K.envJ_pos]
        exact this
      have hmass_tau : ∫⁻ x : K.toSet,
          ENNReal.ofReal ((0 + K.envJ / P.toReal * ‖x.1‖ ^ 2)⁻¹) ∂K.tau =
          ENNReal.ofReal (P.toReal * K.H_enn.toReal / K.envJ) := by
        have hcongr : ∀ x : K.toSet,
            ENNReal.ofReal ((0 + K.envJ / P.toReal * ‖x.1‖ ^ 2)⁻¹) =
            ENNReal.ofReal (P.toReal / K.envJ) * ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹) := by
          intro x
          rw [zero_add, ← ENNReal.ofReal_mul (div_nonneg hPpos.le K.envJ_pos.le)]
          congr 1; rw [mul_inv, inv_div]
        simp_rw [hcongr]
        rw [lintegral_const_mul _ (show Measurable (fun x : K.toSet => ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹)) from
              ENNReal.measurable_ofReal.comp ((measurable_norm.comp measurable_subtype_coe).pow_const 2).inv)]
        change ENNReal.ofReal (P.toReal / K.envJ) * K.H_enn = _
        rw [← ENNReal.ofReal_toReal hHne, ← ENNReal.ofReal_mul (div_nonneg hPpos.le K.envJ_pos.le)]
        congr 1
        rw [ENNReal.toReal_ofReal hHpos.le]
        ring
      have hpow_tau : ∫⁻ x : K.toSet,
          ENNReal.ofReal (‖x.1‖ ^ 2 * (0 + K.envJ / P.toReal * ‖x.1‖ ^ 2)⁻¹) ∂K.tau = P := by
        have hzero : ∀ᵐ x ∂K.tau, x ≠ ⟨0, K.zero_mem⟩ := by
          rw [ae_iff]; simp [K.tau_singleton_zero hn]
        have hae : (fun x : K.toSet => ENNReal.ofReal (‖x.1‖ ^ 2 * (0 + K.envJ / P.toReal * ‖x.1‖ ^ 2)⁻¹)) =ᵐ[K.tau]
            fun _ => ENNReal.ofReal (P.toReal / K.envJ) := by
          filter_upwards [hzero] with x hx
          have hnx : ‖x.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (fun h => hx (Subtype.ext h)))
          congr 1
          rw [zero_add, mul_inv, inv_div, ← mul_assoc, mul_comm (‖x.1‖ ^ 2), mul_assoc,
              mul_inv_cancel₀ hnx, mul_one]
        rw [lintegral_congr_ae hae, lintegral_const, K.tau_univ,
            ← ENNReal.ofReal_mul (div_nonneg hPpos.le K.envJ_pos.le), div_mul_cancel₀ _ K.envJ_pos.ne',
            ENNReal.ofReal_toReal hPne]
      refine ⟨le_rfl, div_nonneg K.envJ_pos.le hPpos.le, hm_nonneg, by ring,
        fun x hx => by
          rw [zero_add]
          exact mul_pos (div_pos K.envJ_pos hPpos) (sq_pos_of_pos (norm_pos_iff.mpr hx)),
        ?_, hpow_tau.le, Or.inr hpow_tau, ?_⟩
      · rw [hmass_tau, ← ENNReal.ofReal_add (div_nonneg (mul_nonneg hPpos.le hHpos.le) K.envJ_pos.le) hm_nonneg]
        simp
      · simp only [hPne, ↓reduceIte, zero_add]
        exact div_mul_cancel₀ _ hPpos.ne'

/-- The limiting distribution `μ_* = τ / q + m δ_0` as a `ProbabilityMeasure K.toSet`. -/
def muStar (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) : ProbabilityMeasure K.toSet :=
  ⟨K.tau.withDensity (fun x => ENNReal.ofReal ((K.qFun hn P hP x.1)⁻¹)) +
    ENNReal.ofReal (K.optParams hn P hP).2.2 • Measure.dirac ⟨0, K.zero_mem⟩,
    ⟨by
      simp only [Measure.add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
        smul_eq_mul, mul_one]
      dsimp only [qFun]
      exact (K.optParams_props hn P hP).2.2.2.2.2.1⟩⟩

lemma muStar_mem_feasibleSet (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    K.muStar hn P hP ∈ K.feasibleSet P := by
  show (∫⁻ x : K.toSet, ENNReal.ofReal (‖x.1‖ ^ 2) ∂(K.muStar hn P hP : Measure K.toSet)) ≤ P
  unfold muStar
  simp only [ProbabilityMeasure.coe_mk, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, smul_eq_mul, mul_zero,
    add_zero]
  rw [lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun x : K.toSet => ENNReal.ofReal ((K.qFun hn P hP x.1)⁻¹)) from
      ENNReal.measurable_ofReal.comp
        ((measurable_const.add (measurable_const.mul
          ((measurable_norm.comp measurable_subtype_coe).pow_const 2))).inv))
    (show Measurable (fun x : K.toSet => ENNReal.ofReal (‖x.1‖ ^ 2)) from
      ENNReal.measurable_ofReal.comp ((measurable_norm.comp measurable_subtype_coe).pow_const 2))]
  have hcongr : ∀ x : K.toSet,
      ENNReal.ofReal ((K.qFun hn P hP x.1)⁻¹) * ENNReal.ofReal (‖x.1‖ ^ 2) =
      ENNReal.ofReal (‖x.1‖ ^ 2 * ((K.optParams hn P hP).1 + (K.optParams hn P hP).2.1 * ‖x.1‖ ^ 2)⁻¹) := by
    intro x
    have hprops := K.optParams_props hn P hP
    have hq_nn : 0 ≤ K.qFun hn P hP x.1 := add_nonneg hprops.1 (mul_nonneg hprops.2.1 (sq_nonneg _))
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hq_nn), mul_comm]; rfl
  simp only [Pi.mul_apply]
  rw [lintegral_congr hcongr]
  exact (K.optParams_props hn P hP).2.2.2.2.2.2.1

/-- **Proposition 1 (Part 3a):** `∫_K q(x) dμ(x) ≤ J` for all `μ ∈ M(K, P)`, with equality at `μ_*`. -/
theorem integral_qFun_le (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {μ : ProbabilityMeasure K.toSet} (hμ : μ ∈ K.feasibleSet P) :
    ∫ x : K.toSet, K.qFun hn P hP x.1 ∂(μ : Measure K.toSet) ≤ K.envJ := by
  have hprops := K.optParams_props hn P hP
  set c := (K.optParams hn P hP).1
  set lam := (K.optParams hn P hP).2.1
  have hint_sq : Integrable (fun x : K.toSet => ‖x.1‖ ^ 2) (μ : Measure K.toSet) :=
    (by fun_prop : Continuous fun x : K.toSet => ‖x.1‖ ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heval : ∫ x : K.toSet, K.qFun hn P hP x.1 ∂(μ : Measure K.toSet) =
      c + lam * ∫ x : K.toSet, ‖x.1‖ ^ 2 ∂(μ : Measure K.toSet) := by
    unfold qFun
    rw [integral_add (integrable_const _) (hint_sq.const_mul _),
        integral_const, integral_const_mul]
    simp [c, lam]
  rw [heval]
  by_cases hPtop : P = ⊤
  · have hbudg : c = K.envJ ∧ lam = 0 := by
      have h := hprops.2.2.2.2.2.2.2.2; rwa [if_pos hPtop] at h
    rw [hbudg.1, hbudg.2, zero_mul, add_zero]
  · have hbudg : c + lam * P.toReal = K.envJ := by
      have h := hprops.2.2.2.2.2.2.2.2; rwa [if_neg hPtop] at h
    have hpow_le : ∫ x : K.toSet, ‖x.1‖ ^ 2 ∂(μ : Measure K.toSet) ≤ P.toReal := by
      have h1 : ENNReal.ofReal (∫ x : K.toSet, ‖x.1‖ ^ 2 ∂(μ : Measure K.toSet)) ≤ P := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        exact hμ
      exact (ENNReal.ofReal_le_iff_le_toReal hPtop).mp h1
    calc c + lam * ∫ x : K.toSet, ‖x.1‖ ^ 2 ∂(μ : Measure K.toSet)
        ≤ c + lam * P.toReal := by gcongr; exact hprops.2.1
      _ = K.envJ := hbudg

theorem integral_qFun_muStar (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    ∫ x : K.toSet, K.qFun hn P hP x.1 ∂(K.muStar hn P hP : Measure K.toSet) = K.envJ := by
  have hprops := K.optParams_props hn P hP
  set c := (K.optParams hn P hP).1
  set lam := (K.optParams hn P hP).2.1
  have hint_sq : Integrable (fun x : K.toSet => ‖x.1‖ ^ 2) (K.muStar hn P hP : Measure K.toSet) :=
    (by fun_prop : Continuous fun x : K.toSet => ‖x.1‖ ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heval : ∫ x : K.toSet, K.qFun hn P hP x.1 ∂(K.muStar hn P hP : Measure K.toSet) =
      c + lam * ∫ x : K.toSet, ‖x.1‖ ^ 2 ∂(K.muStar hn P hP : Measure K.toSet) := by
    unfold qFun
    rw [integral_add (integrable_const _) (hint_sq.const_mul _),
        integral_const, integral_const_mul]
    simp [c, lam]
  rw [heval]
  by_cases hPtop : P = ⊤
  · have hbudg : c = K.envJ ∧ lam = 0 := by
      have h := hprops.2.2.2.2.2.2.2.2; rwa [if_pos hPtop] at h
    rw [hbudg.1, hbudg.2, zero_mul, add_zero]
  · have hbudg : c + lam * P.toReal = K.envJ := by
      have h := hprops.2.2.2.2.2.2.2.2; rwa [if_neg hPtop] at h
    rcases hprops.2.2.2.2.2.2.2.1 with hlam0 | hpow_eq
    · change lam = 0 at hlam0
      rw [hlam0, zero_mul] at hbudg ⊢
      exact hbudg
    · have hpow_real : ∫ x : K.toSet, ‖x.1‖ ^ 2 ∂(K.muStar hn P hP : Measure K.toSet) = P.toReal := by
        have h1 : ENNReal.ofReal (∫ x : K.toSet, ‖x.1‖ ^ 2 ∂(K.muStar hn P hP : Measure K.toSet)) = P := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
          unfold muStar
          simp only [ProbabilityMeasure.coe_mk, lintegral_add_measure, lintegral_smul_measure,
            lintegral_dirac, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, smul_eq_mul,
            mul_zero, add_zero]
          rw [lintegral_withDensity_eq_lintegral_mul _
            (show Measurable (fun x : K.toSet => ENNReal.ofReal ((K.qFun hn P hP x.1)⁻¹)) from
              ENNReal.measurable_ofReal.comp
                ((measurable_const.add (measurable_const.mul
                  ((measurable_norm.comp measurable_subtype_coe).pow_const 2))).inv))
            (show Measurable (fun x : K.toSet => ENNReal.ofReal (‖x.1‖ ^ 2)) from
              ENNReal.measurable_ofReal.comp ((measurable_norm.comp measurable_subtype_coe).pow_const 2))]
          have hcongr : ∀ x : K.toSet,
              ENNReal.ofReal ((K.qFun hn P hP x.1)⁻¹) * ENNReal.ofReal (‖x.1‖ ^ 2) =
              ENNReal.ofReal (‖x.1‖ ^ 2 * ((K.optParams hn P hP).1 + (K.optParams hn P hP).2.1 * ‖x.1‖ ^ 2)⁻¹) := by
            intro x
            have hq_nn : 0 ≤ K.qFun hn P hP x.1 := add_nonneg hprops.1 (mul_nonneg hprops.2.1 (sq_nonneg _))
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hq_nn), mul_comm]; rfl
          simp only [Pi.mul_apply]
          rw [lintegral_congr hcongr]
          exact hpow_eq
        rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), h1]
      rw [hpow_real]
      exact hbudg

/-- **Proposition 1 (Part 2, uniqueness):** Any triple `(c, λ, m) ∈ [0, ∞)^3` with `q > 0`
on `K \ {0}` (i.e., `c > 0 ∨ λ > 0`) satisfying the complementary-slackness system equals
`K.optParams hn P hP`. -/
theorem optParams_unique (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    (c lam m : ℝ) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hm : 0 ≤ m)
    (hcl : 0 < c ∨ 0 < lam)
    (hcm : c * m = 0)
    (hmass : (∫⁻ x : K.toSet, ENNReal.ofReal ((c + lam * ‖x.1‖ ^ 2)⁻¹) ∂K.tau) +
      ENNReal.ofReal m = 1)
    (hpow_le : (∫⁻ x : K.toSet, ENNReal.ofReal (‖x.1‖ ^ 2 * (c + lam * ‖x.1‖ ^ 2)⁻¹) ∂K.tau) ≤ P)
    (hcs : lam = 0 ∨
      ∫⁻ x : K.toSet, ENNReal.ofReal (‖x.1‖ ^ 2 * (c + lam * ‖x.1‖ ^ 2)⁻¹) ∂K.tau = P) :
    (c, lam, m) = K.optParams hn P hP := by
  by_cases hlam0 : lam = 0
  · -- Case 1: `lam = 0`, so `c > 0`, `m = 0`, `c = J`, and `P ≥ P0`
    subst hlam0
    have hcpos : 0 < c := hcl.resolve_right (lt_irrefl 0)
    have hm0 : m = 0 := (mul_eq_zero.mp hcm).resolve_left hcpos.ne'
    subst hm0
    simp only [zero_mul, add_zero, ENNReal.ofReal_zero] at hmass hpow_le
    rw [lintegral_const, K.tau_univ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcpos.le)] at hmass
    have hcJ : c = K.envJ := by
      have h1 : c⁻¹ * K.envJ = 1 :=
        (ENNReal.ofReal_eq_one.mp hmass)
      have := congr_arg (c * ·) h1
      field_simp [hcpos.ne'] at this
      linarith
    subst hcJ
    have hP0_le : ENNReal.ofReal K.P0 ≤ P := by
      have hint : Integrable (fun x : K.toSet => ‖x.1‖ ^ 2 * K.envJ⁻¹) K.tau :=
        K.integrable_norm_sq_tau.mul_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => by positivity),
          integral_mul_const, mul_comm _ K.envJ⁻¹] at hpow_le
      exact hpow_le
    unfold optParams
    simp [hP0_le]
  · -- Case 2: `lam > 0`, so the power constraint is active (`= P`)
    have hlampos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    have hpow_eq : ∫⁻ x : K.toSet, ENNReal.ofReal (‖x.1‖ ^ 2 * (c + lam * ‖x.1‖ ^ 2)⁻¹) ∂K.tau = P :=
      hcs.resolve_left hlam0
    by_cases hc0 : c = 0
    · -- Case 2a: `c = 0`, `lam > 0`
      subst hc0
      have hzero : ∀ᵐ x ∂K.tau, x ≠ ⟨0, K.zero_mem⟩ := by
        rw [ae_iff]; simp [K.tau_singleton_zero hn]
      have hae_pow : (fun x : K.toSet => ENNReal.ofReal (‖x.1‖ ^ 2 * (0 + lam * ‖x.1‖ ^ 2)⁻¹)) =ᵐ[K.tau]
          fun _ => ENNReal.ofReal lam⁻¹ := by
        filter_upwards [hzero] with x hx
        have hnx : ‖x.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (fun h => hx (Subtype.ext h)))
        congr 1; field_simp; ring
      rw [lintegral_congr_ae hae_pow, lintegral_const, K.tau_univ,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hlampos.le)] at hpow_eq
      have hPne : P ≠ ⊤ := by rw [← hpow_eq]; exact ENNReal.ofReal_ne_top
      have hPpos : 0 < P.toReal := ENNReal.toReal_pos hP.ne' hPne
      have hlam_eq : lam = K.envJ / P.toReal := by
        have h1 : lam⁻¹ * K.envJ = P.toReal := by
          rw [← hpow_eq, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hlampos.le) K.envJ_pos.le)]
        field_simp [hlampos.ne', hPpos.ne'] at h1 ⊢
        linarith
      -- Now evaluate `hmass`: `lam⁻¹ * H_enn + ofReal m = 1`, so `H_enn < ⊤` and `P ≤ critP`
      have hcongr_mass : ∀ x : K.toSet,
          ENNReal.ofReal ((0 + lam * ‖x.1‖ ^ 2)⁻¹) =
          ENNReal.ofReal lam⁻¹ * ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹) := by
        intro x
        rw [zero_add, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlampos.le)]
        congr 1; field_simp
      simp_rw [hcongr_mass] at hmass
      rw [lintegral_const_mul _ (show Measurable (fun x : K.toSet => ENNReal.ofReal ((‖x.1‖ ^ 2)⁻¹)) from
            ENNReal.measurable_ofReal.comp
              ((measurable_norm.comp measurable_subtype_coe).pow_const 2).inv)] at hmass
      change ENNReal.ofReal lam⁻¹ * K.H_enn + ENNReal.ofReal m = 1 at hmass
      have hHne : K.H_enn ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hlampos)).ne',
            top_add] at hmass
        exact ENNReal.top_ne_one hmass
      have hHpos : 0 < K.H_enn.toReal := ENNReal.toReal_pos (K.H_enn_pos hn).ne' hHne
      have hm_eq : m = 1 - P.toReal * K.H_enn.toReal / K.envJ := by
        rw [← ENNReal.ofReal_toReal hHne, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlampos.le),
            ← ENNReal.ofReal_add (by positivity) hm] at hmass
        have h1 : lam⁻¹ * K.H_enn.toReal + m = 1 := ENNReal.ofReal_eq_one.mp hmass
        rw [hlam_eq] at h1
        have : (K.envJ / P.toReal)⁻¹ * K.H_enn.toReal = P.toReal * K.H_enn.toReal / K.envJ := by
          field_simp [K.envJ_pos.ne', hPpos.ne']
        linarith
      have hPle_crit : P ≤ ENNReal.ofReal K.critP := by
        rw [ENNReal.le_ofReal_iff_toReal_le hPne K.critP_nonneg]
        unfold critP; simp only [hHne, ↓reduceIte]
        rw [le_div_iff₀ hHpos]
        have : P.toReal * K.H_enn.toReal / K.envJ ≤ 1 := by linarith
        exact (div_le_one K.envJ_pos).mp this
      have hPlt_P0 : P < ENNReal.ofReal K.P0 :=
        lt_of_le_of_lt hPle_crit (ENNReal.ofReal_lt_ofReal_iff (K.P0_pos hn) |>.mpr (K.critP_lt_P0 hn))
      unfold optParams
      simp only [not_le.mpr hPlt_P0, ↓reduceDIte, not_lt.mpr hPle_crit, hlam_eq, hm_eq]
    · -- Case 2b: `c > 0`, `lam > 0`, so `m = 0`, `t = lam / c > 0`, `Φ(t) = P`
      have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hm0 : m = 0 := (mul_eq_zero.mp hcm).resolve_left hcpos.ne'
      subst hm0
      set t := lam / c
      have htpos : 0 < t := div_pos hlampos hcpos
      have hq_eq : ∀ x : E n, c + lam * ‖x‖ ^ 2 = c * (1 + t * ‖x‖ ^ 2) := by
        intro x; unfold t; field_simp
      have hq_pos : ∀ x : E n, 0 < c + lam * ‖x‖ ^ 2 := fun x =>
        add_pos_of_pos_of_nonneg hcpos (mul_nonneg hlampos.le (sq_nonneg _))
      have hq_cont : Continuous (fun x : K.toSet => c + lam * ‖x.1‖ ^ 2) :=
        continuous_const.add (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2))
      have hint1 : Integrable (fun x : K.toSet => (c + lam * ‖x.1‖ ^ 2)⁻¹) K.tau :=
        (hq_cont.inv₀ fun x => (hq_pos x.1).ne').integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun x : K.toSet => ‖x.1‖ ^ 2 * (c + lam * ‖x.1‖ ^ 2)⁻¹) K.tau :=
        (((continuous_norm.comp continuous_subtype_val).pow 2).mul
          (hq_cont.inv₀ fun x => (hq_pos x.1).ne')).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [ENNReal.ofReal_zero, add_zero,
          ← ofReal_integral_eq_lintegral_ofReal hint1
            (Filter.Eventually.of_forall fun x => inv_nonneg.mpr (hq_pos x.1).le)] at hmass
      have hmass_real : ∫ x : K.toSet, (c + lam * ‖x.1‖ ^ 2)⁻¹ ∂K.tau = 1 :=
        ENNReal.ofReal_eq_one.mp hmass
      have hcZ : c = K.Zfun t := by
        have h1 : ∫ x : K.toSet, (c + lam * ‖x.1‖ ^ 2)⁻¹ ∂K.tau = c⁻¹ * K.Zfun t := by
          unfold Zfun
          rw [← integral_const_mul]
          congr 1; ext x; rw [hq_eq, mul_inv]
        rw [h1] at hmass_real
        have := congr_arg (c * ·) hmass_real
        field_simp [hcpos.ne'] at this
        linarith
      rw [← ofReal_integral_eq_lintegral_ofReal hint2 (Filter.Eventually.of_forall fun _ => by positivity)] at hpow_eq
      have hPne : P ≠ ⊤ := by rw [← hpow_eq]; exact ENNReal.ofReal_ne_top
      have hPhi_eq : K.Phifun t = P.toReal := by
        have h1 : ∫ x : K.toSet, ‖x.1‖ ^ 2 * (c + lam * ‖x.1‖ ^ 2)⁻¹ ∂K.tau = c⁻¹ * K.Nfun t := by
          unfold Nfun
          rw [← integral_const_mul]
          congr 1; ext x; rw [hq_eq, mul_inv]; ring
        have h2 : ∫ x : K.toSet, ‖x.1‖ ^ 2 * (c + lam * ‖x.1‖ ^ 2)⁻¹ ∂K.tau = P.toReal := by
          rw [← hpow_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
        unfold Phifun
        rw [← hcZ, div_eq_inv_mul, ← h1, h2]
      have hP_lt_P0 : P.toReal < K.P0 := by
        rw [← hPhi_eq, ← K.Phifun_zero]
        exact K.strictAntiOn_Phifun hn (Set.mem_Ici.mpr le_rfl) htpos.le htpos
      have hcrit_lt_P : K.critP < P.toReal := by
        rw [← hPhi_eq]
        have h1 : K.Phifun (t + 1) < K.Phifun t :=
          K.strictAntiOn_Phifun hn htpos.le (by show 0 ≤ t + 1; linarith) (by linarith)
        have h2 : K.critP ≤ K.Phifun (t + 1) := by
          refine le_of_tendsto (K.tendsto_Phifun_atTop hn) ?_
          filter_upwards [eventually_ge_atTop (t + 1)] with s hs
          by_cases hseq : s = t + 1
          · rw [hseq]
          · exact (K.strictAntiOn_Phifun hn (by show 0 ≤ t + 1; linarith) (by show 0 ≤ s; linarith)
              (lt_of_le_of_ne hs (Ne.symm hseq))).le
        linarith
      have hnot_slack : ¬ ENNReal.ofReal K.P0 ≤ P := by
        rw [not_le, ENNReal.lt_ofReal_iff_toReal_lt hPne]
        exact hP_lt_P0
      have hgt_crit : ENNReal.ofReal K.critP < P :=
        (ENNReal.ofReal_lt_iff_lt_toReal K.critP_nonneg hPne).mpr hcrit_lt_P
      unfold optParams
      simp only [hnot_slack, ↓reduceDIte, hgt_crit]
      have ht_uniq : t = (K.existsUnique_Phi_eq hn hcrit_lt_P hP_lt_P0).choose :=
        (K.existsUnique_Phi_eq hn hcrit_lt_P hP_lt_P0).choose_spec.2 t ⟨htpos, hPhi_eq⟩
      have hlam_eq : lam = t * K.Zfun t := by
        rw [← hcZ]; unfold t; field_simp [hcpos.ne']
      rw [hcZ, hlam_eq, ← ht_uniq]

/-- **Proposition 1 (Part 3b):** `log q ∈ L¹(τ)` in every regime. -/
theorem integrable_log_qFun (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    Integrable (fun x : K.toSet => Real.log (K.qFun hn P hP x.1)) K.tau := by
  have hprops := K.optParams_props hn P hP
  set c := (K.optParams hn P hP).1
  set lam := (K.optParams hn P hP).2.1
  by_cases hcpos : 0 < c
  · -- `c > 0`: `log q` is continuous on compact `K`, hence integrable
    have hcont : Continuous (fun x : K.toSet => Real.log (K.qFun hn P hP x.1)) := by
      refine Continuous.log (by unfold qFun; fun_prop) fun x => ?_
      unfold qFun
      exact ne_of_gt (lt_of_lt_of_le hcpos (le_add_of_nonneg_right (mul_nonneg hprops.2.1 (sq_nonneg _))))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · -- `c = 0`: `lam > 0` and `q(x) = lam * ‖x‖^2`, so `log q(x) = log lam + 2 log ‖x‖`
    have hc0 : c = 0 := le_antisymm (not_lt.mp hcpos) hprops.1
    have hlampos : 0 < lam := by
      by_contra hle
      have hlam0 : lam = 0 := le_antisymm (not_lt.mp hle) hprops.2.1
      have hzero : ∀ x : E n, x ≠ 0 → 0 < c + lam * ‖x‖ ^ 2 := hprops.2.2.2.2.1
      have h1 := hzero (EuclideanSpace.single ⟨0, by omega⟩ 1) (by
        intro h
        have := congr_arg (fun v : E n => v ⟨0, by omega⟩) h
        simp at this)
      simp [hc0, hlam0] at h1
    have hzero : ∀ᵐ x ∂K.tau, x ≠ ⟨0, K.zero_mem⟩ := by
      rw [ae_iff]; simp [K.tau_singleton_zero hn]
    have hae : (fun x : K.toSet => Real.log (K.qFun hn P hP x.1)) =ᵐ[K.tau]
        fun x : K.toSet => Real.log lam + 2 * Real.log ‖x.1‖ := by
      filter_upwards [hzero] with x hx
      have hnx : 0 < ‖x.1‖ := norm_pos_iff.mpr (fun h => hx (Subtype.ext h))
      show Real.log (c + lam * ‖x.1‖ ^ 2) = Real.log lam + 2 * Real.log ‖x.1‖
      rw [hc0, zero_add, Real.log_mul hlampos.ne' (pow_ne_zero 2 hnx.ne'), Real.log_pow]
      push_cast; ring
    rw [integrable_congr hae]
    refine (integrable_const _).add (Integrable.const_mul ?_ 2)
    -- Show `Integrable (fun x : K.toSet => Real.log ‖x.1‖) K.tau`
    rcases K.exists_ball_subset_interior with ⟨r₀, hr₀, hsub⟩
    rcases K.exists_subset_closedBall with ⟨R, hRpos, hR⟩
    let B : Set (E n) := Metric.ball (0 : E n) r₀
    have hBmeas : MeasurableSet B := measurableSet_ball
    -- Split into `B` and `Bᶜ`
    have hsplit : (fun x : K.toSet => Real.log ‖x.1‖) =
        (fun x : K.toSet => B.indicator (fun z => Real.log ‖z‖) x.1) +
        (fun x : K.toSet => Bᶜ.indicator (fun z => Real.log ‖z‖) x.1) := by
      ext x; simp only [Pi.add_apply]; by_cases hx : x.1 ∈ B <;> simp [hx]
    change Integrable (fun x : K.toSet => Real.log ‖x.1‖) K.tau
    rw [hsplit]
    refine Integrable.add ?_ ?_
    · -- On `B`, `τ` coincides with Lebesgue measure, and `|log ‖y‖|` is integrable on `B`
      have haesm : AEStronglyMeasurable (fun x : K.toSet => B.indicator (fun z => Real.log ‖z‖) x.1) K.tau :=
        ((Real.measurable_log.comp measurable_norm).indicator hBmeas |>.comp measurable_subtype_coe).aestronglyMeasurable
      refine ⟨haesm, ?_⟩
      change (∫⁻ x : K.toSet, ‖B.indicator (fun z => Real.log ‖z‖) x.1‖ₑ ∂K.tau) < ⊤
      have hcongr : (fun x : K.toSet => ‖B.indicator (fun z => Real.log ‖z‖) x.1‖ₑ) =
          fun x : K.toSet => B.indicator (fun z => ENNReal.ofReal |Real.log ‖z‖|) x.1 := by
        ext x
        by_cases hx : x.1 ∈ B
        · simp [hx, Real.eNorm_eq_ofReal_abs]
        · simp [hx]
      rw [hcongr, K.lintegral_tau_indicator_interior hBmeas hsub _
        (show Measurable (fun z : E n => ENNReal.ofReal |Real.log ‖z‖|) from
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (Real.measurable_log.comp measurable_norm)))]
      -- Use `integrableOn_fun_norm_addHaar` on `B = ball 0 r₀`
      have hNontriv : Nontrivial (E n) := by
        refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
        intro h
        have := congr_arg (fun v : E n => v ⟨0, by omega⟩) h
        simp at this
      have hint_B : IntegrableOn (fun y : E n => |Real.log ‖y‖|) B volume := by
        rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure (E n))) (f := fun r : ℝ => |Real.log r|),
            finrank_euclideanSpace_fin]
        -- `r^(n-1) * |log r| ≤ r₀^(n-1) * |log r|` on `(0, r₀)`
        have hlog_int : IntegrableOn (fun r : ℝ => |Real.log r|) (Ioo 0 r₀) volume := by
          have hrpow : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) (Ioo 0 r₀) volume := by
            rw [intervalIntegral.integrableOn_Ioo_rpow_iff hr₀]; norm_num
          have hdom : IntegrableOn (fun r : ℝ => r + 2 * r ^ (-(1 / 2 : ℝ))) (Ioo 0 r₀) volume :=
            (continuousOn_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add (hrpow.const_mul 2)
          refine hdom.mono' (continuous_abs.measurable.comp Real.measurable_log).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hrpos : 0 < r := hr.1
          rw [Real.norm_eq_abs, abs_abs, abs_le]
          have h1 : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hrpos]
          have h2 : -Real.log r ≤ 2 * r ^ (-(1 / 2 : ℝ)) := by
            have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hrpos (-(1 / 2 : ℝ)))
            rw [Real.log_rpow hrpos] at hle
            linarith
          have hpos1 : 0 ≤ 2 * r ^ (-(1 / 2 : ℝ)) := by positivity
          constructor <;> linarith
        refine (hlog_int.const_mul (r₀ ^ (n - 1))).mono'
          ((measurable_id.pow_const (n - 1)).smul
            (continuous_abs.measurable.comp Real.measurable_log)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2.le _) (abs_nonneg _)
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => abs_nonneg _)).mp
        hint_B.hasFiniteIntegral
    · -- Off `B`, `r₀ ≤ ‖x‖ ≤ R`, so `|log ‖x‖| ≤ max |log r₀| |log R|`
      refine (integrable_const (max |Real.log r₀| |Real.log R|)).mono'
        (((Real.measurable_log.comp measurable_norm).indicator hBmeas.compl |>.comp measurable_subtype_coe).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x.1 ∈ Bᶜ
      · simp only [indicator_of_mem hx, Real.norm_eq_abs]
        have hge : r₀ ≤ ‖x.1‖ := by
          simp only [B, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
          exact hx
        have hle : ‖x.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR x.2
        have h1 : Real.log r₀ ≤ Real.log ‖x.1‖ := Real.log_le_log hr₀ hge
        have h2 : Real.log ‖x.1‖ ≤ Real.log R := Real.log_le_log (lt_of_lt_of_le hr₀ hge) hle
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log r₀), le_max_left |Real.log r₀| |Real.log R|]
        · linarith [le_abs_self (Real.log R), le_max_right |Real.log r₀| |Real.log R|]
      · simp [hx, le_max_of_le_left (abs_nonneg _)]

end ValidSet

end InfoTheory.PaperProofs.SibsonLargeOrder

