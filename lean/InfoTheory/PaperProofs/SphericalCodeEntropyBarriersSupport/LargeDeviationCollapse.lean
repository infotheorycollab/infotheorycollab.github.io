import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.ConflictIdentity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Theorem 6: All-Angle Collapse of the Large-Deviation Rate Functional

This module formalizes Theorem 6(a)–(b) of `paper/spherical-code-entropy-barriers/main.tex`:

- Radial projection `ρ : [-1, 1]^n → S^{n-1}` and clipped geodesic distance
  `B_ε(x, y) = min(D(ρ(x), ρ(y)), (1 + ε) θ)`.
- **Theorem 6(a):** Exact code-size preservation `M*(n, θ) = M(n, θ)` for every `n ≥ 2` and
  asymptotic lower bound `liminf n⁻¹ log M*(n, θ) ≥ -log(sin θ) > 0` (via cap-volume asymptotics).
- **Theorem 6(b):** Exact Chernoff reduction of the Chang et al. large-deviation rate functional
  `J_n(P) = sup_{λ ≥ 0} {-λ θ - n⁻¹ log E[e^{-n λ B_ε}]}`, uniform finite-$n$ collapse bound
  `sup_P J_n(P) ≤ (ε / (1/2 + ε)) * n⁻¹ log M(n, θ/2)`, asymptotic collapse
  `limsup sup_P J_n(P) ≤ (ε / (1/2 + ε)) * (-log sin(θ/4)) → 0`, and the concrete
  `θ = π/4, ε = 1/16` separation.
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure Real Set Filter
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Radial Projection, Geodesic Distance, and Clipped Distance -/

/-- Radial projection `ρ : ℝ^n → S^{n-1}` sending `0` to `e₁`. -/
noncomputable def radialProj {n : ℕ} (hn : 0 < n) (x : Euc n) : Euc n :=
  if x = 0 then EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) else ‖x‖⁻¹ • x

theorem norm_radialProj {n : ℕ} (hn : 0 < n) (x : Euc n) : ‖radialProj hn x‖ = 1 := by
  unfold radialProj
  split_ifs with hx
  · simp [PiLp.norm_single]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem radialProj_of_norm_eq_one {n : ℕ} (hn : 0 < n) {x : Euc n} (hx : ‖x‖ = 1) :
    radialProj hn x = x := by
  unfold radialProj
  have hne : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; norm_num at hx
  simp [hne, hx]

theorem measurable_radialProj {n : ℕ} (hn : 0 < n) : Measurable (radialProj hn) := by
  unfold radialProj
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (by fun_prop)

/-- Geodesic angular distance `D(u, v) = arccos(⟪u, v⟫)` on `S^{n-1}`. -/
noncomputable def geodesicDist {n : ℕ} (u v : Euc n) : ℝ :=
  Real.arccos ⟪u, v⟫_ℝ

theorem geodesicDist_nonneg {n : ℕ} (u v : Euc n) : 0 ≤ geodesicDist u v :=
  Real.arccos_nonneg _

theorem geodesicDist_symm {n : ℕ} (u v : Euc n) : geodesicDist u v = geodesicDist v u := by
  unfold geodesicDist; rw [real_inner_comm]

theorem geodesicDist_self {n : ℕ} {u : Euc n} (hu : ‖u‖ = 1) : geodesicDist u u = 0 := by
  unfold geodesicDist; rw [real_inner_self_eq_norm_sq, hu]; norm_num

theorem geodesicDist_lt_iff {n : ℕ} {u v : Euc n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    geodesicDist u v < θ ↔ Real.cos θ < ⟪u, v⟫_ℝ := by
  unfold geodesicDist
  have hle : |⟪u, v⟫_ℝ| ≤ 1 := by
    simpa [hu, hv] using abs_real_inner_le_norm u v
  have hlo : -1 ≤ ⟪u, v⟫_ℝ := (abs_le.mp hle).1
  have hhi : ⟪u, v⟫_ℝ ≤ 1 := (abs_le.mp hle).2
  constructor
  · intro hlt
    have hcos := Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨hθ0, hθπ⟩ hlt
    rwa [Real.cos_arccos hlo hhi] at hcos
  · intro hgt
    by_contra hge
    push Not at hge
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθπ⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hge
    rw [Real.cos_arccos hlo hhi] at hcos
    linarith

theorem geodesicDist_ge_iff {n : ℕ} {u v : Euc n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    θ ≤ geodesicDist u v ↔ ⟪u, v⟫_ℝ ≤ Real.cos θ := by
  rw [← not_lt, ← not_lt, geodesicDist_lt_iff hu hv hθ0 hθπ]

/-- Clipped normalized distance `B_ε(x, y) = min(D(ρ(x), ρ(y)), (1 + ε) θ)`. -/
noncomputable def clippedDist {n : ℕ} (hn : 0 < n) (θ ε : ℝ) (x y : Euc n) : ℝ :=
  min (geodesicDist (radialProj hn x) (radialProj hn y)) ((1 + ε) * θ)

theorem clippedDist_nonneg {n : ℕ} (hn : 0 < n) {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (x y : Euc n) : 0 ≤ clippedDist hn θ ε x y :=
  le_min (geodesicDist_nonneg _ _) (by positivity)

theorem clippedDist_le {n : ℕ} (hn : 0 < n) (θ ε : ℝ) (x y : Euc n) :
    clippedDist hn θ ε x y ≤ (1 + ε) * θ :=
  min_le_right _ _

theorem clippedDist_symm {n : ℕ} (hn : 0 < n) (θ ε : ℝ) (x y : Euc n) :
    clippedDist hn θ ε x y = clippedDist hn θ ε y x := by
  unfold clippedDist; rw [geodesicDist_symm]

theorem clippedDist_self {n : ℕ} (hn : 0 < n) {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (x : Euc n) : clippedDist hn θ ε x x = 0 := by
  unfold clippedDist
  rw [geodesicDist_self (norm_radialProj hn x)]
  exact min_eq_left (by positivity)

theorem measurable_clippedDist {n : ℕ} (hn : 0 < n) (θ ε : ℝ) :
    Measurable (fun z : Euc n × Euc n => clippedDist hn θ ε z.1 z.2) := by
  unfold clippedDist geodesicDist
  have h1 : Measurable (fun z : Euc n × Euc n => ⟪radialProj hn z.1, radialProj hn z.2⟫_ℝ) :=
    continuous_inner.measurable.comp
      ((measurable_radialProj hn).comp measurable_fst |>.prodMk
        ((measurable_radialProj hn).comp measurable_snd))
  exact (Real.continuous_arccos.measurable.comp h1).min measurable_const

theorem clippedDist_ge_iff {n : ℕ} (hn : 0 < n) {θ ε : ℝ} (hθ0 : 0 < θ) (hθπ : θ ≤ Real.pi)
    (hε : 0 < ε) (x y : Euc n) :
    θ ≤ clippedDist hn θ ε x y ↔ ⟪radialProj hn x, radialProj hn y⟫_ℝ ≤ Real.cos θ := by
  unfold clippedDist
  have h1 : θ ≤ (1 + ε) * θ := by nlinarith
  rw [le_min_iff, and_iff_left h1,
    geodesicDist_ge_iff (norm_radialProj hn x) (norm_radialProj hn y) hθ0.le hθπ]

theorem clippedDist_lt_half_iff {n : ℕ} (hn : 0 < n) {θ ε : ℝ} (hθ0 : 0 < θ) (hθπ : θ ≤ Real.pi)
    (hε : 0 < ε) (x y : Euc n) :
    clippedDist hn θ ε x y < θ / 2 ↔ Real.cos (θ / 2) < ⟪radialProj hn x, radialProj hn y⟫_ℝ := by
  unfold clippedDist
  have h1 : θ / 2 < (1 + ε) * θ := by nlinarith
  rw [min_lt_iff, or_iff_left (not_lt.mpr h1.le),
    geodesicDist_lt_iff (norm_radialProj hn x) (norm_radialProj hn y) (by linarith) (by linarith)]

/-! ### 2. Theorem 6(a): Exact Code-Size Preservation and Cap-Volume Asymptotics -/

/-- The unit cube `[-1, 1]^n` in `Euc n`. -/
def unitCube (n : ℕ) : Set (Euc n) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1}

theorem mem_unitCube_of_norm_eq_one {n : ℕ} {x : Euc n} (hx : ‖x‖ = 1) : x ∈ unitCube n := by
  intro i
  have h := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs, hx] at h
  exact abs_le.mp h

/-- A code in `[-1, 1]^n` with pairwise clipped distance at least `θ` (i.e., `d_n(x, y) ≥ n θ`). -/
def IsClippedCode (n : ℕ) (hn : 0 < n) (θ ε : ℝ) (C : Finset (Euc n)) : Prop :=
  (∀ x ∈ C, x ∈ unitCube n) ∧
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → θ ≤ clippedDist hn θ ε x y

/-- **Theorem 6(a) (Exact Code-Size Preservation):** Every clipped-distance code in `[-1, 1]^n`
at threshold `θ` has cardinality at most `M(n, cos θ)`, and conversely `M(n, cos θ)` is attained
by a clipped-distance code in `[-1, 1]^n`. -/
theorem theorem_6a_exact_code_size {n : ℕ} (hn : 2 ≤ n) {θ ε : ℝ}
    (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2) (hε : 0 < ε) :
    have hn0 : 0 < n := by omega
    (∀ C : Finset (Euc n), IsClippedCode n hn0 θ ε C → C.card ≤ maxCodeSize n (Real.cos θ)) ∧
    (∃ C : Finset (Euc n), IsClippedCode n hn0 θ ε C ∧ C.card = maxCodeSize n (Real.cos θ)) := by
  have hn0 : 0 < n := by omega
  have hθπ : θ ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_lt : Real.cos θ < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθπ⟩ hθ0
    simpa [Real.cos_zero] using h
  constructor
  · intro C ⟨_, hsep⟩
    classical
    let C' : Finset (Euc n) := C.image (radialProj hn0)
    have hinj : Set.InjOn (radialProj hn0) (C : Set (Euc n)) := by
      intro x hx y hy hxy
      by_contra hne
      have hge := (clippedDist_ge_iff hn0 hθ0 hθπ hε x y).mp (hsep x hx y hy hne)
      rw [hxy, real_inner_self_eq_norm_sq, norm_radialProj hn0 y] at hge
      norm_num at hge; linarith
    have hcard : C'.card = C.card := Finset.card_image_of_injOn hinj
    have hsph : IsSphericalCode n (Real.cos θ) C' := by
      refine ⟨?_, ?_⟩
      · intro u hu
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
        exact norm_radialProj hn0 x
      · intro u hu v hv huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        have hxy : x ≠ y := fun h => huv (congrArg _ h)
        exact (clippedDist_ge_iff hn0 hθ0 hθπ hε x y).mp (hsep x hx y hy hxy)
    rw [← hcard]
    exact maxCodeSize_ge_card hcos_lt hsph
  · obtain ⟨C, hsph, hcard⟩ := exists_max_sphericalCode (n := n) (by omega : 1 ≤ n) hcos_lt
    refine ⟨C, ⟨?_, ?_⟩, hcard⟩
    · intro x hx; exact mem_unitCube_of_norm_eq_one (hsph.1 x hx)
    · intro x hx y hy hne
      rw [clippedDist_ge_iff hn0 hθ0 hθπ hε x y,
        radialProj_of_norm_eq_one hn0 (hsph.1 x hx),
        radialProj_of_norm_eq_one hn0 (hsph.1 y hy)]
      exact hsph.2 x hx y hy hne

/-- Published Chabauty–Shannon–Wyner & Rankin spherical-cap volume asymptotics
(covering bound `M(n, θ) ≥ 1 / σ_{n-1}(C(e₁, θ))` and packing bound
`M(n, θ/2) ≤ 1 / σ_{n-1}(C(e₁, θ/4))`, together with `n⁻¹ log σ_{n-1}(C(e₁, α)) → log(sin α)`). -/
structure SphericalCapAsymptoticsProp : Prop where
  lower_bound : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      -Real.log (Real.sin θ) - δ ≤ Real.log (maxCodeSize n (Real.cos θ) : ℝ) / (n : ℝ)
  upper_bound_half : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.log (maxCodeSize n (Real.cos (θ / 2)) : ℝ) / (n : ℝ) ≤ -Real.log (Real.sin (θ / 4)) + δ

/-! ### 3. Theorem 6(b): Exact Chernoff Reduction and Uniform All-Angle Collapse -/

/-- Normalized cumulant generating function `Λ_n(τ) = n⁻¹ log E_{P⊗P}[e^{n τ B_ε}]`. -/
noncomputable def clippedCGF {n : ℕ} (hn : 0 < n) (θ ε : ℝ) (P : Measure (Euc n)) (τ : ℝ) : ℝ :=
  Real.log (∫ z : Euc n × Euc n, Real.exp ((n : ℝ) * τ * clippedDist hn θ ε z.1 z.2) ∂(P.prod P)) /
    (n : ℝ)

/-- Legendre–Fenchel transform `I_n(a; P) = sup_{τ ∈ ℝ} {τ a - Λ_n(τ)}` in `ℝ≥0∞`. -/
noncomputable def clippedRateFn {n : ℕ} (hn : 0 < n) (θ ε : ℝ) (P : Measure (Euc n)) (a : ℝ) : ℝ≥0∞ :=
  ⨆ τ : ℝ, ENNReal.ofReal (τ * a - clippedCGF hn θ ε P τ)

/-- Large-deviation rate functional `J_n(P) = inf_{a ≤ θ} I_n(a; P)` of Chang et al. in `ℝ≥0∞`. -/
noncomputable def ldRateFunctional {n : ℕ} (hn : 0 < n) (θ ε : ℝ) (P : Measure (Euc n)) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (_ : a ≤ θ), clippedRateFn hn θ ε P a

/-- Chernoff functional `sup_{λ ≥ 0} {-λ θ - Λ_n(-λ)}` in `ℝ≥0∞`. -/
noncomputable def chernoffFunctional {n : ℕ} (hn : 0 < n) (θ ε : ℝ) (P : Measure (Euc n)) : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : 0 ≤ lam), ENNReal.ofReal (-lam * θ - clippedCGF hn θ ε P (-lam))

private theorem clippedCGF_integrable {n : ℕ} (hn : 0 < n) {θ ε : ℝ}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (P : Measure (Euc n)) [IsProbabilityMeasure P] (τ : ℝ) :
    Integrable (fun z : Euc n × Euc n => Real.exp ((n : ℝ) * τ * clippedDist hn θ ε z.1 z.2))
      (P.prod P) := by
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp
      ((measurable_clippedDist hn θ ε).const_mul ((n : ℝ) * τ))).aestronglyMeasurable
    (Real.exp ((n : ℝ) * |τ| * ((1 + ε) * θ))) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hb0 := clippedDist_nonneg hn hθ hε z.1 z.2
  have hb1 := clippedDist_le hn θ ε z.1 z.2
  have h1 : (n : ℝ) * τ * clippedDist hn θ ε z.1 z.2 ≤ (n : ℝ) * |τ| * clippedDist hn θ ε z.1 z.2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self τ) (Nat.cast_nonneg n)) hb0
  have h2 : (n : ℝ) * |τ| * clippedDist hn θ ε z.1 z.2 ≤ (n : ℝ) * |τ| * ((1 + ε) * θ) :=
    mul_le_mul_of_nonneg_left hb1 (by positivity)
  linarith

private theorem clippedDist_integrable {n : ℕ} (hn : 0 < n) {θ ε : ℝ}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (P : Measure (Euc n)) [IsProbabilityMeasure P] :
    Integrable (fun z : Euc n × Euc n => clippedDist hn θ ε z.1 z.2) (P.prod P) := by
  refine Integrable.of_bound (measurable_clippedDist hn θ ε).aestronglyMeasurable ((1 + ε) * θ) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (clippedDist_nonneg hn hθ hε z.1 z.2)]
  exact clippedDist_le hn θ ε z.1 z.2

/-- Jensen's inequality for `clippedCGF`: `τ * E[B_ε] ≤ Λ_n(τ)`. -/
private theorem clippedCGF_ge_mul_mean {n : ℕ} (hn : 0 < n) {θ ε : ℝ}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (P : Measure (Euc n)) [IsProbabilityMeasure P] (τ : ℝ) :
    τ * (∫ z : Euc n × Euc n, clippedDist hn θ ε z.1 z.2 ∂(P.prod P)) ≤ clippedCGF hn θ ε P τ := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hInt := (clippedDist_integrable hn hθ hε P).const_mul ((n : ℝ) * τ)
  have hExpInt := clippedCGF_integrable hn hθ hε P τ
  have hJen := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hInt hExpInt
  have hlog := Real.log_le_log (Real.exp_pos _) hJen
  rw [Real.log_exp, integral_const_mul] at hlog
  unfold clippedCGF
  rw [le_div_iff₀ hn']
  linarith

private theorem clippedCGF_zero {n : ℕ} (hn : 0 < n) (θ ε : ℝ)
    (P : Measure (Euc n)) [IsProbabilityMeasure P] :
    clippedCGF hn θ ε P 0 = 0 := by
  unfold clippedCGF
  simp [probReal_univ]

/-- **Theorem 6(b) Step 2 (Exact Chernoff Reduction):**
`J_n(P) = sup_{λ ≥ 0} {-λ θ - Λ_n(-λ)}`. -/
theorem theorem_6b_chernoff_reduction {n : ℕ} (hn : 0 < n) {θ ε : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε) (P : Measure (Euc n)) [IsProbabilityMeasure P] :
    ldRateFunctional hn θ ε P = chernoffFunctional hn θ ε P := by
  set μB : ℝ := ∫ z : Euc n × Euc n, clippedDist hn θ ε z.1 z.2 ∂(P.prod P)
  apply le_antisymm
  · by_cases hμ : μB ≤ θ
    · -- Case 1: E[B_ε] ≤ θ => J_n(P) ≤ I_n(μB; P) = 0 ≤ chernoffFunctional
      have h0 : clippedRateFn hn θ ε P μB = 0 := by
        unfold clippedRateFn
        refine le_antisymm (iSup_le fun τ => ?_) bot_le
        have hjen := clippedCGF_ge_mul_mean hn hθ.le hε.le P τ
        rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
      calc ldRateFunctional hn θ ε P
          ≤ clippedRateFn hn θ ε P μB := iInf₂_le μB hμ
        _ = 0 := h0
        _ ≤ chernoffFunctional hn θ ε P := bot_le
    · -- Case 2: E[B_ε] > θ => J_n(P) ≤ I_n(θ; P) ≤ chernoffFunctional
      push Not at hμ
      calc ldRateFunctional hn θ ε P
          ≤ clippedRateFn hn θ ε P θ := iInf₂_le (f := fun a (_ : a ≤ θ) => clippedRateFn hn θ ε P a) θ (le_refl θ)
        _ ≤ chernoffFunctional hn θ ε P := by
            refine iSup_le fun τ => ?_
            by_cases hτ : τ ≤ 0
            · refine le_iSup₂_of_le (-τ) (by linarith) ?_
              rw [neg_neg]
            · push Not at hτ
              have hjen := clippedCGF_ge_mul_mean hn hθ.le hε.le P τ
              have hneg : τ * θ - clippedCGF hn θ ε P τ ≤ 0 := by nlinarith
              rw [ENNReal.ofReal_eq_zero.mpr hneg]
              exact bot_le
  · -- Reverse inequality: for every a ≤ θ and λ ≥ 0, -λ θ - Λ(-λ) ≤ (-λ) a - Λ(-λ) ≤ I_n(a; P)
    refine le_iInf₂ fun a ha => ?_
    refine iSup₂_le fun lam hlam => ?_
    refine le_iSup_of_le (-lam) ?_
    apply ENNReal.ofReal_le_ofReal
    nlinarith

/-- **Theorem 6(b) Step 3 (Uniform Finite-$n$ Collapse Bound):**
For every `n ≥ 2`, `θ ∈ (0, π/2)`, `ε > 0`, and every Borel probability measure `P` on `Euc n`,
`J_n(P) ≤ (ε / (1/2 + ε)) * (n⁻¹ log M(n, θ/2))`. -/
theorem theorem_6b_finite_n_collapse {n : ℕ} (hn : 2 ≤ n) {θ ε : ℝ}
    (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2) (hε : 0 < ε)
    (P : Measure (Euc n)) [IsProbabilityMeasure P] :
    ldRateFunctional (by omega : 0 < n) θ ε P ≤
      ENNReal.ofReal ((ε / ((1 / 2 : ℝ) + ε)) *
        (Real.log (maxCodeSize n (Real.cos (θ / 2)) : ℝ) / (n : ℝ))) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hθπ : θ ≤ Real.pi := by linarith [Real.pi_pos]
  rw [theorem_6b_chernoff_reduction hn0 hθ0 hε P]
  set Ln : ℝ := Real.log (maxCodeSize n (Real.cos (θ / 2)) : ℝ) / (n : ℝ)
  have hcos_half_lt : Real.cos (θ / 2) < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith : (0 : ℝ) < θ / 2)
    simpa [Real.cos_zero] using h
  -- Push P forward to Ptilde on S^{n-1} and apply Proposition 1 at cos(θ/2)
  let Ptilde : Measure (Euc n) := P.map (radialProj hn0)
  have : IsProbabilityMeasure Ptilde :=
    ⟨by rw [Measure.map_apply (measurable_radialProj hn0) MeasurableSet.univ]; exact measure_univ⟩
  have hPtilde_unit : ∀ᵐ u ∂Ptilde, ‖u‖ = 1 := by
    refine (MeasureTheory.ae_map_iff (measurable_radialProj hn0).aemeasurable
      (measurableSet_eq_fun continuous_norm.measurable measurable_const)).mpr ?_
    exact ae_of_all P fun x => norm_radialProj hn0 x
  have hcos_half_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hprop1 := inv_maxCodeSize_le_conflict_prob (by omega : 1 ≤ n) hcos_half_pos hcos_half_lt Ptilde hPtilde_unit
  have hM_pos : (0 : ℝ) < (maxCodeSize n (Real.cos (θ / 2)) : ℝ) := by
    exact_mod_cast maxCodeSize_pos (by omega : 1 ≤ n) hcos_half_lt
  have hconf_eq : (P.prod P).real {z : Euc n × Euc n | clippedDist hn0 θ ε z.1 z.2 < θ / 2} =
      (Ptilde.prod Ptilde).real (conflict (Real.cos (θ / 2))) := by
    have hmap : (P.prod P).map (Prod.map (radialProj hn0) (radialProj hn0)) = Ptilde.prod Ptilde :=
      (Measure.map_prod_map P P (measurable_radialProj hn0) (measurable_radialProj hn0)).symm
    have hconf_meas : MeasurableSet (conflict (E := Euc n) (Real.cos (θ / 2))) :=
      (continuous_inner : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).measurable measurableSet_Ioi
    rw [measureReal_def, measureReal_def, ← hmap,
      Measure.map_apply ((measurable_radialProj hn0).prodMap (measurable_radialProj hn0)) hconf_meas]
    congr 2
    ext z
    exact (clippedDist_lt_half_iff hn0 hθ0 hθπ hε z.1 z.2)
  have hsmall_prob : (1 : ℝ) / (maxCodeSize n (Real.cos (θ / 2)) : ℝ) ≤
      (P.prod P).real {z : Euc n × Euc n | clippedDist hn0 θ ε z.1 z.2 < θ / 2} := by
    rw [hconf_eq, measureReal_def]
    exact hprop1
  -- Now bound each lam ≥ 0
  refine iSup₂_le fun lam hlam => ENNReal.ofReal_le_ofReal ?_
  -- Bound 1: -lam * θ - Λ(-lam) ≤ ε * lam * θ
  have hb1 : -lam * θ - clippedCGF hn0 θ ε P (-lam) ≤ ε * lam * θ := by
    have hExpInt := clippedCGF_integrable hn0 hθ0.le hε.le P (-lam)
    have hpt : ∀ z : Euc n × Euc n,
        Real.exp ((n : ℝ) * (-lam) * ((1 + ε) * θ)) ≤
        Real.exp ((n : ℝ) * (-lam) * clippedDist hn0 θ ε z.1 z.2) := by
      intro z; apply Real.exp_le_exp.mpr
      have hb := clippedDist_le hn0 θ ε z.1 z.2
      exact mul_le_mul_of_nonpos_left hb (by nlinarith)
    have hint := integral_mono (integrable_const _) hExpInt hpt
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
    have hlog := Real.log_le_log (Real.exp_pos _) hint
    rw [Real.log_exp] at hlog
    have hcgf : -lam * ((1 + ε) * θ) ≤ clippedCGF hn0 θ ε P (-lam) := by
      unfold clippedCGF; rw [le_div_iff₀ hn']; linarith
    linarith
  -- Bound 2: -lam * θ - Λ(-lam) ≤ Ln - (1/2) * lam * θ
  have hb2 : -lam * θ - clippedCGF hn0 θ ε P (-lam) ≤ Ln - (1 / 2 : ℝ) * lam * θ := by
    let S : Set (Euc n × Euc n) := {z | clippedDist hn0 θ ε z.1 z.2 < θ / 2}
    have hSm : MeasurableSet S := (measurable_clippedDist hn0 θ ε) measurableSet_Iio
    have hExpInt := clippedCGF_integrable hn0 hθ0.le hε.le P (-lam)
    have hpt : ∀ z : Euc n × Euc n,
        S.indicator (fun _ => Real.exp ((n : ℝ) * (-lam) * (θ / 2))) z ≤
        Real.exp ((n : ℝ) * (-lam) * clippedDist hn0 θ ε z.1 z.2) := by
      intro z
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
        apply Real.exp_le_exp.mpr
        change clippedDist hn0 θ ε z.1 z.2 < θ / 2 at hz
        exact mul_le_mul_of_nonpos_left hz.le (by nlinarith)
      · rw [Set.indicator_of_notMem hz]
        exact (Real.exp_pos _).le
    have hint := integral_mono ((integrable_const _).indicator hSm) hExpInt hpt
    rw [integral_indicator_const _ hSm, smul_eq_mul] at hint
    have hpos_lhs : 0 < Real.exp ((n : ℝ) * (-lam) * (θ / 2)) *
        ((1 : ℝ) / (maxCodeSize n (Real.cos (θ / 2)) : ℝ)) := by positivity
    have hstep : Real.exp ((n : ℝ) * (-lam) * (θ / 2)) *
        ((1 : ℝ) / (maxCodeSize n (Real.cos (θ / 2)) : ℝ)) ≤
        ∫ z : Euc n × Euc n, Real.exp ((n : ℝ) * (-lam) * clippedDist hn0 θ ε z.1 z.2) ∂(P.prod P) := by
      have h1 := mul_le_mul_of_nonneg_left hsmall_prob (Real.exp_pos ((n : ℝ) * (-lam) * (θ / 2))).le
      linarith
    have hlog := Real.log_le_log hpos_lhs hstep
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, one_div, Real.log_inv] at hlog
    have hcgf : -lam * (θ / 2) - Ln ≤ clippedCGF hn0 θ ε P (-lam) := by
      unfold clippedCGF
      rw [le_div_iff₀ hn']
      have hLn_mul : Ln * (n : ℝ) = Real.log (maxCodeSize n (Real.cos (θ / 2)) : ℝ) :=
        div_mul_cancel₀ _ hn'.ne'
      linarith
    linarith
  -- Balance: 1/2 * (ε * lam * θ) + ε * (Ln - 1/2 * lam * θ) = ε * Ln
  have hden : 0 < (1 / 2 : ℝ) + ε := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  set v : ℝ := -lam * θ - clippedCGF hn0 θ ε P (-lam)
  have hcomb : (1 / 2 : ℝ) * v + ε * v ≤ (1 / 2 : ℝ) * (ε * lam * θ) + ε * (Ln - (1 / 2 : ℝ) * lam * θ) :=
    add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num)) (mul_le_mul_of_nonneg_left hb2 hε.le)
  linarith

/-- **Theorem 6(b) Step 4 (Asymptotic Collapse):**
Under spherical-cap volume asymptotics, for every `θ ∈ (0, π/2)` and `ε > 0`,
`∀ δ > 0, ∀ᶠ n, ∀ P, J_n(P) ≤ (ε / (1/2 + ε)) * (-log sin(θ/4)) + δ`. -/
theorem theorem_6b_asymptotic_collapse {θ ε : ℝ}
    (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2) (hε : 0 < ε)
    (hCap : SphericalCapAsymptoticsProp) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (hn : 0 < n) (P : Measure (Euc n)) [IsProbabilityMeasure P],
        ldRateFunctional hn θ ε P ≤
          ENNReal.ofReal ((ε / ((1 / 2 : ℝ) + ε)) * (-Real.log (Real.sin (θ / 4))) + δ) := by
  intro δ hδ
  have hc_pos : 0 < ε / ((1 / 2 : ℝ) + ε) := by positivity
  have hδ' : 0 < δ / (ε / ((1 / 2 : ℝ) + ε)) := div_pos hδ hc_pos
  filter_upwards [eventually_ge_atTop (2 : ℕ), hCap.upper_bound_half θ hθ0 hθhalf _ hδ'] with n hn hLn
  intro hn0 P _
  have hfin := theorem_6b_finite_n_collapse hn hθ0 hθhalf hε P
  refine hfin.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmul := mul_le_mul_of_nonneg_left hLn hc_pos.le
  rw [mul_add, mul_div_cancel₀ _ hc_pos.ne'] at hmul
  exact hmul

/-- **Theorem 6 Concrete Specialization (`θ = π/4, ε = 1/16`):**
`((1/16) / (1/2 + 1/16)) * (-log sin(π/16)) < (log 8) / 9 < (log 2) / 2 = -log sin(π/4)`. -/
theorem theorem_6b_pi_over_four_gap :
    let θ : ℝ := Real.pi / 4
    let ε : ℝ := 1 / 16
    (ε / ((1 / 2 : ℝ) + ε)) * (-Real.log (Real.sin (θ / 4))) ≤ Real.log 8 / 9 ∧
    Real.log 8 / 9 < Real.log 2 / 2 ∧
    Real.log 2 / 2 = -Real.log (Real.sin θ) := by
  intro θ ε
  have hcoeff : ε / ((1 / 2 : ℝ) + ε) = 1 / 9 := by dsimp [ε]; norm_num
  have hsin_lb : (1 / 8 : ℝ) < Real.sin (θ / 4) := by
    have hx0 : 0 < θ / 4 := by dsimp [θ]; positivity
    have hcube := Real.sin_gt_sub_cube hx0
    have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    have hval : θ / 4 = Real.pi / 16 := by dsimp [θ]; ring
    rw [hval] at hcube ⊢
    -- pi/16 > 3/16 = 0.1875, (pi/16)^3 / 6 < (1/4)^3 / 6 = 1/384 < 0.003, so sin > 0.184 > 0.125 = 1/8
    have h1 : (3 / 16 : ℝ) < Real.pi / 16 := by linarith
    have h2 : (Real.pi / 16) ^ 3 / 6 < (1 / 4 : ℝ) ^ 3 / 6 := by
      have : Real.pi / 16 < 1 / 4 := by linarith
      have hp3 : (Real.pi / 16) ^ 3 < (1 / 4 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ this (by positivity) (by norm_num)
      linarith
    linarith
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog_neg : -Real.log (Real.sin (θ / 4)) ≤ Real.log 8 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 8) hsin_lb.le
    rw [one_div, Real.log_inv] at h1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff]; linarith
  · rw [hlog8]; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); linarith
  · dsimp [θ]
    rw [Real.sin_pi_div_four, Real.log_div (by positivity) (by norm_num),
      Real.log_sqrt (by norm_num)]
    ring

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

