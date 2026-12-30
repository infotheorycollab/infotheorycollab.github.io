import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Cited External Literature Interfaces (Zero Custom Axioms)

Per §1.6 of the manuscript standards, ONLY genuinely cited external published
theorems explicitly cited in `paper/slotted-aloha-three-user-stability/main.tex`
are packaged here as explicit hypothesis structures (never global Lean `axiom`
declarations), together with proved non-vacuity sanity checks:

1. `KelloggWarschawskiInput`:
   - Boundary regularity of the Riemann mapping on smooth symmetric Jordan domains
     and Poisson-integral canonical weight construction (Pommerenke 1992,
     *Boundary Behaviour of Conformal Maps*, Theorem 3.6);
   - Classical strong minimum principle + Harnack inequality + Cauchy–Riemann
     boundary monotonicity for holomorphic functions real on `[x₁, x₂]`;
2. `SzpankowskiDominanceInput`:
   - Stochastic-dominance stability characterization
     `⋃_k R_k(p) ⊆ Λ_N(p) ⊆ cl(⋃_k R_k(p))` (Tsybakov–Mikhailov 1979;
     Rao–Ephremides 1988; Szpankowski 1994, Theorem 1);
   - Persistent-queue domination: `∀ i, λ_i < q_i ∏_{j ≠ i} (1 - q_j) → λ ∈ Λ_N(q)`.
3. `HarrisCorrelationInput`:
   - Positive association of finite-state attractive nearest-neighbor CTMCs
     (Harris 1977; Liggett 1985, Theorem II.2.14).

These are explicit hypotheses. The connection between the smooth disk chart,
the concrete kernel curve, and the analytic outputs requires separate proofs.
-/

noncomputable section

open Real Complex Set Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-! ### 1. Classical Complex Analysis & Kellogg–Warschawski (Pommerenke 1992, Thm. 3.6) -/

/-- Abstract symmetric Jordan domain `Ω ⊂ ℂ` enclosing `[0, 1] ⊂ [x₁, x₂]` with upper
boundary arc `Γ ⊂ ∂Ω ∩ {Im z > 0}`. -/
structure SymmetricJordanDomain where
  Ω : Set ℂ
  Γ : Set ℂ
  x1 : ℝ
  x2 : ℝ
  hx1_le_zero : x1 ≤ 0
  hzero_lt_one : (0 : ℝ) < 1
  hone_le_x2 : 1 ≤ x2
  hΩ_open : IsOpen Ω
  hIcc_sub : ∀ t ∈ Set.Icc x1 x2, (t : ℂ) ∈ closure Ω
  hΓ_sub : Γ ⊆ frontier Ω
  hΓ_im_pos : ∀ z ∈ Γ, 0 < z.im

/-- Smooth conformal disk coordinates for the geometric hypotheses of the
canonical-weight construction and the two harmonic barrier principles. -/
structure SmoothSymmetricDiskChart (D : SymmetricJordanDomain) where
  toDomain : ℂ → ℂ
  fromDomain : ℂ → ℂ
  image_open : toDomain '' Metric.ball (0 : ℂ) 1 = D.Ω
  image_closed : toDomain '' Metric.closedBall (0 : ℂ) 1 = closure D.Ω
  left_inverse : Set.LeftInvOn fromDomain toDomain (Metric.closedBall (0 : ℂ) 1)
  right_inverse : Set.RightInvOn fromDomain toDomain (closure D.Ω)
  holomorphic : DifferentiableOn ℂ toDomain (Metric.ball (0 : ℂ) 1)
  inverse_holomorphic : DifferentiableOn ℂ fromDomain D.Ω
  smooth : ContDiffOn ℝ ⊤ toDomain (Metric.closedBall (0 : ℂ) 1)
  inverse_smooth : ContDiffOn ℝ ⊤ fromDomain (closure D.Ω)
  conjugate : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
    toDomain (starRingEnd ℂ z) = starRingEnd ℂ (toDomain z)
  real_diameter : toDomain '' (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) =
    ((↑) : ℝ → ℂ) '' Set.Icc D.x1 D.x2
  upper_open : toDomain '' {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.im} =
    {z ∈ D.Ω | 0 < z.im}
  upper_boundary : toDomain '' {z : ℂ | ‖z‖ = 1 ∧ 0 < z.im} = D.Γ
  zero_interior : (0 : ℂ) ∈ D.Ω
  one_interior : (1 : ℂ) ∈ D.Ω

/-- The conditional analytic consequences of a smooth symmetric disk chart.
The chart is the output of boundary regularity in Pommerenke, Theorem 3.6.
The other fields state the Poisson-integral construction and barrier steps. -/
structure KelloggWarschawskiInput (D : SymmetricJordanDomain) where
  chart : SmoothSymmetricDiskChart D
  /-- The positive-real smooth symmetric coefficient supplies a smooth odd
  boundary phase in disk coordinates. -/
  canonical_weight :
    ∀ (c : ℂ → ℂ), ContDiffOn ℝ ⊤ c (frontier D.Ω) →
      (∀ x ∈ frontier D.Ω, c (starRingEnd ℂ x) = starRingEnd ℂ (c x)) →
      (∀ x ∈ frontier D.Ω, 0 < (c x).re) →
      ∃ W : ℂ → ℂ,
        DifferentiableOn ℂ W D.Ω ∧
        ContDiffOn ℝ ⊤ W (closure D.Ω) ∧
        ContinuousOn W (closure D.Ω) ∧
        (∀ z ∈ closure D.Ω, W z ≠ 0) ∧
        (∀ t ∈ Set.Icc D.x1 D.x2, (W (t : ℂ)).im = 0 ∧ 0 < (W (t : ℂ)).re) ∧
        W 1 = 1 ∧
        (∀ x ∈ D.Γ, ∀ z : ℂ,
          (W x * z).im = (‖W x‖ / ‖c x‖) * (c x * z).im)
  /-- Strong minimum principle + Harnack + Cauchy–Riemann on `Ω⁺ = Ω ∩ {Im z > 0}`:
  if `g` is holomorphic on `Ω`, continuous on `closure Ω`, real on `[x₁, x₂]` with
  `g(0) = 0`, and `Im g(x) > 0` for all `x ∈ Γ`, then `g(1).re > 0`. -/
  harmonic_strict_barrier :
    ∀ (g : ℂ → ℂ),
      DifferentiableOn ℂ g D.Ω →
      ContinuousOn g (closure D.Ω) →
      (∀ t ∈ Set.Icc D.x1 D.x2, (g (t : ℂ)).im = 0) →
      g 0 = 0 →
      (∀ x ∈ D.Γ, 0 < (g x).im) →
      0 < (g 1).re
  /-- Non-strict version of the harmonic minimum principle on `Ω⁺`:
  if `Im g(x) ≥ 0` for all `x ∈ Γ`, then `g(1).re ≥ 0`. -/
  harmonic_nonstrict_barrier :
    ∀ (g : ℂ → ℂ),
      DifferentiableOn ℂ g D.Ω →
      ContinuousOn g (closure D.Ω) →
      (∀ t ∈ Set.Icc D.x1 D.x2, (g (t : ℂ)).im = 0) →
      g 0 = 0 →
      (∀ x ∈ D.Γ, 0 ≤ (g x).im) →
      0 ≤ (g 1).re

/-- Non-vacuity check: `SymmetricJordanDomain` is inhabited (e.g. disk of radius 2
centered at `1/2`). -/
lemma symmetricJordanDomain_nonempty : Nonempty SymmetricJordanDomain := by
  refine ⟨{
    Ω := Metric.ball ((1 / 2 : ℝ) : ℂ) 2
    Γ := {z | dist z ((1 / 2 : ℝ) : ℂ) = 2 ∧ 0 < z.im}
    x1 := -3 / 2
    x2 := 5 / 2
    hx1_le_zero := by norm_num
    hzero_lt_one := by norm_num
    hone_le_x2 := by norm_num
    hΩ_open := Metric.isOpen_ball
    hIcc_sub := fun t ht => by
      have hdist : dist (t : ℂ) ((1 / 2 : ℝ) : ℂ) ≤ 2 := by
        rw [Complex.dist_eq, show (t : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((t - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hmem : (t : ℂ) ∈ Metric.closedBall ((1 / 2 : ℝ) : ℂ) 2 := hdist
      rwa [closure_ball ((1 / 2 : ℝ) : ℂ) (by norm_num : (2 : ℝ) ≠ 0)]
    hΓ_sub := fun z hz => by
      rw [frontier_ball _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact hz.1
    hΓ_im_pos := fun _ hz => hz.2
  }⟩

/-! ### 2. Szpankowski (1994, Thm. 1) & Rao–Ephremides (1988) Dominance Interface -/

/-- Dominant-system stability characterization (Tsybakov–Mikhailov 1979;
Rao–Ephremides 1988; Szpankowski 1994, Theorem 1). -/
structure SzpankowskiDominanceInput (N : ℕ) where
  /-- Fixed-`p` stability region `Λ_N(p) ⊂ ℝ₊^N`. -/
  Lambda : (Fin N → ℝ) → Set (Fin N → ℝ)
  /-- `k`-th dominant-system region `R_k(p) ⊂ ℝ₊^N`. -/
  R_dom : Fin N → (Fin N → ℝ) → Set (Fin N → ℝ)
  /-- Szpankowski inclusion (eq. (11)): `⋃_k R_k(p) ⊆ Λ_N(p) ⊆ cl(⋃_k R_k(p))`. -/
  szpankowski_lower : ∀ p, (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    (⋃ k : Fin N, R_dom k p) ⊆ Lambda p
  szpankowski_upper : ∀ p, (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    Lambda p ⊆ closure (⋃ k : Fin N, R_dom k p)
  /-- Persistent-queue domination: strictly below `alohaThroughput q` implies stable
  under `q`. -/
  persistent_dom : ∀ q lam : Fin N → ℝ,
    (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    (∀ i, 0 ≤ lam i ∧ lam i < alohaThroughput q i) →
    lam ∈ Lambda q

/-- The ALOHA stability region `S_ALOHA^(N) = cl(⋃_{p ∈ [0,1]^N} Λ_N(p))` (eq. (2)). -/
def regionSALOHA {N : ℕ} (Dom : SzpankowskiDominanceInput N) : Set (Fin N → ℝ) :=
  closure (⋃ (p : Fin N → ℝ) (_ : ∀ i, 0 ≤ p i ∧ p i ≤ 1), Dom.Lambda p)

/-- Non-vacuity check: `SzpankowskiDominanceInput N` is inhabited by taking
`Lambda p = hatLambda p` and `R_dom k p = hatLambda p` for all `k`. -/
lemma szpankowskiDominanceInput_nonempty (N : ℕ) (hN : 0 < N) :
    Nonempty (SzpankowskiDominanceInput N) := by
  refine ⟨{
    Lambda := fun p => hatLambda p
    R_dom := fun _ p => hatLambda p
    szpankowski_lower := fun p _ => Set.iUnion_subset fun _ => subset_rfl
    szpankowski_upper := fun p _ => by
      exact (Set.subset_iUnion (fun _ : Fin N => hatLambda p) ⟨0, hN⟩).trans subset_closure
    persistent_dom := fun q lam hq hlam =>
      ⟨fun i => (hlam i).1, q, fun i => ⟨(hq i).1, le_refl _⟩, fun i => le_of_lt (hlam i).2⟩
  }⟩

/-! ### 3. Harris's Correlation Theorem (Harris 1977; Liggett 1985, Thm. II.2.14) -/

/-- Coordinatewise partial order on `ℕ^m`: `x ≤ y ↔ ∀ i, x i ≤ y i`. -/
def IsCoordIncreasing {m : ℕ} (f : (Fin m → ℕ) → ℝ) : Prop :=
  ∀ x y : Fin m → ℕ, (∀ i, x i ≤ y i) → f x ≤ f y

/-- Positive association of a probability mass function `mu` on `ℕ^m` (for all bounded
coordinatewise increasing functions `f, g`). -/
def IsPosAssociatedPMF {m : ℕ} (mu : (Fin m → ℕ) → ℝ) : Prop :=
  (∀ x, 0 ≤ mu x) ∧
  (∑' x, mu x = 1) ∧
  ∀ f g : (Fin m → ℕ) → ℝ,
    IsCoordIncreasing f → IsCoordIncreasing g →
    (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, |g x| ≤ C) →
    (∑' x, mu x * f x) * (∑' x, mu x * g x) ≤ ∑' x, mu x * (f x * g x)

/-- Harris's correlation theorem (Harris 1977; Liggett 1985, Theorem II.2.14):
for the continuous-time dominant system `S₁` on `ℤ₊^{N-1}`, the reflected finite-box
truncations `π^{(M)}` on `{0, …, M}^{N-1}` are positively associated and converge
pointwise (in `ℓ¹`) to the stationary law `π`. -/
structure HarrisCorrelationInput (m : ℕ) where
  /-- Stationary law `π` on `ℕ^m`. -/
  pi : (Fin m → ℕ) → ℝ
  /-- Truncated finite-box stationary laws `π^{(M)}` on `{0, …, M}^m`. -/
  piTrunc : ℕ → (Fin m → ℕ) → ℝ
  hpi_nonneg : ∀ x, 0 ≤ pi x
  hpi_sum : ∑' x, pi x = 1
  hpiTrunc_pa : ∀ M, IsPosAssociatedPMF (piTrunc M)
  /-- Pointwise convergence `π^{(M)}(x) → π(x)` as `M → ∞`. -/
  hpiTrunc_tendsto : ∀ x, Tendsto (fun M => piTrunc M x) atTop (𝓝 (pi x))
  /-- Summable dominating envelope (from monotone coupling / tightness) yielding `ℓ¹` convergence. -/
  hpiTrunc_l1 : Tendsto (fun M => ∑' x, |piTrunc M x - pi x|) atTop (𝓝 0)

/-- Non-vacuity check: `HarrisCorrelationInput m` is inhabited by the Dirac mass at `0`. -/
lemma harrisCorrelationInput_nonempty (m : ℕ) : Nonempty (HarrisCorrelationInput m) := by
  let δ0 : (Fin m → ℕ) → ℝ := fun x => if x = 0 then 1 else 0
  have hδ_nonneg : ∀ x, 0 ≤ δ0 x := fun x => by
    by_cases hx : x = 0 <;> simp [δ0, hx]
  have hδ_sum : ∑' x, δ0 x = 1 := by simp [δ0]
  have hδ_pa : IsPosAssociatedPMF δ0 := by
    refine ⟨hδ_nonneg, hδ_sum, fun f g _ _ _ _ => ?_⟩
    have h1 : (∑' x, δ0 x * f x) = f 0 := by simp [δ0]
    have h2 : (∑' x, δ0 x * g x) = g 0 := by simp [δ0]
    have h3 : (∑' x, δ0 x * (f x * g x)) = f 0 * g 0 := by simp [δ0]
    rw [h1, h2, h3]
  refine ⟨{
    pi := δ0
    piTrunc := fun _ => δ0
    hpi_nonneg := hδ_nonneg
    hpi_sum := hδ_sum
    hpiTrunc_pa := fun _ => hδ_pa
    hpiTrunc_tendsto := fun _ => tendsto_const_nhds
    hpiTrunc_l1 := by simp [tendsto_const_nhds]
  }⟩

open Lean Elab Command in
run_cmd do
  for n in [``symmetricJordanDomain_nonempty, ``szpankowskiDominanceInput_nonempty,
      ``harrisCorrelationInput_nonempty] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
