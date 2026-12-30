import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Lattice
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Envelope

/-! Cited background theorems, stated as named propositions in their published generality.

The paper's own results are never assumed.  Two classical facts of convex geometry and calculus
are taken as hypotheses of the downstream theorems:

* `BrunnSlices`: Fubini over hyperplane slices together with Brunn's concavity principle
  (the Brunn--Minkowski inequality in `ℝ^{d-1}` applied to parallel sections of a convex body),
  see R. J. Gardner, "The Brunn--Minkowski inequality", Bull. Amer. Math. Soc. 39 (2002),
  Section 4 (Brunn's theorem on parallel sections).
* `PolarFacetAveraging`: the cone-volume (pyramid) decomposition of a bounded polyhedron
  `P = {x | ⟪x, v⟫ ≤ |v|²/2, v ∈ R}` around the origin, followed by polar coordinates in each
  pyramid around the foot `v/2` of its facet.  This is the radial integration over facet
  pyramids used in the proof of Theorem B of T. Liu, arXiv:2611.00100 (v2), and is the
  elementary polar-coordinates formula `∫_{cone(F)} f(|x|) dx = ∫_F h |y|^{-d}
  ∫_0^{|y|} f(s) s^{d-1} ds dσ(y)` written in polar coordinates on the facet. -/

open Set MeasureTheory Real
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

/-- `κ_m`, the volume of the unit ball of `ℝ^m`. -/
def kappa (m : ℕ) : ℝ := (volume (Metric.ball (0 : Sp m) 1)).toReal

theorem kappa_nonneg (m : ℕ) : 0 ≤ kappa m := ENNReal.toReal_nonneg

/-- The support function `max_{x ∈ K} ⟪u, x⟫` (as a supremum). -/
def supportFn {d : ℕ} (K : Set (Sp d)) (u : Sp d) : ℝ := sSup ((fun x => ⟪u, x⟫_ℝ) '' K)

/-- **Cited (Brunn's concavity principle with Fubini).**  For a compact, convex, centrally
symmetric, nonempty `K ⊂ ℝ^d` (`d ≥ 2`) and a unit vector `u`, with `h₀ = max_K ⟪u,·⟫`, the
`(d-1)`-volume `A(t)` of the section `K ∩ {⟪u,x⟫ = t}` is `g(t)^{d-1}` with `g` even, nonnegative
and concave on `[-h₀, h₀]` (Brunn), and `A` is integrable with `∫_K φ(⟪u,x⟫) dx = ∫_{-h₀}^{h₀} φ(t) A(t) dt` (Fubini).
Degenerate bodies are covered with `g = 0` or `h₀ = 0`. -/
def BrunnSlices : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : Set (Sp d), IsCompact K → Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
    K.Nonempty → ∀ u : Sp d, ‖u‖ = 1 →
    ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc (-supportFn K u) (supportFn K u)) g ∧ (∀ t, 0 ≤ g t) ∧
      (∀ t, g (-t) = g t) ∧
      IntervalIntegrable (fun t => g t ^ (d - 1)) volume (-supportFn K u) (supportFn K u) ∧
      ∀ φ : ℝ → ℝ, Continuous φ →
        ∫ x in K, φ ⟪u, x⟫_ℝ = ∫ t in (-supportFn K u)..(supportFn K u), φ t * g t ^ (d - 1)

/-- **Cited (polar coordinates over facet pyramids).**  Let `d ≥ 2`, let `R` be a finite set of
nonzero vectors such that `P = {x | ⟪x,v⟫ ≤ |v|²/2 ∀ v ∈ R}` is bounded and contains every
foot `v/2`.  Let `k` be continuous and `M` real.  If, for every `v ∈ R` and every radius
`r ≥ 0`, the circular-cone functional `∫₀^r ω'(t) (∫₀^{h√(1+t²)} k(s) s^{d-1} ds - M) dt` at
height `h = |v|/2` is at most `S(v)`, then `∫_P k(|x|) dx - M·dκ_d ≤ Σ_{v ∈ R} S(v)`.

Indeed, `P` is the a.e.-disjoint union of the pyramids `conv({0} ∪ F_v)` over the faces
`F_v = P ∩ {⟪x,v⟫ = |v|²/2}`; each face is convex and contains its foot, so polar coordinates
on it around the foot write the pyramid's contribution as an average over directions
`θ ∈ S^{d-2}` of the circular-cone functional at the radius `r(θ)` of the face in direction `θ`,
and the solid angles of the pyramids add up to `|S^{d-1}| = dκ_d`. -/
def PolarFacetAveraging : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ R : Finset (Sp d), (∀ v ∈ R, v ≠ 0) →
    Bornology.IsBounded {x : Sp d | ∀ v ∈ R, ⟪x, v⟫_ℝ ≤ ‖v‖ ^ 2 / 2} →
    (∀ v ∈ R, ∀ w ∈ R, ⟪(2⁻¹ : ℝ) • v, w⟫_ℝ ≤ ‖w‖ ^ 2 / 2) →
    ∀ k : ℝ → ℝ, Continuous k → ∀ (M : ℝ) (S : Sp d → ℝ),
      (∀ v ∈ R, ∀ r : ℝ, 0 ≤ r →
        ∫ t in (0 : ℝ)..r, omegaD d (kappa (d - 1)) t *
          ((∫ s in (0 : ℝ)..(‖v‖ / 2 * √(1 + t ^ 2)), k s * s ^ (d - 1)) - M) ≤ S v) →
      (∫ x in {x : Sp d | ∀ v ∈ R, ⟪x, v⟫_ℝ ≤ ‖v‖ ^ 2 / 2}, k ‖x‖) - M * ((d : ℝ) * kappa d) ≤
        ∑ v ∈ R, S v

/-! ### Sanity instances of the cited statements -/

/-- `BrunnSlices` holds for the one-point body `K = {0}` (with `g = 0`). -/
theorem brunnSlices_singleton {d : ℕ} (hd : 2 ≤ d) (u : Sp d) :
    ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc (-supportFn {0} u) (supportFn {0} u)) g ∧ (∀ t, 0 ≤ g t) ∧
      (∀ t, g (-t) = g t) ∧
      IntervalIntegrable (fun t => g t ^ (d - 1)) volume (-supportFn {0} u) (supportFn {0} u) ∧
      ∀ φ : ℝ → ℝ, Continuous φ →
        ∫ x in ({0} : Set (Sp d)), φ ⟪u, x⟫_ℝ =
          ∫ t in (-supportFn {0} u)..(supportFn {0} u), φ t * g t ^ (d - 1) := by
  have h0 : supportFn ({0} : Set (Sp d)) u = 0 := by
    simp [supportFn]
  refine ⟨fun _ => 0, ?_, fun _ => le_rfl, fun _ => rfl, ?_, fun φ _ => ?_⟩
  · rw [h0]; exact concaveOn_const 0 (convex_Icc _ _)
  · rw [h0, neg_zero]
  · rw [h0, neg_zero, intervalIntegral.integral_same]
    have : Nontrivial (Sp d) :=
      nontrivial_of_ne (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) 0 (by simp)
    have : volume ({0} : Set (Sp d)) = 0 := measure_singleton 0
    rw [Measure.restrict_eq_zero.mpr this, integral_zero_measure]

/-- `PolarFacetAveraging` holds for the zero radial profile with `M = 0`. -/
theorem polarFacetAveraging_zero {d : ℕ} (R : Finset (Sp d)) (S : Sp d → ℝ)
    (hS : ∀ v ∈ R, ∀ r : ℝ, 0 ≤ r →
        ∫ t in (0 : ℝ)..r, omegaD d (kappa (d - 1)) t *
          ((∫ s in (0 : ℝ)..(‖v‖ / 2 * √(1 + t ^ 2)), (fun _ => (0 : ℝ)) s * s ^ (d - 1)) - 0) ≤
            S v) :
    (∫ x in {x : Sp d | ∀ v ∈ R, ⟪x, v⟫_ℝ ≤ ‖v‖ ^ 2 / 2}, (fun _ => (0 : ℝ)) ‖x‖) -
        0 * ((d : ℝ) * kappa d) ≤ ∑ v ∈ R, S v := by
  have : ∀ v ∈ R, 0 ≤ S v := fun v hv => by
    simpa using hS v hv 0 le_rfl
  simpa using Finset.sum_nonneg this

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
