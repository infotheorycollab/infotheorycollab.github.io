import Mathlib

/-!
# Published theorems assumed by the formalization

Each definition below is a `Prop` stating a standard theorem of several complex variables.  They
are explicit hypotheses of the final theorems, never axioms.  Instances proved directly are in
`CitedInstances` and `UniformCited`.
-/

open Filter Topology Metric Set

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- **Local parametrization of complex analytic curves.**  Through every nonisolated zero of a
holomorphic map there passes a nonconstant holomorphic disk of zeros.

Source: J.-P. Demailly, *Complex Analytic and Differential Geometry* (author's version of
June 21, 2012), Ch. II: Theorem 4.7 (finite decomposition of a germ into irreducible germs),
Theorem 4.19 (local parametrization) and Example 4.27 (every irreducible germ of curve is the image
of a disk under a bijective holomorphic map).  The zero set near a nonisolated zero `a` has an
irreducible component at `a` other than the germ of the point.  If it has dimension one, Example 4.27
applies after rescaling the disk.  If it has dimension two, the map vanishes near `a` and any small
complex line segment through `a` works. -/
def HolomorphicDiskTheorem : Prop :=
  ∀ (F : ℂ × ℂ → ℂ × ℂ) (U : Set (ℂ × ℂ)) (a : ℂ × ℂ), IsOpen U → a ∈ U →
    DifferentiableOn ℂ F U → F a = 0 → (∃ᶠ z in 𝓝[≠] a, F z = 0) →
    ∃ γ : ℂ → ℂ × ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧ γ 0 = a ∧
      (∀ w ∈ ball (0 : ℂ) 1, γ w ∈ U ∧ F (γ w) = 0) ∧ ∃ w ∈ ball (0 : ℂ) 1, γ w ≠ a

/-- **Stability of the local multiplicity, from Rouché's theorem in several variables.**  Let `F` be
holomorphic on an open set `U ⊆ ℂ²` with an isolated zero at `a`.  Then `a` has a neighborhood `W`
and a finite number `k` (the multiplicity) such that every sequence of holomorphic maps converging to
`F` locally uniformly on `U` eventually has at most `k` zeros in `W`.

Source: the `n`-dimensional Rouché theorem, L. A. Aizenberg and A. P. Yuzhakov, *Integral
Representations and Residues in Multidimensional Complex Analysis* (AMS, 1983), Theorem 2.5, read
as restated with the definition of multiplicity in U. Haagerup, arXiv:0803.2629, Section 4.  Take
for `W` a ball about `a` whose closure lies in `U` and contains no other zero. -/
def LocalZeroCount : Prop :=
  ∀ (F : ℂ × ℂ → ℂ × ℂ) (U : Set (ℂ × ℂ)) (a : ℂ × ℂ), IsOpen U → a ∈ U →
    DifferentiableOn ℂ F U → F a = 0 → (∀ᶠ z in 𝓝[≠] a, F z ≠ 0) →
    ∃ k : ℕ, ∃ W ∈ 𝓝 a, ∀ Fn : ℕ → ℂ × ℂ → ℂ × ℂ, (∀ n, DifferentiableOn ℂ (Fn n) U) →
      TendstoLocallyUniformlyOn Fn F atTop U →
      ∀ᶠ n in atTop, {z ∈ W | Fn n z = 0}.encard ≤ k

end InfoTheory.PaperProofs.PolygonalGaussianSupport
