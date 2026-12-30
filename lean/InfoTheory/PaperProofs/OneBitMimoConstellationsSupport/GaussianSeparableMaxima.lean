import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianCurvature
import Mathlib.Basic.Finite.Prod

/-! Finite maximizers for separated real Gaussian sign payoffs. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real Set

/-- The one-coordinate payoff after subtracting its quadratic power cost. -/
noncomputable def scalarPayoff (a t : ℝ) : ℝ :=
  gaussianDivergence t - a * t ^ 2

theorem gaussianDivergence_at_sqrt_square (t : ℝ) :
    gaussianDivergence (sqrt (t ^ 2)) = gaussianDivergence t := by
  rw [sqrt_sq_eq_abs]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    simp [gaussianDivergence, gaussianPlus_neg, binEntropy_one_sub]

theorem scalar_maximizers_square_eq (a u v : ℝ)
    (hu : ∀ x, scalarPayoff a x ≤ scalarPayoff a u)
    (hv : ∀ x, scalarPayoff a x ≤ scalarPayoff a v) :
    u ^ 2 = v ^ 2 := by
  let g := fun s => gaussianDivergence (sqrt s) - a * s
  have hlin : ConvexOn ℝ (Ici 0) (fun s => a * s) := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy s t hs ht hst
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have hg : StrictConcaveOn ℝ (Ici 0) g :=
    strictConcaveOn_gaussianDivergence_sqrt.sub_convexOn hlin
  have hmax (z : ℝ) (hz : ∀ x, scalarPayoff a x ≤ scalarPayoff a z) :
      IsMaxOn g (Ici 0) (z ^ 2) := by
    intro s hs
    change gaussianDivergence (sqrt s) - a * s ≤ gaussianDivergence (sqrt (z ^ 2)) - a * z ^ 2
    have hs' : 0 ≤ s := hs
    simpa only [scalarPayoff, sq_sqrt hs', gaussianDivergence_at_sqrt_square] using hz (sqrt s)
  exact hg.eq_of_isMaxOn (hmax u hu) (hmax v hv) (sq_nonneg u) (sq_nonneg v)

/-- The maximizers of a separated two-margin payoff lie in the product of
two sets of at most two opposite signs. -/
theorem separatedGaussianPayoff_maximizers_finite (a c : ℝ) :
    {z : ℝ × ℝ | ∀ w : ℝ × ℝ,
      scalarPayoff a w.1 + scalarPayoff c w.2 ≤ scalarPayoff a z.1 + scalarPayoff c z.2}.Finite := by
  let S := {z : ℝ × ℝ | ∀ w : ℝ × ℝ,
    scalarPayoff a w.1 + scalarPayoff c w.2 ≤ scalarPayoff a z.1 + scalarPayoff c z.2}
  change S.Finite
  rcases S.eq_empty_or_nonempty with h | ⟨u, hu⟩
  · rw [h]; exact finite_empty
  · have hset : ({u.1, -u.1} ×ˢ {u.2, -u.2} : Set (ℝ × ℝ)).Finite :=
      ((finite_singleton _).insert _).prod ((finite_singleton _).insert _)
    apply hset.subset
    intro v hv
    have hcoord (z : ℝ × ℝ) (hz : z ∈ S) :
        (∀ t, scalarPayoff a t ≤ scalarPayoff a z.1) ∧
        (∀ t, scalarPayoff c t ≤ scalarPayoff c z.2) := by
      change ∀ w : ℝ × ℝ, _ at hz
      exact ⟨fun t => le_of_add_le_add_right (hz (t, z.2)),
        fun t => le_of_add_le_add_left (hz (z.1, t))⟩
    have he (s t : ℝ) (h : s ^ 2 = t ^ 2) : s ∈ ({t, -t} : Set ℝ) := by
      have hh : (s - t) * (s + t) = 0 := by nlinarith only [h]
      rcases mul_eq_zero.mp hh with hs | hs
      · exact Or.inl (sub_eq_zero.mp hs)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hs)
    exact ⟨he _ _ (scalar_maximizers_square_eq a v.1 u.1 (hcoord v hv).1 (hcoord u hu).1),
      he _ _ (scalar_maximizers_square_eq c v.2 u.2 (hcoord v hv).2 (hcoord u hu).2)⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianDivergence_at_sqrt_square, ``scalar_maximizers_square_eq,
      ``separatedGaussianPayoff_maximizers_finite] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
