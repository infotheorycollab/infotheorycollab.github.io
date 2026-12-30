import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryGram
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The implicit systems for the three-atom transition

Eliminating the endpoint weight in the two divergence equations gives the
positive Schur complement of the Poisson Gram matrix. The stationary
location equation contributes a separate, nonzero diagonal entry.
-/

open Filter
open scoped ContDiff Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The location equation is the last row. Its first two coefficients are
free because the location derivative also depends on the weights. -/
noncomputable def ternaryStationaryJacobian (G₁₁ G₁₂ G₂₂ Lp Lq Lt : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  let p := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let q := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let t := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  ((-G₁₁) • p + (-G₁₂) • q).prod
    (((-G₁₂) • p + (-G₂₂) • q).prod (Lp • p + Lq • q + Lt • t))

@[simp]
theorem ternaryStationaryJacobian_apply (G₁₁ G₁₂ G₂₂ Lp Lq Lt : ℝ)
    (z : ℝ × ℝ × ℝ) :
    ternaryStationaryJacobian G₁₁ G₁₂ G₂₂ Lp Lq Lt z =
      (-G₁₁ * z.1 - G₁₂ * z.2.1,
       -G₁₂ * z.1 - G₂₂ * z.2.1,
       Lp * z.1 + Lq * z.2.1 + Lt * z.2.2) := by
  simp [ternaryStationaryJacobian, sub_eq_add_neg]

/-- The first two linearized KKT equations identify the derivative of the
middle weight after subtracting the optimized binary branch. -/
theorem ternaryMiddleWeight_slope {G₁₁ G₁₂ G₂₂ p q g : ℝ}
    (h₁₁ : 0 < G₁₁) (hS : 0 < G₂₂ - G₁₂ ^ 2 / G₁₁)
    (h₁ : -G₁₁ * p - G₁₂ * q = 0)
    (h₂ : -G₁₂ * p - G₂₂ * q + g = 0) :
    q = g / (G₂₂ - G₁₂ ^ 2 / G₁₁) := by
  have hp : p = -(G₁₂ * q) / G₁₁ := by
    apply (eq_div_iff h₁₁.ne').2
    linarith only [h₁]
  apply (eq_div_iff hS.ne').2
  rw [hp] at h₂
  linear_combination -h₂

/-- Positive Gram Schur complement and nonzero location curvature suffice
to invert the full three-equation system. -/
theorem ternaryStationaryJacobian_isInvertible {G₁₁ G₁₂ G₂₂ Lp Lq Lt : ℝ}
    (h₁₁ : 0 < G₁₁) (hS : 0 < G₂₂ - G₁₂ ^ 2 / G₁₁) (ht : Lt ≠ 0) :
    (ternaryStationaryJacobian G₁₁ G₁₂ G₂₂ Lp Lq Lt).IsInvertible := by
  let J := ternaryStationaryJacobian G₁₁ G₁₂ G₂₂ Lp Lq Lt
  have hz (z : ℝ × ℝ × ℝ) (h : J z = 0) : z = 0 := by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) h
    have h₃ := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h
    simp only [J, ternaryStationaryJacobian_apply, Prod.fst_zero, Prod.snd_zero] at h₁ h₂ h₃
    have hq : z.2.1 = 0 := by
      simpa only [zero_div] using
        ternaryMiddleWeight_slope h₁₁ hS h₁ (by rwa [add_zero] :
          -G₁₂ * z.1 - G₂₂ * z.2.1 + 0 = 0)
    rw [hq, mul_zero, sub_zero] at h₁
    have hp : z.1 = 0 := (mul_eq_zero.mp h₁).resolve_left (neg_ne_zero.mpr h₁₁.ne')
    rw [hp, hq, mul_zero, mul_zero, zero_add, zero_add] at h₃
    have hloc : z.2.2 = 0 := (mul_eq_zero.mp h₃).resolve_left ht
    exact Prod.ext hp (Prod.ext hq hloc)
  have hinj : Function.Injective J := by
    intro x y h
    exact sub_eq_zero.mp (hz (x - y) (by rw [map_sub, h, sub_self]))
  exact ⟨(LinearEquiv.ofInjectiveEndo J.toLinearMap hinj).toContinuousLinearEquiv, rfl⟩

/-- The actual Poisson Gram coefficients make the three-atom Jacobian
invertible at an interior stationary contact of nonzero curvature. -/
theorem poissonTernaryStationaryJacobian_isInvertible {lo u hi p Lp Lq Lt : ℝ}
    (hlo : 0 < lo) (hlu : lo < u) (huh : u < hi)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) (ht : Lt ≠ 0) :
    let Q := fun y => (1 - p) * poissonPmf lo y + p * poissonPmf hi y
    let d₁ := fun y => poissonPmf hi y - poissonPmf lo y
    let d₂ := fun y => poissonPmf u y - poissonPmf lo y
    (ternaryStationaryJacobian
      (∑' y, d₁ y ^ 2 / Q y)
      (∑' y, d₁ y * d₂ y / Q y)
      (∑' y, d₂ y ^ 2 / Q y)
      Lp Lq Lt).IsInvertible := by
  intro Q d₁ d₂
  have h := poisson_ternary_gram_schur_pos hlo hlu huh hpl hpr
  exact ternaryStationaryJacobian_isInvertible h.1 h.2 ht

/-- A smooth three-equation KKT map with the Poisson block Jacobian has a
locally unique smooth stationary branch. -/
theorem ternaryStationary_implicitBranch {F : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}
    {a₀ : ℝ} {z₀ : ℝ × ℝ × ℝ} {k : ℕ∞ω}
    (hF : ContDiffAt ℝ k F (a₀, z₀)) (hk : k ≠ 0) (hzero : F (a₀, z₀) = 0)
    {G₁₁ G₁₂ G₂₂ Lp Lq Lt : ℝ}
    (hJac : fderiv ℝ F (a₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ) =
      ternaryStationaryJacobian G₁₁ G₁₂ G₂₂ Lp Lq Lt)
    (h₁₁ : 0 < G₁₁) (hS : 0 < G₂₂ - G₁₂ ^ 2 / G₁₁) (ht : Lt ≠ 0) :
    ∃ z : ℝ → ℝ × ℝ × ℝ, z a₀ = z₀ ∧ ContDiffAt ℝ k z a₀ ∧
      (∀ᶠ a in 𝓝 a₀, F (a, z a) = 0) ∧
      (∀ᶠ v in 𝓝 (a₀, z₀), F v = 0 ↔ z v.1 = v.2) := by
  have hinv : (fderiv ℝ F (a₀, z₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)).IsInvertible := by
    rw [hJac]
    exact ternaryStationaryJacobian_isInvertible h₁₁ hS ht
  refine ⟨hF.implicitFunction hk hinv, hF.implicitFunction_apply_self hk hinv,
    hF.contDiffAt_implicitFunction hk hinv, ?_, ?_⟩
  · simpa only [hzero] using hF.eventually_apply_implicitFunction hk hinv
  · simpa only [hzero] using hF.eventually_apply_eq_iff_implicitFunction hk hinv

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ternaryMiddleWeight_slope,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ternaryStationaryJacobian_isInvertible,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryStationaryJacobian_isInvertible,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ternaryStationary_implicitBranch] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
