import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCompactDual
import Mathlib.Analysis.Convex.Deriv

/-! The compact convex objective in the two-scalar dual. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real Set

variable {n : ℕ}

/-- The maximum of the payoff on the common power sublevel. -/
noncomputable def twoDualInner (a₁ a₂ : Fin n → ℝ) (cutoff : ℝ) (z : ℝ × ℝ) : ℝ :=
  sSup (twoDualPayoff a₁ a₂ z.1 z.2 '' {x | inputPower x ≤ cutoff})

/-- The outer objective of the compact Gaussian dual. -/
noncomputable def twoDualObjective (a₁ a₂ : Fin n → ℝ) (P B ell : ℝ) (z : ℝ × ℝ) : ℝ :=
  log (cosh z.1) + z.2 * P + twoDualInner a₁ a₂ ((2 * log 2 + B) / ell) z

theorem twoDualInner_eq_of_maximizer (a₁ a₂ : Fin n → ℝ) {cutoff : ℝ} {z : ℝ × ℝ}
    {x : Fin n → ℝ} (hx : inputPower x ≤ cutoff)
    (hmax : ∀ y, inputPower y ≤ cutoff →
      twoDualPayoff a₁ a₂ z.1 z.2 y ≤ twoDualPayoff a₁ a₂ z.1 z.2 x) :
    twoDualInner a₁ a₂ cutoff z = twoDualPayoff a₁ a₂ z.1 z.2 x := by
  let S := twoDualPayoff a₁ a₂ z.1 z.2 '' {x | inputPower x ≤ cutoff}
  have hmem : twoDualPayoff a₁ a₂ z.1 z.2 x ∈ S := ⟨x, hx, rfl⟩
  have hbound : ∀ y ∈ S, y ≤ twoDualPayoff a₁ a₂ z.1 z.2 x := by
    rintro y ⟨v, hv, rfl⟩
    exact hmax v hv
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbound) (le_csSup ⟨_, hbound⟩ hmem)

theorem twoDualInner_global_bound (a₁ a₂ : Fin n → ℝ)
    {B ell : ℝ} {z : ℝ × ℝ} (hb : z.1 ∈ Icc 0 B) (hell : 0 < ell) (hp : ell ≤ z.2) :
    ∀ x, twoDualPayoff a₁ a₂ z.1 z.2 x ≤ twoDualInner a₁ a₂ ((2 * log 2 + B) / ell) z := by
  obtain ⟨⟨x, hx, hmax⟩, _⟩ := twoDualPayoff_compact_max a₁ a₂ hb.1 hb.2 hell hp
  rw [twoDualInner_eq_of_maximizer a₁ a₂ hx (fun a _ => hmax a)]
  exact hmax

theorem twoDualObjective_capacity_le (a₁ a₂ : Fin n → ℝ)
    {P B ell : ℝ} {z : ℝ × ℝ} (hP : 0 ≤ P) (hb : z.1 ∈ Icc 0 B)
    (hell : 0 < ell) (hp : ell ≤ z.2) :
    gaussianMimoCapacity ![a₁, a₂] P ≤ twoDualObjective a₁ a₂ P B ell z :=
  twoDualPayoff_capacity_upper a₁ a₂ hP (hell.le.trans hp) (twoDualInner_global_bound a₁ a₂ hb hell hp)

theorem strictConvexOn_log_cosh :
    StrictConvexOn ℝ univ (fun x : ℝ => log (cosh x)) := by
  have h₁ (x : ℝ) : HasDerivAt (fun a : ℝ => log (cosh a)) (sinh x / cosh x) x :=
    (hasDerivAt_cosh x).log (cosh_pos x).ne'
  have h₂ (x : ℝ) : HasDerivAt (fun a : ℝ => sinh a / cosh a) (1 / cosh x ^ 2) x := by
    convert (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne' using 1
    rw [← sq, ← sq, cosh_sq_sub_sinh_sq]
  apply strictConvexOn_of_deriv2_pos convex_univ
  · exact (continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt).continuousOn
  · intro x _
    change 0 < deriv (deriv (fun a : ℝ => log (cosh a))) x
    rw [show deriv (fun a : ℝ => log (cosh a)) = _ from funext fun y => (h₁ y).deriv, (h₂ x).deriv]
    exact div_pos zero_lt_one (pow_pos (cosh_pos x) _)

private theorem twoDualInner_mix_le (a₁ a₂ : Fin n → ℝ) {B ell U : ℝ} (hell : 0 < ell)
    {u v : ℝ × ℝ} (hu : u ∈ Icc 0 B ×ˢ Icc ell U) (hv : v ∈ Icc 0 B ×ˢ Icc ell U)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    let D := (2 * log 2 + B) / ell
    twoDualInner a₁ a₂ D (s • u + t • v) ≤
      s * twoDualInner a₁ a₂ D u + t * twoDualInner a₁ a₂ D v := by
  let z := s • u + t • v
  let D := (2 * log 2 + B) / ell
  have hz : z ∈ Icc 0 B ×ˢ Icc ell U :=
    ((convex_Icc 0 B).prod (convex_Icc ell U)) hu hv hs ht hst
  obtain ⟨⟨x, hx, hmax⟩, _⟩ := twoDualPayoff_compact_max a₁ a₂ hz.1.1 hz.1.2 hell hz.2.1
  change twoDualInner a₁ a₂ D z ≤ _
  rw [twoDualInner_eq_of_maximizer a₁ a₂ hx (fun y _ => hmax y)]
  have hpay : twoDualPayoff a₁ a₂ z.1 z.2 x =
      s * twoDualPayoff a₁ a₂ u.1 u.2 x + t * twoDualPayoff a₁ a₂ v.1 v.2 x := by
    change twoDualPayoff a₁ a₂ (s * u.1 + t * v.1) (s * u.2 + t * v.2) x = _
    unfold twoDualPayoff
    have ha := congrArg (fun w : ℝ => w * twoAmplitude a₁ a₂ x) hst
    nlinarith only [ha]
  rw [hpay]
  exact add_le_add (mul_le_mul_of_nonneg_left (twoDualInner_global_bound a₁ a₂ hu.1 hell hu.2.1 x) hs)
    (mul_le_mul_of_nonneg_left (twoDualInner_global_bound a₁ a₂ hv.1 hell hv.2.1 x) ht)

/-- The objective is convex on the entire printed correlation and price box. -/
theorem convexOn_twoDualObjective (a₁ a₂ : Fin n → ℝ) {P B ell U : ℝ}
    (hell : 0 < ell) :
    ConvexOn ℝ (Icc 0 B ×ˢ Icc ell U) (twoDualObjective a₁ a₂ P B ell) := by
  refine ⟨(convex_Icc 0 B).prod (convex_Icc ell U), ?_⟩
  intro u hu v hv s t hs ht hst
  have hI := twoDualInner_mix_le a₁ a₂ hell hu hv hs ht hst
  have hlog := strictConvexOn_log_cosh.convexOn.2 (mem_univ u.1) (mem_univ v.1) hs ht hst
  let D := (2 * log 2 + B) / ell
  change log (cosh (s * u.1 + t * v.1)) ≤ s * log (cosh u.1) + t * log (cosh v.1) at hlog
  change twoDualInner a₁ a₂ D (s • u + t • v) ≤
    s * twoDualInner a₁ a₂ D u + t * twoDualInner a₁ a₂ D v at hI
  change log (cosh (s * u.1 + t * v.1)) + (s * u.2 + t * v.2) * P +
      twoDualInner a₁ a₂ D (s • u + t • v) ≤ s * twoDualObjective a₁ a₂ P B ell u +
        t * twoDualObjective a₁ a₂ P B ell v
  unfold twoDualObjective
  change _ ≤ s * (log (cosh u.1) + u.2 * P + twoDualInner a₁ a₂ D u) +
    t * (log (cosh v.1) + v.2 * P + twoDualInner a₁ a₂ D v)
  nlinarith only [hI, hlog]

/-- Distinct first coordinates give strict convexity at the midpoint. -/
theorem twoDualObjective_strict_midpoint (a₁ a₂ : Fin n → ℝ) {P B ell U : ℝ}
    (hell : 0 < ell) {u v : ℝ × ℝ}
    (hu : u ∈ Icc 0 B ×ˢ Icc ell U) (hv : v ∈ Icc 0 B ×ˢ Icc ell U) (hne : u.1 ≠ v.1) :
    twoDualObjective a₁ a₂ P B ell ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) <
      (twoDualObjective a₁ a₂ P B ell u + twoDualObjective a₁ a₂ P B ell v) / 2 := by
  have ht : 0 < (1 / 2 : ℝ) := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hI := twoDualInner_mix_le a₁ a₂ hell hu hv ht.le ht.le hsum
  have hlog := strictConvexOn_log_cosh.2 (mem_univ u.1) (mem_univ v.1) hne ht ht hsum
  let D := (2 * log 2 + B) / ell
  change log (cosh ((1 / 2 : ℝ) * u.1 + (1 / 2 : ℝ) * v.1)) <
    (1 / 2 : ℝ) * log (cosh u.1) + (1 / 2 : ℝ) * log (cosh v.1) at hlog
  change twoDualInner a₁ a₂ D ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ≤
    (1 / 2 : ℝ) * twoDualInner a₁ a₂ D u + (1 / 2 : ℝ) * twoDualInner a₁ a₂ D v at hI
  change log (cosh ((1 / 2 : ℝ) * u.1 + (1 / 2 : ℝ) * v.1)) +
    ((1 / 2 : ℝ) * u.2 + (1 / 2 : ℝ) * v.2) * P +
    twoDualInner a₁ a₂ D ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) <
    ((log (cosh u.1) + u.2 * P + twoDualInner a₁ a₂ D u) +
      (log (cosh v.1) + v.2 * P + twoDualInner a₁ a₂ D v)) / 2
  nlinarith only [hI, hlog]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``twoDualInner_eq_of_maximizer, ``twoDualInner_global_bound, ``strictConvexOn_log_cosh,
      ``twoDualObjective_capacity_le, ``convexOn_twoDualObjective, ``twoDualObjective_strict_midpoint] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
