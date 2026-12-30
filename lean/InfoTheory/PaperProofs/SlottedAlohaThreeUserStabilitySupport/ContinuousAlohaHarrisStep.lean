import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Quantitative Harris inequality for Euler steps built from common,
order-preserving finite marks and comparable jumps. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Expectation of a test function after a marked update. -/
def harrisMarkStep {X Z : Type*} [Fintype Z] (w : Z → ℝ) (u : X → Z → X)
    (f : X → ℝ) (x : X) : ℝ :=
  ∑ z, w z * f (u x z)

/-- Bernoulli Euler step with event probability h. -/
def harrisEulerStep {X Z : Type*} [Fintype Z] (w : Z → ℝ) (u : X → Z → X)
    (h : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (1 - h) * f x + h * harrisMarkStep w u f x

private theorem harrisMarkStep_bounds {X Z : Type*} [Fintype Z] (w : Z → ℝ) (u : X → Z → X)
    (hw : ∀ z, 0 ≤ w z) (hw₁ : ∑ z, w z = 1)
    (f : X → ℝ) {C : ℝ} (hf : ∀ x, -C ≤ f x ∧ f x ≤ C) (x : X) :
    -C ≤ harrisMarkStep w u f x ∧ harrisMarkStep w u f x ≤ C := by
  have hun (c : ℝ) : ∑ z, w z * c = c := by rw [← Finset.sum_mul, hw₁, one_mul]
  unfold harrisMarkStep
  constructor
  · rw [← hun (-C)]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf (u x z)).1 (hw z)
  · rw [← hun C]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf (u x z)).2 (hw z)

private theorem harrisEulerStep_bounds {X Z : Type*} [Fintype Z] (w : Z → ℝ) (u : X → Z → X)
    (hw : ∀ z, 0 ≤ w z) (hw₁ : ∑ z, w z = 1)
    (h : ℝ) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (f : X → ℝ) {C : ℝ} (hf : ∀ x, -C ≤ f x ∧ f x ≤ C) (x : X) :
    -C ≤ harrisEulerStep w u h f x ∧ harrisEulerStep w u h f x ≤ C := by
  obtain ⟨hl, hu⟩ := harrisMarkStep_bounds w u hw hw₁ f hf x
  have ha := sub_nonneg.mpr hh₁
  unfold harrisEulerStep
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hf x).1 ha, mul_le_mul_of_nonneg_left hl hh₀]
  · linarith only [mul_le_mul_of_nonneg_left (hf x).2 ha, mul_le_mul_of_nonneg_left hu hh₀]

private theorem harrisEulerStep_order {X Z : Type*} [Fintype Z] (w : Z → ℝ) (u : X → Z → X)
    (hw : ∀ z, 0 ≤ w z) (h : ℝ) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    Monotone (harrisEulerStep w u h) := by
  intro f g hfg x
  exact add_le_add (mul_le_mul_of_nonneg_left (hfg x) (sub_nonneg.mpr hh₁))
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hfg (u x z)) (hw z)) hh₀)

private theorem harrisEulerStep_mono_test {X Z : Type*} [Preorder X] [Fintype Z]
    (w : Z → ℝ) (u : X → Z → X) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, Monotone fun x => u x z) (h : ℝ) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    {f : X → ℝ} (hf : Monotone f) :
    Monotone (harrisEulerStep w u h f) := by
  intro x y hxy
  exact add_le_add (mul_le_mul_of_nonneg_left (hf hxy) (sub_nonneg.mpr hh₁))
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf (hu z hxy)) (hw z)) hh₀)

private theorem harrisEulerStep_sub_const {X Z : Type*} [Fintype Z] (w : Z → ℝ) (u : X → Z → X)
    (hw₁ : ∑ z, w z = 1) (h : ℝ) (f : X → ℝ) (c : ℝ) :
    harrisEulerStep w u h (fun x => f x - c) = fun x => harrisEulerStep w u h f x - c := by
  funext x
  simp only [harrisEulerStep, harrisMarkStep, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul]
  ring

/-- A comparable jump has nonnegative product of the two increments.
The Euler step therefore has covariance no smaller than
`-4 * C * D * h^2` at every deterministic state. -/
theorem harris_euler_step_covariance {X Z : Type*} [Preorder X] [Fintype Z] (w : Z → ℝ)
    (u : X → Z → X) (hw : ∀ z, 0 ≤ w z) (hw₁ : ∑ z, w z = 1)
    (hu : ∀ x z, x ≤ u x z ∨ u x z ≤ x) (h : ℝ) (hh : 0 ≤ h)
    (f g : X → ℝ) (hf : Monotone f) (hg : Monotone g) {C D : ℝ}
    (hfB : ∀ x, -C ≤ f x ∧ f x ≤ C) (hgB : ∀ x, -D ≤ g x ∧ g x ≤ D) (x : X) :
    harrisEulerStep w u h f x * harrisEulerStep w u h g x - 4 * C * D * h ^ 2 ≤
      harrisEulerStep w u h (fun y => f y * g y) x := by
  let K := harrisMarkStep w u
  have hinc : 0 ≤ ∑ z, w z * ((f (u x z) - f x) * (g (u x z) - g x)) := by
    refine Finset.sum_nonneg fun z _ => mul_nonneg (hw z) ?_
    rcases hu x z with hz | hz
    · exact mul_nonneg (sub_nonneg.mpr (hf hz)) (sub_nonneg.mpr (hg hz))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hz)) (sub_nonpos.mpr (hg hz))
  have he : (∑ z, w z * ((f (u x z) - f x) * (g (u x z) - g x))) =
      K (fun y => f y * g y) x - K f x * g x - f x * K g x + f x * g x := by
    simp only [K, harrisMarkStep]
    calc
      _ = ∑ z, (w z * (f (u x z) * g (u x z)) - (w z * f (u x z)) * g x -
          f x * (w z * g (u x z)) + w z * (f x * g x)) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hw₁, one_mul]
  rw [he] at hinc
  obtain ⟨hfl, hfu⟩ := harrisMarkStep_bounds w u hw hw₁ f hfB x
  obtain ⟨hgl, hgu⟩ := harrisMarkStep_bounds w u hw hw₁ g hgB x
  have hfδ : |K f x - f x| ≤ 2 * C := abs_le.mpr
    ⟨by linarith only [hfl, (hfB x).2], by linarith only [hfu, (hfB x).1]⟩
  have hgδ : |K g x - g x| ≤ 2 * D := abs_le.mpr
    ⟨by linarith only [hgl, (hgB x).2], by linarith only [hgu, (hgB x).1]⟩
  have hm : (K f x - f x) * (K g x - g x) ≤ (2 * C) * (2 * D) := by
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hfδ hgδ (abs_nonneg _) ((abs_nonneg _).trans hfδ))
  have hhinc := mul_nonneg hh hinc
  have hhm := mul_le_mul_of_nonneg_right hm (sq_nonneg h)
  simp only [harrisEulerStep]
  change ((1 - h) * f x + h * K f x) * ((1 - h) * g x + h * K g x) - 4 * C * D * h ^ 2 ≤
    (1 - h) * (f x * g x) + h * K (fun y => f y * g y) x
  nlinarith only [hhinc, hhm]

/-- Shared marks preserve monotonicity of the evolved test functions.
After n steps the covariance error is at most linear in n and quadratic
in the one-step event probability. -/
theorem harris_euler_iterate_covariance {X Z : Type*} [Preorder X] [Fintype Z] (w : Z → ℝ)
    (u : X → Z → X) (hw : ∀ z, 0 ≤ w z) (hw₁ : ∑ z, w z = 1)
    (hmono : ∀ z, Monotone fun x => u x z) (hcomp : ∀ x z, x ≤ u x z ∨ u x z ≤ x)
    (h : ℝ) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (n : ℕ)
    (f g : X → ℝ) (hf : Monotone f) (hg : Monotone g) {C D : ℝ}
    (hfB : ∀ x, -C ≤ f x ∧ f x ≤ C) (hgB : ∀ x, -D ≤ g x ∧ g x ≤ D) (x : X) :
    (harrisEulerStep w u h)^[n] f x * (harrisEulerStep w u h)^[n] g x - (n : ℝ) * (4 * C * D * h ^ 2) ≤
      (harrisEulerStep w u h)^[n] (fun y => f y * g y) x := by
  let E := harrisEulerStep w u h
  let B := 4 * C * D * h ^ 2
  have hE := harrisEulerStep_order w u hw h hh₀ hh₁
  have hshift (k : ℕ) (F : X → ℝ) : E^[k] (fun y => F y - B) = fun y => E^[k] F y - B := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact harrisEulerStep_sub_const w u hw₁ h _ B
  change E^[n] f x * E^[n] g x - (n : ℝ) * B ≤ E^[n] (fun y => f y * g y) x
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply, Nat.cast_succ]
    have hf' := harrisEulerStep_mono_test w u hw hmono h hh₀ hh₁ hf
    have hg' := harrisEulerStep_mono_test w u hw hmono h hh₀ hh₁ hg
    have hfB' := harrisEulerStep_bounds w u hw hw₁ h hh₀ hh₁ f hfB
    have hgB' := harrisEulerStep_bounds w u hw hw₁ h hh₀ hh₁ g hgB
    have hi := ih (E f) (E g) hf' hg' hfB' hgB'
    have hp : (fun y => E f y * E g y - B) ≤ E (fun y => f y * g y) :=
      fun y => harris_euler_step_covariance w u hw hw₁ hcomp h hh₀ f g hf hg hfB hgB y
    have hj := hE.iterate n hp x
    rw [hshift] at hj
    linarith only [hi, hj]

open Lean Elab Command in
run_cmd do
  for n in [``harris_euler_step_covariance, ``harris_euler_iterate_covariance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
