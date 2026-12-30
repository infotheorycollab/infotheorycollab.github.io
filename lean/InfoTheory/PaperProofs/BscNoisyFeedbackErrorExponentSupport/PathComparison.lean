import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CausalLaw
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CouplingLift
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CoupledTesting

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {n : ℕ}

noncomputable section

/-- A projection retaining the true observation of one encoder. -/
structure View (A B : Type) (n : ℕ) where
  g : A → B
  s : B → A
  hs : Function.RightInverse s g
  p : Step B n
  pos : ∀ t x b, 0 < p t x b

namespace View
variable (v : View A B n) (k : Step A n)

def law : Step A n := fun t x => liftLaw v.g v.s (k t x) (v.p t (v.g ∘ x))

def logRatio : Step A n := fun t x a =>
  Real.log (marginal v.g (k t x) (v.g a) / v.p t (v.g ∘ x) (v.g a))

def cost (t : Fin n) (x : Fin t → A) : ℝ := ∑ b,
  marginal v.g (k t x) b * Real.log (marginal v.g (k t x) b / v.p t (v.g ∘ x) b)

def moment (t : Fin n) (x : Fin t → A) : ℝ := ∑ b,
  marginal v.g (k t x) b * Real.log (marginal v.g (k t x) b / v.p t (v.g ∘ x) b)^2

def center : Step A n := fun t x a => v.logRatio k t x a - v.cost k t x

theorem observation (F : (Fin n → B) → ℝ) :
    (∑ y, path (v.law k) y * F (v.g ∘ y)) = ∑ x, path v.p x * F x := by
  apply path_project
  intro t x f
  rw [marginal_test]
  simp only [law, liftLaw_marginal v.g v.s v.hs]

omit [Fintype B] in
theorem likelihood (h₀ : ∀ t x a, 0 ≤ k t x a) (x : Fin n → A) (hx : 0 < path k x) :
    path k x * Real.exp (-total (v.logRatio k) x) = path (v.law k) x := by
  apply path_ratio _ _ _ _ _ hx.ne'
  exact fun t y => liftLaw_ratio v.g v.s _ _ (h₀ t y) (v.pos t _)

omit [DecidableEq A] in
theorem variance (h₀ : ∀ t x a, 0 ≤ k t x a) (hk : ∀ t x, ∑ a, k t x a = 1)
    (V : ℝ) (hv : ∀ t x, v.moment k t x ≤ V) :
    (∑ y, path k y * (total (v.center k) y)^2) ≤ (n : ℝ) * V := by
  apply path_variance _ _ _ h₀ hk
  · exact fun t x => (projected_moments v.g (k t x) (v.p t (v.g ∘ x)) (hk t x)).1
  · exact fun t x =>
      (projected_moments v.g (k t x) (v.p t (v.g ∘ x)) (hk t x)).2.trans (hv t x)

omit [DecidableEq A] in
theorem envelope (a : Step A n) (ha : ∀ t x b, v.cost k t x ≤ a t x b) (y : Fin n → A) :
    total (v.logRatio k) y ≤ total a y + total (v.center k) y := by
  unfold total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  unfold center
  linarith only [ha t (history y t) (y t)]

omit [Fintype B] in
theorem nonneg (h₀ : ∀ t x a, 0 ≤ k t x a) (x : Fin n → A) : 0 ≤ path (v.law k) x :=
  Finset.prod_nonneg fun t _ => liftLaw_nonneg _ _ _ _ (h₀ t _) (v.pos t _) _

theorem error (e : (Fin n → B) → Prop) [DecidablePred e] :
    (∑ y, if e (v.g ∘ y) then path (v.law k) y else 0) =
    ∑ x, if e x then path v.p x else 0 := by
  simpa only [mul_ite, mul_one, mul_zero] using
    v.observation k (fun x => if e x then 1 else 0)

end View

/-- Coupled two-message testing on a finite causal tree, with a common
predictable cost bound. All second moments and drifts are per transition. -/
theorem projected_testing (k a : Step A n) (v₁ v₂ : View A B n)
    (e₁ e₂ : (Fin n → B) → Prop) [DecidablePred e₁] [DecidablePred e₂]
    (h₀ : ∀ t x b, 0 ≤ k t x b) (hk : ∀ t x, ∑ b, k t x b = 1)
    (he : ∀ y, e₁ (v₁.g ∘ y) ∨ e₂ (v₂.g ∘ y))
    (hc₁ : ∀ t x b, v₁.cost k t x ≤ a t x b)
    (hc₂ : ∀ t x b, v₂.cost k t x ≤ a t x b)
    (V : ℝ) (hm₁ : ∀ t x, v₁.moment k t x ≤ V)
    (hm₂ : ∀ t x, v₂.moment k t x ≤ V) :
    Real.exp (-(∑ y, path k y * total a y) - 2 * Real.sqrt ((n : ℝ) * V)) ≤
      (∑ x, if e₁ x then path v₁.p x else 0) + (∑ x, if e₂ x then path v₂.p x else 0) := by
  rw [← v₁.error k e₁, ← v₂.error k e₂]
  exact coupled_testing (path k) (path (v₁.law k)) (path (v₂.law k))
    (total (v₁.logRatio k)) (total (v₂.logRatio k))
    (total (v₁.center k)) (total (v₂.center k)) (total a)
    (fun y => e₁ (v₁.g ∘ y)) (fun y => e₂ (v₂.g ∘ y))
    (fun y => Finset.prod_nonneg fun t _ => h₀ t _ _) (path_mass k hk)
    (v₁.nonneg k h₀) (v₂.nonneg k h₀) (fun y _ => he y)
    (v₁.likelihood k h₀) (v₂.likelihood k h₀)
    (v₁.envelope k a hc₁) (v₂.envelope k a hc₂)
    (v₁.variance k h₀ hk V hm₁) (v₂.variance k h₀ hk V hm₂) le_rfl


end
open Lean Elab Command in
run_cmd do
  for result in #[``View.observation, ``View.likelihood, ``View.variance, ``View.envelope, ``projected_testing] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
