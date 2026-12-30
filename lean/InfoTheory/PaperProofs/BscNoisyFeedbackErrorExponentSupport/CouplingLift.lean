import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

/-- One-step pushforward to the observed output and one encoder's echo. -/
noncomputable def marginal (g : A → B) (q : A → ℝ) (b : B) : ℝ :=
  ∑ a, if g a = b then q a else 0

theorem marginal_test (g : A → B) (q : A → ℝ) (f : B → ℝ) :
    (∑ a, q a * f (g a)) = ∑ b, marginal g q b * f b := by
  unfold marginal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset B))]
  simp [ite_mul]

omit [Fintype B] in
theorem marginal_pos (g : A → B) (q : A → ℝ) (hq : ∀ a, 0 ≤ q a)
    (a : A) (ha : q a ≠ 0) : 0 < marginal g q (g a) := by
  apply Finset.sum_pos'
  · intro i _
    split <;> simp [hq]
  · exact ⟨a, Finset.mem_univ _, by simpa using (hq a).lt_of_ne (Ne.symm ha)⟩

/-- Complete a projected true law with the auxiliary conditional law on
positive fibers, using a section to fill null fibers. -/
noncomputable def liftLaw [DecidableEq A] (g : A → B) (s : B → A)
    (q : A → ℝ) (p : B → ℝ) (a : A) : ℝ :=
  if marginal g q (g a) = 0 then
    (if s (g a) = a then p (g a) else 0)
  else q a * (p (g a) / marginal g q (g a))

variable [DecidableEq A]

omit [Fintype B] in
theorem liftLaw_nonneg (g : A → B) (s : B → A) (q : A → ℝ) (p : B → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hp : ∀ b, 0 < p b) (a : A) :
    0 ≤ liftLaw g s q p a := by
  unfold liftLaw
  split_ifs
  · exact (hp _).le
  · exact le_rfl
  · apply mul_nonneg (hq a) (div_nonneg (hp _).le _)
    exact Finset.sum_nonneg fun i _ => by split <;> simp [hq]

omit [Fintype B] in
theorem liftLaw_marginal (g : A → B) (s : B → A) (hs : Function.RightInverse s g)
    (q : A → ℝ) (p : B → ℝ) (b : B) :
    marginal g (liftLaw g s q p) b = p b := by
  by_cases h : marginal g q b = 0
  · have he (a : A) : (if g a = b then liftLaw g s q p a else 0) =
        if s b = a then p b else 0 := by
      by_cases ha : g a = b
      · simp [liftLaw, ha, h]
      · have hne : s b ≠ a := by intro e; exact ha (e ▸ hs b)
        simp [ha, hne]
    unfold marginal
    simp_rw [he]
    simp
  · have he (a : A) : (if g a = b then liftLaw g s q p a else 0) =
        (if g a = b then q a else 0) * (p b / marginal g q b) := by
      by_cases ha : g a = b <;> simp [liftLaw, ha, h]
    unfold marginal
    simp_rw [he]
    rw [← Finset.sum_mul]
    exact mul_div_cancel₀ _ h

omit [Fintype B] in
theorem liftLaw_ratio (g : A → B) (s : B → A) (q : A → ℝ) (p : B → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hp : ∀ b, 0 < p b) (a : A) (ha : q a ≠ 0) :
    q a * Real.exp (-Real.log (marginal g q (g a) / p (g a))) = liftLaw g s q p a := by
  have hm := marginal_pos g q hq a ha
  rw [Real.exp_neg, Real.exp_log (div_pos hm (hp _)), inv_div, liftLaw, ite_eq_right hm.ne']

omit [DecidableEq A] in
/-- The projected log-likelihood has precisely the projected divergence
as drift. Centering can only decrease its second moment. -/
theorem projected_moments (g : A → B) (q : A → ℝ) (p : B → ℝ)
    (hm : ∑ a, q a = 1) :
    let L := fun b => Real.log (marginal g q b / p b)
    let D := ∑ b, marginal g q b * L b
    (∑ a, q a * (L (g a) - D)) = 0 ∧
    (∑ a, q a * (L (g a) - D)^2) ≤ ∑ b, marginal g q b * L b ^ 2 := by
  intro L D
  have h : (∑ a, q a * L (g a)) = D := marginal_test g q L
  constructor
  · simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, h]
    ring
  · have he (a : A) : q a * (L (g a) - D)^2 =
        q a * (L (g a))^2 - q a * L (g a) * (2*D) + q a * D^2 := by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      h, hm, ← marginal_test g q (fun b => L b ^ 2)]
    linarith only [sq_nonneg D]

open Lean Elab Command in
run_cmd do
  for result in #[``marginal_test, ``marginal_pos, ``liftLaw_nonneg, ``liftLaw_marginal, ``liftLaw_ratio, ``projected_moments] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
