import Mathlib
import Lean.Util.CollectAxioms

/-!
# Finite-Product Harris / FKG Inequality (From First Principles)

This module proves the finite-dimensional Harris (1960) / FKG (1971) positive correlation
inequality on any finite product of finite totally ordered probability spaces
`∏_{k : Fin n} α` directly from first principles via Chebyshev's sum inequality and
induction on `n`.

This completely eliminates Harris/FKG from `CitedInputs.lean` for both:
- Theorem 1 (`α = Fin 2`, i.e., i.i.d. `Bern(q)` coins `U(0), ..., U(t-1)`), and
- Theorem 2 (`α = Fin 3`, i.e., the 3-interval partition of `V(0), ..., V(t-1) ~ Unif[0,1]`).
-/

noncomputable section

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 1. One-Dimensional Chebyshev Sum Inequality -/

/-- One-dimensional Chebyshev / Harris inequality for a probability mass function `w`
    on a finite linearly ordered type `α`: if `f, g : α → ℝ` are both monotone
    (or both antitone), then `∑ w_a f_a g_a ≥ (∑ w_a f_a)(∑ w_a g_a)`. -/
theorem chebyshev_weighted_mono {α : Type*} [Fintype α] [LinearOrder α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1)
    (f g : α → ℝ) (hf : Monotone f) (hg : Monotone g) :
    (∑ a : α, w a * f a) * (∑ a : α, w a * g a) ≤ ∑ a : α, w a * (f a * g a) := by
  have hnonneg :
      0 ≤ ∑ a : α, ∑ b : α, w a * w b * ((f a - f b) * (g a - g b)) := by
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    apply mul_nonneg (mul_nonneg (hw a) (hw b))
    rcases le_total a b with hab | hba
    · have h1 : f a - f b ≤ 0 := sub_nonpos.mpr (hf hab)
      have h2 : g a - g b ≤ 0 := sub_nonpos.mpr (hg hab)
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have h1 : 0 ≤ f a - f b := sub_nonneg.mpr (hf hba)
      have h2 : 0 ≤ g a - g b := sub_nonneg.mpr (hg hba)
      exact mul_nonneg h1 h2
  have hexpand :
      ∑ a : α, ∑ b : α, w a * w b * ((f a - f b) * (g a - g b)) =
      2 * ((∑ a : α, w a * (f a * g a)) -
           (∑ a : α, w a * f a) * (∑ a : α, w a * g a)) := by
    have h1 : ∀ a b : α,
        w a * w b * ((f a - f b) * (g a - g b)) =
        (w a * (f a * g a)) * w b + w a * (w b * (f b * g b)) -
        (w a * f a) * (w b * g b) - (w a * g a) * (w b * f b) := fun a b => by ring
    simp_rw [h1]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ a : α, ∑ b : α, (w a * (f a * g a)) * w b =
        (∑ a : α, w a * (f a * g a)) * (∑ b : α, w b) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hB : ∑ a : α, ∑ b : α, w a * (w b * (f b * g b)) =
        (∑ a : α, w a) * (∑ b : α, w b * (f b * g b)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hC : ∑ a : α, ∑ b : α, (w a * f a) * (w b * g b) =
        (∑ a : α, w a * f a) * (∑ b : α, w b * g b) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hD : ∑ a : α, ∑ b : α, (w a * g a) * (w b * f b) =
        (∑ a : α, w a * g a) * (∑ b : α, w b * f b) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hA, hB, hC, hD, hsum]
    ring
  linarith

/-- One-dimensional Chebyshev inequality for two antitone functions. -/
theorem chebyshev_weighted_anti {α : Type*} [Fintype α] [LinearOrder α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1)
    (f g : α → ℝ) (hf : Antitone f) (hg : Antitone g) :
    (∑ a : α, w a * f a) * (∑ a : α, w a * g a) ≤ ∑ a : α, w a * (f a * g a) := by
  have h := chebyshev_weighted_mono w hw hsum (fun a => -f a) (fun a => -g a)
    (fun a b hab => neg_le_neg (hf hab)) (fun a b hab => neg_le_neg (hg hab))
  simp only [mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib] at h
  linarith

/-- One-dimensional Chebyshev inequality for one monotone and one antitone function. -/
theorem chebyshev_weighted_mono_anti {α : Type*} [Fintype α] [LinearOrder α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1)
    (f g : α → ℝ) (hf : Monotone f) (hg : Antitone g) :
    ∑ a : α, w a * (f a * g a) ≤ (∑ a : α, w a * f a) * (∑ a : α, w a * g a) := by
  have h := chebyshev_weighted_mono w hw hsum f (fun a => -g a) hf
    (fun a b hab => neg_le_neg (hg hab))
  simp only [mul_neg, Finset.sum_neg_distrib] at h
  linarith

/-! ### 2. Product Expectation and Finite-Dimensional Harris / FKG Inequality -/

/-- Product probability weight on `Fin n → α` for i.i.d. weights `w : α → ℝ`. -/
def prodWeight {α : Type*} (w : α → ℝ) {n : ℕ} (x : Fin n → α) : ℝ :=
  ∏ k : Fin n, w (x k)

lemma prodWeight_nonneg {α : Type*} {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    {n : ℕ} (x : Fin n → α) : 0 ≤ prodWeight w x :=
  Finset.prod_nonneg fun k _ => hw (x k)

/-- Expectation under the product measure `prodWeight w` on `Fin n → α`. -/
def prodExpect {α : Type*} [Fintype α] (w : α → ℝ) {n : ℕ} (f : (Fin n → α) → ℝ) : ℝ :=
  ∑ x : Fin n → α, prodWeight w x * f x

lemma prodExpect_succ {α : Type*} [Fintype α] (w : α → ℝ) {n : ℕ}
    (f : (Fin (n + 1) → α) → ℝ) :
    prodExpect w f =
      ∑ a : α, w a * prodExpect w (fun x : Fin n → α => f (Fin.cons a x)) := by
  unfold prodExpect prodWeight
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp]
  rw [Fintype.sum_prod_type]
  congr 1
  ext a
  rw [Finset.mul_sum]
  congr 1
  ext x
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

lemma prodExpect_const {α : Type*} [Fintype α] (w : α → ℝ) (hsum : ∑ a : α, w a = 1)
    {n : ℕ} (c : ℝ) : prodExpect w (fun _ : Fin n → α => c) = c := by
  induction n with
  | zero =>
    unfold prodExpect prodWeight
    simp
  | succ n ih =>
    rw [prodExpect_succ]
    simp_rw [ih, ← Finset.sum_mul, hsum, one_mul]

/-- Coordinatewise monotonicity on `Fin n → α`. -/
def CoordMonotone {α : Type*} [Preorder α] {n : ℕ} (f : (Fin n → α) → ℝ) : Prop :=
  ∀ x y : Fin n → α, (∀ k, x k ≤ y k) → f x ≤ f y

/-- Coordinatewise antitonicity on `Fin n → α`. -/
def CoordAntitone {α : Type*} [Preorder α] {n : ℕ} (f : (Fin n → α) → ℝ) : Prop :=
  ∀ x y : Fin n → α, (∀ k, x k ≤ y k) → f y ≤ f x

/-- **Finite-Dimensional Harris / FKG Inequality** (proved from first principles):
    For any finite linearly ordered space `α` with probability weights `w`, and any two
    coordinatewise monotone functions `f, g : (Fin n → α) → ℝ`,
    `E[f] E[g] ≤ E[f g]`. -/
theorem harris_fkg_mono {α : Type*} [Fintype α] [LinearOrder α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) :
    ∀ {n : ℕ} (f g : (Fin n → α) → ℝ),
      CoordMonotone f → CoordMonotone g →
      prodExpect w f * prodExpect w g ≤ prodExpect w (fun x => f x * g x)
  | 0, f, g, _, _ => by
    unfold prodExpect prodWeight
    have hcard : ∀ h : (Fin 0 → α) → ℝ,
        (∑ x : Fin 0 → α, (∏ k : Fin 0, w (x k)) * h x) = h Fin.elim0 := by
      intro h
      rw [Fintype.sum_unique]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      congr 1
    rw [hcard f, hcard g, hcard (fun x => f x * g x)]
  | n + 1, f, g, hf, hg => by
    rw [prodExpect_succ, prodExpect_succ, prodExpect_succ]
    let f' : α → ℝ := fun a => prodExpect w (fun x : Fin n → α => f (Fin.cons a x))
    let g' : α → ℝ := fun a => prodExpect w (fun x : Fin n → α => g (Fin.cons a x))
    have hf'_mono : Monotone f' := by
      intro a b hab
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (prodWeight_nonneg hw x)
      apply hf
      intro k
      refine Fin.cases hab (fun j => le_rfl) k
    have hg'_mono : Monotone g' := by
      intro a b hab
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (prodWeight_nonneg hw x)
      apply hg
      intro k
      refine Fin.cases hab (fun j => le_rfl) k
    have hstep1 : (∑ a : α, w a * f' a) * (∑ a : α, w a * g' a) ≤
        ∑ a : α, w a * (f' a * g' a) :=
      chebyshev_weighted_mono w hw hsum f' g' hf'_mono hg'_mono
    have hstep2 : ∑ a : α, w a * (f' a * g' a) ≤
        ∑ a : α, w a * prodExpect w (fun x => f (Fin.cons a x) * g (Fin.cons a x)) := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hw a)
      apply harris_fkg_mono w hw hsum
      · intro x y hxy
        exact hf _ _ (fun k => Fin.cases le_rfl hxy k)
      · intro x y hxy
        exact hg _ _ (fun k => Fin.cases le_rfl hxy k)
    exact le_trans hstep1 hstep2

/-- **Harris / FKG for two coordinatewise antitone functions:** `E[f] E[g] ≤ E[f g]`. -/
theorem harris_fkg_anti {α : Type*} [Fintype α] [LinearOrder α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1)
    {n : ℕ} (f g : (Fin n → α) → ℝ)
    (hf : CoordAntitone f) (hg : CoordAntitone g) :
    prodExpect w f * prodExpect w g ≤ prodExpect w (fun x => f x * g x) := by
  have h := harris_fkg_mono w hw hsum (fun x => -f x) (fun x => -g x)
    (fun x y hxy => neg_le_neg (hf x y hxy))
    (fun x y hxy => neg_le_neg (hg x y hxy))
  unfold prodExpect at h ⊢
  simp only [mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib] at h
  linarith

/-- **Harris / FKG for one monotone and one antitone function:** `E[f g] ≤ E[f] E[g]`. -/
theorem harris_fkg_mono_anti {α : Type*} [Fintype α] [LinearOrder α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1)
    {n : ℕ} (f g : (Fin n → α) → ℝ)
    (hf : CoordMonotone f) (hg : CoordAntitone g) :
    prodExpect w (fun x => f x * g x) ≤ prodExpect w f * prodExpect w g := by
  have h := harris_fkg_mono w hw hsum f (fun x => -g x) hf
    (fun x y hxy => neg_le_neg (hg x y hxy))
  unfold prodExpect at h ⊢
  simp only [mul_neg, Finset.sum_neg_distrib] at h
  linarith

/-! ### 3. Law of Total Covariance Decomposition on the Last Coordinate -/

/-- **One-step Law of Total Covariance lower bound (antitone case, used in Theorem 1):**
    For two coordinatewise antitone functions `f, g : (Fin (n + 1) → α) → ℝ`,
    `Cov(f, g) ≥ Cov(E[f | X_0], E[g | X_0])`.
    (We condition on the `0`-th coordinate `a : α`, which by i.i.d. symmetry corresponds
    to `U(t - 1)` when indexing time backwards.) -/
theorem ltc_lower_bound_anti {α : Type*} [Fintype α] [LinearOrder α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1)
    {n : ℕ} (f g : (Fin (n + 1) → α) → ℝ)
    (hf : CoordAntitone f) (hg : CoordAntitone g) :
    (∑ a : α, w a *
      (prodExpect w (fun x : Fin n → α => f (Fin.cons a x)) *
       prodExpect w (fun x : Fin n → α => g (Fin.cons a x)))) -
    prodExpect w f * prodExpect w g ≤
    prodExpect w (fun y => f y * g y) - prodExpect w f * prodExpect w g := by
  rw [sub_le_sub_iff_right, prodExpect_succ]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  exact harris_fkg_anti w hw hsum _ _
    (fun x y hxy => hf _ _ (fun k => Fin.cases le_rfl hxy k))
    (fun x y hxy => hg _ _ (fun k => Fin.cases le_rfl hxy k))

/-- **One-step Law of Total Covariance upper bound (monotone/antitone case, used in Theorem 2):**
    For `f` coordinatewise monotone and `g` coordinatewise antitone,
    `Cov(f, g) ≤ Cov(E[f | X_0], E[g | X_0])`. -/
theorem ltc_upper_bound_mono_anti {α : Type*} [Fintype α] [LinearOrder α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1)
    {n : ℕ} (f g : (Fin (n + 1) → α) → ℝ)
    (hf : CoordMonotone f) (hg : CoordAntitone g) :
    prodExpect w (fun y => f y * g y) - prodExpect w f * prodExpect w g ≤
    (∑ a : α, w a *
      (prodExpect w (fun x : Fin n → α => f (Fin.cons a x)) *
       prodExpect w (fun x : Fin n → α => g (Fin.cons a x)))) -
    prodExpect w f * prodExpect w g := by
  rw [sub_le_sub_iff_right, prodExpect_succ]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  exact harris_fkg_mono_anti w hw hsum _ _
    (fun x y hxy => hf _ _ (fun k => Fin.cases le_rfl hxy k))
    (fun x y hxy => hg _ _ (fun k => Fin.cases le_rfl hxy k))

open Lean Elab Command in
run_cmd do
  for n in [``chebyshev_weighted_mono,
      ``chebyshev_weighted_anti,
      ``chebyshev_weighted_mono_anti,
      ``prodWeight_nonneg,
      ``prodExpect_succ,
      ``prodExpect_const,
      ``harris_fkg_mono,
      ``harris_fkg_anti,
      ``harris_fkg_mono_anti,
      ``ltc_lower_bound_anti,
      ``ltc_upper_bound_mono_anti] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
