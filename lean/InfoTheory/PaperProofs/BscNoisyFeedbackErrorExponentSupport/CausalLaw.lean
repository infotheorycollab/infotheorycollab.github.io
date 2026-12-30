import Mathlib.Tactic

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

variable {A B : Type} {n : ℕ}

abbrev Step (A : Type) (n : ℕ) := (t : Fin n) → (Fin t → A) → A → ℝ

def history (x : Fin n → A) (t : Fin n) : Fin t → A :=
  fun j => x ⟨j.val, lt_trans j.isLt t.isLt⟩

def initial (k : Step A (n+1)) : Step A n := fun t => k t.castSucc

noncomputable def path (k : Step A n) (x : Fin n → A) :=
  ∏ t, k t (history x t) (x t)

noncomputable def total (k : Step A n) (x : Fin n → A) :=
  ∑ t, k t (history x t) (x t)

theorem history_init (x : Fin n → A) (a : A) (t : Fin n) :
    history (Fin.snoc x a) t.castSucc = history x t := by
  funext j
  change (Fin.snoc x a : Fin (n+1) → A) (⟨j.val, lt_trans j.isLt t.isLt⟩ : Fin n).castSucc = _
  rw [Fin.snoc_castSucc]
  rfl

theorem history_last (x : Fin n → A) (a : A) :
    history (Fin.snoc x a) (Fin.last n) = x := by
  funext j
  change (Fin.snoc x a : Fin (n+1) → A) j.castSucc = _
  rw [Fin.snoc_castSucc]

theorem path_snoc (k : Step A (n+1)) (x : Fin n → A) (a : A) :
    path k (Fin.snoc x a) = path (initial k) x * k (Fin.last n) x a := by
  simp [path, Fin.prod_univ_castSucc, history_init, history_last, initial]

theorem total_snoc (k : Step A (n+1)) (x : Fin n → A) (a : A) :
    total k (Fin.snoc x a) = total (initial k) x + k (Fin.last n) x a := by
  simp [total, Fin.sum_univ_castSucc, history_init, history_last, initial]

variable [Fintype A]

theorem causal_sum (f : (Fin (n+1) → A) → ℝ) :
    ∑ y, f y = ∑ x : Fin n → A, ∑ a : A, f (Fin.snoc x a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => A)) f,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem path_mass (k : Step A n) (hk : ∀ t x, ∑ a, k t x a = 1) :
    ∑ y, path k y = 1 := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [causal_sum]
    simp_rw [path_snoc, ← Finset.mul_sum, hk, mul_one]
    exact ih (initial k) (fun t => hk t.castSucc)

/-- Projecting each step of a causal experiment gives the corresponding
projected path law whenever the projected transition uses only the
projected history. -/
theorem path_project [Fintype B] (g : A → B) (k : Step A n) (l : Step B n)
    (h : ∀ t x (f : B → ℝ), ∑ a, k t x a * f (g a) =
        ∑ b, l t (g ∘ x) b * f b)
    (F : (Fin n → B) → ℝ) :
    (∑ y, path k y * F (g ∘ y)) = ∑ z, path l z * F z := by
  induction n with
  | zero =>
    have he : g ∘ (default : Fin 0 → A) = (default : Fin 0 → B) :=
      Subsingleton.elim _ _
    simp [path, he]
  | succ n ih =>
    have hs (x : Fin n → A) (a : A) :
        g ∘ Fin.snoc x a = Fin.snoc (g ∘ x) (g a) := by
      funext i
      cases i using Fin.lastCases <;> simp
    rw [causal_sum, causal_sum (A := B)]
    simp_rw [path_snoc, hs, mul_assoc, ← Finset.mul_sum]
    have hh (x : Fin n → A) := h (Fin.last n) x (fun b => F (Fin.snoc (g ∘ x) b))
    simp_rw [hh]
    exact ih (initial k) (initial l) (fun t => h t.castSucc)
      (fun z => ∑ b, l (Fin.last n) z b * F (Fin.snoc z b))

/-- Martingale second-moment estimate directly under the product path
law, including an empty block and zero transition probabilities. -/
theorem path_variance (k z : Step A n) (V : ℝ)
    (h₀ : ∀ t x a, 0 ≤ k t x a) (hk : ∀ t x, ∑ a, k t x a = 1)
    (hz : ∀ t x, (∑ a, k t x a * z t x a) = 0)
    (hv : ∀ t x, (∑ a, k t x a * (z t x a)^2) ≤ V) :
    (∑ y, path k y * (total z y)^2) ≤ (n : ℝ) * V := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hi := ih (initial k) (initial z) (fun t => h₀ t.castSucc)
      (fun t => hk t.castSucc) (fun t => hz t.castSucc) (fun t => hv t.castSucc)
    have hs (t : Fin (n+1)) (y : Fin t → A) (c : ℝ) :
        (∑ a, k t y a * (c + z t y a)^2) ≤ c^2 + V := by
      have he (a : A) : k t y a * (c + z t y a)^2 =
          k t y a * c^2 + 2*c*(k t y a * z t y a) + k t y a * z t y a ^ 2 := by ring
      simp_rw [he]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, hk, hz]
      linarith only [hv t y]
    rw [causal_sum]
    simp_rw [path_snoc, total_snoc, mul_assoc, ← Finset.mul_sum]
    calc
      _ ≤ ∑ x, path (initial k) x * ((total (initial z) x)^2 + V) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hs (Fin.last n) x _) ?_
        exact Finset.prod_nonneg fun t _ => h₀ t.castSucc _ _
      _ ≤ _ := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, path_mass (initial k) (fun t => hk t.castSucc)]
        push_cast
        linarith only [hi]

/-- A product transition with separate feedback histories gives
independent complete histories, including for adaptive encoders. -/
theorem path_product [Fintype B] (k : Step (A × B) n) (l : Step A n) (r : Step B n)
    (h : ∀ t x a b, k t x (a,b) =
      l t (Prod.fst ∘ x) a * r t (Prod.snd ∘ x) b)
    (f : (Fin n → A) → ℝ) (g : (Fin n → B) → ℝ) :
    (∑ x, path k x * (f (Prod.fst ∘ x) * g (Prod.snd ∘ x))) =
      (∑ y, path l y * f y) * (∑ z, path r z * g z) := by
  let e : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    { toFun := fun yz i => (yz.1 i, yz.2 i)
      invFun := fun x => (Prod.fst ∘ x, Prod.snd ∘ x)
      left_inv := by intro yz; rfl
      right_inv := by intro x; rfl }
  have he (y : Fin n → A) (z : Fin n → B) :
      path k (e (y,z)) = path l y * path r z := by
    unfold path
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => h t (history (e (y,z)) t) (y t) (z t)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [he]
  change path l y * path r z * (f y * g z) = _
  ring

omit [Fintype A] in
/-- The trajectory likelihood identity needs the per-use ratios only on
positive auxiliary branches. -/
theorem path_ratio (k l d : Step A n) (x : Fin n → A)
    (h : ∀ t y a, k t y a ≠ 0 → k t y a * Real.exp (-(d t y a)) = l t y a)
    (hx : path k x ≠ 0) :
    path k x * Real.exp (-(total d x)) = path l x := by
  unfold path total
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht => h t _ _ ?_
  intro he
  exact hx (Finset.prod_eq_zero ht he)

open Lean Elab Command in
run_cmd do
  for result in #[``path_mass, ``path_project, ``total_snoc, ``path_variance, ``path_ratio, ``path_product] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
