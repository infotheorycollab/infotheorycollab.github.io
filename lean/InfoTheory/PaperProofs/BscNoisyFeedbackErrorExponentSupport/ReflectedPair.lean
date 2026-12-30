import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BinaryPair

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section

def reflect3 : Triple ≃ Triple where
  toFun a := (!a.1,!a.2.1,!a.2.2)
  invFun a := (!a.1,!a.2.1,!a.2.2)
  left_inv := by intro a; simp
  right_inv := by intro a; simp

def reflect2 : Obs ≃ Obs where
  toFun b := (!b.1,!b.2)
  invFun b := (!b.1,!b.2)
  left_inv := by intro b; simp
  right_inv := by intro b; simp

def rad (γ : ℝ) (x z : Bool) : ℝ := if x = z then (1+γ)/2 else (1-γ)/2

theorem rad_sum (γ : ℝ) (x : Bool) : ∑ z, rad γ x z = 1 := by
  cases x <;> simp [rad] <;> ring

theorem rad_nonneg {γ : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (x z : Bool) : 0 ≤ rad γ x z := by
  unfold rad
  split <;> linarith [hγ.1, hγ.2]

def reflected (Q : Bool → Triple → ℝ) (x y : Bool) : Triple → ℝ :=
  if x then Q y else (Q (!y)) ∘ reflect3

theorem reflected_mass (Q : Bool → Triple → ℝ) (h : ∀ y, ∑ a, Q y a = 1) (x y : Bool) :
    ∑ a, reflected Q x y a = 1 := by
  cases x
  · exact (Equiv.sum_comp reflect3 (Q (!y))).trans (h _)
  · exact h y

theorem reflected_marginal (g : Triple → Obs) (hg : ∀ a, g (reflect3 a) = reflect2 (g a))
    (k : Triple → ℝ) (b : Obs) :
    marginal g (k ∘ reflect3) b = marginal g k (reflect2 b) := by
  unfold marginal
  rw [← Equiv.sum_comp reflect3 (fun a => if g a = reflect2 b then k a else 0)]
  simp [hg]

theorem reflected_echo (Q : Bool → Triple → ℝ) (γ : ℝ)
    (h : ∀ y e, marginal Prod.snd (Q y) e = rad γ true e.1 * rad γ y e.2)
    (x y : Bool) (e : Obs) :
    marginal Prod.snd (reflected Q x y) e = rad γ x e.1 * rad γ y e.2 := by
  cases x
  · change marginal Prod.snd (Q (!y) ∘ reflect3) e = _
    rw [reflected_marginal _ (fun _ => rfl), h]
    rcases e with ⟨a,b⟩
    cases a <;> cases b <;> cases y <;> rfl
  · exact h y e

theorem reflected_moment (g : Triple → Obs) (hg : ∀ a, g (reflect3 a) = reflect2 (g a))
    (k : Triple → ℝ) (p q : ℝ) (x : Bool) (r : ℕ) :
    localMoment g (k ∘ reflect3) (trueStep p q (!x)) r =
      localMoment g k (trueStep p q x) r := by
  have ht (b : Obs) : trueStep p q (!x) b = trueStep p q x (reflect2 b) := by
    rcases b with ⟨a,b⟩
    cases x <;> cases a <;> cases b <;> rfl
  unfold localMoment
  simp_rw [reflected_marginal g hg, ht]
  exact Equiv.sum_comp reflect2 (fun b => marginal g k b *
    Real.log (marginal g k b / trueStep p q x b)^r)

def stepBound (Q : Bool → Triple → ℝ) (p q : ℝ) (r : ℕ) (y : Bool) :=
  max (localMoment leftObs (Q y) (trueStep p q true) r)
    (localMoment rightObs (Q y) (trueStep p q y) r)

theorem reflected_bounds (Q : Bool → Triple → ℝ) (p q : ℝ) (r : ℕ) (x y : Bool) :
    localMoment leftObs (reflected Q x y) (trueStep p q x) r ≤
        (if x = y then stepBound Q p q r true else stepBound Q p q r false) ∧
    localMoment rightObs (reflected Q x y) (trueStep p q y) r ≤
        (if x = y then stepBound Q p q r true else stepBound Q p q r false) := by
  have hl := reflected_moment leftObs (fun _ => rfl) (Q (!y)) p q true r
  have hr := reflected_moment rightObs (fun _ => rfl) (Q (!y)) p q (!y) r
  cases x <;> cases y <;> simp only [Bool.not_true, Bool.not_false, reflected,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, stepBound] at *
  · exact ⟨hl.le.trans (le_max_left _ _), hr.le.trans (le_max_right _ _)⟩
  · exact ⟨hl.le.trans (le_max_left _ _), hr.le.trans (le_max_right _ _)⟩
  · exact ⟨le_max_left _ _, le_max_right _ _⟩
  · exact ⟨le_max_left _ _, le_max_right _ _⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``reflected_mass, ``reflected_echo, ``reflected_bounds, ``rad_sum, ``rad_nonneg] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
