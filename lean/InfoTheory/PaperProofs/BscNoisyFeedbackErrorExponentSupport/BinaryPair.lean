import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PathComparison
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
noncomputable section

abbrev Triple := Bool × Bool × Bool
abbrev Obs := Bool × Bool

def leftObs (a : Triple) : Obs := (a.1,a.2.1)
def rightObs (a : Triple) : Obs := (a.1,a.2.2)

def trueStep (p q : ℝ) (x : Bool) (b : Obs) : ℝ :=
  (if b.1 = x then 1-p else p) * (if b.2 = b.1 then 1-q else q)

theorem trueStep_pos {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (x : Bool) (b : Obs) : 0 < trueStep p q x b := by
  unfold trueStep
  split_ifs <;> exact mul_pos (by linarith [hp.1,hp.2]) (by linarith [hq.1,hq.2])

variable {m n : ℕ}

def observed (p q : ℝ) (enc : FeedbackEncoder m n) (i : Fin m) : Step Obs n :=
  fun t y => trueStep p q (enc t i (Prod.snd ∘ y))

def messageError (p q : ℝ) (enc : FeedbackEncoder m n) (dec : Decoder m n)
    (i : Fin m) := ∑ y, if dec y ≠ i then noisyOutputProb p q enc i y else 0

theorem observed_error (p q : ℝ) (enc : FeedbackEncoder m n) (dec : Decoder m n)
    (i : Fin m) :
    (∑ x, if dec (Prod.fst ∘ x) ≠ i then path (observed p q enc i) x else 0) =
      messageError p q enc dec i := by
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Obs) :=
    { toFun := fun yz t => (yz.1 t, yz.2 t)
      invFun := fun x => (Prod.fst ∘ x, Prod.snd ∘ x)
      left_inv := by intro yz; rfl
      right_inv := by intro x; rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∑ z, if dec y ≠ i then path (observed p q enc i) (e (y,z)) else 0) = _
  by_cases h : dec y ≠ i
  · simp only [ite_eq_left h]
    rfl
  · simp [h]

def pairStep (Q : Bool → Bool → Triple → ℝ) (enc : FeedbackEncoder m n)
    (i j : Fin m) : Step Triple n := fun t x =>
  Q (enc t i (fun s => (x s).2.1)) (enc t j (fun s => (x s).2.2))

def pairCost (c d : ℝ) (enc : FeedbackEncoder m n) (i j : Fin m) : Step Triple n :=
  fun t x _ => if enc t i (fun s => (x s).2.1) = enc t j (fun s => (x s).2.2) then c else d

def localMoment (g : Triple → Obs) (k : Triple → ℝ) (p : Obs → ℝ) (r : ℕ) :=
  ∑ b, marginal g k b * Real.log (marginal g k b / p b)^r

/-- Two messages of a given BSC code, using bounds on the four input pairs. -/
theorem binary_pair_testing {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (Q : Bool → Bool → Triple → ℝ)
    (h₀ : ∀ x y a, 0 ≤ Q x y a) (hk : ∀ x y, ∑ a, Q x y a = 1)
    (c d V : ℝ)
    (hc₁ : ∀ x y, localMoment leftObs (Q x y) (trueStep p q x) 1 ≤ if x = y then c else d)
    (hc₂ : ∀ x y, localMoment rightObs (Q x y) (trueStep p q y) 1 ≤ if x = y then c else d)
    (hm₁ : ∀ x y, localMoment leftObs (Q x y) (trueStep p q x) 2 ≤ V)
    (hm₂ : ∀ x y, localMoment rightObs (Q x y) (trueStep p q y) 2 ≤ V)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) (i j : Fin m) (hij : i ≠ j) :
    Real.exp (-(∑ y, path (pairStep Q enc i j) y * total (pairCost c d enc i j) y)
      - 2 * Real.sqrt ((n : ℝ) * V)) ≤ messageError p q enc dec i + messageError p q enc dec j := by
  let v₁ : View Triple Obs n := ⟨leftObs, fun b => (b.1,b.2,false), fun _ => rfl,
      observed p q enc i, fun _ _ => trueStep_pos hp hq _⟩
  let v₂ : View Triple Obs n := ⟨rightObs, fun b => (b.1,false,b.2), fun _ => rfl,
      observed p q enc j, fun _ _ => trueStep_pos hp hq _⟩
  rw [← observed_error, ← observed_error p q enc dec j]
  simp only [localMoment, pow_one] at hc₁ hc₂
  refine projected_testing (pairStep Q enc i j) (pairCost c d enc i j) v₁ v₂
    (fun x => dec (Prod.fst ∘ x) ≠ i) (fun x => dec (Prod.fst ∘ x) ≠ j)
    (fun _ _ => h₀ _ _) (fun _ _ => hk _ _) ?_ (fun _ _ _ => hc₁ _ _)
    (fun _ _ _ => hc₂ _ _) V (fun _ _ => hm₁ _ _) (fun _ _ => hm₂ _ _)
  intro y
  by_cases he : dec (Prod.fst ∘ y) = i
  · exact Or.inr (he ▸ hij : dec (Prod.fst ∘ y) ≠ j)
  · exact Or.inl he

end
open Lean Elab Command in
run_cmd do
  for result in #[``observed_error, ``binary_pair_testing] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
