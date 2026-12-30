import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BinaryCosts
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ReflectedPair

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section

def feasible (γ : ℝ) (y : Bool) (k : Triple → ℝ) : Prop :=
  (∀ a, 0 ≤ k a) ∧ ∀ e, marginal Prod.snd k e = rad γ true e.1 * rad γ y e.2

theorem feasible_mass {γ : ℝ} {y : Bool} {k : Triple → ℝ} (hk : feasible γ y k) :
    ∑ a, k a = 1 := by
  have h := marginal_test Prod.snd k (fun _ => 1)
  simpa only [mul_one, Fintype.sum_prod_type, hk.2, ← Finset.mul_sum, rad_sum] using h

def exchange : Triple ≃ Triple where
  toFun a := (a.1,a.2.2,a.2.1)
  invFun a := (a.1,a.2.2,a.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def transposeLaw (y : Bool) (k : Triple → ℝ) :=
  if y then k ∘ exchange else (k ∘ exchange) ∘ reflect3

def symLaw (y : Bool) (k : Triple → ℝ) := fun a => (k a + transposeLaw y k a)/2

theorem symmetric (y : Bool) (k : Triple → ℝ) :
    transposeLaw y (symLaw y k) = symLaw y k := by
  funext a
  cases y <;> simp [transposeLaw, symLaw, exchange, reflect3, add_comm]

theorem exchange_echo (k : Triple → ℝ) (b : Obs) :
    marginal Prod.snd (k ∘ exchange) b = marginal Prod.snd k b.swap := by
  unfold marginal
  rw [← Equiv.sum_comp exchange (fun a => if a.2 = b.swap then k a else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (if a.2 = b then k (exchange a) else 0) = (if a.2.swap = b.swap then k (exchange a) else 0)
  simp

theorem transpose_feasible {γ : ℝ} {y : Bool} {k : Triple → ℝ} (hk : feasible γ y k) :
    feasible γ y (transposeLaw y k) := by
  constructor
  · intro a
    cases y <;> exact hk.1 _
  · rintro ⟨a,b⟩
    cases y
    · change marginal Prod.snd ((k ∘ exchange) ∘ reflect3) (a,b) = _
      rw [reflected_marginal _ (fun _ => rfl), exchange_echo, hk.2, mul_comm]
      cases a <;> cases b <;> rfl
    · change marginal Prod.snd (k ∘ exchange) (a,b) = _
      rw [exchange_echo, hk.2, mul_comm]
      rfl

theorem sym_feasible {γ : ℝ} {y : Bool} {k : Triple → ℝ} (hk : feasible γ y k) :
    feasible γ y (symLaw y k) := by
  have hl := transpose_feasible hk
  constructor
  · exact fun a => div_nonneg (add_nonneg (hk.1 a) (hl.1 a)) (by norm_num)
  · intro e
    unfold symLaw
    rw [marginal_midpoint, hk.2, hl.2]
    ring

theorem exchange_left (k : Triple → ℝ) (P : Obs → ℝ) :
    localMoment leftObs (k ∘ exchange) P 1 = localMoment rightObs k P 1 := by
  have h (b : Obs) : marginal leftObs (k ∘ exchange) b = marginal rightObs k b := by
    unfold marginal
    rw [← Equiv.sum_comp exchange (fun a => if rightObs a = b then k a else 0)]
    rfl
  simp only [localMoment, h]

theorem transpose_left (k : Triple → ℝ) (y : Bool) (p q : ℝ) :
    localMoment leftObs (transposeLaw y k) (trueStep p q true) 1 =
      localMoment rightObs k (trueStep p q y) 1 := by
  cases y
  · exact (reflected_moment leftObs (fun _ => rfl) (k ∘ exchange) p q false 1).trans
      (exchange_left _ _)
  · exact exchange_left _ _

def pairKL (p q : ℝ) (y : Bool) (k : Triple → ℝ) :=
  max (localMoment leftObs k (trueStep p q true) 1)
    (localMoment rightObs k (trueStep p q y) 1)

theorem symmetric_cost {k : Triple → ℝ} {y : Bool} (hs : transposeLaw y k = k) (p q : ℝ) :
    pairKL p q y k = localMoment leftObs k (trueStep p q true) 1 := by
  unfold pairKL
  rw [← transpose_left, hs, max_self]

theorem sym_cost_le {p q γ : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    {y : Bool} {k : Triple → ℝ} (hk : feasible γ y k) :
    pairKL p q y (symLaw y k) ≤ pairKL p q y k := by
  rw [symmetric_cost (symmetric y k)]
  have h := localMoment_midpoint leftObs k (transposeLaw y k) hk.1
    (transpose_feasible hk).1 _ (trueStep_pos hp hq true)
  rw [transpose_left] at h
  refine h.trans ?_
  unfold pairKL
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
    rw [mul_two]
    exact add_le_add (le_max_left _ _) (le_max_right _ _))

end
open Lean Elab Command in
run_cmd do
  for result in #[``feasible_mass, ``symmetric, ``sym_feasible, ``symmetric_cost, ``sym_cost_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
