import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.EchoCost
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PairAveraging
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ReflectedPair

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-- Theorem 1(1), both displays. The first input is positive in the two
canonical distributions: Q true is the equal-input law and Q false
the unequal-input law. Natural logs, uniform error and prior error
are taken for the same deterministic causal code. -/
theorem finite_coupling_converse {p q γ : ℝ}
    (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (Q : Bool → Triple → ℝ)
    (h₀ : ∀ y a, 0 ≤ Q y a) (hk : ∀ y, ∑ a, Q y a = 1)
    (h : ∀ y e, marginal Prod.snd (Q y) e = rad γ true e.1 * rad γ y e.2) :
    let c := stepBound Q p q 1 true
    let d := stepBound Q p q 1 false
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (n m : ℕ), 2 ≤ m →
      ∀ (enc : FeedbackEncoder m n) (dec : Decoder m n),
      -Real.log (2 * noisyAvgError p q enc dec) ≤
        (n : ℝ) * max c ((1-plotkinFraction m)*c + plotkinFraction m*d) +
          2 * Real.sqrt ((n : ℝ) * V) ∧
      ∀ π : Fin m → ℝ, (∀ i, 0 ≤ π i) → ∑ i, π i = 1 → (∑ i, π i ^ 2) < 1 → c ≤ d →
        let T := 1 - ∑ i, π i ^ 2
        T / 2 * Real.exp (-(n : ℝ) * (c + (d-c)/(2*T)) - 2 * Real.sqrt ((n : ℝ) * V)) ≤
          ∑ i, π i * messageError p q enc dec i := by
  intro c d
  let V := max 0 (max (stepBound Q p q 2 true) (stepBound Q p q 2 false))
  refine ⟨V, le_max_left _ _, ?_⟩
  intro n m hm enc dec
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hq' : 0 < q ∧ q < 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hpos (x y : Bool) (a : Triple) : 0 ≤ reflected Q x y a := by
    cases x <;> exact h₀ _ _
  have hV (x y : Bool) :
      (if x = y then stepBound Q p q 2 true else stepBound Q p q 2 false) ≤ V := by
    apply le_max_of_le_right
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  let X := fun t i => echoMean (rad γ) enc i t
  have hx (t : Fin n) (i : Fin m) : -1 ≤ X t i ∧ X t i ≤ 1 :=
    echoMean_bounds _ (rad_nonneg hγ) (rad_sum γ) enc i t
  have he (i j : Fin m) (hij : i ≠ j) :
      Real.exp (-(∑ t, (c + (d-c) * disagreement (X t) i j)) -
        2 * Real.sqrt ((n : ℝ) * V)) ≤ messageError p q enc dec i + messageError p q enc dec j := by
    have H := binary_pair_testing hp' hq' (reflected Q) hpos (reflected_mass Q hk) c d V
      (fun x y => (reflected_bounds Q p q 1 x y).1)
      (fun x y => (reflected_bounds Q p q 1 x y).2)
      (fun x y => (reflected_bounds Q p q 2 x y).1.trans (hV x y))
      (fun x y => (reflected_bounds Q p q 2 x y).2.trans (hV x y)) enc dec i j hij
    rw [echo_cost _ (rad γ) (reflected_mass Q hk) (reflected_echo Q γ h)] at H
    exact H
  constructor
  · exact uniform_pair_average (messageError p q enc dec) X c d _ hm hx he
  · intro π hπ hsum hs hcd
    have he₀ (i : Fin m) : 0 ≤ messageError p q enc dec i := by
      rw [← observed_error]
      apply Finset.sum_nonneg
      intro y _
      split
      · exact Finset.prod_nonneg fun t _ => (trueStep_pos hp' hq' _ _).le
      · exact le_rfl
    exact prior_pair_average π (messageError p q enc dec) X c d _ hcd hπ he₀ hsum hs hx he

open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``finite_coupling_converse
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "finite_coupling_converse depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
