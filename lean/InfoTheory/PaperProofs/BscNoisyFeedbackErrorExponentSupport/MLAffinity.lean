import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.MessageDeletion

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport Real
noncomputable section
variable {K n : ℕ}

def affinity (p q : ℝ) (enc : FeedbackEncoder K n) (i j : Fin K) :=
  ∑ y, sqrt (noisyOutputProb p q enc i y * noisyOutputProb p q enc j y)

theorem affinity_comm (p q : ℝ) (enc : FeedbackEncoder K n) (i j : Fin K) :
    affinity p q enc i j = affinity p q enc j i := by
  exact Finset.sum_congr rfl fun _ _ => congrArg sqrt (mul_comm _ _)

theorem ml_affinity (p q : ℝ) (hK : 0 < K) (enc : FeedbackEncoder K n) :
    ∃ dec : Decoder K n, ∀ i, messageError p q enc dec i ≤
      ∑ j : Fin K, if j = i then 0 else affinity p q enc i j := by
  have : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  have h (y : Fin n → Bool) := Finset.exists_max_image Finset.univ
    (fun i => noisyOutputProb p q enc i y) Finset.univ_nonempty
  choose dec _ hd using h
  refine ⟨dec,fun i => ?_⟩
  let A := fun y j => if j = i then 0 else
    sqrt (noisyOutputProb p q enc i y*noisyOutputProb p q enc j y)
  have ha (y j) : 0 ≤ A y j := by unfold A; split <;> positivity
  have hs (y) : (if dec y ≠ i then noisyOutputProb p q enc i y else 0) ≤ ∑ j, A y j := by
    split
    · rename_i hne
      refine le_trans ?_ (Finset.single_le_sum (f:=A y) (fun j _ => ha y j) (Finset.mem_univ (dec y)))
      unfold A
      rw [ite_eq_right hne]
      by_cases hp : 0 ≤ noisyOutputProb p q enc i y
      · exact le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left (hd y i (Finset.mem_univ _)) hp)
      · exact (lt_of_not_ge hp).le.trans (sqrt_nonneg _)
    · exact Finset.sum_nonneg fun j _ => ha y j
  refine (Finset.sum_le_sum fun y _ => hs y).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hji : j = i <;> simp [A,hji,affinity]

theorem optimal_affinity (p q : ℝ) (hK : 0 < K) (enc : FeedbackEncoder K n) :
    noisyMinError p q n K ≤ (1/(K:ℝ)) * ∑ i : Fin K, ∑ j : Fin K,
      if j = i then 0 else affinity p q enc i j := by
  obtain ⟨dec,h⟩ := ml_affinity p q hK enc
  exact (noisyMin_le_code enc dec).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity))

end
open Lean Elab Command in
run_cmd do
  for result in #[``affinity_comm,``optimal_affinity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
