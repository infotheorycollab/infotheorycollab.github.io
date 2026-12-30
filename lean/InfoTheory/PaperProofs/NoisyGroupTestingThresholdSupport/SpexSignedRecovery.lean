import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedObservation

/-! Statistical recovery from an initializer using the same observations. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T : ℕ}

def finish (pool : Fin T → Finset (Fin n)) (active : Finset (Fin n))
    (D : ℕ) (c : ℚ) (initial : (Fin T → Bool) → Finset (Fin n)) (b : Fin T → Bool) :=
  (update pool b active D c)^[n] (initial b)

def GoodStart (S active : Finset (Fin n)) (budget : ℕ)
    (initial : (Fin T → Bool) → Finset (Fin n)) (b : Fin T → Bool) : Prop :=
  errors S (initial b) ⊆ active ∧ (errors S (initial b)).card ≤ budget

theorem sufficient_rounds (n : ℕ) : n < 3^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- Conditional on the design and support, any initializer with few errors
can be refined without fresh data. The right-hand side is the actual
fixed-support success in the original noisy experiment. -/
theorem finish_success {D budget : ℕ} {p η : ℝ} {c : ℚ}
    {pool : Fin T → Finset (Fin n)} {S active : Finset (Fin n)}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : Expands pool active D budget η)
    (initial : (Fin T → Bool) → Finset (Fin n)) :
    1 - observationProb p pool S (fun b => ¬GoodStart S active budget initial b) -
        observationProb p pool S (fun b => ¬Separated pool b active S D c η) ≤
      originalSuccessAt p pool
        (fun U b => if U = finish pool active D c initial b then 1 else 0) S := by
  classical
  have hu (j) : displayedProb p pool S j ∈ Set.Icc (0:ℝ) 1 := by
    unfold displayedProb
    split
    · exact ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
    · exact hp
  unfold originalSuccessAt observationProb
  conv_lhs => lhs; lhs; rw [← bernoulliCubeMass_sum (displayedProb p pool S)]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro b _
  simp only [observation_eq]
  have hm := bernoulliCubeMass_nonneg _ (fun j => (hu j).1) (fun j => (hu j).2) b
  by_cases ha : GoodStart S active budget initial b
  · by_cases hs : Separated pool b active S D c η
    · have hf : S = finish pool active D c initial b :=
        (cleanup_exact hs hx ha.1 ha.2 (sufficient_rounds n)).symm
      simp [ha, hs, hf.symm]
    · simp only [ha, hs, not_true_eq_false, not_false_eq_true, ite_false, ite_true]
      split <;> linarith
  · simp only [ha, not_false_eq_true, ite_true]
    split_ifs <;> linarith

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``sufficient_rounds, ``finish_success] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
