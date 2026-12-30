import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedRecovery

/-! Uniform fixed-size support average of the signed decoder. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T : ℕ}

def Regular (pool : Fin T → Finset (Fin n)) (S active : Finset (Fin n))
    (D : ℕ) (x θ ε L : ℝ) : Prop :=
  TypeEnvelope pool S (active ∩ S) D x θ ε L ∧
  TypeEnvelope pool S (active \ S) D x 1 ε L

open scoped Classical in
/-- The pre-cleanup error budget charges every irregular support and the
actual probability of excessive initialization error on regular supports. -/
noncomputable def initialRisk (p : ℝ) (pool : Fin T → Finset (Fin n))
    (S active : Finset (Fin n)) (D budget : ℕ) (x θ ε L : ℝ)
    (initial : (Fin T → Bool) → Finset (Fin n)) : ℝ :=
  if Regular pool S active D x θ ε L then
    observationProb p pool S (fun b => ¬GoodStart S active budget initial b)
  else 1

noncomputable def meanRisk (p : ℝ) (pool : Fin T → Finset (Fin n))
    (active : Finset (Fin n)) (k D budget : ℕ) (x θ ε L : ℝ)
    (initial : (Fin T → Bool) → Finset (Fin n)) : ℝ :=
  (∑ S ∈ supports k, initialRisk p pool S active D budget x θ ε L initial) / (n.choose k : ℝ)

theorem average_success {D budget k : ℕ} {θ p x β γ η ε L : ℝ} {c : ℚ}
    {pool : Fin T → Finset (Fin n)} {active : Finset (Fin n)}
    (hk : k ≤ n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hD : 0 < D) (hβx : 0 < β*x)
    (hd₁ : (θ+2*ε)*L*(β*x) ≤ D*(θ+γ))
    (hd₀ : (1+2*ε)*L*(β*x) ≤ D*(1+γ))
    (hx : Expands pool active D budget η)
    (hs : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1,
        (y*(2*z-1) ≤ (c:ℝ)+η → θ+γ ≤ spexA p x β y z) ∧
        ((c:ℝ)-η ≤ y*(2*z-1) → 1+γ ≤ spexB p x β y z))
    (initial : (Fin T → Bool) → Finset (Fin n)) :
    1 - 2*((D+1:ℝ)^2 * Real.exp (-ε*L)) -
      meanRisk p pool active k D budget x θ ε L initial ≤
      originalDecoderSuccess p pool k
        (fun U b => if U = finish pool active D c initial b then 1 else 0) := by
  classical
  let B := 2*((D+1:ℝ)^2 * Real.exp (-ε*L))
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have he : 1-B = (∑ _S ∈ (supports k : Finset (Finset (Fin n))), (1-B))/(n.choose k : ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    simp only [supports, card_powersetCard, card_univ, Fintype.card_fin]
    rw [mul_div_cancel_left₀ _ hc.ne']
  unfold originalDecoderSuccess meanRisk
  rw [he, ← sub_div, ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) hc.le
  intro S _
  unfold initialRisk
  split
  · rename_i h
    have hsep := separation_failure_le hp hD hβx hd₁ hd₀ h.1 h.2 hs
    rw [sub_right_comm]
    exact le_trans (sub_le_sub_left hsep _) (finish_success (Set.Ioo_subset_Icc_self hp) hx initial)
  · have hb : 0 ≤ B := by unfold B; positivity
    refine le_trans (by linarith only [hb] : 1-B-1 ≤ 0) ?_
    unfold originalSuccessAt
    apply sum_nonneg
    intro b _
    apply mul_nonneg
    · apply prod_nonneg
      intro j _
      unfold noisyRowMass
      split
      · exact (sub_pos.mpr hp.2).le
      · exact hp.1.le
    · change (0:ℝ) ≤ if S = finish pool active D c initial b then 1 else 0
      split <;> norm_num

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``average_success
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
