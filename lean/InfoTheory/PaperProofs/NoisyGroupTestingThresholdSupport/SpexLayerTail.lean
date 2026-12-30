import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerMoments

/-! A Chernoff inequality for the actual layered noisy test law. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T B D : ℕ}
variable {row : Fin n → Fin D → Fin B → Fin T} {G : Fin n → Fin n → Fin D → Prop}

theorem layerMoment_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (G : Fin n → Fin n → Fin D → Prop) (S : Finset (Fin n))
    (i : Fin n) (w : Fin D → (Fin n → Fin B) → Bool → ℝ) (j : Fin D) :
    0 ≤ layerMoment p G S i w j := by
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro y _
  apply mul_nonneg _ (Real.exp_nonneg _)
  unfold bitMass
  split
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

theorem layer_tail (hg : Groups row G) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (Fin n)) (i : Fin n) (w : Fin D → (Fin n → Fin B) → Bool → ℝ)
    (e : Fin D → ℝ) (t : ℝ)
    (h : ∀ j, layerMoment p G S i w j ≤ (Fintype.card (Fin n → Fin B):ℝ)*Real.exp (e j)) :
    (∑ x : Fin n → Fin D → Fin B, observationProb p (pools (layers row) x) S
      (fun b => t ≤ ∑ j, w j (fun k => x k j) (b (row i j (x i j))))) ≤
        (Fintype.card (Fin n → Fin D → Fin B):ℝ) * Real.exp ((∑ j, e j)-t) := by
  classical
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (b := ∏ j, layerMoment p G S i w j) ?_ ?_
  · rw [← joint_moment hg, sum_mul]
    apply sum_le_sum
    intro x _
    unfold observationProb
    rw [sum_mul]
    apply sum_le_sum
    intro b _
    have hm : 0 ≤ ∏ r, noisyRowMass p (pools (layers row) x r) S (b r) := by
      apply prod_nonneg
      intro r _
      unfold noisyRowMass
      split
      · exact sub_nonneg.mpr hp.2
      · exact hp.1
    split
    · rename_i hb
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) hm
    · rw [zero_mul]
      exact mul_nonneg hm (Real.exp_nonneg _)
  · apply le_trans (prod_le_prod₀ (fun j _ => layerMoment_nonneg hp G S i w j)
      (fun j _ => h j))
    rw [prod_mul_distrib,Real.exp_sum]
    apply le_of_eq
    simp [Fintype.card_fun, ← pow_mul, Nat.mul_comm]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``layer_tail
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
