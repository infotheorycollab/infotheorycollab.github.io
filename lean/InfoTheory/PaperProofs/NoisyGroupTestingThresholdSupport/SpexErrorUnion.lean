import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexOpenMargin
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexPrefixGuarantee
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedRecovery

/-! Fixed-support union bound for the two-stage decoder. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {n T : ℕ}

theorem observation_sum_le {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (pool : Fin T → Finset (Fin n)) (S : Finset (Fin n))
    (P : (Fin T → Bool) → Prop) (Q : Fin n → (Fin T → Bool) → Prop)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ b, P b → 1 ≤ a*((univ.filter fun i => Q i b).card:ℝ)) :
    observationProb p pool S P ≤ a * ∑ i, observationProb p pool S (Q i) := by
  unfold observationProb
  rw [sum_comm (s := (univ : Finset (Fin n))),mul_sum]
  apply sum_le_sum
  intro b _
  let m := ∏ j, noisyRowMass p (pool j) S (b j)
  have hm : 0 ≤ m := by
    apply prod_nonneg
    intro j _
    unfold noisyRowMass
    split
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  split
  · rename_i hb
    exact le_mul_of_one_le_left hm (h b hb)
  · exact mul_nonneg (mul_nonneg ha (by positivity)) hm

theorem any_margin_le {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (pool : Fin T → Finset (Fin n)) (S : Finset (Fin n)) (D : ℕ) (c : ℚ) (η : ℝ) :
    observationProb p pool S (fun b => ¬Separated pool b univ S D c η) ≤
      ∑ i, observationProb p pool S (badMargin pool S D c η i) := by
  refine (observation_sum_le hp pool S _ (badMargin pool S D c η) zero_le_one ?_).trans
    (by rw [one_mul])
  intro b hb
  rw [one_mul]
  have he : (univ.filter fun i => badMargin pool S D c η i b).Nonempty := by
    by_contra hn
    apply hb
    intro i _
    have h : ¬badMargin pool S D c η i b := fun h => hn ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    by_cases hi : i ∈ S <;> simp [badMargin,hi] at h ⊢ <;> exact h
  exact_mod_cast card_pos.mpr he

theorem large_error_le {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (pool : Fin T → Finset (Fin n)) (S : Finset (Fin n))
    (E : (Fin T → Bool) → Finset (Fin n)) (budget : ℕ) :
    observationProb p pool S (fun b => 2*budget < 3*(E b).card) ≤
      3/(budget+1:ℝ) * ∑ i, observationProb p pool S (fun b => i ∈ E b) := by
  apply observation_sum_le hp pool S _ (fun i b => i ∈ E b) (by positivity)
  intro b hb
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  have he : ∀ (P : Fin n → Prop) [DecidablePred P], (∀ i, P i ↔ i ∈ E b) →
      (univ.filter P).card = (E b).card := by
    intro P _ h
    congr 1
    ext i
    simp [h]
  rw [he]
  · exact_mod_cast (by omega : budget+1 ≤ 3*(E b).card)
  · exact fun i => Iff.rfl

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``any_margin_le,``large_error_le] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
