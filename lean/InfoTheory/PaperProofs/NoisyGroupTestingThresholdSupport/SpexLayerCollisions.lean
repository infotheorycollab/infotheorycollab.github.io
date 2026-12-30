import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexWitnessUnion

/-! Collision tail for one column with an independent uniform bucket
in each layer. The possible donors may differ between layers. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {D B : ℕ}

theorem collision_tail [Nonempty (Fin B)] (W : Fin D → Finset (Fin B))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hw : ∀ j, ((W j).card:ℝ) ≤ B*ρ) (h : ℕ) :
    weight (fun a : Fin D → Fin B => h ≤ (univ.filter fun j => a j ∈ W j).card) ≤
      (Fintype.card (Fin D → Fin B):ℝ) * (2^D*ρ^h) := by
  let C : Finset (Finset (Fin D)) := univ.powersetCard h
  let P (a : Fin D → Fin B) (j : Fin D) := a j ∈ W j
  let Q (R : Finset (Fin D)) (a : Fin D → Fin B) := ∀ j ∈ R, P a j
  have hold (i j : Fin D) (hij : i ≠ j) (_ : (0:ℕ) ≤ 0) (x : Fin D → Fin B) (a : Fin B) :
      P (Function.update x i a) j ↔ P x j := by
    simp [P,Function.update_of_ne (Ne.symm hij)]
  have hnew (i : Fin D) (x : Fin D → Fin B) :
      weight (fun a => P (Function.update x i a) i) ≤ (Fintype.card (Fin B):ℝ)*ρ := by
    unfold weight P
    simp only [Function.update_self, Fintype.card_fin]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    exact hw i
  have hb (R) (hr : R ∈ C) : weight (Q R) ≤ (Fintype.card (Fin D → Fin B):ℝ)*ρ^h := by
    have he := (mem_powersetCard.mp hr).2
    simpa only [Q,he] using exposure_le (fun _ => 0) P hρ hold hnew R
  refine (weight_cover _ C Q ?_ hb).trans ?_
  · intro a ha
    obtain ⟨R,hr,he⟩ := exists_subset_card_eq ha
    refine ⟨R,mem_powersetCard.mpr ⟨subset_univ _,he⟩,fun j hj => ?_⟩
    exact (mem_filter.mp (hr hj)).2
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [C,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_two_pow D h

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``collision_tail
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
