import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexDirectedExpansion
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexWitnessUnion

/-! A finite expansion bound for independently sampled columns. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T : ℕ} {α : Type*}

def pools (C : Fin n → α → Finset (Fin T)) (x : Fin n → α) (j : Fin T) :=
  univ.filter fun i => j ∈ C i (x i)

theorem affected_iff {C : Fin n → α → Finset (Fin T)} {x : Fin n → α}
    {M : Finset (Fin n)} {i : Fin n} {j : Fin T} :
    j ∈ affected (pools C x) M i ↔ j ∈ C i (x i) ∧ ∃ k ∈ M, k ≠ i ∧ j ∈ C k (x k) := by
  simp only [affected, pools, mem_filter, mem_univ, true_and, not_disjoint_iff, mem_erase]
  grind

theorem receives_stable (C : Fin n → α → Finset (Fin T)) (f : Bool)
    (M : Finset (Fin n)) (h : ℝ) (i j : Fin n) (hij : i ≠ j) (hr : rank f j ≤ rank f i)
    (x : Fin n → α) (a : α) :
    Receives (pools C (Function.update x i a)) f M j h ↔ Receives (pools C x) f M j h := by
  have he : affected (pools C (Function.update x i a)) (earlier f M j) j =
      affected (pools C x) (earlier f M j) j := by
    ext r
    rw [affected_iff, affected_iff, Function.update_of_ne (Ne.symm hij)]
    apply and_congr_right'
    apply exists_congr
    intro k
    apply and_congr_right
    intro hk
    have hki : k ≠ i := by
      rintro rfl
      exact hr.not_gt (mem_filter.mp hk).2
    rw [Function.update_of_ne hki]
  simp only [Receives, he]

variable [Fintype α] [Nonempty α]

/-- A per-column conditional probability ≤ (n+1)⁻⁹ suffices. Its uniformity
in the earlier columns handles errors chosen after seeing the design. -/
theorem expansion_probability (C : Fin n → α → Finset (Fin T))
    (active : Finset (Fin n)) (D budget : ℕ) (η : ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hsmall : (n+1:ℝ)^9*q ≤ 1)
    (hcol : ∀ (M : Finset (Fin n)), M.card ≤ budget → ∀ f i x,
      weight (fun a => Receives (pools C (Function.update x i a)) f M i (η*D)) ≤
        (Fintype.card α:ℝ)*q) :
    weight (fun x => ¬Expands (pools C x) active D budget η) ≤
      (Fintype.card (Fin n → α):ℝ)*(2/(n+1:ℝ)) := by
  let Q (f : Bool) (M R : Finset (Fin n)) (x : Fin n → α) :=
    M.card ≤ budget ∧ ∀ i ∈ R, Receives (pools C x) f M i (η*D)
  refine witness_union _ Q ?_ hq hsmall ?_
  · intro x hx
    obtain ⟨f,M,R,hm,hr,he⟩ := expansion_witness hx
    exact ⟨f,M,R,⟨hm,he⟩,hr⟩
  · intro f M R
    by_cases hm : M.card ≤ budget
    · simpa only [Q,hm,true_and] using exposure_le (rank f)
        (fun x i => Receives (pools C x) f M i (η*D)) hq
        (receives_stable C f M (η*D)) (hcol M hm f) R
    · have he : weight (Q f M R) = 0 := by simp [weight,Q,hm]
      rw [he]
      positivity

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``expansion_probability
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
