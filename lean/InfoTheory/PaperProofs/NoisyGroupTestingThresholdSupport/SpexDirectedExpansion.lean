import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedCleanup

/-!
# Directed witnesses for failures of expansion

Several receivers may share exactly the same rows. Instead of inferring
many distinct rows from a large total incidence count, choose an ordering
of the columns and charge each receiver only for collisions with earlier
columns. One of the two orders retains at least half the receivers at half
the threshold. This avoids the distinct-row inference in Appendix C,
(C.1), of Coja-Oghlan et al., CPC 34 (2025).
-/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T : ℕ}

def rank (forward : Bool) (i : Fin n) : ℕ :=
  if forward then i.val else n - 1 - i.val

def earlier (forward : Bool) (M : Finset (Fin n)) (i : Fin n) :=
  M.filter fun k => rank forward k < rank forward i

theorem affected_split (pool : Fin T → Finset (Fin n)) (M : Finset (Fin n)) (i : Fin n) :
    (affected pool M i).card ≤ (affected pool (earlier true M i) i).card +
      (affected pool (earlier false M i) i).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j hj
  obtain ⟨hi,hd⟩ := (mem_filter.mp hj).2
  obtain ⟨k,hk,hm⟩ := not_disjoint_iff.mp hd
  have hki := (mem_erase.mp hk).1
  have orank : rank true k < rank true i ∨ rank false k < rank false i := by
    simp only [rank, ite_true, Bool.false_eq_true, ite_false]
    omega
  rw [mem_union]
  rcases orank with ho | ho
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hi,
      not_disjoint_iff.mpr ⟨k,hk,mem_filter.mpr ⟨hm,ho⟩⟩⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _,hi,
      not_disjoint_iff.mpr ⟨k,hk,mem_filter.mpr ⟨hm,ho⟩⟩⟩)

def Receives (pool : Fin T → Finset (Fin n)) (forward : Bool)
    (M : Finset (Fin n)) (i : Fin n) (h : ℝ) : Prop :=
  h/2 ≤ ((affected pool (earlier forward M i) i).card : ℝ)

theorem expansion_witness {pool : Fin T → Finset (Fin n)} {active : Finset (Fin n)}
    {D budget : ℕ} {η : ℝ} (he : ¬Expands pool active D budget η) :
    ∃ (forward : Bool) (M R : Finset (Fin n)),
      M.card ≤ budget ∧ M.card < 6*R.card ∧
      ∀ i ∈ R, Receives pool forward M i (η*D) := by
  classical
  unfold Expands at he
  push Not at he
  obtain ⟨M,_,hm,hfail⟩ := he
  let A := active.filter fun i => η*D ≤ ((affected pool M i).card : ℝ)
  let R f := active.filter fun i => Receives pool f M i (η*D)
  have hs : A ⊆ R true ∪ R false := by
    intro i hi
    obtain ⟨ha,hc⟩ := mem_filter.mp hi
    have h := affected_split pool M i
    have h' : ((affected pool M i).card:ℝ) ≤ ((affected pool (earlier true M i) i).card:ℝ) +
        ((affected pool (earlier false M i) i).card:ℝ) := by exact_mod_cast h
    rw [mem_union]
    by_cases hyes : Receives pool true M i (η*D)
    · exact Or.inl (mem_filter.mpr ⟨ha,hyes⟩)
    · refine Or.inr (mem_filter.mpr ⟨ha,?_⟩)
      change Receives pool false M i (η*D)
      unfold Receives at hyes ⊢
      linarith only [hyes,hc,h']
  have hr := (card_le_card hs).trans (card_union_le _ _)
  change M.card < 3*A.card at hfail
  have ho : M.card < 6*(R true).card ∨ M.card < 6*(R false).card := by omega
  rcases ho with ho | ho
  · exact ⟨true,M,R true,hm,ho,fun _ hi => (mem_filter.mp hi).2⟩
  · exact ⟨false,M,R false,hm,ho,fun _ hi => (mem_filter.mp hi).2⟩

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``expansion_witness
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
