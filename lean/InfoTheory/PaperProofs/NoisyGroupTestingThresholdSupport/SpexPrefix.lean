import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedCleanup

/-!
# Induction over the ordered compartments

An earlier mistake is charged to its own exceptional ideal score or to
tests colliding with strictly earlier mistakes. Charging every prefix
against the previous prefix controls growth without multiplying the
exception budget by the number of compartments.
-/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T : ℕ}

def prefixSet (g : Fin n → ℕ) (t : ℕ) (S : Finset (Fin n)) := S.filter fun i => g i < t

theorem prefix_mono (g : Fin n → ℕ) {s t : ℕ} (hst : s ≤ t) (S : Finset (Fin n)) :
    prefixSet g s S ⊆ prefixSet g t S := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_of_lt_of_le (mem_filter.mp hi).2 hst⟩

theorem affected_mono (pool : Fin T → Finset (Fin n)) {A B : Finset (Fin n)} (h : A ⊆ B)
    (i : Fin n) : affected pool A i ⊆ affected pool B i := by
  intro j hj
  obtain ⟨hu,hi,hd⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hu,hi,fun hd' => hd (hd'.mono_right h)⟩

theorem ordered_errors {pool : Fin T → Finset (Fin n)} {D budget : ℕ} {η : ℝ}
    (hx : Expands pool univ D budget η) (g : Fin n → ℕ)
    (M bad : Finset (Fin n)) (hb : 3*bad.card ≤ 2*budget)
    (hs : ∀ i ∈ M, i ∉ bad → η*D ≤ ((affected pool (prefixSet g (g i) M) i).card : ℝ)) :
    M.card ≤ budget := by
  have hh (t : ℕ) : (prefixSet g t M).card ≤ budget := by
    induction t with
    | zero => simp [prefixSet]
    | succ t ih =>
      let A := univ.filter fun i => η*D ≤ ((affected pool (prefixSet g t M) i).card:ℝ)
      have hu : prefixSet g (t+1) M ⊆ bad ∪ A := by
        intro i hi
        by_cases h : i ∈ bad
        · exact mem_union.mpr (Or.inl h)
        obtain ⟨hm,hg⟩ := mem_filter.mp hi
        refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,(hs i hm h).trans ?_⟩))
        exact_mod_cast card_le_card (affected_mono pool
          (prefix_mono g (Nat.le_of_lt_succ hg) M) i)
      have hr : 3*A.card ≤ (prefixSet g t M).card := hx _ (subset_univ _) ih
      have he := (card_le_card hu).trans (card_union_le _ _)
      omega
  have hu : M ⊆ prefixSet g (M.sup g + 1) M := fun i hi =>
    mem_filter.mpr ⟨hi,Nat.lt_succ_of_le (le_sup hi)⟩
  exact (card_le_card hu).trans (hh _)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``ordered_errors
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
