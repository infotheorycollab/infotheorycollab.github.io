import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerLemma

/-! Lemma 1 for lists of signed bits, including repeated identical entries. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Keeping an index for each test, duplicates within a test have no effect on
success, automaticity, or the number of distinct bits. -/
theorem lemma1_hetero_finner_lists {X ι : Type*} [Fintype X] [Fintype ι] {k : ℕ}
    (hk : 2 ≤ k) (T : ι → List (X × Bool)) (hcard : ∀ t, (T t).length ≤ k)
    (hdeg : ∀ x : X, (Finset.univ.filter (fun t : ι => ∃ b : Bool, (x, b) ∈ T t)).card ≤ k) :
    let remaining : Finset ι := Finset.univ.filter (fun t => ¬ ∃ x, (x, true) ∈ T t ∧ (x, false) ∈ T t)
    let usedBits : Finset X := Finset.univ.filter (fun x => ∃ t ∈ remaining, ∃ b : Bool, (x, b) ∈ T t)
    boolProb X (fun ω => ∀ t : ι, (∃ s ∈ T t, ω s.1 = s.2) ∧ (∃ s ∈ T t, ω s.1 ≠ s.2)) ≤
      (pkParam k) ^ ((usedBits.card : ℝ) / (k : ℝ)) := by
  have h := lemma1_hetero_finner hk (fun t => (T t).toFinset)
    (fun t => (List.toFinset_card_le (T t)).trans (hcard t))
    (fun x => by simpa only [List.mem_toFinset] using hdeg x)
  simpa only [nonconstTest, isAutomaticTest, List.mem_toFinset] using h

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
