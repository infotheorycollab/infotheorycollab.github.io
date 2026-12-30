import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalFlowRefinement

/-! The schedule mixture of a countable deterministic table, with its
support and maximum atom comparison. -/

noncomputable section

open Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DiscreteScheduleMix

variable {q : ℝ}

/-- A choice of one infinite schedule for each countable strategy value
defines a discrete mixture with the original auxiliary weights. -/
def ofCountableTable (D : DiscreteStrategy q) (C : ℕ → Continuation 0)
    (hC : (DAGFlow.countableMix D.prob D.prob_hasSum D.prob_nonneg
      (fun u => (C u).pathFlow q)).FiniteMean) : DiscreteScheduleMix q where
  prob := D.prob
  prob_nonneg := D.prob_nonneg
  prob_hasSum := D.prob_hasSum
  sched u := ⟨(C u).s, (C u).start_eq, (C u).strictMono⟩
  flow := DAGFlow.countableMix D.prob D.prob_hasSum D.prob_nonneg (fun u => (C u).pathFlow q)
  flow_eq i j _ := by
    change (∑' u, D.prob u * ((C u).pathFlow q).pi i j) =
      ∑' u, if (∃ k, (C u).s k = i ∧ (C u).s (k + 1) = j) then D.prob u else 0
    apply tsum_congr
    intro u
    by_cases h : ∃ k, (C u).s k = i ∧ (C u).s (k + 1) = j <;> simp [Continuation.pathFlow, h]
  finiteMean := hC

theorem ofCountableTable_supportLe (D : DiscreteStrategy q) (C : ℕ → Continuation 0)
    (hC : (DAGFlow.countableMix D.prob D.prob_hasSum D.prob_nonneg
      (fun u => (C u).pathFlow q)).FiniteMean) {m : ℕ} (h : D.SupportLe m) :
    (ofCountableTable D C hC).SupportLe m :=
  h

/-- The mass of the schedule assigned to a table index is at least that
index's weight, including when multiple indices name the same schedule. -/
theorem ofCountableTable_maxAtom_ge (D : DiscreteStrategy q) (C : ℕ → Continuation 0)
    (hC : (DAGFlow.countableMix D.prob D.prob_hasSum D.prob_nonneg
      (fun u => (C u).pathFlow q)).FiniteMean) :
    D.maxAtom ≤ (ofCountableTable D C hC).maxAtom := by
  let M := ofCountableTable D C hC
  let a (S : InfSchedule) (u : ℕ) := if M.sched u = S then D.prob u else 0
  have hn (S : InfSchedule) (u : ℕ) : 0 ≤ a S u := by
    unfold a
    split_ifs
    · exact D.prob_nonneg u
    · exact le_rfl
  have hle (S : InfSchedule) (u : ℕ) : a S u ≤ D.prob u := by
    unfold a
    split_ifs
    · exact le_rfl
    · exact D.prob_nonneg u
  have hs (S : InfSchedule) : Summable (a S) :=
    D.prob_hasSum.summable.of_nonneg_of_le (hn S) (hle S)
  have hB : BddAbove (Set.range fun S => ∑' u, a S u) :=
    ⟨1, by rintro _ ⟨S, rfl⟩
           exact ((hs S).tsum_le_tsum (hle S) D.prob_hasSum.summable).trans_eq D.prob_hasSum.tsum_eq⟩
  change (⨆ u, D.prob u) ≤ ⨆ S, ∑' u, a S u
  apply ciSup_le
  intro u
  calc
    D.prob u = a (M.sched u) u := by simp [a]
    _ ≤ ∑' v, a (M.sched u) v := (hs (M.sched u)).le_tsum u (fun v _ => hn (M.sched u) v)
    _ ≤ _ := le_ciSup hB (M.sched u)

end DiscreteScheduleMix

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DiscreteScheduleMix.ofCountableTable_supportLe,
      ``DiscreteScheduleMix.ofCountableTable_maxAtom_ge] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
