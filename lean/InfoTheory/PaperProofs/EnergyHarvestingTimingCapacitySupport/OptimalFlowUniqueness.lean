import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalEarliestFirst

/-! The optimizing edge probabilities are unique among finite-mean flows,
which lets coordinatewise compactness identify the optimizer limit. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Any two finite-mean flows achieving the capacity have identical edge
probabilities. This is the form of Theorem 1 needed for varying parameters. -/
theorem DAGFlow.optimal_pi_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F G : DAGFlow q) (hF : F.FiniteMean) (hG : G.FiniteMean)
    (hFopt : F.rate = capNats q) (hGopt : G.rate = capNats q) :
    ∀ i j, F.pi i j = G.pi i j := by
  obtain ⟨P, hP, _, hUnique, _, _, _, _, _, _, _, hSlack, _, hTight, hOutgoing, _, _, _⟩ :=
    lemma1_optimal_bellman_potential hq0 hq1
  have hp := P.output_feasible hq0 hq1 hP
  have hOpt (D : DAGFlow q) (hD : D.FiniteMean) (hR : D.rate = capNats q) :
      ∀ i j, D.pi i j = (efFlow hq0 hq1 (P.toDistN hq0 hq1) hp).pi i j := by
    have hm := zero_lt_one.trans_le ((D.toDistN hq0 hq1).mean_ge_one hD)
    have hLag : lagrangian q D = 0 := sub_eq_zero.mpr ((div_eq_iff hm.ne').mp hR)
    exact (theorem1_capacity_flow_unique hq0 hq1 _ hp _ _ hSlack
      (fun i _ => hOutgoing i) D (hUnique D hD hLag) (hTight D hD hLag)).2
  intro i j
  exact (hOpt F hF hFopt i j).trans (hOpt G hG hGopt i j).symm

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``DAGFlow.optimal_pi_eq
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "DAGFlow.optimal_pi_eq depends on disallowed axioms: {extra}"
