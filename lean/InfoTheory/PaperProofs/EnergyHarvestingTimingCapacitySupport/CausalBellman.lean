import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalScheduleAttainment

/-! The Bellman lemma at the single-letter capacity of the causal timing
channel, with its slack identity over general schedule laws. -/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Lemma 1 of the manuscript, written for the output law of an optimal
schedule measure and using the causal timing capacity. -/
theorem lemma1_causal_bellman_potential {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ μ : ProbabilityMeasure (Continuation 0),
      ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) ∧
      causalScheduleObjective q (μ : Measure (Continuation 0)) = 0 ∧
      let c := causalTimingCapacity q
      let p := scheduleLawOutput q (μ : Measure (Continuation 0))
      let z := zPotential c p
      let V := bellmanV q z
      (∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, |V i| ≤ K * ((1 : ℝ) + i) * xGrid q i) ∧
      V 0 = 0 ∧
      (∀ i, V i = sSup {v : ℝ | ∃ j : ℕ, i < j ∧ v = branchF q V z j (xGrid q i)}) ∧
      (∀ i j, i < j → 0 ≤ edgeSlack q V z i j) ∧
      (∀ ν : ProbabilityMeasure (Continuation 0), ScheduleLawFiniteMean q (ν : Measure (Continuation 0)) →
        HasSum (fun j => ∑ i ∈ Finset.range j,
          ((ν : Measure (Continuation 0)) (Continuation.traverses i j)).toReal * edgeSlack q V z i j)
          (c * scheduleLawMean q (ν : Measure (Continuation 0)) -
            scheduleLawMutualInfo q (ν : Measure (Continuation 0)) -
            ∑' j : ℕ, bregman (scheduleLawOutput q (ν : Measure (Continuation 0)) j) (p j))) ∧
      (∀ (F : DAGFlow q), F.FiniteMean → F.rate = c →
        ∀ i j, i < j → 0 < F.pi i j → edgeSlack q V z i j = 0) ∧
      (∀ i, ∃ j, i < j ∧ edgeSlack q V z i j = 0) ∧
      (ConvexOn ℝ (Set.Ioc 0 1) (phiInterpolation q V) ∧
        ∀ i : ℕ, Set.EqOn (phiInterpolation q V) (phiLine q V i)
          (Set.Icc (xGrid q (i + 1)) (xGrid q i))) ∧
      (∀ h j k, h < j → j < k → aParam q ≤ secantSlope q V h j - secantSlope q V j k) ∧
      (∀ i h j k, i < h → h < j → j < k → tauMargin q j <
        max (edgeSlack q V z i k) (edgeSlack q V z h j)) := by
  obtain ⟨P, hP, hPopt, _, _, _, _, _, hbound, hroot, hrec, hslack, hsum, htight,
    houtgoing, hconv, hsecant, hcross⟩ := lemma1_optimal_bellman_potential hq0 hq1
  obtain ⟨hμ, hOut, hm, hi⟩ := P.markovScheduleLaw_functionals hq0 hq1 hP
  let μ : ProbabilityMeasure (Continuation 0) := ⟨P.markovScheduleLaw, inferInstance⟩
  have hcap := causalTimingCapacity_eq_capNats hq0 hq1
  have hPout : scheduleLawOutput q (μ : Measure (Continuation 0)) = P.outP := funext hOut
  have hμOpt : causalScheduleObjective q (μ : Measure (Continuation 0)) = 0 := by
    change scheduleLawMutualInfo q P.markovScheduleLaw -
      causalTimingCapacity q * scheduleLawMean q P.markovScheduleLaw = 0
    rwa [hm, hi, hcap]
  refine ⟨μ, hμ, hμOpt, ?_⟩
  simp only [hcap, hPout]
  refine ⟨hbound, hroot, hrec, hslack, ?_, ?_, houtgoing, hconv, hsecant, hcross⟩
  · intro ν hν
    let F := Continuation.flowOfMeasure q (ν : Measure (Continuation 0))
    have hF : F.FiniteMean := (scheduleLawFiniteMean_iff q _).mp hν
    rw [scheduleLawMean_eq_flow, scheduleLawMutualInfo_eq_flow hq0 hq1 _ hν]
    simp_rw [scheduleLawOutput_eq_flow]
    exact hsum F hF
  · intro F hF hr
    have hmF : 0 < F.mean := one_pos.trans_le ((F.toDistN hq0 hq1).mean_ge_one hF)
    exact htight F hF (sub_eq_zero.mpr ((div_eq_iff hmF.ne').mp hr))

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``lemma1_causal_bellman_potential
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "lemma1_causal_bellman_potential depends on disallowed axioms: {extra}"
