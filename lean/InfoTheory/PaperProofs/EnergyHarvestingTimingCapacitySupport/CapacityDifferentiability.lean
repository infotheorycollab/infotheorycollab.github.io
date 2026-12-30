import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowRateSlopeLimits
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.LocalOptimizerDerivative
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.OptimalFlowContinuity
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.OptimalFlowLocalBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The local envelope argument for the actual timing capacity, with the
capacity derivative expressed by the optimal flow's Lagrangian columns. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem continuousAt_diagonal (g : ℝ × ℝ → ℝ) (x : ℝ)
    (hg : ContinuousAt g (x, x)) : ContinuousAt (fun t : ℝ => g (t, t)) x := by
  have hDiag : Continuous (fun t : ℝ => (t, t)) := continuous_id.prodMk continuous_id
  have hIn : Tendsto (fun t : ℝ => (t, t)) (𝓝 x) (𝓝 (x, x)) := hDiag.continuousAt
  have h := Filter.Tendsto.comp (f := fun t : ℝ => (t, t)) (g := g)
    (x := 𝓝 x) (y := 𝓝 (x, x)) (z := 𝓝 (g (x, x))) hg.tendsto hIn
  exact h

set_option maxHeartbeats 1000000 in
/-- The timing capacity is locally continuously differentiable at every
interior arrival parameter. Its derivative is the partial timing rate
derivative of any finite-mean optimizing flow. -/
theorem capNats_contDiffAt_and_hasDerivAt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContDiffAt ℝ 1 capNats q ∧
      ∀ P : DAGFlow q, P.FiniteMean → P.rate = capNats q →
        HasDerivAt capNats (P.rateSlope q) q := by
  obtain ⟨a, b, K, B, d, ha, haq, hqb, hb, hK, _, hd, hUniform⟩ :=
    exists_optimalFlow_local_output_bounds hq0 hq1
  obtain ⟨F, hOpt⟩ := exists_local_optimizer_flows q ha hb
  have hLocal (s : ℝ) (hs : s ∈ Set.Icc a b) (t : ℝ) (ht : t ∈ Set.Icc a b)
      (j : ℕ) (hj : 1 ≤ j) :
      K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ ((F s).atParameter t).outP j ∧
        ((F s).atParameter t).outP j ≤ K * Real.exp (-d * (j : ℝ)) :=
    hUniform hs ht ((F s).atParameter s) (hOpt s hs).1 (hOpt s hs).2 j hj
  have hFin (s : ℝ) (hs : s ∈ Set.Icc a b) (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ((F s).atParameter t).FiniteMean :=
    (((F s).atParameter t).finiteMean_of_exponential_bound (ha.trans_le ht.1) (ht.2.trans_lt hb)
      hd (fun j hj => (hLocal s hs t ht j hj).2)).1
  have hJoint (s : ℝ) (hs : s ∈ Set.Ioo a b) :
      ContinuousAt (fun p : ℝ × ℝ => (F p.1).rateSlope p.2) (s, s) := by
    change Tendsto (fun p : ℝ × ℝ => (F p.1).rateSlope p.2) (𝓝 (s, s)) (𝓝 ((F s).rateSlope s))
    rw [tendsto_nhds_iff_seq_tendsto]
    intro p hSeq
    have hfst := continuous_fst.continuousAt.tendsto.comp hSeq
    have hsnd := continuous_snd.continuousAt.tendsto.comp hSeq
    have hN := Icc_mem_nhds hs.1 hs.2
    have hMem : ∀ᶠ n in atTop, (p n).1 ∈ Set.Icc a b ∧ (p n).2 ∈ Set.Icc a b :=
      (hfst.eventually hN).and (hsnd.eventually hN)
    have hs' : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le⟩
    have hP (j : ℕ) (hj : 1 ≤ j) : 0 < ((F s).atParameter s).outP j :=
      (mul_pos (inv_pos.mpr hK) (Real.exp_pos _)).trans_le (hLocal s hs' s hs' j hj).1
    exact DAGFlow.tendsto_rateSlope_of_local_output_bounds ha hb hs.1.le hs.2.le hsnd
      (fun i j => (continuousAt_optimal_flow_edges ha hb hs hK hd F hOpt hLocal i j).tendsto.comp hfst)
      (hOpt s hs').1 hP hK hd
      (hMem.mono (fun n hn => ⟨hn.2.1, hn.2.2, hLocal _ hn.1 _ hn.2⟩))
  have hDeriv (s : ℝ) (hs : s ∈ Set.Ioo a b) : HasDerivAt capNats ((F s).rateSlope s) s := by
    have hs' : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le⟩
    have hNear := isOpen_Ioo.mem_nhds hs
    have hD : ∀ᶠ x in 𝓝 s, ∀ t ∈ Set.uIcc s x,
        HasDerivAt (fun u => ((F s).atParameter u).rate) ((F s).rateSlope t) t ∧
        HasDerivAt (fun u => ((F x).atParameter u).rate) ((F x).rateSlope t) t := by
      filter_upwards [hNear] with x hx t ht
      have ht' : t ∈ Set.Ioo a b :=
        ⟨(lt_min hs.1 hx.1).trans_le ht.1, ht.2.trans_lt (max_lt hs.2 hx.2)⟩
      exact ⟨(F s).hasDerivAt_rate_of_local_output_bounds ha hb ht' hK hd
          (fun u hu => hLocal s hs' u ⟨hu.1.le, hu.2.le⟩),
        (F x).hasDerivAt_rate_of_local_output_bounds ha hb ht' hK hd
          (fun u hu => hLocal x ⟨hx.1.le, hx.2.le⟩ u ⟨hu.1.le, hu.2.le⟩)⟩
    have hCompare : ∀ᶠ x in 𝓝 s, ((F s).atParameter x).rate ≤ ((F x).atParameter x).rate ∧
        ((F x).atParameter s).rate ≤ ((F s).atParameter s).rate := by
      filter_upwards [hNear] with x hx
      have hx' : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
      exact ⟨(((F s).atParameter x).rate_le_capNats (ha.trans hx.1) (hx.2.trans hb)
            (hFin s hs' x hx')).trans_eq (hOpt x hx').2.symm,
        (((F x).atParameter s).rate_le_capNats (ha.trans hs.1) (hs.2.trans hb)
            (hFin x hx' s hs')).trans_eq (hOpt s hs').2.symm⟩
    have h := hasDerivAt_value_of_continuous_partialDeriv
      (fun D t => (D.atParameter t).rate) (fun D t => D.rateSlope t) F (hJoint s hs) hD hCompare
    apply h.congr_of_eventuallyEq
    filter_upwards [hNear] with t ht
    exact (hOpt t ⟨ht.1.le, ht.2.le⟩).2.symm
  have hCD : ContDiffOn ℝ 1 capNats (Set.Ioo a b) := by
    apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
    refine ⟨fun s hs => (hDeriv s hs).differentiableAt.differentiableWithinAt, ?_⟩
    have hCont : ContinuousOn (fun s => (F s).rateSlope s) (Set.Ioo a b) := by
      intro s hs
      exact (continuousAt_diagonal (fun p => (F p.1).rateSlope p.2) s
        (hJoint s hs)).continuousWithinAt
    have hEq (s : ℝ) (hs : s ∈ Set.Ioo a b) :
        derivWithin capNats (Set.Ioo a b) s = (F s).rateSlope s := by
      have hd : HasDerivWithinAt capNats ((F s).rateSlope s) (Set.Ioo a b) s :=
        (hDeriv s hs).hasDerivWithinAt
      exact hd.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hs)
    exact hCont.congr (fun s hs => hEq s hs)
  have hq : q ∈ Set.Ioo a b := ⟨haq, hqb⟩
  refine ⟨hCD.contDiffAt (isOpen_Ioo.mem_nhds hq), fun P hP hPopt => ?_⟩
  have hFopt := hOpt q ⟨haq.le, hqb.le⟩
  have hPi := (F q).optimal_pi_eq hq0 hq1 P hFopt.1 hP hFopt.2 hPopt
  have hOut (j : ℕ) : ((F q).atParameter q).outP j = (P.atParameter q).outP j := by
    simp only [DAGFlow.outP, DAGFlow.atParameter, hPi]
  have hMean : ((F q).atParameter q).mean = (P.atParameter q).mean := by
    simp only [DAGFlow.mean, hOut]
  have hRate : ((F q).atParameter q).rate = (P.atParameter q).rate := hFopt.2.trans hPopt.symm
  have hSlope : (F q).rateSlope q = P.rateSlope q := by
    simp only [DAGFlow.rateSlope, DAGFlow.lagrangianColumnSlope, hPi, hOut, hMean, hRate]
  rw [← hSlope]
  exact hDeriv q hq

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``capNats_contDiffAt_and_hasDerivAt
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "capNats_contDiffAt_and_hasDerivAt depends on disallowed axioms: {extra}"
