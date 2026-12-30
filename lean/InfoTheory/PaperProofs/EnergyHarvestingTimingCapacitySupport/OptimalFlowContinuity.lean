import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowRateLimits
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowCompactness
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.OptimalFlowUniqueness

/-! Bounded-mean compactness and uniqueness identify every subsequential
limit of the optimizing edge flows as the flow at the limiting parameter. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Every finite-mean flow achieves a rate at most the timing capacity. -/
theorem DAGFlow.rate_le_capNats {q : ℝ} (D : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1) (hD : D.FiniteMean) : D.rate ≤ capNats q :=
  (div_le_iff₀ (zero_lt_one.trans_le ((D.toDistN hq0 hq1).mean_ge_one hD))).mpr
    (sub_nonpos.mp (lagrangian_nonpos hq0 hq1 D hD))

/-- If optimizing flows evaluated on a common compact neighborhood have
the two local output bounds of Lemma 2, their edge probabilities converge
coordinatewise along any convergent sequence of arrival parameters. -/
theorem tendsto_optimal_flow_edges {a b q K B d : ℝ} (ha : 0 < a) (hb : b < 1)
    (hq : q ∈ Set.Icc a b) (hK : 0 < K) (hd : 0 < d)
    (F : ℝ → DAGFlow q)
    (hOpt : ∀ s ∈ Set.Icc a b, ((F s).atParameter s).FiniteMean ∧
      ((F s).atParameter s).rate = capNats s)
    (hLocal : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ j : ℕ, 1 ≤ j →
      K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ ((F s).atParameter t).outP j ∧
        ((F s).atParameter t).outP j ≤ K * Real.exp (-d * (j : ℝ)))
    {param : ℕ → ℝ} (hParam : Tendsto param atTop (𝓝 q))
    (hParamMem : ∀ n, param n ∈ Set.Icc a b) :
    ∀ i j, Tendsto (fun n => (F (param n)).pi i j) atTop (𝓝 ((F q).pi i j)) := by
  have hq0 := ha.trans_le hq.1
  have hq1 := hq.2.trans_lt hb
  have hRef (s : ℝ) (hs : s ∈ Set.Icc a b) :
      (F s).FiniteMean ∧ (F s).mean ≤ K * ∑' j : ℕ, (j : ℝ) * Real.exp (-d * (j : ℝ)) :=
    (F s).finiteMean_of_exponential_bound hq0 hq1 hd (fun j hj => (hLocal s hs q hq j hj).2)
  have hFq : (F q).FiniteMean := (hRef q hq).1
  have hFqOpt : (F q).rate = capNats q := (hOpt q hq).2
  have hExtract (k : ℕ → ℕ) (hk : StrictMono k) :
      ∃ r : ℕ → ℕ, ∀ i j,
        Tendsto (fun n => (F (param (k (r n)))).pi i j) atTop (𝓝 ((F q).pi i j)) := by
    obtain ⟨P, r, hr, hEdge, hOut⟩ := DAGFlow.exists_subsequence_of_bounded_mean hq0 hq1
      (fun n => F (param (k n))) (fun n => (hRef _ (hParamMem (k n))).1) _
      (fun n => (hRef _ (hParamMem (k n))).2)
    let s (n : ℕ) := param (k (r n))
    have hs : Tendsto s atTop (𝓝 q) := hParam.comp (hk.tendsto_atTop.comp hr.tendsto_atTop)
    have hsMem (n : ℕ) : s n ∈ Set.Icc a b := hParamMem (k (r n))
    have hPBound (j : ℕ) (hj : 1 ≤ j) : P.outP j ≤ K * Real.exp (-d * (j : ℝ)) :=
      le_of_tendsto (hOut j) (Eventually.of_forall (fun n => (hLocal _ (hsMem n) q hq j hj).2))
    have hPFin := (P.finiteMean_of_exponential_bound hq0 hq1 hd hPBound).1
    have hRate := DAGFlow.tendsto_rate_of_local_output_bounds ha hb hq.1 hq.2 hs hEdge hPFin hK hd
      (Eventually.of_forall (fun n => ⟨(hsMem n).1, (hsMem n).2,
        hLocal (s n) (hsMem n) (s n) (hsMem n)⟩))
    have hRateFixed := DAGFlow.tendsto_rate_of_local_output_bounds ha hb hq.1 hq.2 hs
      (F := fun _ => F q) (P := F q) (fun _ _ => tendsto_const_nhds) hFq hK hd
      (Eventually.of_forall (fun n => ⟨(hsMem n).1, (hsMem n).2, hLocal q hq (s n) (hsMem n)⟩))
    have hComp (n : ℕ) : ((F q).atParameter (s n)).rate ≤ ((F (s n)).atParameter (s n)).rate := by
      rw [(hOpt _ (hsMem n)).2]
      have hs0 := ha.trans_le (hsMem n).1
      have hs1 := (hsMem n).2.trans_lt hb
      exact ((F q).atParameter (s n)).rate_le_capNats hs0 hs1 (((F q).atParameter (s n)).finiteMean_of_exponential_bound
        hs0 hs1 hd (fun j hj => (hLocal _ hq _ (hsMem n) j hj).2)).1
    have hPLower : (F q).rate ≤ P.rate :=
      le_of_tendsto_of_tendsto hRateFixed hRate (Eventually.of_forall hComp)
    rw [hFqOpt] at hPLower
    have hPOpt : P.rate = capNats q :=
      le_antisymm (P.rate_le_capNats hq0 hq1 hPFin) hPLower
    have hEq := P.optimal_pi_eq hq0 hq1 (F q) hPFin hFq hPOpt hFqOpt
    exact ⟨r, fun i j => hEq i j ▸ hEdge i j⟩
  intro i j
  by_contra h
  obtain ⟨S, hS, hBad⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨k, hk, hkBad⟩ := extraction_of_frequently_atTop hBad
  obtain ⟨r, hr⟩ := hExtract k hk
  have hMem := (hr i j).eventually hS
  have hNot : ∀ᶠ n in atTop, (F (param (k (r n)))).pi i j ∉ S :=
    Eventually.of_forall (fun n => hkBad (r n))
  obtain ⟨_, hGood, hBad⟩ := (hMem.and hNot).exists
  exact hBad hGood


/-- On an interval of interior arrival parameters, select an optimal flow
at each point and view all of the selections at one reference parameter. -/
theorem exists_local_optimizer_flows (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ F : ℝ → DAGFlow q, ∀ s ∈ Set.Icc a b, ((F s).atParameter s).FiniteMean ∧
      ((F s).atParameter s).rate = capNats s := by
  classical
  have h (s : ℝ) (hs : s ∈ Set.Icc a b) : ∃ P : DAGFlow s,
      P.FiniteMean ∧ lagrangian s P = 0 :=
    capNats_attained_flow (ha.trans_le hs.1) (hs.2.trans_lt hb)
  choose P hP hObj using h
  let F (s : ℝ) : DAGFlow q := if hs : s ∈ Set.Icc a b then
    (P s hs).atParameter q else parityFlow q
  refine ⟨F, fun s hs => ?_⟩
  have heq : (F s).atParameter s = P s hs := by
    simpa only [F, dite_eq_left hs] using
      (show ((P s hs).atParameter q).atParameter s = P s hs from rfl)
  rw [heq]
  have hm := zero_lt_one.trans_le (((P s hs).toDistN (ha.trans_le hs.1)
    (hs.2.trans_lt hb)).mean_ge_one (hP s hs))
  exact ⟨hP s hs, (div_eq_iff hm.ne').mpr (sub_eq_zero.mp (hObj s hs))⟩

/-- The edge coordinates of a local choice of optimal flows are continuous
throughout the interior of the neighborhood. -/
theorem continuousAt_optimal_flow_edges {a b q₀ s K B d : ℝ}
    (ha : 0 < a) (hb : b < 1) (hs : s ∈ Set.Ioo a b) (hK : 0 < K) (hd : 0 < d)
    (F : ℝ → DAGFlow q₀)
    (hOpt : ∀ t ∈ Set.Icc a b, ((F t).atParameter t).FiniteMean ∧
      ((F t).atParameter t).rate = capNats t)
    (hLocal : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc a b, ∀ j : ℕ, 1 ≤ j →
      K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ ((F t).atParameter u).outP j ∧
        ((F t).atParameter u).outP j ≤ K * Real.exp (-d * (j : ℝ))) (i j : ℕ) :
    ContinuousAt (fun t => (F t).pi i j) s := by
  classical
  change Tendsto (fun t => (F t).pi i j) (𝓝 s) (𝓝 ((F s).pi i j))
  rw [tendsto_nhds_iff_seq_tendsto]
  intro seq hSeq
  have hs' : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le⟩
  have hSeqMem : ∀ᶠ n in atTop, seq n ∈ Set.Icc a b :=
    hSeq.eventually (Icc_mem_nhds hs.1 hs.2)
  let t (n : ℕ) := if seq n ∈ Set.Icc a b then seq n else s
  have hMem (n : ℕ) : t n ∈ Set.Icc a b := by
    by_cases h : seq n ∈ Set.Icc a b
    · simpa only [t, ite_eq_left h] using h
    · simpa only [t, ite_eq_right h] using hs'
  have hEq : t =ᶠ[atTop] seq := hSeqMem.mono (fun _ hn => ite_eq_left hn)
  have ht : Tendsto t atTop (𝓝 s) := hSeq.congr' hEq.symm
  let G (u : ℝ) := (F u).atParameter s
  have h := tendsto_optimal_flow_edges ha hb hs' hK hd G hOpt hLocal ht hMem i j
  apply h.congr'
  filter_upwards [hEq] with n hn
  change (F (t n)).pi i j = (F (seq n)).pi i j
  rw [hn]

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DAGFlow.rate_le_capNats, ``tendsto_optimal_flow_edges, ``exists_local_optimizer_flows,
      ``continuousAt_optimal_flow_edges] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
