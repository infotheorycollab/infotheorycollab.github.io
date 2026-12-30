import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanOptimality
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanInterpolation
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowAttainment
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.OutputTails

/-! The capacity-attaining output law and its Bellman potential. The
continuation-value, convex interpolation, and crossing statements use the
actual supremum over finite-mean continuations. -/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

variable {q : ℝ}

/-- The normalized upper bound in Proposition 2(4) controls all positive-slot potentials. -/
lemma zPotential_bounded_of_estimate (hq0 : 0 < q) (hq1 : q < 1) {c : ℝ} (p : ℕ → ℝ)
    (hzt : ∀ t, 1 ≤ t →
      (1 - xGrid q t) * zPotential c p t ≤
        binEnt (xGrid q t) + xGrid q t * geomEnt q + c * xGrid q t * ((t : ℝ) + 1 / q)) :
    ∃ C₀ : ℝ, ∀ t, 1 ≤ t → zPotential c p t ≤ C₀ := by
  have hx : Tendsto (xGrid q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hbin : Continuous binEnt := by
    unfold binEnt negMulLog
    exact Real.continuous_mul_log.neg.add
      ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg)
  have hbt : Tendsto (fun j => binEnt (xGrid q j)) atTop (𝓝 0) := by
    have h : Tendsto (fun j => binEnt (xGrid q j)) atTop (𝓝 (binEnt 0)) :=
      (hbin.tendsto 0).comp hx
    simpa only [binEnt, sub_zero, negMulLog_zero, negMulLog_one, zero_add] using h
  have htx : Tendsto (fun j : ℕ => (j : ℝ) * xGrid q j) atTop (𝓝 0) := by
    simpa [xGrid] using tendsto_pow_const_mul_const_pow_of_lt_one 1
      (by linarith : 0 ≤ 1 - q) (by linarith : 1 - q < 1)
  let U := fun j : ℕ =>
    (binEnt (xGrid q j) + xGrid q j * geomEnt q + c * xGrid q j * ((j : ℝ) + 1 / q)) /
      (1 - xGrid q j)
  have hnum : Tendsto (fun j : ℕ =>
      binEnt (xGrid q j) + xGrid q j * geomEnt q + c * xGrid q j * ((j : ℝ) + 1 / q))
      atTop (𝓝 0) := by
    have h := ((hbt.add (hx.mul_const (geomEnt q))).add (htx.const_mul c)).add
      (hx.const_mul (c / q))
    convert h using 1
    · ext j
      ring
    · ring
  have hden : Tendsto (fun j : ℕ => 1 - xGrid q j) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hx
  have hU : Tendsto U atTop (𝓝 0) := by
    have h : Tendsto U atTop (𝓝 ((0 : ℝ) / 1)) := hnum.div hden one_ne_zero
    simpa only [zero_div] using h
  obtain ⟨C₀, hC₀⟩ := hU.bddAbove_range
  refine ⟨C₀, fun t ht => ?_⟩
  have hxlt : xGrid q t < 1 := by
    simpa only [xGrid, pow_zero] using xGrid_strictAnti hq0 hq1 (show 0 < t by omega)
  exact ((le_div_iff₀' (sub_pos.mpr hxlt)).mpr (hzt t ht)).trans (hC₀ ⟨t, rfl⟩)

/-- Lemma 1 for the capacity problem on finite-mean timing flows. -/
theorem lemma1_optimal_bellman_potential (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ P : DAGFlow q, P.FiniteMean ∧ lagrangian q P = 0 ∧
      (∀ F : DAGFlow q, F.FiniteMean → lagrangian q F = 0 → ∀ t, F.outP t = P.outP t) ∧
      (∀ t, 1 ≤ t → 0 < P.outP t) ∧
      (∀ t, 1 ≤ t → (1 - xGrid q t) * zPotential (capNats q) P.outP t ≤
        binEnt (xGrid q t) + xGrid q t * geomEnt q + capNats q * xGrid q t * ((t : ℝ) + 1 / q)) ∧
      limsup (zPotential (capNats q) P.outP) atTop ≤ 0 ∧
      capNats q < Real.log 2 ∧
      let z := zPotential (capNats q) P.outP
      let V := bellmanV q z
      (∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, |V i| ≤ K * ((1 : ℝ) + i) * xGrid q i) ∧
      V 0 = 0 ∧
      (∀ i, V i = sSup {v : ℝ | ∃ j : ℕ, i < j ∧ v = branchF q V z j (xGrid q i)}) ∧
      (∀ i j, i < j → 0 ≤ edgeSlack q V z i j) ∧
      (∀ F : DAGFlow q, F.FiniteMean →
        HasSum (fun j => ∑ i ∈ Finset.range j, F.pi i j * edgeSlack q V z i j)
          (capNats q * F.mean - F.mutualInfo - (F.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1))) ∧
      (∀ F : DAGFlow q, F.FiniteMean → lagrangian q F = 0 →
        ∀ i j, i < j → 0 < F.pi i j → edgeSlack q V z i j = 0) ∧
      (∀ i, ∃ j, i < j ∧ edgeSlack q V z i j = 0) ∧
      (ConvexOn ℝ (Set.Ioc 0 1) (phiInterpolation q V) ∧
        ∀ i : ℕ, Set.EqOn (phiInterpolation q V) (phiLine q V i)
          (Set.Icc (xGrid q (i + 1)) (xGrid q i))) ∧
      (∀ h j k, h < j → j < k → aParam q ≤ secantSlope q V h j - secantSlope q V j k) ∧
      (∀ i h j k, i < h → h < j → j < k → tauMargin q j <
        max (edgeSlack q V z i k) (edgeSlack q V z h j)) := by
  obtain ⟨⟨_, hclt⟩, P, hP, hopt, huniq, hp, hvar, hzt, hlim⟩ :=
    proposition2_attainment_of_exists hq0 hq1 (capNats_attained_flow hq0 hq1)
  obtain ⟨hbdd, hroot, hrec, hs, hsum, ht, hto⟩ := lemma1_bellman_value_at_optimum
    hq0 hq1 P hP hopt hp (zPotential_bounded_of_estimate hq0 hq1 P.outP hzt) hvar
  let z := zPotential (capNats q) P.outP
  let V := bellmanV q z
  have ht' (i : ℕ) (_ : 1 ≤ i) : ∃ j, i < j ∧ edgeSlack q V z i j = 0 := hto i
  exact ⟨P, hP, hopt, huniq, hp, hzt, hlim, hclt, hbdd, hroot, hrec, hs, hsum, ht, hto,
    phiInterpolation_convex hq0 hq1 V z hs ht',
    fun _ _ _ hhj hjk => lemma1_secant_jump hq0 hq1 V z hs ht' hhj hjk,
    fun _ _ _ _ hih hhj hjk => lemma1_crossing_margin hq0 hq1 V z hs hih hhj hjk
      (lemma1_secant_jump hq0 hq1 V z hs ht' hhj hjk)⟩

/-- Theorem 3 for the unique optimal output law of the timing-flow problem. -/
theorem theorem3_optimal_output_tails (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ P : DAGFlow q, P.FiniteMean ∧ lagrangian q P = 0 ∧
      (∀ F : DAGFlow q, F.FiniteMean → lagrangian q F = 0 → ∀ t, F.outP t = P.outP t) ∧
      (1 / 2 ≤ q → capNats q < aParam q) ∧
      (capNats q < aParam q →
        ∃ (A C : ℝ) (t₀ : ℕ), 1 ≤ A ∧ 0 < C ∧
          ∀ t : ℕ, t₀ ≤ t →
            A * Real.exp (-capNats q * (t : ℝ)) *
              (1 - C * (t : ℝ) * Real.exp (-(aParam q - capNats q) * (t : ℝ))) ≤ P.outP t ∧
            P.outP t < A * Real.exp (-capNats q * (t : ℝ))) ∧
      (capNats q = aParam q →
        ∃ b₀ B₀ : ℝ, 0 < b₀ ∧ b₀ ≤ B₀ ∧
          ∀ t : ℕ, 2 ≤ t →
            b₀ * xGrid q t ≤ P.outP t ∧ P.outP t ≤ B₀ * (t : ℝ) * Real.log ((t : ℝ) + 1) * xGrid q t) ∧
      (aParam q < capNats q →
        ∃ b₀ B₀ : ℝ, 0 < b₀ ∧ b₀ ≤ B₀ ∧
          ∀ t : ℕ, 1 ≤ t → b₀ * xGrid q t ≤ P.outP t ∧ P.outP t ≤ B₀ * xGrid q t) := by
  obtain ⟨P, hP, ho, huniq, hp, hz, hlim, hclt, _, _, _, hs, _, ht, _, _, _, _⟩ :=
    lemma1_optimal_bellman_potential hq0 hq1
  exact ⟨P, hP, ho, huniq, theorem3_three_regime_output_tails hq0 hq1 P _ hp hz hlim hs
    (ht P hP ho) (fun i _ => P.exists_outgoing_of_full_support hq0 hq1 hp i) hclt⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for result in [``capNats_attained_flow, ``flow_hasSum_slack,
      ``lemma1_optimal_bellman_potential, ``theorem3_optimal_output_tails] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
