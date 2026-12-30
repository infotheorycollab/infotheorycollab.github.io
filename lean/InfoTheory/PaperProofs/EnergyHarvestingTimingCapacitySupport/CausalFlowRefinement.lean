import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalOutput
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowEntropyComparison
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.EarliestFirst

/-! A countable causal timing strategy admits a unit flow with the same
output distribution and at least as much mutual information. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private lemma weighted_summable {a f : ℕ → ℝ} (ha : Summable a) (ha0 : ∀ u, 0 ≤ a u)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) : Summable (fun u => a u * f u) :=
  ha.of_nonneg_of_le (fun u => mul_nonneg (ha0 u) (hf0 u))
    (fun u => mul_le_of_le_one_right (ha0 u) (hf1 u))

private lemma DAGFlow.edge_le_one {q : ℝ} (F : DAGFlow q) (i j : ℕ) : F.pi i j ≤ 1 := by
  have h := (F.out_sum i).summable.le_tsum j (fun k _ => F.nonneg i k)
  rw [(F.out_sum i).tsum_eq] at h
  exact h.trans (F.rho_le_one i)

private lemma weighted_edge_summable {q : ℝ} (a : ℕ → ℝ) (ha : HasSum a 1)
    (ha0 : ∀ u, 0 ≤ a u) (F : ℕ → DAGFlow q) (i j : ℕ) :
    Summable (fun u => a u * (F u).pi i j) :=
  weighted_summable ha.summable ha0 (fun u => (F u).nonneg i j) (fun u => (F u).edge_le_one i j)

/-- The weighted mixture of unit flows, with countably many summable weights. -/
def DAGFlow.countableMix {q : ℝ} (a : ℕ → ℝ) (ha : HasSum a 1)
    (ha0 : ∀ u, 0 ≤ a u) (F : ℕ → DAGFlow q) : DAGFlow q where
  pi i j := ∑' u, a u * (F u).pi i j
  rho i := ∑' u, a u * (F u).rho i
  nonneg i j := tsum_nonneg (fun u => mul_nonneg (ha0 u) ((F u).nonneg i j))
  upper i j hij := by simp only [DAGFlow.upper _ i j hij, mul_zero, tsum_zero]
  rho_zero := by simpa only [DAGFlow.rho_zero, mul_one] using ha.tsum_eq
  out_sum i := by
    have hrow (u : ℕ) := ((F u).out_sum i).mul_left (a u)
    have hrowEq (u : ℕ) : (∑' j, a u * (F u).pi i j) = a u * (F u).rho i :=
      (hrow u).tsum_eq
    have hrho : Summable (fun u => a u * (F u).rho i) :=
      weighted_summable ha.summable ha0 (fun u => (F u).rho_nonneg i) (fun u => (F u).rho_le_one i)
    have hs : Summable (fun p : ℕ × ℕ => a p.1 * (F p.1).pi i p.2) :=
      (summable_prod_of_nonneg (fun p => mul_nonneg (ha0 p.1) ((F p.1).nonneg i p.2))).2
        ⟨fun u => (hrow u).summable, by simpa only [hrowEq] using hrho⟩
    have hsum := hs.prod_symm.prod
    have heq : (∑' j, ∑' u, a u * (F u).pi i j) = ∑' u, a u * (F u).rho i :=
      hs.tsum_comm.trans (tsum_congr hrowEq)
    have hresult := hsum.hasSum
    change HasSum (fun j => ∑' u, a u * (F u).pi i j)
      (∑' j, ∑' u, a u * (F u).pi i j) at hresult
    rwa [heq] at hresult
  in_sum j hj := by
    rw [← Summable.tsum_finsetSum (fun i _ => weighted_edge_summable a ha ha0 F i j)]
    exact tsum_congr (fun u => by rw [← Finset.mul_sum, (F u).in_sum j hj])

theorem DAGFlow.countableMix_column {q : ℝ} (a : ℕ → ℝ) (ha : HasSum a 1)
    (ha0 : ∀ u, 0 ≤ a u) (F : ℕ → DAGFlow q) (A : ℕ → ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ Finset.range j, (countableMix a ha ha0 F).pi i j * A i j) =
      ∑' u, a u * (∑ i ∈ Finset.range j, (F u).pi i j * A i j) := by
  change (∑ i ∈ Finset.range j, (∑' u, a u * (F u).pi i j) * A i j) = _
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun i _ => (weighted_edge_summable a ha ha0 F i j).mul_right (A i j))]
  exact tsum_congr (fun u => by simp_rw [mul_assoc, Finset.mul_sum])

namespace DiscreteStrategy

variable {q : ℝ}

private def refinementRow (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) (u : ℕ) :
    DAGFlow q :=
  efFlow hq0 hq1 (D.conditionalDist hq0 hq1 u) (D.conditionalDist_feasible hq0 hq1 u)

private lemma refinementRow_outP (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1)
    (u t : ℕ) : (D.refinementRow hq0 hq1 u).outP t = D.condOut u t :=
  efFlow_outP hq0 hq1 _ _ t

/-- The unit flow obtained by refining each causal conditional output. -/
def refinementFlow (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) : DAGFlow q :=
  DAGFlow.countableMix D.prob D.prob_hasSum D.prob_nonneg (D.refinementRow hq0 hq1)

theorem refinementFlow_outP (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) (t : ℕ) :
    (D.refinementFlow hq0 hq1).outP t = D.outP t := by
  unfold refinementFlow DAGFlow.outP
  rw [DAGFlow.countableMix_column]
  exact tsum_congr (fun u => congrArg (D.prob u * ·) (D.refinementRow_outP hq0 hq1 u t))

theorem refinementFlow_finiteMean (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) :
    (D.refinementFlow hq0 hq1).FiniteMean := by
  simpa only [DAGFlow.FiniteMean, D.refinementFlow_outP hq0 hq1, DiscreteStrategy.outP] using D.finiteMean

private lemma momentProduct_summable (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun p : ℕ × ℕ => (p.2 : ℝ) * (D.prob p.1 * D.condOut p.1 p.2)) := by
  let f (p : ℕ × ℕ) := (p.1 : ℝ) * (D.prob p.2 * D.condOut p.2 p.1)
  have hrow (t : ℕ) : Summable (fun u => f (t, u)) :=
    (D.prob_mul_condOut_summable hq0 hq1 t).mul_left (t : ℝ)
  have hsum : Summable (fun t => ∑' u, f (t, u)) := by
    simpa only [f, tsum_mul_left] using D.finiteMean
  have hnonneg (p : ℕ × ℕ) : 0 ≤ f p :=
    mul_nonneg (Nat.cast_nonneg p.1)
      (mul_nonneg (D.prob_nonneg p.2) ((D.conditionalDist hq0 hq1 p.2).nonneg p.1))
  have hs : Summable f := (summable_prod_of_nonneg hnonneg).mpr ⟨hrow, hsum⟩
  exact hs.prod_symm

private lemma entropyProduct_summable (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun p : ℕ × ℕ => D.prob p.1 * negMulLog (D.condOut p.1 p.2)) := by
  let e (u t : ℕ) := D.prob u * negMulLog (D.condOut u t)
  have he0 (u t : ℕ) : 0 ≤ e u t := mul_nonneg (D.prob_nonneg u)
    (negMulLog_nonneg ((D.conditionalDist hq0 hq1 u).nonneg t) ((D.conditionalDist hq0 hq1 u).le_one t))
  have hrow (u : ℕ) : Summable (e u) := by
    by_cases h : D.prob u = 0
    · simp [e, h]
    · have hu : 0 < D.prob u := lt_of_le_of_ne (D.prob_nonneg u) (Ne.symm h)
      have hs : Summable (fun t : ℕ => negMulLog (D.condOut u t)) :=
        (D.conditionalDist hq0 hq1 u).summable_entropy (D.conditionalDist_finiteMean hq0 hq1 u hu)
      exact hs.mul_left (D.prob u)
  let m (u t : ℕ) := (t : ℝ) * (D.prob u * D.condOut u t)
  have hMoment : Summable (fun u => Real.log 2 * ∑' t, m u t) :=
    (D.momentProduct_summable hq0 hq1).prod.mul_left (Real.log 2)
  have hBound (u : ℕ) : (∑' t, e u t) ≤ Real.log 2 * ∑' t, m u t := by
    by_cases h : D.prob u = 0
    · simp [e, m, h]
    · have hu : 0 < D.prob u := lt_of_le_of_ne (D.prob_nonneg u) (Ne.symm h)
      have hb := (D.conditionalDist hq0 hq1 u).entropy_le_log2_mul_mean
        (D.conditionalDist_finiteMean hq0 hq1 u hu)
      have hm (t : ℕ) : m u t = D.prob u * ((t : ℝ) * D.condOut u t) := by
        dsimp [m]
        ring
      simp_rw [e, hm, tsum_mul_left]
      rw [mul_left_comm (Real.log 2)]
      exact mul_le_mul_of_nonneg_left hb (D.prob_nonneg u)
  have hsum : Summable (fun u => ∑' t, e u t) :=
    hMoment.of_nonneg_of_le (fun u => tsum_nonneg (he0 u)) hBound
  exact (summable_prod_of_nonneg (fun p => he0 p.1 p.2)).mpr ⟨hrow, hsum⟩

private lemma refinementFlow_condEnt_le (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) :
    (D.refinementFlow hq0 hq1).condEnt ≤ ∑' u, D.prob u * (∑' t, negMulLog (D.condOut u t)) := by
  let R := D.refinementRow hq0 hq1
  let F := D.refinementFlow hq0 hq1
  let e (u t : ℕ) := D.prob u * negMulLog (D.condOut u t)
  let A (i j : ℕ) := negMulLog (edgeWeight q i j)
  let c (u t : ℕ) := D.prob u * (∑ i ∈ Finset.range t, (R u).pi i t * A i t)
  have hc0 (u t : ℕ) : 0 ≤ c u t := by
    refine mul_nonneg (D.prob_nonneg u) (Finset.sum_nonneg (fun i hi => ?_))
    exact mul_nonneg ((R u).nonneg i t)
      (negMulLog_nonneg (edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hi)).le
        (edgeWeight_lt_one hq0 hq1 (Finset.mem_range.mp hi)).le)
  have hce (u t : ℕ) : c u t ≤ e u t := by
    apply mul_le_mul_of_nonneg_left _ (D.prob_nonneg u)
    rw [← D.refinementRow_outP hq0 hq1 u t]
    exact (R u).condEnt_column_le_margEnt hq0 hq1 t
  have heProd : Summable (fun p : ℕ × ℕ => e p.1 p.2) := D.entropyProduct_summable hq0 hq1
  have hcProd : Summable (fun p : ℕ × ℕ => c p.1 p.2) :=
    heProd.of_nonneg_of_le (fun p => hc0 p.1 p.2) (fun p => hce p.1 p.2)
  have hcol (t : ℕ) : (∑ i ∈ Finset.range t, F.pi i t * A i t) = ∑' u, c u t :=
    DAGFlow.countableMix_column D.prob D.prob_hasSum D.prob_nonneg R A t
  have hsum : (∑' u, ∑' t, c u t) ≤ ∑' u, ∑' t, e u t :=
    hcProd.prod.tsum_le_tsum
      (fun u => (hcProd.prod_factor u).tsum_le_tsum (hce u) (heProd.prod_factor u)) heProd.prod
  change (∑' t, ∑ i ∈ Finset.range t, F.pi i t * A i t) ≤ _
  simp_rw [hcol]
  rw [hcProd.tsum_comm]
  simpa only [e, tsum_mul_left] using hsum

/-- Refinement preserves the timing mean and cannot increase the conditional
entropy. This proves the causal-to-flow rate inequality. -/
theorem refinementFlow_mutualInfo (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) :
    D.mutualInfo ≤ (D.refinementFlow hq0 hq1).mutualInfo := by
  unfold DiscreteStrategy.mutualInfo DAGFlow.mutualInfo DAGFlow.margEnt
  simp_rw [D.refinementFlow_outP hq0 hq1]
  exact sub_le_sub_left (D.refinementFlow_condEnt_le hq0 hq1) _

theorem rate_le_flowCapacity (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) :
    D.rate ≤ capNats q := by
  let F := D.refinementFlow hq0 hq1
  have hF := D.refinementFlow_finiteMean hq0 hq1
  have hmean : F.mean = D.meanT := by
    simp only [F, DAGFlow.mean, DiscreteStrategy.meanT, D.refinementFlow_outP hq0 hq1]
  have hpos : 0 < F.mean := lt_of_lt_of_le zero_lt_one ((F.toDistN hq0 hq1).mean_ge_one hF)
  have h₁ : D.rate ≤ F.rate := by
    unfold DiscreteStrategy.rate DAGFlow.rate
    rw [← hmean]
    exact div_le_div_of_nonneg_right (D.refinementFlow_mutualInfo hq0 hq1) hpos.le
  exact h₁.trans ((div_le_iff₀ hpos).2 (sub_nonpos.mp (lagrangian_nonpos hq0 hq1 F hF)))

end DiscreteStrategy

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DiscreteStrategy.refinementFlow_mutualInfo, ``DiscreteStrategy.rate_le_flowCapacity] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
