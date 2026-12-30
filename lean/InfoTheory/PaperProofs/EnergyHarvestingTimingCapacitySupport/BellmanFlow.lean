import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanValue
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementAndAttainment

/-! The slack identity for a finite-mean flow. Absolute summability of the
potential permits cancellation of the incoming and outgoing terms. -/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

variable {q : ℝ}

private lemma DAGFlow.incoming_tsum (F : DAGFlow q) (g : ℕ → ℕ → ℝ) (j : ℕ) :
    (∑' i, F.pi i j * g i j) = ∑ i ∈ Finset.range j, F.pi i j * g i j :=
  tsum_eq_sum (fun i hi => by rw [F.upper i j (by simpa using hi), zero_mul])

private lemma DAGFlow.incoming_summable (F : DAGFlow q) (g : ℕ → ℕ → ℝ) (j : ℕ) :
    Summable (fun i => F.pi i j * g i j) :=
  summable_of_ne_finset_zero (s := Finset.range j)
    (fun i hi => by rw [F.upper i j (by simpa using hi), zero_mul])

private lemma DAGFlow.summable_visit_mul (F : DAGFlow q) {V : ℕ → ℝ}
    (hV : Summable fun i => |V i|) : Summable (fun i => F.rho i * V i) := by
  refine Summable.of_norm_bounded hV (fun i => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (F.rho_nonneg i)]
  exact mul_le_of_le_one_left (abs_nonneg _) (F.rho_le_one i)

set_option maxHeartbeats 500000 in
private lemma DAGFlow.telescope_potential (F : DAGFlow q) {V : ℕ → ℝ}
    (hV : Summable fun i => |V i|) :
    HasSum (fun j => ∑ i ∈ Finset.range j, F.pi i j * (V i - V j)) (V 0) := by
  have hsOut : Summable (fun p : ℕ × ℕ => F.pi p.1 p.2 * V p.1) := by
    have hrows (i : ℕ) : Summable (fun j => F.pi i j * |V i|) :=
      (F.out_sum i).summable.mul_right (|V i|)
    have hsum (i : ℕ) : (∑' j, F.pi i j * |V i|) = F.rho i * |V i| :=
      ((F.out_sum i).mul_right (|V i|)).tsum_eq
    have hvis : Summable (fun i => ∑' j, F.pi i j * |V i|) := by
      simp_rw [hsum]
      exact Summable.of_nonneg_of_le
        (fun i => mul_nonneg (F.rho_nonneg i) (abs_nonneg _))
        (fun i => mul_le_of_le_one_left (abs_nonneg _) (F.rho_le_one i)) hV
    have habs : Summable (fun p : ℕ × ℕ => F.pi p.1 p.2 * |V p.1|) :=
      (summable_prod_of_nonneg (fun (p : ℕ × ℕ) =>
        mul_nonneg (F.nonneg p.1 p.2) (abs_nonneg (V p.1)))).mpr ⟨hrows, hvis⟩
    exact Summable.of_norm_bounded habs (fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (F.nonneg _ _)])
  have hin (j : ℕ) : (∑ i ∈ Finset.range j, F.pi i j * V j) =
      if j = 0 then 0 else F.rho j * V j := by
    cases j with
    | zero => simp
    | succ k => rw [← Finset.sum_mul, F.in_sum (k + 1) (by omega)]; simp
  have hsRows := F.summable_visit_mul hV
  have hsIn : HasSum (fun j => ∑ i ∈ Finset.range j, F.pi i j * V j)
      ((∑' j, F.rho j * V j) - V 0) := by
    have ht : Summable (fun j : ℕ => F.rho (j + 1) * V (j + 1)) :=
      (summable_nat_add_iff (f := fun j : ℕ => F.rho j * V j) 1).mpr hsRows
    have htotal : (∑' j : ℕ, F.rho (j + 1) * V (j + 1)) =
        (∑' j, F.rho j * V j) - V 0 := by
      have h := hsRows.tsum_eq_zero_add
      rw [F.rho_zero, one_mul] at h
      linarith
    have htail := ht.hasSum
    rw [htotal] at htail
    rw [← hasSum_nat_add_iff' 1]
    simpa only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, sub_zero,
      hin, Nat.add_one_ne_zero, ite_false, ite_true, sub_zero] using htail
  have hsOutColumns : HasSum (fun j => ∑ i ∈ Finset.range j, F.pi i j * V i)
      (∑' i, F.rho i * V i) := by
    have hrow (i : ℕ) := (F.out_sum i).mul_right (V i)
    have hprod : (∑' p : ℕ × ℕ, F.pi p.1 p.2 * V p.1) = (∑' i, F.rho i * V i) :=
      (hsOut.tsum_prod' (fun i => (hrow i).summable)).trans
        (tsum_congr fun i => (hrow i).tsum_eq)
    have hmain : HasSum (fun p : ℕ × ℕ => F.pi p.1 p.2 * V p.1)
        (∑' i, F.rho i * V i) := by simpa only [hprod] using hsOut.hasSum
    have hswap : HasSum (fun p : ℕ × ℕ => F.pi p.2 p.1 * V p.2) (∑' i, F.rho i * V i) :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hmain
    refine hswap.prod_fiberwise (fun j => ?_)
    simpa only [F.incoming_tsum (fun i _ => V i) j] using
      (F.incoming_summable (fun i _ => V i) j).hasSum
  convert hsOutColumns.sub hsIn using 1
  · simp only [← Finset.sum_sub_distrib, mul_sub]
  · ring

private lemma flow_cross_summable (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q)
    (hF : F.FiniteMean) {c C₀ : ℝ} {P : DAGFlow q}
    (hz : ∀ j : ℕ, 1 ≤ j → zPotential c P.outP j ≤ C₀) :
    Summable (fun j : ℕ => F.outP j * (-Real.log (P.outP j))) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    ((hF.mul_left c).add ((F.outP_hasSum_one hq0 hq1).summable.mul_left C₀))
  · exact mul_nonneg (F.outP_nonneg hq0 hq1 _) (neg_nonneg.mpr
      (Real.log_nonpos (P.outP_nonneg hq0 hq1 j) ((P.toDistN hq0 hq1).le_one j)))
  · cases j with
    | zero => simp [F.outP_zero]
    | succ j =>
      have hlog : -Real.log (P.outP (j + 1)) ≤ c * ((j + 1 : ℕ) : ℝ) + C₀ := by
        have h := hz (j + 1) (by omega)
        unfold zPotential at h
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog (F.outP_nonneg hq0 hq1 (j + 1))
      nlinarith only [hmul]

private lemma flow_kl_eq (hq0 : 0 < q) (hq1 : q < 1) (F P : DAGFlow q)
    (hF : F.FiniteMean) (hP : ∀ j : ℕ, 1 ≤ j → 0 < P.outP j)
    (hs : Summable (fun j : ℕ => F.outP j * (-Real.log (P.outP j)))) :
    (F.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1) =
      (∑' j, F.outP j * (-Real.log (P.outP j))) - F.margEnt := by
  have hpoint (j : ℕ) :
      bregman (F.outP j) (P.outP j) = F.outP j * (-Real.log (P.outP j)) -
        negMulLog (F.outP j) - F.outP j + P.outP j := by
    by_cases hj : F.outP j = 0
    · simp [hj, bregman, negMulLog]
    · have jpos : 1 ≤ j := by
        by_contra! hn
        have : j = 0 := by omega
        subst j
        exact hj F.outP_zero
      rw [bregman, ite_eq_right hj, Real.log_div hj (hP j jpos).ne']
      unfold negMulLog
      ring
  change (∑' j, bregman (F.outP j) (P.outP j)) = _
  simp_rw [hpoint]
  have hH : Summable (fun j => negMulLog (F.outP j)) :=
    (F.toDistN hq0 hq1).summable_entropy hF
  have hx := F.outP_hasSum_one hq0 hq1
  have hy := P.outP_hasSum_one hq0 hq1
  exact (((hs.hasSum.sub hH.hasSum).sub hx).add hy).tsum_eq.trans (by
    unfold DAGFlow.margEnt
    ring)

/-- Expanded slack identity with the source potential shown explicitly.
The edge sum is absolutely convergent. -/
theorem flow_hasSum_slack (hq0 : 0 < q) (hq1 : q < 1)
    (F P : DAGFlow q) (hF : F.FiniteMean) (hp : ∀ j : ℕ, 1 ≤ j → 0 < P.outP j)
    {V : ℕ → ℝ} (hV : Summable fun i => |V i|) {c C₀ : ℝ}
    (hz : ∀ j : ℕ, 1 ≤ j → zPotential c P.outP j ≤ C₀) :
    HasSum (fun j => ∑ i ∈ Finset.range j, F.pi i j * edgeSlack q V (zPotential c P.outP) i j)
      (V 0 + c * F.mean - F.mutualInfo - (F.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1)) := by
  have hcross := flow_cross_summable hq0 hq1 F hF hz
  have hkl := flow_kl_eq hq0 hq1 F P hF hp hcross
  have hce := F.condEnt_summable hq0 hq1 hF
  have hs := ((F.telescope_potential hV).add hce.hasSum).sub
    (hcross.hasSum.sub (hF.mul_left c).hasSum)
  convert hs using 1
  · ext j
    change _ = _ + _ - (F.outP j * (-Real.log (P.outP j)) - c * ((j : ℝ) * F.outP j))
    rw [show F.outP j = ∑ i ∈ Finset.range j, F.pi i j * edgeWeight q i j by rfl]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold edgeSlack branchF zPotential negMulLog edgeWeight
    ring
  · rw [hkl]
    unfold DAGFlow.mutualInfo DAGFlow.mean DAGFlow.condEnt
    rw [tsum_mul_left]
    ring

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for result in [``proposition2_attainment_of_exists, ``flow_hasSum_slack] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
