import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementAndAttainment
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences

/-! Coordinatewise compactness for a sequence of unit DAG flows with bounded
output means. The mean bound prevents loss of mass to arbitrarily late
destinations in any fixed row. -/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

variable {q : ℝ}

private lemma DAGFlow.pi_le_one (F : DAGFlow q) (i j : ℕ) : F.pi i j ≤ 1 := by
  have h := (F.out_sum i).summable.le_tsum j (fun k _ => F.nonneg i k)
  rw [(F.out_sum i).tsum_eq] at h
  exact h.trans (F.rho_le_one i)

private lemma edgeWeight_ge_source (hq0 : 0 < q) (hq1 : q < 1)
    {i j : ℕ} (hij : i < j) : q * xGrid q i ≤ edgeWeight q i j := by
  have hx : xGrid q j ≤ xGrid q (i + 1) := (xGrid_strictAnti hq0 hq1).antitone (by omega)
  calc
    q * xGrid q i = xGrid q i - xGrid q (i + 1) := by unfold xGrid; rw [pow_succ]; ring
    _ ≤ edgeWeight q i j := sub_le_sub_left hx _

private lemma DAGFlow.row_tail_bound (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q)
    (hF : F.FiniteMean) (i : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    F.rho i - ∑ j ∈ Finset.range N, F.pi i j ≤ F.mean / ((N : ℝ) * (q * xGrid q i)) := by
  let K := (N : ℝ) * (q * xGrid q i)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK : 0 < K := mul_pos hNpos (mul_pos hq0 (xGrid_pos hq1 i))
  have hrow := (F.out_sum i).summable
  have hmean := (summable_nat_add_iff N).mpr hF
  have htail (k : ℕ) : K * F.pi i (k + N) ≤ ((k + N : ℕ) : ℝ) * F.outP (k + N) := by
    by_cases h : i < k + N
    · have hout : F.pi i (k + N) * edgeWeight q i (k + N) ≤ F.outP (k + N) :=
        Finset.single_le_sum
          (fun l hl => mul_nonneg (F.nonneg l _) (edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hl)).le)
          (Finset.mem_range.mpr h)
      have hs := mul_le_mul_of_nonneg_left (edgeWeight_ge_source hq0 hq1 h) (F.nonneg i (k + N))
      have h := hs.trans hout
      calc
        _ = (N : ℝ) * (F.pi i (k + N) * (q * xGrid q i)) := by dsimp [K]; ring
        _ ≤ (N : ℝ) * F.outP (k + N) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left N k)
          (F.outP_nonneg hq0 hq1 _)
    · rw [F.upper i _ (by omega), mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (F.outP_nonneg hq0 hq1 _)
  have hsum := (((summable_nat_add_iff N).mpr hrow).mul_left K).tsum_le_tsum htail hmean
  rw [tsum_mul_left] at hsum
  have hsplit := hrow.sum_add_tsum_nat_add N
  rw [(F.out_sum i).tsum_eq] at hsplit
  have hmsplit := hF.sum_add_tsum_nat_add N
  have hm : (∑' k, ((k + N : ℕ) : ℝ) * F.outP (k + N)) ≤ F.mean := by
    have hp : 0 ≤ ∑ j ∈ Finset.range N, (j : ℝ) * F.outP j :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (F.outP_nonneg hq0 hq1 _))
    change _ + _ = F.mean at hmsplit
    linarith
  change _ ≤ F.mean / K
  apply (le_div_iff₀ hK).mpr
  rw [mul_comm]
  nlinarith [hsum.trans hm]

/-- A bounded-mean sequence has a subsequence converging on every edge to a
unit flow. Its output coordinates, which are finite column sums, also converge. -/
theorem DAGFlow.exists_subsequence_of_bounded_mean (hq0 : 0 < q) (hq1 : q < 1)
    (F : ℕ → DAGFlow q) (hF : ∀ n, (F n).FiniteMean) (M : ℝ)
    (hM : ∀ n, (F n).mean ≤ M) :
    ∃ P : DAGFlow q, ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ i j, Tendsto (fun n => (F (f n)).pi i j) atTop (𝓝 (P.pi i j))) ∧
      ∀ j, Tendsto (fun n => (F (f n)).outP j) atTop (𝓝 (P.outP j)) := by
  let B := Set.pi Set.univ (fun _ : ℕ × ℕ => Set.Icc (0 : ℝ) 1)
  let seq (n : ℕ) (p : ℕ × ℕ) := (F n).pi p.1 p.2
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem (n : ℕ) : seq n ∈ B := fun p _ => ⟨(F n).nonneg _ _, (F n).pi_le_one _ _⟩
  obtain ⟨pi, hpi, f, hf, hconv⟩ := hB.isSeqCompact hmem
  have hp (i j : ℕ) : Tendsto (fun n => (F (f n)).pi i j) atTop (𝓝 (pi (i, j))) :=
    tendsto_pi_nhds.mp hconv (i, j)
  let rho (i : ℕ) := if i = 0 then 1 else ∑ j ∈ Finset.range i, pi (j, i)
  have hr (i : ℕ) : Tendsto (fun n => (F (f n)).rho i) atTop (𝓝 (rho i)) := by
    cases i with
    | zero => simp [DAGFlow.rho_zero, rho]
    | succ i =>
        simpa only [rho, Nat.succ_ne_zero, ite_false, ← DAGFlow.in_sum _ _ (Nat.succ_pos i)]
          using tendsto_finset_sum (Finset.range (i + 1)) (fun j _ => hp j (i + 1))
  have hnonneg (i j : ℕ) : 0 ≤ pi (i, j) := (hpi (i, j) (Set.mem_univ _)).1
  have hupper (i j : ℕ) (hji : j ≤ i) : pi (i, j) = 0 := by
    have h := hp i j
    simp only [DAGFlow.upper _ i j hji] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hrow (i : ℕ) (N : ℕ) :
      0 ≤ rho i - ∑ j ∈ Finset.range N, pi (i, j) := by
    have hlim := (hr i).sub (tendsto_finset_sum (Finset.range N) (fun j _ => hp i j))
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n => ?_)
    apply sub_nonneg.mpr
    rw [← ((F (f n)).out_sum i).tsum_eq]
    exact ((F (f n)).out_sum i).summable.sum_le_tsum _ (fun j _ => (F (f n)).nonneg _ _)
  have htail (i : ℕ) {N : ℕ} (hN : 1 ≤ N) :
      rho i - ∑ j ∈ Finset.range N, pi (i, j) ≤ M / ((N : ℝ) * (q * xGrid q i)) := by
    have hlim := (hr i).sub (tendsto_finset_sum (Finset.range N) (fun j _ => hp i j))
    exact le_of_tendsto hlim (Eventually.of_forall fun n =>
      ((F (f n)).row_tail_bound hq0 hq1 (hF (f n)) i hN).trans
        (div_le_div_of_nonneg_right (hM (f n)) (by positivity [xGrid_pos hq1 i])))
  have hhasSum (i : ℕ) : HasSum (fun j => pi (i, j)) (rho i) := by
    have hs := summable_of_sum_range_le (hnonneg i) (fun N => sub_nonneg.mp (hrow i N))
    have ht := hs.hasSum.tendsto_sum_nat
    have hlim : Tendsto (fun N : ℕ => M / ((N : ℝ) * (q * xGrid q i))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      convert hinv.const_mul (M / (q * xGrid q i)) using 1
      · ext N
        rw [div_mul_eq_div_div_swap, div_eq_mul_inv (M / (q * xGrid q i))]
      · simp
    have hlim' := (tendsto_const_nhds (x := rho i)).sub ht
    have hzero : Tendsto (fun N => rho i - ∑ j ∈ Finset.range N, pi (i, j)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall (hrow i))
        ((eventually_ge_atTop 1).mono fun _ hN => htail i hN) hlim
    have heq := tendsto_nhds_unique hlim' hzero
    have hsum : (∑' j, pi (i, j)) = rho i := by linarith
    simpa only [hsum] using hs.hasSum
  let P : DAGFlow q :=
    { pi := fun i j => pi (i, j)
      rho := rho
      nonneg := hnonneg
      upper := hupper
      rho_zero := by simp [rho]
      out_sum := hhasSum
      in_sum := fun j hj => by simp [rho, show j ≠ 0 by omega] }
  refine ⟨P, f, hf, hp, fun j => ?_⟩
  apply tendsto_finset_sum
  intro i _
  exact (hp i j).mul_const _

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity
