import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleArrival

/-! Conditional output distributions of causal waits under geometric availability. -/

noncomputable section

open scoped BigOperators
open Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

lemma geomPMF_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (g : ℕ) :
    0 ≤ geomPMF q g := by
  unfold geomPMF
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hq0.le (pow_nonneg (sub_nonneg.mpr hq1.le) _)

lemma geomPMF_hasSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : HasSum (geomPMF q) 1 := by
  have hs := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hq1.le)
    (show 1 - q < 1 by linarith)).mul_left q
  have heq : q * (1 - (1 - q))⁻¹ = 1 := by
    rw [show 1 - (1 - q) = q by ring, mul_inv_cancel₀ hq0.ne']
  rw [heq] at hs
  rw [← hasSum_nat_add_iff' 1]
  simpa [geomPMF, Nat.add_sub_cancel] using hs

/-- The sum of geometric masses up to and including time `n`. -/
lemma geomPMF_sum_range (q : ℝ) (n : ℕ) :
    (∑ g ∈ Finset.range (n + 1), geomPMF q g) = 1 - xGrid q n := by
  induction n with
  | zero => simp [geomPMF, xGrid]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [geomPMF, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, xGrid, pow_succ]
      ring

namespace DiscreteStrategy

variable {q : ℝ}

private lemma condOut_summable_availability (D : DiscreteStrategy q)
    (hq0 : 0 < q) (hq1 : q < 1) (u t : ℕ) :
    Summable (fun g => if D.wait u g = t then geomPMF q g else 0) :=
  (geomPMF_hasSum hq0 hq1).summable.of_nonneg_of_le
    (fun g => by split_ifs; exacts [geomPMF_nonneg hq0 hq1 g, le_rfl])
    (fun g => by split_ifs; exacts [le_rfl, geomPMF_nonneg hq0 hq1 g])

/-- Under each fixed causal strategy value, the output is a probability
distribution on positive integers. -/
def conditionalDist (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) (u : ℕ) : DistN where
  p := D.condOut u
  zero_eq := by
    rw [D.condOut_def]
    have hz (g : ℕ) : (if D.wait u g = 0 then geomPMF q g else 0) = 0 := by
      by_cases hg : g = 0
      · simp [hg, geomPMF]
      · have hw := D.wait_ge u g (by omega)
        exact ite_eq_right (by omega)
    simp [hz]
  nonneg := fun t => by
    rw [D.condOut_def]
    exact tsum_nonneg (fun g => by split_ifs; exacts [geomPMF_nonneg hq0 hq1 g, le_rfl])
  hasSum_one := by
    have habs := (geomPMF_hasSum hq0 hq1).tsum_fiberwise (D.wait u)
    have hcond (t : ℕ) :
        (∑' g : {g // D.wait u g ∈ ({t} : Set ℕ)}, geomPMF q g) = D.condOut u t := by
      rw [D.condOut_def]
      let S : Set ℕ := {g | D.wait u g ∈ ({t} : Set ℕ)}
      change (∑' g : S, geomPMF q g) = _
      rw [tsum_subtype]
      simp only [S, Set.indicator, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    convert habs using 1
    funext t
    exact (hcond t).symm

/-- A causal wait stochastically dominates geometric availability,
so every conditional output is feasible in the earliest-first model. -/
theorem conditionalDist_feasible (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) (u : ℕ) :
    (D.conditionalDist hq0 hq1 u).Feasible q := by
  intro n
  rw [DistN.surv_eq_one_sub_sum]
  have hp : (∑ t ∈ Finset.range (n + 1), D.condOut u t) ≤ 1 - xGrid q n := by
    rw [← geomPMF_sum_range]
    simp_rw [D.condOut_def]
    rw [← Summable.tsum_finsetSum (fun t _ => D.condOut_summable_availability hq0 hq1 u t)]
    have hsum (g : ℕ) :
        (∑ t ∈ Finset.range (n + 1), if D.wait u g = t then geomPMF q g else 0) =
          if D.wait u g ∈ Finset.range (n + 1) then geomPMF q g else 0 := by
      simp [eq_comm (a := D.wait u g)]
    simp_rw [hsum]
    have hs : Summable (fun g => if D.wait u g ∈ Finset.range (n + 1) then geomPMF q g else 0) :=
      (geomPMF_hasSum hq0 hq1).summable.of_nonneg_of_le
        (fun g => by split_ifs; exacts [geomPMF_nonneg hq0 hq1 g, le_rfl])
        (fun g => by split_ifs; exacts [le_rfl, geomPMF_nonneg hq0 hq1 g])
    have ht : Summable (fun g => if g ∈ Finset.range (n + 1) then geomPMF q g else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (n + 1)) (fun _ hg => ite_eq_right hg)
    have hle (g : ℕ) :
        (if D.wait u g ∈ Finset.range (n + 1) then geomPMF q g else 0) ≤
          if g ∈ Finset.range (n + 1) then geomPMF q g else 0 := by
      by_cases hg : g = 0
      · subst g
        simp [geomPMF]
      · have hw := D.wait_ge u g (by omega)
        by_cases ht : D.wait u g ∈ Finset.range (n + 1)
        · have hg' := Finset.mem_range.mpr (hw.trans_lt (Finset.mem_range.mp ht))
          simp [ht, hg']
        · simp only [ht, ite_false]
          split_ifs
          · exact geomPMF_nonneg hq0 hq1 _
          · exact le_rfl
    have htEq : (∑' g, if g ∈ Finset.range (n + 1) then geomPMF q g else 0) =
        ∑ g ∈ Finset.range (n + 1), geomPMF q g := by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun g hg => ite_eq_right hg)]
      exact Finset.sum_congr rfl (fun g hg => ite_eq_left hg)
    exact (hs.tsum_le_tsum hle ht).trans_eq htEq
  change xGrid q n ≤ 1 - ∑ t ∈ Finset.range (n + 1), D.condOut u t
  linarith

lemma prob_mul_condOut_summable (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) (t : ℕ) :
    Summable (fun u => D.prob u * D.condOut u t) :=
  D.prob_hasSum.summable.of_nonneg_of_le
    (fun u => mul_nonneg (D.prob_nonneg u) ((D.conditionalDist hq0 hq1 u).nonneg t))
    (fun u => mul_le_of_le_one_right (D.prob_nonneg u) ((D.conditionalDist hq0 hq1 u).le_one t))

theorem conditionalDist_finiteMean (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1)
    (u : ℕ) (hu : 0 < D.prob u) : (D.conditionalDist hq0 hq1 u).FiniteMean := by
  have hs : Summable (fun t : ℕ => ((t : ℝ) * D.outP t) / D.prob u) := D.finiteMean.div_const _
  exact hs.of_nonneg_of_le (fun t => mul_nonneg (Nat.cast_nonneg t)
    ((D.conditionalDist hq0 hq1 u).nonneg t)) (fun t => by
      change ((t : ℝ) * D.condOut u t) ≤ _
      rw [le_div_iff₀ hu, mul_assoc, mul_comm (D.condOut u t) (D.prob u)]
      exact mul_le_mul_of_nonneg_left
        ((D.prob_mul_condOut_summable hq0 hq1 t).le_tsum u (fun v _ =>
          mul_nonneg (D.prob_nonneg v) ((D.conditionalDist hq0 hq1 v).nonneg t))) (Nat.cast_nonneg t))

end DiscreteStrategy

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``geomPMF_hasSum, ``DiscreteStrategy.conditionalDist_feasible,
      ``DiscreteStrategy.conditionalDist_finiteMean] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
