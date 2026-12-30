import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalFlowRefinement
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedAvailability

/-! Basic comparisons for the capacity with an actual finite causal alphabet. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private def oneLetterStrategy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : DiscreteStrategy q where
  prob u := if u = 0 then 1 else 0
  prob_nonneg u := by split_ifs <;> norm_num
  prob_hasSum := hasSum_ite_eq 0 1
  wait _ g := g
  wait_ge _ _ _ := le_rfl
  condOut _ t := geomPMF q t
  condOut_def _ t := by
    calc
      geomPMF q t = (∑' g : ℕ, if g = t then geomPMF q t else 0) := by rw [tsum_ite_eq]
      _ = _ := tsum_congr (fun g => by by_cases h : g = t <;> simp [h])
  finiteMean := by
    have h (t : ℕ) : (∑' u : ℕ, (if u = 0 then 1 else 0) * geomPMF q t) = geomPMF q t := by
      simp only [ite_mul, one_mul, zero_mul, tsum_ite_eq]
    simp_rw [h]
    exact (geomPMF_mean_hasSum hq0 hq1).summable

private theorem oneLetterStrategy_support {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) : (oneLetterStrategy hq0 hq1).SupportLe m := by
  refine ⟨{0}, by simpa using hm, ?_⟩
  intro u hu
  exact ite_eq_right (by simpa using hu)

private theorem oneLetterStrategy_rate {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (oneLetterStrategy hq0 hq1).rate = 0 := by
  have hOut (t : ℕ) : (oneLetterStrategy hq0 hq1).outP t = geomPMF q t := by
    simp only [DiscreteStrategy.outP, oneLetterStrategy, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  simp_rw [DiscreteStrategy.rate, DiscreteStrategy.mutualInfo, hOut]
  simp only [oneLetterStrategy, ite_mul, one_mul, zero_mul, tsum_ite_eq, sub_self, zero_div]

private theorem finiteRates_nonempty {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) : {v : ℝ | ∃ D : DiscreteStrategy q, D.SupportLe m ∧ v = D.rate}.Nonempty :=
  ⟨_, oneLetterStrategy hq0 hq1, oneLetterStrategy_support hq0 hq1 hm, rfl⟩

private theorem finiteRates_bddAbove {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    BddAbove {v : ℝ | ∃ D : DiscreteStrategy q, D.SupportLe m ∧ v = D.rate} := by
  refine ⟨capNats q, ?_⟩
  rintro v ⟨D, _, rfl⟩
  exact D.rate_le_flowCapacity hq0 hq1

/-- Every causal strategy with at most `m` active letters gives a lower bound on `c_m`. -/
theorem DiscreteStrategy.rate_le_capFinite {q : ℝ} (D : DiscreteStrategy q)
    (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hD : D.SupportLe m) : D.rate ≤ capFinite q m :=
  le_csSup (finiteRates_bddAbove hq0 hq1 m) ⟨D, hD, rfl⟩

/-- The finite-alphabet rate supremum is nonnegative and bounded by timing capacity. -/
theorem capFinite_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ capFinite q m ∧ capFinite q m ≤ capNats q := by
  let D := oneLetterStrategy hq0 hq1
  have hD := oneLetterStrategy_support hq0 hq1 hm
  refine ⟨(oneLetterStrategy_rate hq0 hq1).ge.trans (D.rate_le_capFinite hq0 hq1 hD), ?_⟩
  apply csSup_le (finiteRates_nonempty hq0 hq1 hm)
  rintro v ⟨P, _, rfl⟩
  exact P.rate_le_flowCapacity hq0 hq1

/-- Every strict lower bound on `c_m` is exceeded by an actual causal strategy
using at most `m` letters. -/
theorem exists_discreteStrategy_of_lt_capFinite {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : v < capFinite q m) :
    ∃ D : DiscreteStrategy q, D.SupportLe m ∧ v < D.rate := by
  obtain ⟨_, ⟨D, hD, rfl⟩, h⟩ := exists_lt_of_lt_csSup (finiteRates_nonempty hq0 hq1 hm) hv
  exact ⟨D, hD, h⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DiscreteStrategy.rate_le_capFinite, ``capFinite_bounds,
      ``exists_discreteStrategy_of_lt_capFinite] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
