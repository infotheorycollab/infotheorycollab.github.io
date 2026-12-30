import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-! A countable-alphabet KL bound for the discrete-sum equivocation argument. -/

open InformationTheory MeasureTheory
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

/-- The surprisal in nats of a discrete atom, with infinite cost at probability zero. -/
def atomSurprisal (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 0 then ∞ else ENNReal.ofReal (-Real.log p.toReal)

theorem measurable_atomSurprisal : Measurable atomSurprisal := by
  unfold atomSurprisal
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (by fun_prop : Measurable fun p : ℝ≥0∞ => ENNReal.ofReal (-Real.log p.toReal))

variable {U : Type*} [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
  (μ ν : Measure U) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem no_missing_atoms (h : ∀ u, ν {u} = 0 → μ {u} = 0) : μ ≪ ν := by
  intro s hs
  have hcover : s = ⋃ u : s, {(u : U)} := by
    ext u
    constructor
    · intro hu
      exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, rfl⟩
    · intro hu
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hu
      have heq : u = (v : U) := hv
      exact heq.symm ▸ v.property
  rw [hcover, measure_iUnion_null_iff]
  intro u
  exact h u (measure_mono_null (Set.singleton_subset_iff.mpr u.property) hs)

private theorem klFun_atom_le (hac : μ ≪ ν) (u : U) :
    ENNReal.ofReal (klFun (μ.rnDeriv ν u).toReal) ≤
      μ.rnDeriv ν u * atomSurprisal (ν {u}) + 1 := by
  let r := μ.rnDeriv ν u
  let q := ν {u}
  change ENNReal.ofReal (klFun r.toReal) ≤ r * atomSurprisal q + 1
  by_cases hq : q = 0
  · by_cases hr : r = 0
    · simp [atomSurprisal, hq, hr, klFun_apply]
    · simp [atomSurprisal, hq, ENNReal.mul_top hr]
  have hqtop : q ≠ ∞ := measure_ne_top _ _
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq hqtop
  have hqr : q.toReal ≤ 1 := measureReal_le_one
  have hproduct : r * q = μ {u} := by
    have h := Measure.setLIntegral_rnDeriv hac {u}
    simpa only [lintegral_singleton, r, q] using h
  have hrfinite : r ≠ ∞ := by
    intro hr
    rw [hr, ENNReal.top_mul hq] at hproduct
    exact (measure_ne_top μ {u}) hproduct.symm
  have hreal : r.toReal * q.toReal ≤ 1 := by
    rw [← ENNReal.toReal_mul, hproduct]
    exact measureReal_le_one
  have hnonneg : 0 ≤ -Real.log q.toReal := neg_nonneg.mpr (Real.log_nonpos hqpos.le hqr)
  have hlog : klFun r.toReal ≤ r.toReal * (-Real.log q.toReal) + 1 := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := r)) with hr | hr
    · simp [← hr, klFun_apply]
    have hratio : r.toReal ≤ q.toReal⁻¹ := by
      rwa [inv_eq_one_div, le_div_iff₀ hqpos]
    have hmono := Real.log_le_log hr hratio
    rw [Real.log_inv] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hr.le
    rw [klFun_apply]
    linarith only [hmul, hr.le]
  refine (ENNReal.ofReal_le_ofReal hlog).trans ?_
  rw [atomSurprisal, ite_eq_right hq, ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hnonneg)
    zero_le_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hrfinite,
    ENNReal.ofReal_one]

/-- Relative entropy is at most the cross entropy plus one nat. The additive constant
vanishes after dividing by block length. The bound includes infinite cross entropy. -/
theorem klDiv_le_discrete_crossEntropy_add_one :
    klDiv μ ν ≤ (∫⁻ u, atomSurprisal (ν {u}) ∂μ) + 1 := by
  let cost : U → ℝ≥0∞ := fun u => atomSurprisal (ν {u})
  have hcost : Measurable cost := measurable_of_countable _
  by_cases hac : μ ≪ ν
  · rw [klDiv_eq_lintegral_klFun_of_ac hac]
    calc
      _ ≤ ∫⁻ u, μ.rnDeriv ν u * cost u + 1 ∂ν := lintegral_mono (klFun_atom_le μ ν hac)
      _ = _ := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_rnDeriv_mul hac hcost.aemeasurable, lintegral_const, measure_univ, mul_one]
  · have hbad : ∃ u, ν {u} = 0 ∧ μ {u} ≠ 0 := by
      by_contra! h
      exact hac (no_missing_atoms μ ν h)
    obtain ⟨u, hq, hp⟩ := hbad
    have hInf : ∫⁻ u, cost u ∂μ = ∞ := by
      apply lintegral_eq_top_of_measure_eq_top_ne_zero hcost.aemeasurable
      intro hz
      apply hp
      apply measure_mono_null _ hz
      rintro v (rfl : v = u)
      simp [cost, atomSurprisal, hq]
    change _ ≤ (∫⁻ u, cost u ∂μ) + 1
    simp [hInf]

open Lean in
run_cmd do
  let decl := ``klDiv_le_discrete_crossEntropy_add_one
  let extra := (← Lean.collectAxioms decl).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
