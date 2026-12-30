import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationNats
import Mathlib.Analysis.Convex.StdSimplex

/-! Probability vectors on a finite complex alphabet, represented as
actual input measures. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def fadingFiniteLaw (M : Finset ℂ) (p : M → ℝ) : Measure ℂ :=
  Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac (i:ℂ)

theorem fadingFiniteLaw_apply (M : Finset ℂ) (p : M → ℝ) (s : Set ℂ) :
    fadingFiniteLaw M p s = ∑ i, ENNReal.ofReal (p i) * Measure.dirac (i:ℂ) s := by
  simp only [fadingFiniteLaw,Measure.sum_apply_of_countable,tsum_fintype,smul_apply,smul_eq_mul]

theorem fadingFiniteLaw_probability (M : Finset ℂ) {p : M → ℝ}
    (hp : p ∈ stdSimplex ℝ M) : IsProbabilityMeasure (fadingFiniteLaw M p) := by
  constructor
  simp [fadingFiniteLaw_apply, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i)]
  exact hp.2

theorem fadingFiniteLaw_supported (M : Finset ℂ) (p : M → ℝ) :
    ∀ᵐ x ∂fadingFiniteLaw M p, x ∈ M := by
  rw [ae_iff,fadingFiniteLaw_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [Measure.dirac_apply,Set.indicator_of_notMem,i.2]

theorem fadingFiniteLaw_power (M : Finset ℂ) {p : M → ℝ} (hp : p ∈ stdSimplex ℝ M)
    {L : ℝ} (hL : ∀ i : M, ‖(i:ℂ)‖ ≤ L) :
    Integrable (fun x => ‖x‖^2) (fadingFiniteLaw M p) ∧
      (∫ x, ‖x‖^2 ∂fadingFiniteLaw M p) ≤ L^2 := by
  haveI := fadingFiniteLaw_probability M hp
  have he : ∀ᵐ x ∂fadingFiniteLaw M p, ‖x‖^2 ≤ L^2 :=
    (fadingFiniteLaw_supported M p).mono fun x hx =>
      pow_le_pow_left₀ (norm_nonneg _) (hL ⟨x,hx⟩) _
  have hi : Integrable (fun x => ‖x‖^2) (fadingFiniteLaw M p) :=
    (integrable_const (L^2)).mono' (by fun_prop) (he.mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hx)
  exact ⟨hi,by simpa using integral_mono_ae hi (integrable_const (L^2)) he⟩

theorem fadingFiniteLaw_recover (M : Finset ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ x ∂ν, x ∈ M) :
    (fun i : M => ν.real {(i:ℂ)}) ∈ stdSimplex ℝ M ∧
      fadingFiniteLaw M (fun i => ν.real {(i:ℂ)}) = ν := by
  have hm : ν.restrict (M : Set ℂ) = ν := Measure.restrict_eq_self_of_ae_mem hs
  have hu : ν (M : Set ℂ) = 1 := by
    rw [← Measure.restrict_apply_univ,hm,measure_univ]
  refine ⟨⟨fun _ => measureReal_nonneg,?_⟩,?_⟩
  · calc
      _ = ∑ i ∈ M, ν.real {i} := Finset.sum_attach M _
      _ = ν.real M := sum_measureReal_singleton M
      _ = 1 := by simp [measureReal_def,hu]
  · ext s hs'
    have ha : ∑ i : M, (ν.restrict s) {(i:ℂ)} = ν s := by
      calc
        _ = ∑ i ∈ M, (ν.restrict s) {i} := Finset.sum_attach M _
        _ = ν.restrict s M := sum_measure_singleton
        _ = ν s := by rw [Measure.restrict_apply M.measurableSet,inter_comm,
          ← Measure.restrict_apply hs',hm]
    rw [fadingFiniteLaw_apply,← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ofReal_measureReal (measure_ne_top _ _),Measure.restrict_apply (measurableSet_singleton _),
      Measure.dirac_apply]
    by_cases hi : (i:ℂ) ∈ s
    · simp [hi,Set.singleton_inter_of_mem]
    · simp [hi,Set.singleton_inter_of_notMem]

open Lean in
run_cmd do
  for decl in [``fadingFiniteLaw,``fadingFiniteLaw_apply,``fadingFiniteLaw_probability,
      ``fadingFiniteLaw_supported,``fadingFiniteLaw_power,``fadingFiniteLaw_recover] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
