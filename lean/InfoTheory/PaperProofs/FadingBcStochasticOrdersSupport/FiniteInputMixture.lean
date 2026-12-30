import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteInputLaw

/-! Nearby probability vectors on a fixed alphabet contain a prescribed
fraction of the reference law. The reference may lie on any face. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem simplex_residual {M : Finset ℂ} {p : M → ℝ} (hp : p ∈ stdSimplex ℝ M)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ q in 𝓝[stdSimplex ℝ M] p,
      ∃ r ∈ stdSimplex ℝ M, ∀ i, q i = (1-t)*p i + t*r i := by
  have h : ∀ᶠ q in 𝓝[stdSimplex ℝ M] p, ∀ i, (1-t)*p i ≤ q i := by
    apply eventually_all.mpr
    intro i
    rcases (hp.1 i).eq_or_lt with hz|hi
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [← hz,mul_zero]
      exact hq.1 i
    · have hlt : (1-t)*p i < p i := by nlinarith
      exact ((continuous_apply i).continuousWithinAt.tendsto.eventually
        (Ioi_mem_nhds hlt)).mono fun _ ha => le_of_lt ha
  filter_upwards [self_mem_nhdsWithin,h] with q hq hle
  refine ⟨fun i => (q i - (1-t)*p i)/t,⟨fun i => div_nonneg (sub_nonneg.mpr (hle i)) ht.le,?_⟩,?_⟩
  · rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,hp.2,hq.2]
    field_simp
    <;> ring
  · intro i
    rw [mul_div_cancel₀ _ ht.ne']
    ring

private theorem finite_mixture_identity {M : Finset ℂ} {p q r : M → ℝ}
    (hp : p ∈ stdSimplex ℝ M) (hr : r ∈ stdSimplex ℝ M)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hq : ∀ i, q i = (1-t)*p i + t*r i) :
    fadingFiniteLaw M q = ENNReal.ofReal (1-t) • fadingFiniteLaw M p +
      ENNReal.ofReal t • fadingFiniteLaw M r := by
  ext s
  rw [add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    fadingFiniteLaw_apply,fadingFiniteLaw_apply,fadingFiniteLaw_apply,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq,ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht'.le) (hp.1 i))
    (mul_nonneg ht.le (hr.1 i)),ENNReal.ofReal_mul (sub_nonneg.mpr ht'.le),
    ENNReal.ofReal_mul ht.le,add_mul,mul_assoc,mul_assoc]

theorem fadingFiniteLaw_nearby {M : Finset ℂ} {p : M → ℝ} (hp : p ∈ stdSimplex ℝ M)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∀ᶠ q in 𝓝[stdSimplex ℝ M] p,
      ∃ (r : M → ℝ) (κ : Kernel Bool ℂ), r ∈ stdSimplex ℝ M ∧ IsMarkovKernel κ ∧
        κ false = fadingFiniteLaw M p ∧ κ true = fadingFiniteLaw M r ∧
        κ ∘ₘ flashBinaryLaw t = fadingFiniteLaw M q := by
  filter_upwards [simplex_residual hp ht] with q hq
  obtain ⟨r,hr,h⟩ := hq
  let κ : Kernel Bool ℂ := ⟨fun b => if b then fadingFiniteLaw M r else fadingFiniteLaw M p,
    measurable_of_countable _⟩
  refine ⟨r,κ,hr,?_,rfl,rfl,?_⟩
  · constructor
    intro b
    cases b
    · exact fadingFiniteLaw_probability M hp
    · exact fadingFiniteLaw_probability M hr
  · rw [finite_mixture_identity hp hr ht ht' h]
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable,flashBinaryLaw_lintegral,
      add_apply,smul_apply,smul_apply]
    rfl

open Lean in
run_cmd do
  let decl := ``fadingFiniteLaw_nearby
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
