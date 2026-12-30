import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationBudget
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalAlphabet
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TableContinuity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Energy of the table law and a common upper bound for changes in
weighted averages of the two coherent channel information values. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

theorem CanonicalTableReceiver.mean {r : Bool} {μ : Measure ℂ}
    (hμ : CanonicalTableReceiver r μ) : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) = 1 := by
  unfold CanonicalTableReceiver at hμ
  rw [hμ]
  cases r
  · simp
  · simpa using (gammaGainMean zero_lt_one zero_lt_one).2

theorem fadingTableLaw_cost {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (b : I → Fin 2 → ℚ) :
    (∫ y, ‖y‖^2 ∂fadingTableLaw p (tableSymbol ∘ b)) =
      ∑ i, p i * (tableEnergy (b i):ℝ) := by
  have hv := fadingTableLaw_integrable p (tableSymbol ∘ b)
  unfold fadingTableLaw at hv ⊢
  rw [integral_sum_measure hv,tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp i),
    smul_eq_mul,Function.comp_apply,tableSymbol_norm]

theorem tableInfo_le (hImmse : GuoShamaiVerduVectorIMMSE2005) {r : Bool}
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : CanonicalTableReceiver r μ)
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    {b : I → Fin 2 → ℚ} {B : ℝ} (hb : ∀ i, (tableEnergy (b i):ℝ) ≤ B) :
    |tableInfo μ p b| ≤ B := by
  let ν := fadingTableLaw p (tableSymbol ∘ b)
  haveI : IsProbabilityMeasure ν := fadingTableLaw_probability hp hp' _
  have hn : 0 ≤ ∫ y, ‖y‖^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have he : (∫ y, ‖y‖^2 ∂ν) ≤ B := by
    unfold ν; rw [fadingTableLaw_cost hp]
    simpa only [← Finset.sum_mul,hp',one_mul] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp i))
  have h := fading_information_log_mean hImmse μ ν hμ.integrable
    (fadingTableLaw_integrable p _) hμ.mean.le
  rw [one_mul] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (Real.log_nonneg (le_add_of_nonneg_right hn))] at h'
  rw [tableInfo,abs_of_nonneg ENNReal.toReal_nonneg]
  exact h'.trans ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [he]))

open Lean in
run_cmd do
  for decl in [``CanonicalTableReceiver.mean,``fadingTableLaw_cost,``tableInfo_le] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
