import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

noncomputable def matchPart (P Q : Measure E) : Measure (E × E) :=
  (max (P univ) (Q univ))⁻¹ • P.prod Q

theorem matchPart_fst (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (matchPart P Q).fst = ((max (P univ) (Q univ))⁻¹ * Q univ) • P := by
  ext s hs
  rw [Measure.fst_apply hs, show Prod.fst ⁻¹' s = s ×ˢ (univ : Set E) by ext; simp]
  simp [matchPart, Measure.prod_prod, mul_assoc, mul_comm, mul_left_comm]

theorem matchPart_snd (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (matchPart P Q).snd = ((max (P univ) (Q univ))⁻¹ * P univ) • Q := by
  ext s hs
  rw [Measure.snd_apply hs, show Prod.snd ⁻¹' s = (univ : Set E) ×ˢ s by ext; simp]
  simp [matchPart, Measure.prod_prod, mul_assoc]

theorem matchPart_mass (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    matchPart P Q univ = min (P univ) (Q univ) := by
  by_cases hP : P univ = 0
  · simp [Measure.measure_univ_eq_zero.mp hP, matchPart]
  by_cases hQ : Q univ = 0
  · simp [Measure.measure_univ_eq_zero.mp hQ, matchPart]
  rcases le_total (P univ) (Q univ) with h|h
  · rw [← Measure.fst_univ, matchPart_fst, max_eq_right h, min_eq_left h,
      ENNReal.inv_mul_cancel hQ (measure_ne_top Q _), one_smul]
  · rw [← Measure.snd_univ, matchPart_snd, max_eq_left h, min_eq_right h,
      ENNReal.inv_mul_cancel hP (measure_ne_top P _), one_smul]

lemma inv_scale_le {a b : ℝ≥0∞} (ha : a ≠ ∞) (h : b ≤ a) : a⁻¹ * b ≤ 1 := by
  by_cases h0 : a = 0
  · simp [le_zero_iff.mp (h.trans_eq h0)]
  exact (mul_le_mul_right h _).trans_eq (ENNReal.inv_mul_cancel h0 ha)

theorem matchPart_le (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (matchPart P Q).fst ≤ P ∧ (matchPart P Q).snd ≤ Q := by
  have ht : max (P univ) (Q univ) ≠ ∞ :=
    (max_lt (measure_lt_top _ _) (measure_lt_top _ _)).ne
  rw [matchPart_fst, matchPart_snd]
  constructor
  · intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' (inv_scale_le ht (le_max_right _ _))
  · intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' (inv_scale_le ht (le_max_left _ _))

theorem matchPart_eq (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : P univ = Q univ) : (matchPart P Q).fst = P ∧ (matchPart P Q).snd = Q := by
  by_cases h0 : Q univ = 0
  · simp [Measure.measure_univ_eq_zero.mp h0, Measure.measure_univ_eq_zero.mp (h.trans h0), matchPart]
  rw [matchPart_fst, matchPart_snd, h, max_self,
    ENNReal.inv_mul_cancel h0 (measure_ne_top Q _), one_smul, one_smul]
  exact ⟨rfl,rfl⟩

run_cmd do
  for result in #[``matchPart_fst, ``matchPart_snd, ``matchPart_mass, ``inv_scale_le, ``matchPart_le, ``matchPart_eq] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
