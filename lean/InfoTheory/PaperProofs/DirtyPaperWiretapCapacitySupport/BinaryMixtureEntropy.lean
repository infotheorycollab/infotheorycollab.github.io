import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BinaryMixtureKL
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.FiniteMessageKL
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The conditional information cost of exposing a binary mixture label. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The information between a binary mixture label and its observation. -/
noncomputable def binaryLabelKL (p : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  let T := binaryLawMix p P Q
  ENNReal.ofReal (1-p) * klDiv P T + ENNReal.ofReal p * klDiv Q T

private theorem weighted_kl_of_component (P T : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure T] {a : ℝ} (ha : 0 < a)
    (h : ENNReal.ofReal a • P ≤ T) :
    ENNReal.ofReal a * klDiv P T ≤ ENNReal.ofReal (a * Real.log a⁻¹) := by
  let w := ENNReal.ofReal a
  have hw₀ : w ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hdom : P ≤ w⁻¹ • T := by
    apply Measure.le_iff'.mpr
    intro s
    have hs := Measure.le_iff'.mp h s
    rw [Measure.smul_apply, smul_eq_mul] at hs ⊢
    calc
      P s = w⁻¹ * (w * P s) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hw₀ ENNReal.ofReal_ne_top, one_mul]
      _ ≤ w⁻¹ * T s := by gcongr
  have hkl := klDiv_le_log_of_domination P T (ENNReal.inv_ne_top.mpr hw₀) hdom
  rw [ENNReal.toReal_inv, show w.toReal = a from ENNReal.toReal_ofReal ha.le] at hkl
  rw [ENNReal.ofReal_mul ha.le]
  gcongr

/-- The binary label cannot reveal more than its own entropy. -/
theorem binaryLabelKL_le_entropy (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    binaryLabelKL p P Q ≤ ENNReal.ofReal (Real.binEntropy p) := by
  let T := binaryLawMix p P Q
  have hT := binaryLawMix_probability p hp₀.le hp₁.le P Q
  have hP := weighted_kl_of_component P T (sub_pos.mpr hp₁)
    (show ENNReal.ofReal (1-p) • P ≤ T from Measure.le_add_right le_rfl)
  have hQ := weighted_kl_of_component Q T hp₀
    (show ENNReal.ofReal p • Q ≤ T from Measure.le_add_left le_rfl)
  have h₀ : 0 ≤ (1-p) * Real.log (1-p)⁻¹ := mul_nonneg (sub_nonneg.mpr hp₁.le)
    (Real.log_nonneg ((one_le_inv₀ (sub_pos.mpr hp₁)).mpr (by linarith)))
  have h₁ : 0 ≤ p * Real.log p⁻¹ := mul_nonneg hp₀.le
    (Real.log_nonneg ((one_le_inv₀ hp₀).mpr hp₁.le))
  have hc := add_le_add hP hQ
  rw [← ENNReal.ofReal_add h₀ h₁] at hc
  rw [show (1-p) * Real.log (1-p)⁻¹ + p * Real.log p⁻¹ = Real.binEntropy p by
    unfold Real.binEntropy; exact add_comm _ _] at hc
  exact hc

/-- Revealing the binary label increases conditional divergence to a
fixed input reference by a quantity between zero and the binary entropy. -/
theorem binary_mixture_conditionalKL_bounds [StandardBorelSpace X]
    (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1)
    (P Q : Measure (X × Y)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (U : Measure X) [IsProbabilityMeasure U] :
    let J := binaryLawMix p P Q
    let weighted := ENNReal.ofReal (1-p) * klDiv P (U.prod P.snd) +
      ENNReal.ofReal p * klDiv Q (U.prod Q.snd)
    klDiv J (U.prod J.snd) ≤ weighted ∧
      weighted ≤ klDiv J (U.prod J.snd) + ENNReal.ofReal (Real.binEntropy p) := by
  let J := binaryLawMix p P Q
  have hJ := binaryLawMix_probability p hp₀.le hp₁.le P Q
  let F := fun L : Measure (X × Y) => klDiv L (U.prod L.snd)
  let W := ENNReal.ofReal (1-p) * F P + ENNReal.ofReal p * F Q
  have hs : J.snd = binaryLawMix p P.snd Q.snd := binaryLawMix_map p P Q measurable_snd
  have hmono : binaryLabelKL p P.snd Q.snd ≤ binaryLabelKL p P Q := by
    unfold binaryLabelKL
    rw [← hs]
    have hP : klDiv P.snd J.snd ≤ klDiv P J := klDiv_map_le P J measurable_snd
    have hQ : klDiv Q.snd J.snd ≤ klDiv Q J := klDiv_map_le Q J measurable_snd
    exact add_le_add (mul_le_mul_of_nonneg_left hP bot_le) (mul_le_mul_of_nonneg_left hQ bot_le)
  have h := binary_mixture_kl_chain p hp₀.le hp₁.le P Q (U.prod J.snd)
  have heq : W + binaryLabelKL p P.snd Q.snd = F J + binaryLabelKL p P Q := by
    change _ = klDiv J (U.prod J.snd) + binaryLabelKL p P Q at h
    rw [klDiv_product_replace_output P U J.snd, klDiv_product_replace_output Q U J.snd,
      mul_add, mul_add, add_add_add_comm] at h
    simpa only [W, F, binaryLabelKL, ← hs] using h
  have hb := binaryLabelKL_le_entropy p hp₀ hp₁ P Q
  have hbTop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  change F J ≤ W ∧ W ≤ F J + ENNReal.ofReal (Real.binEntropy p)
  constructor
  · apply ENNReal.le_of_add_le_add_right hbTop
    rw [← heq]
    exact add_le_add_right hmono _
  · apply ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top hbTop hmono)
    rw [heq]
    exact (add_le_add_right hb _).trans le_self_add

open Lean in
run_cmd do
  for result in #[``binaryLabelKL_le_entropy, ``binary_mixture_conditionalKL_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
