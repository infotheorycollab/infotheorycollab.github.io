import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MixRegular
import Mathlib.Probability.Independence.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Bump
variable {j k : ℕ}


open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B U : Ω → ℝ} {K : Ω → ℕ} {f : ℝ → ℝ}

/-- Density identity on every Borel set. -/
def Law (P : Measure Ω) (X : Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s → P.real (X ⁻¹' s) = ∫ x, s.indicator f x

theorem ae_range {s : Set ℝ} (hs : MeasurableSet s) (hl : Law P B f)
    (hf : ∀ x, f x ≠ 0 → x ∈ s) : ∀ᵐ x ∂P, B x ∈ s := by
  have he : sᶜ.indicator f = 0 := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    simp [hx,show f x = 0 by by_contra hn; exact hx (hf x hn)]
  have hz := hl _ hs.compl
  rw [he] at hz
  apply ae_iff.mpr
  change P (B ⁻¹' sᶜ) = 0
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (by simpa using hz)

theorem law_split (hk : Measurable K) (hb : Measurable B)
    (hi : IndepFun K B P) (hm : ∀ j, P.real {x | K x = j} = mass j)
    (hl : Law P B f) {s : Set ℝ} (hs : MeasurableSet s) :
    P.real ((fun x => radius (K x) + B x) ⁻¹' s) =
      ∑' j, mass j * ∫ x, ((fun y => radius j + y) ⁻¹' s).indicator f x := by
  let T (j : ℕ) := (fun y => radius j + y) ⁻¹' s
  let D (j : ℕ) := K ⁻¹' {j} ∩ B ⁻¹' T j
  have ht (j : ℕ) : MeasurableSet (T j) := (measurable_const.add measurable_id) hs
  have hd (j : ℕ) : MeasurableSet (D j) := (hk (measurableSet_singleton j)).inter (hb (ht j))
  have he : ((fun x => radius (K x) + B x) ⁻¹' s) = ⋃ j, D j := by
    ext x
    simp [D,T]
  have hp : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun x hi' hj' => hij ?_)
    exact (show K x = i from hi'.1).symm.trans (show K x = j from hj'.1)
  rw [he,measureReal_def,measure_iUnion hp hd,ENNReal.tsum_toReal_eq (fun j => measure_ne_top _ _)]
  apply tsum_congr
  intro j
  change (P (K ⁻¹' {j} ∩ B ⁻¹' T j)).toReal = _
  rw [hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton j) (ht j),ENNReal.toReal_mul]
  exact congrArg₂ (· * ·) (hm j) (hl _ (ht j))

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.ae_range, ``Bump.law_split] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
