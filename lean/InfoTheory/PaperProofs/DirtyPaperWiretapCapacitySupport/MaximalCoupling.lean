import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! General coupling with the exact total variation convention of the paper. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {A : Type*} [MeasurableSpace A]

/-- The common measure from a Hahn decomposition leaves two oppositely
supported remainders, both of mass equal to half the total variation. -/
theorem half_tv_common_part (P Q : Measure A) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ∃ s : Set A, MeasurableSet s ∧ ∃ C U V : Measure A,
      U + C = P ∧ V + C = Q ∧ U sᶜ = U univ ∧ V s = V univ ∧
      U univ = V univ ∧ (U univ).toReal = tvDist P Q / 2 := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  let C := P.restrict s + Q.restrict sᶜ
  let U := P.restrict sᶜ - Q.restrict sᶜ
  let V := Q.restrict s - P.restrict s
  have hP : U + C = P := by
    calc U + C = (U + Q.restrict sᶜ) + P.restrict s := by dsimp [C]; ac_rfl
      _ = P.restrict sᶜ + P.restrict s := by
        rw [Measure.sub_add_cancel_of_le hs.ge_on_compl]
      _ = P := Measure.restrict_compl_add_restrict hs.measurableSet
  have hQ : V + C = Q := by
    calc V + C = (V + P.restrict s) + Q.restrict sᶜ := by dsimp [C]; ac_rfl
      _ = Q.restrict s + Q.restrict sᶜ := by
        rw [Measure.sub_add_cancel_of_le hs.le_on]
      _ = Q := Measure.restrict_add_restrict_compl hs.measurableSet
  have hC : IsFiniteMeasure C := by dsimp [C]; infer_instance
  have hd : U univ = V univ := by
    apply (ENNReal.add_right_inj (measure_ne_top C univ)).mp
    simp only [add_comm (C univ), ← Measure.add_apply, hP, hQ, measure_univ]
  have hU (t : Set A) (ht : MeasurableSet t) :
      U t = P (t ∩ sᶜ) - Q (t ∩ sᶜ) := by
    simp only [U, Measure.sub_apply ht hs.ge_on_compl, Measure.restrict_apply ht]
  have hV (t : Set A) (ht : MeasurableSet t) :
      V t = Q (t ∩ s) - P (t ∩ s) := by
    simp only [V, Measure.sub_apply ht hs.le_on, Measure.restrict_apply ht]
  refine ⟨s, hs.measurableSet, C, U, V, hP, hQ, ?_, ?_, hd, ?_⟩
  · rw [hU _ hs.measurableSet.compl, hU _ MeasurableSet.univ, inter_self, univ_inter]
  · rw [hV _ hs.measurableSet, hV _ MeasurableSet.univ, inter_self, univ_inter]
  · have hUm : U univ = P sᶜ - Q sᶜ := by rw [hU _ MeasurableSet.univ, univ_inter]
    have hVm : V univ = Q s - P s := by rw [hV _ MeasurableSet.univ, univ_inter]
    have he := hs.etvDist_eq
    rw [← hVm, ← hUm, ← hd] at he
    have hreal := congrArg ENNReal.toReal he
    have hUt : U univ ≠ ∞ := by
      rw [hUm]
      exact ne_top_of_le_ne_top (measure_ne_top P _) tsub_le_self
    rw [ENNReal.toReal_add hUt hUt] at hreal
    change tvDist P Q = _ at hreal
    linarith

/-- Coupling with mismatch probability equal to half the total variation
on any space with measurable diagonal. -/
theorem exists_mismatch_eq_half_tv [MeasurableEq A] (P Q : Measure A)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ L : Measure (A × A), L.fst = P ∧ L.snd = Q ∧
      L.real {z | z.1 ≠ z.2} = tvDist P Q / 2 := by
  obtain ⟨s, hs, C, U, V, hP, hQ, hU, hV, hd, hreal⟩ := half_tv_common_part P Q
  let d := U univ
  have hUt : IsFiniteMeasure U := isFiniteMeasure_of_le P
    ((Measure.le_add_right le_rfl : U ≤ U + C).trans_eq hP)
  have hVt : IsFiniteMeasure V := isFiniteMeasure_of_le Q
    ((Measure.le_add_right le_rfl : V ≤ V + C).trans_eq hQ)
  have hdt : d ≠ ∞ := measure_ne_top U univ
  let D := C.map (fun x => (x,x))
  have hm : Measurable (fun x : A => (x,x)) := measurable_id.prodMk measurable_id
  have hDf : D.fst = C := by
    change (C.map (fun x : A => (x,x))).map Prod.fst = C
    rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  have hDs : D.snd = C := by
    change (C.map (fun x : A => (x,x))).map Prod.snd = C
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id
  let bad : Set (A × A) := {z | z.1 ≠ z.2}
  have hbad : MeasurableSet bad := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hDb : D bad = 0 := by
    rw [Measure.map_apply hm hbad]
    simp [bad]
  by_cases hdz : d = 0
  · have hUz : U = 0 := Measure.measure_univ_eq_zero.mp hdz
    have hVz : V = 0 := Measure.measure_univ_eq_zero.mp (hd.symm.trans hdz)
    refine ⟨D, ?_, ?_, ?_⟩
    · simpa [hUz, hDf] using hP
    · simpa [hVz, hDs] using hQ
    · change (D bad).toReal = _
      rw [hDb, ← hreal, show U univ = 0 from hdz]
  · let R := d⁻¹ • (U.prod V)
    have hRf : R.fst = U := by
      change Measure.map Prod.fst R = U
      rw [show R = d⁻¹ • (U.prod V) from rfl,
        Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod,
        ← hd, smul_smul, ENNReal.inv_mul_cancel hdz hdt, one_smul]
    have hRs : R.snd = V := by
      change Measure.map Prod.snd R = V
      rw [show R = d⁻¹ • (U.prod V) from rfl,
        Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod,
        smul_smul, ENNReal.inv_mul_cancel hdz hdt, one_smul]
    have hRb : R bad = d := by
      have hRect : sᶜ ×ˢ s ⊆ bad := by
        intro z hz he
        exact hz.1 (he.symm ▸ hz.2)
      have hRectR : R (sᶜ ×ˢ s) = d := by
        change d⁻¹ * (U.prod V) (sᶜ ×ˢ s) = d
        rw [Measure.prod_prod, hU, hV, ← hd, ← mul_assoc,
          ENNReal.inv_mul_cancel hdz hdt, one_mul]
      have hRT : R univ = d := by
        rw [← Measure.fst_univ, hRf]
      exact le_antisymm ((measure_mono (subset_univ bad)).trans_eq hRT)
        (hRectR.symm.trans_le (measure_mono hRect))
    refine ⟨R + D, ?_, ?_, ?_⟩
    · rw [Measure.fst_add, hRf, hDf, hP]
    · rw [Measure.snd_add, hRs, hDs, hQ]
    · change ((R + D) bad).toReal = _
      rw [Measure.add_apply, hRb, hDb, add_zero]
      exact hreal

open Lean in
run_cmd do
  for result in #[``half_tv_common_part, ``exists_mismatch_eq_half_tv] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
