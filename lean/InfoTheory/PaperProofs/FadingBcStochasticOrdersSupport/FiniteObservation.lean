import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.IncreasingKL
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation

/-! Finite bit-prefix observations of the auxiliary, keeping the receiver output intact. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory MeasurableSpace
open scoped ENNReal Topology ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U Y : Type*} [mU : MeasurableSpace U] [CountablyGenerated U] [mY : MeasurableSpace Y]

/-- Keep the first n indicators of a countable generating family. -/
noncomputable def fadingBits (n : ℕ) (u : U) : Fin n → Bool :=
  fun i => mapNatBool U u i.val

theorem measurable_fadingBits (n : ℕ) : Measurable (fadingBits (U := U) n) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i.val).comp (measurable_mapNatBool U)

private noncomputable def bitOutput (U Y : Type*) [MeasurableSpace U] [CountablyGenerated U] (n : ℕ) :
    U × Y → (Fin n → Bool) × Y :=
  Prod.map (fadingBits n) id

private theorem bitOutput_measurable (n : ℕ) : Measurable (bitOutput U Y n) :=
  (measurable_fadingBits n).prodMap measurable_id

private noncomputable def bitSpace (U Y : Type*) [MeasurableSpace U] [CountablyGenerated U]
    [MeasurableSpace Y] (n : ℕ) : MeasurableSpace (U × Y) :=
  (inferInstance : MeasurableSpace ((Fin n → Bool) × Y)).comap (bitOutput U Y n)

private theorem bitSpace_mono : Monotone (bitSpace U Y) := by
  intro a b hab
  let f : (Fin b → Bool) → (Fin a → Bool) := fun x i => x (Fin.castLE hab i)
  have hf : Measurable f := measurable_of_countable _
  have hh : bitOutput U Y a = (Prod.map f (id : Y → Y)) ∘ bitOutput U Y b := rfl
  unfold bitSpace
  rw [hh, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (hf.prodMap measurable_id).comap_le

private theorem bitSpace_exhausts : (⨆ n, bitSpace U Y n) = mU.prod mY := by
  refine le_antisymm (iSup_le fun n => (bitOutput_measurable n).comap_le) ?_
  apply sup_le
  · have hgen := generateFrom_natGeneratingSequence U
    conv_lhs => rw [← hgen, MeasurableSpace.comap_generateFrom]
    apply generateFrom_le
    rintro s ⟨t, ⟨n, rfl⟩, rfl⟩
    apply (le_iSup (bitSpace U Y) (n+1))
    let i := Fin.last n
    have hm : Measurable (fun z : (Fin (n+1) → Bool) × Y => z.1 i) := by fun_prop
    refine ⟨{z | z.1 i = true}, measurableSet_eq_fun hm measurable_const, ?_⟩
    ext z
    simp [bitOutput, fadingBits, mapNatBool, i]
  · refine le_trans ?_ (le_iSup (bitSpace U Y) 0)
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨Prod.snd ⁻¹' t, measurable_snd ht, rfl⟩

/-- For any joint law of a countably generated auxiliary and a receiver,
finite prefixes recover the mutual information, if it is finite. -/
theorem jointInformation_fadingBits_tendsto (ρ : Measure (U × Y)) [IsProbabilityMeasure ρ]
    (hρ : jointInformation ρ ≠ ∞) :
    Tendsto (fun n => jointInformation (ρ.map (Prod.map (fadingBits n) id))) atTop
      (𝓝 (jointInformation ρ)) := by
  have hac := (klDiv_ne_top_iff.mp hρ).1
  have h := klDiv_tendsto_of_comap ρ (ρ.fst.prod ρ.snd) hac
    (bitOutput U Y) (fun n => bitOutput_measurable n) bitSpace_mono bitSpace_exhausts
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hf := bitOutput_measurable (U := U) (Y := Y) n
  have hp := measurable_fadingBits (U := U) n
  have h₁ : (ρ.map (bitOutput U Y n)).fst = ρ.fst.map (fadingBits n) := by
    unfold Measure.fst
    rw [Measure.map_map measurable_fst hf, Measure.map_map hp measurable_fst]
    rfl
  have h₂ : (ρ.map (bitOutput U Y n)).snd = ρ.snd := by
    unfold Measure.snd
    rw [Measure.map_map measurable_snd hf]
    rfl
  change klDiv (ρ.map (bitOutput U Y n)) ((ρ.fst.prod ρ.snd).map (Prod.map (fadingBits n) id)) =
      jointInformation (ρ.map (bitOutput U Y n))
  rw [jointInformation, h₁, h₂, ← Measure.map_prod_map _ _ hp measurable_id, Measure.map_id]

open Lean in
run_cmd do
  for result in #[``measurable_fadingBits, ``jointInformation_fadingBits_tendsto] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
