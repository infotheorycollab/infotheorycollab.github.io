import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PosteriorWaveform
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapReceiverNormalization

/-! The physical decoder error is bounded by normalized threshold failure. -/

open MeasureTheory ProbabilityTheory Function unitInterval Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

/-- The total physical decoder can only improve on counting erasures as errors. -/
theorem posteriorBookCode_error {n m l : ℕ} {P Q A B : ℝ} (hP : 0 ≤ P)
    (ℓ a b ρ c t : ℝ) (w : Fin (m+1) × Fin (l+1) → V n)
    (draw : BookState (Fin (m+1)) (Fin (l+1)) n → I → Fin (l+1))
    (hd : Measurable (uncurry draw)) :
    let code := posteriorBookCode (Q := Q) (A := A) (B := B) hP ℓ a b ρ c t w draw hd
    code.error ≤ (normalizedObservationLaw code).real
      {p | packingDecoder (blockLog (gaussianIota a b ρ c)) t (p.2.1,w) ≠ some p.1} := by
  intro code
  let M := Fin (m+1)
  let p := fun z : code.Sample => (code.msg z,code.signal z+code.state z+code.noiseY z)
  let q := fun z : code.Sample =>
    let T := code.signal z+code.state z
    (code.msg z,(Real.sqrt A)⁻¹ • (T+code.noiseY z),(Real.sqrt B)⁻¹ • (T+code.noiseZ z))
  let S : Set (M × V n) := {x | code.decode x.2 ≠ x.1}
  let f := blockLog (n := n) (gaussianIota a b ρ c)
  let T : Set (M × V n × V n) := {x | packingDecoder f t (x.2.1,w) ≠ some x.1}
  have hs : Measurable code.signal := code.encode_measurable.comp
    (code.msg_measurable.prodMk (code.state_measurable.prodMk code.seed_measurable))
  have hp : Measurable p := code.msg_measurable.prodMk
    ((hs.add code.state_measurable).add code.noiseY_measurable)
  have hS : MeasurableSet S := (measurableSet_eq_fun
    (code.decode_measurable.comp measurable_snd) measurable_fst).compl
  letI : MeasurableSpace (Option M) := ⊤
  letI : MeasurableSingletonClass (Option M) := ⟨fun _ => trivial⟩
  have hf : Measurable f := by unfold f blockLog gaussianIota; fun_prop
  have hD := packingDecoder_measurable (M := M) (J := Fin (l+1)) hf t
  have hT : MeasurableSet T := (measurableSet_eq_fun (hD.comp (by fun_prop))
    ((measurable_of_countable (some : M → Option M)).comp measurable_fst)).compl
  change ((code.law.toMeasure.map p) S).toReal ≤ ((code.law.toMeasure.map q) T).toReal
  rw [Measure.map_apply hp hS,
    Measure.map_apply (normalizedObservation_measurable code) hT]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro z hbad hgood
  apply hbad
  have he : packingDecoder f t ((q z).2.1,w) = some (q z).1 := hgood
  change (packingDecoder f t ((q z).2.1,w)).getD 0 = (q z).1
  rw [he] <;> rfl

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``posteriorBookCode_error
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "posteriorBookCode_error depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
