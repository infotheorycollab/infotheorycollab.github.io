import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveGaussianScale
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveTransposeGaussian
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
set_option maxHeartbeats 1600000

theorem receiveFlatLinear_gaussian_one {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (hF : ∀ a b, ∑ z, star (receiveFullFrame Φ j B a z) * receiveFullFrame Φ j B b z = if a = b then (1 : ℂ) else 0) :
    (vectorGaussian (0 : Fin (n*mimoQuadratureCount N) → ℝ) 1).map (receiveFlatLinearMap Φ j B e) =
      vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex (fun t => flagOutputWidth p q t*2) n L)) → ℝ) 1 := by
  let w : ℕ → ℕ := fun t => flagOutputWidth p q t*2
  let A := Fin N × Bool
  let C := Fin (mimoQuadratureCount N)
  let ν := gaussianReal 0 1
  let conv : (C → ℝ) → A → ℝ := fun x a => x ((Fintype.equivFin A) a)
  have hc : (Measure.pi (fun _ : C => ν)).map conv = Measure.pi (fun _ : A => ν) := by
    have h := Measure.pi_map_piCongrLeft (Fintype.equivFin A).symm (fun _ : A => ν)
    convert h using 1
    congr 1
    funext x a
    simp [conv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hcm : Measurable conv := by unfold conv; fun_prop
  haveI : SigmaFinite ((Measure.pi (fun _ : C => ν)).map conv) := by rw [hc]; infer_instance
  have hct := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi (fun _ : C => ν))
    (f := fun _ : Fin n => conv) (fun _ => hcm.aemeasurable)
  have hconvert : (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : C => ν))).map (fun x t => conv (x t)) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : A => ν)) := by
    rw [hct]
    simp only [hc]
  obtain ⟨_,_,htime⟩ := receiveProjectionTime_properties (n := n) Φ j B e hF
  let X := Fin n → (a : Fin L) → Fin (w a.val) → ℝ
  let Y := Fin n → Fin ((N-Fintype.card (layerFrameIndex (flagOutputWidth p q) L))*2) → ℝ
  have hfirst := congrArg (fun μ : Measure (X × Y) => μ.map Prod.fst) htime
  have hfirst' : (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : A => ν))).map
      (fun x => (receiveProjectionTime Φ j B e x).1) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun a : Fin L => vectorGaussian (0 : Fin (w a.val) → ℝ) 1)) := by
    rw [Measure.map_map measurable_fst (by
      obtain ⟨T,hT⟩ := (receiveProjectionTime_properties (n := n) Φ j B e hF).1
      rw [← hT]
      exact T.measurable)] at hfirst
    simpa [ν, w, Function.comp_def] using hfirst
  let E := layerTimeFlattenEquiv w n L
  have hflat : (Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin (w a.val) → ℝ) 1))).map E.symm =
      vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex w n L)) → ℝ) 1 := by
    rw [← layerTimeFlattenEquiv_gaussian w n L 1, Measure.map_map E.symm.measurable E.measurable,
      E.symm_comp_self, Measure.map_id]
  rw [show (⇑(receiveFlatLinearMap Φ j B e)) = receiveFlatProjection Φ j B e ∘ blockUnflatten n (mimoQuadratureCount N) from rfl,
    ← Measure.map_map (by unfold receiveFlatProjection receiveProjectionTime receiveProjectionSplit layerComplementSplit layerVolumeReindex realFrameCoordinates; fun_prop) (blockUnflatten n (mimoQuadratureCount N)).measurable,
    blockUnflatten_gaussian]
  change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : C => ν))).map _ = _
  have hproj : Measurable (fun x : Fin n → A → ℝ => (receiveProjectionTime Φ j B e x).1) := by
    obtain ⟨T,hT⟩ := (receiveProjectionTime_properties (n := n) Φ j B e hF).1
    have ht : Measurable (receiveProjectionTime (n := n) Φ j B e) := by rw [← hT]; exact T.measurable
    exact measurable_fst.comp ht
  have hconvtime : Measurable (fun x : Fin n → C → ℝ => fun t => conv (x t)) := by
    unfold conv
    fun_prop
  rw [show receiveFlatProjection Φ j B e = E.symm ∘ receiveLayerTranspose w n L ∘ (fun x => (receiveProjectionTime Φ j B e x).1) ∘ (fun x t => conv (x t)) from rfl,
    ← Measure.map_map E.symm.measurable ((receiveLayerTranspose w n L).measurable.comp (hproj.comp hconvtime)),
    ← Measure.map_map (receiveLayerTranspose w n L).measurable (hproj.comp hconvtime),
    ← Measure.map_map hproj hconvtime, hconvert, hfirst', receiveLayerTranspose_gaussian, hflat]

open Lean in
run_cmd do
  for decl in #[``receiveFlatLinear_gaussian_one] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
