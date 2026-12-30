import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayeredEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularFlatKL
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 1600000

/-- A physical projected cross output has finite flattened Gaussian KL and moments. -/
theorem physical_projected_flat_bounds {K M N L n : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q) (hK : 0 < K)
    (Ψ : ∀ i : Fin K, layerFrameIndex (flagInputWidth p q) L → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hΨ : ∀ i a b, ∑ z, star (Ψ i a z) * Ψ i b z = if a = b then (1 : ℂ) else 0)
    (hspan : ∀ i, Submodule.span ℂ (Set.range (Ψ i)) = ⊤)
    (hΦ : ∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0)
    (hmΨ : ∀ i t a, Ψ i ⟨t,a⟩ ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (ε : ℝ) (hε : 0 < ε)
    (ν : Fin K → Measure (Fin n → Fin M → ℂ)) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i t b, Integrable (fun x => ‖x t b‖^2) (ν i)) (j : Fin K) :
    let w := fun a => flagOutputWidth p q a * 2
    let V := (physicalCrossOutputLaw (flagInputWidth p q) (flagOutputWidth p q) H Φ j ε ν).snd.map
      (layerTimeFlattenEquiv w n L).symm
    (∀ i, Integrable (fun x => (x i)^2) V) ∧
      klDiv V (vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex w n L)) → ℝ) 1) ≠ ⊤ := by
  let u := flagInputWidth p q
  let w := flagOutputWidth p q
  let ψ := fun i t a => Ψ i ⟨t,a⟩
  let A := fun j t => physicalCrossLayerMap u w H ψ Φ j t t
  have hψ : ∀ i t a b, ∑ z, star (ψ i t a z) * ψ i t b z = if a = b then (1 : ℂ) else 0 := by
    intro i t a b
    simpa [ψ] using hΨ i ⟨t,a⟩ ⟨t,b⟩
  have hg (t : Fin L) := physicalCrossLayerMap_diagonal_geometry F hK ψ Φ hψ hΦ hmΨ hmΦ t
  let v : ℝ≥0 := ⟨ε/2, by positivity⟩
  have hv : v ≠ 0 := ne_of_gt (show 0 < v from by change 0 < ε/2; positivity)
  let R := fun i => (ν i).map (layerCleanCoordinates (Ψ i))
  have hclean (i : Fin K) : Measurable (layerCleanCoordinates (n := n) (Ψ i)) := by
    unfold layerCleanCoordinates layerFrameCoordinate
    fun_prop
  haveI : ∀ i, IsProbabilityMeasure (R i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hclean i).aemeasurable).mpr inferInstance
  have hR (i : Fin K) (t : Fin L) (u' : Fin n) (a : Fin (u t.val*2)) :
      Integrable (fun x : LayerBlocks (fun a => u a*2) n L => (x t u' a)^2) (R i) := by
    have hf : Measurable (fun x : LayerBlocks (fun a => u a*2) n L => (x t u' a)^2) := by fun_prop
    apply (integrable_map_measure hf.aestronglyMeasurable (hclean i).aemeasurable).2
    exact layerCleanCoordinates_sq_integrable (Ψ i) (ν i) (hν i) t u' a
  let b := fun j t => physicalHigherLayerShift (m := n) u w H ψ Φ j t
  have hb : ∀ j t, Measurable (b j t) := fun j t => physicalHigherLayerShift_measurable u w H ψ Φ j t
  have hshift (t : Fin L) (u' : Fin n) (a : Fin (w t.val*2)) :
      Integrable (fun γ => (b j t γ u' a)^2)
        (Measure.pi (fun i => (layerLatentPast (fun a => u a*2) (R i) v t).fst)) := by
    apply physicalHigherLayerShift_sq_integrable u w H ψ Φ j t
      (fun i => (layerLatentPast (fun a => u a*2) (R i) v t).fst) ?_ u' a
    exact fun i p q a => layerLatentPast_prefix_sq (fun a => u a*2) (R i) v t p q a (hR i)
  have hh := triangularOutput_flat_bounds (fun a => u a*2) (fun a => w a*2) R v hv (A j) (b j)
    (hb j) (fun t => (hg t).2.2.2.2.2.1 j) hR hshift
  have horth : ∀ (i : Fin K) (a b : layerFrameIndex u L),
      ∑ z, star (ψ i a.1 a.2 z) * ψ i b.1 b.2 z = if a = b then (1 : ℂ) else 0 := by
    intro i a b
    simpa [ψ] using hΨ i a b
  have hs : ∀ i, Submodule.span ℂ (Set.range (fun a : layerFrameIndex u L => ψ i a.1 a.2)) = ⊤ := by
    simpa [ψ] using hspan
  have hz : ∀ t z : Fin L, t.val < z.val → physicalCrossLayerMap u w H ψ Φ j t z = 0 :=
    fun t z h => physicalCrossLayerMap_eq_zero_of_flag F ψ Φ hmΨ hmΦ j t z h
  have hout := physicalCrossOutputLaw_snd_eq_triangular u w H ψ Φ horth hs j hz ε hε.le ν
  have hframe (i : Fin K) : (fun a : layerFrameIndex u L => ψ i a.1 a.2) = Ψ i := by
    funext a
    cases a
    rfl
  simp_rw [hframe] at hout
  dsimp only
  rw [hout]
  exact hh

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``physical_projected_flat_bounds).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "physical_projected_flat_bounds depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
