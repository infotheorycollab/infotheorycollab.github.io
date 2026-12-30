import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveProjectionGaussian
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

def receiveProjectionTime {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (x : Fin n → Fin N × Bool → ℝ) :=
  (fun t => (receiveProjectionSplit Φ j B e (x t)).1,
   fun t => (receiveProjectionSplit Φ j B e (x t)).2)

/-- The timewise split is a measurable equivalence preserving the relevant
product Lebesgue and standard Gaussian references. -/
theorem receiveProjectionTime_properties {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (hF : ∀ a b, ∑ z, star (receiveFullFrame Φ j B a z) * receiveFullFrame Φ j B b z = if a = b then (1 : ℂ) else 0) :
    let X := ∀ t : Fin L, Fin (flagOutputWidth p q t.val*2) → ℝ
    let Y := Fin ((N-Fintype.card (layerFrameIndex (flagOutputWidth p q) L))*2) → ℝ
    let V : Measure X := Measure.pi (fun t : Fin L => volume)
    let G : Measure X := Measure.pi (fun t : Fin L => vectorGaussian (0 : Fin (flagOutputWidth p q t.val*2) → ℝ) 1)
    (∃ T : (Fin n → Fin N × Bool → ℝ) ≃ᵐ ((Fin n → X) × (Fin n → Y)), ⇑T = receiveProjectionTime Φ j B e) ∧
    (Measure.pi (fun _ : Fin n => (volume : Measure (Fin N × Bool → ℝ)))).map (receiveProjectionTime Φ j B e) =
      (Measure.pi (fun _ : Fin n => V)).prod (Measure.pi (fun _ : Fin n => (volume : Measure Y))) ∧
    (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin N × Bool => gaussianReal 0 1))).map (receiveProjectionTime Φ j B e) =
      (Measure.pi (fun _ : Fin n => G)).prod (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Y) 1)) := by
  let X := ∀ t : Fin L, Fin (flagOutputWidth p q t.val*2) → ℝ
  let Y := Fin ((N-Fintype.card (layerFrameIndex (flagOutputWidth p q) L))*2) → ℝ
  let V : Measure X := Measure.pi (fun t : Fin L => volume)
  let G : Measure X := Measure.pi (fun t : Fin L => vectorGaussian (0 : Fin (flagOutputWidth p q t.val*2) → ℝ) 1)
  let Q : Measure Y := vectorGaussian (0 : Y) 1
  let f := receiveProjectionSplit Φ j B e
  obtain ⟨E,hE⟩ := receiveProjectionSplit_measurableEquiv Φ j B e hF
  let split := MeasurableEquiv.arrowProdEquivProdArrow X Y (Fin n)
  let T := (MeasurableEquiv.piCongrRight (fun _ : Fin n => E)).trans split
  have hT : ⇑T = receiveProjectionTime Φ j B e := by
    funext x
    apply Prod.ext
    · funext t
      change (E (x t)).1 = _
      rw [hE]
      rfl
    · funext t
      change (E (x t)).2 = _
      rw [hE]
      rfl
  have hf : Measurable f := by
    change Measurable (receiveProjectionSplit Φ j B e)
    rw [← hE]
    exact E.measurable
  have hvol := receiveProjectionSplit_map Φ j B e hF
  have hgauss := receiveProjectionSplit_gaussian Φ j B e hF
  refine ⟨⟨T,hT⟩,?_,?_⟩
  · have hsigma : SigmaFinite ((volume : Measure (Fin N × Bool → ℝ)).map f) := by
      rw [show f = receiveProjectionSplit Φ j B e from rfl, hvol]
      infer_instance
    have hp := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure (Fin N × Bool → ℝ))) (f := fun _ : Fin n => f) (hμ := fun _ => hsigma) (fun _ => hf.aemeasurable)
    have hs := measurePreserving_arrowProdEquivProdArrow X Y (Fin n) (fun _ => V) (fun _ => (volume : Measure Y))
    change (Measure.pi (fun _ : Fin n => (volume : Measure (Fin N × Bool → ℝ)))).map _ = _
    rw [show receiveProjectionTime Φ j B e = split ∘ (fun x t => f (x t)) from rfl,
      ← Measure.map_map split.measurable (by fun_prop), hp]
    simp only [show f = receiveProjectionSplit Φ j B e from rfl, hvol]
    exact hs.map_eq
  · have hsigma : SigmaFinite ((Measure.pi (fun _ : Fin N × Bool => gaussianReal 0 1)).map f) := by
      rw [show f = receiveProjectionSplit Φ j B e from rfl, hgauss]
      infer_instance
    have hp := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi (fun _ : Fin N × Bool => gaussianReal 0 1)) (f := fun _ : Fin n => f) (hμ := fun _ => hsigma) (fun _ => hf.aemeasurable)
    have hs := measurePreserving_arrowProdEquivProdArrow X Y (Fin n) (fun _ => G) (fun _ => Q)
    change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin N × Bool => gaussianReal 0 1))).map _ = _
    rw [show receiveProjectionTime Φ j B e = split ∘ (fun x t => f (x t)) from rfl,
      ← Measure.map_map split.measurable (by fun_prop), hp]
    simp only [show f = receiveProjectionSplit Φ j B e from rfl, hgauss]
    exact hs.map_eq
open Lean in
run_cmd do
  for decl in #[``receiveProjectionTime_properties] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
