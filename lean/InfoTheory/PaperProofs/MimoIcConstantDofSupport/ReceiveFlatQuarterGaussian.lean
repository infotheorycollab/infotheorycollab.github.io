import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFlatGaussian
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
set_option maxHeartbeats 1600000

theorem receiveFlatLinear_gaussian_quarter {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (hF : ∀ a b, ∑ z, star (receiveFullFrame Φ j B a z) * receiveFullFrame Φ j B b z = if a = b then (1 : ℂ) else 0) :
    (vectorGaussian (0 : Fin (n*mimoQuadratureCount N) → ℝ) (1/4)).map (receiveFlatLinearMap Φ j B e) =
      vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex (fun t => flagOutputWidth p q t*2) n L)) → ℝ) (1/4) := by
  let A := receiveFlatLinearMap (n := n) Φ j B e
  have hm : Measurable A := A.toContinuousLinearMap.measurable
  rw [← vectorGaussian_scale_half (n*mimoQuadratureCount N), Measure.map_map hm (by fun_prop),
    ← vectorGaussian_scale_half (Fintype.card (layerTimeIndex (fun t => flagOutputWidth p q t*2) n L)),
    ← receiveFlatLinear_gaussian_one (n := n) Φ j B e hF, Measure.map_map (by fun_prop) hm]
  congr 1
  funext x
  exact map_smul A (1/2 : ℝ) x

open Lean in
run_cmd do
  for decl in #[``receiveFlatLinear_gaussian_quarter] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
