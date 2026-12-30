import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFlatPhysicalLaw
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
set_option maxHeartbeats 1600000

theorem receiveFlatLinear_smul {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (c : ℝ) (x : Fin (n * mimoQuadratureCount N) → ℝ) :
    receiveFlatLinear Φ j B e (c • x) = c • receiveFlatLinear Φ j B e x := by
  let E := layerTimeFlattenEquiv (fun t => flagOutputWidth p q t * 2) n L
  apply E.injective
  have hp := receiveFlatProjection_physical Φ j B e (blockUnflatten n (mimoQuadratureCount N) (c • x))
  have hq := receiveFlatProjection_physical Φ j B e (blockUnflatten n (mimoQuadratureCount N) x)
  change E (receiveFlatProjection Φ j B e _) = E (c • receiveFlatProjection Φ j B e _)
  have he : E (c • receiveFlatProjection Φ j B e (blockUnflatten n (mimoQuadratureCount N) x)) =
      c • E (receiveFlatProjection Φ j B e (blockUnflatten n (mimoQuadratureCount N) x)) := by rfl
  rw [he, hp, hq]
  funext t s a
  have hx : mimoOutputComplex (blockUnflatten n (mimoQuadratureCount N) (c • x) s) =
      c • mimoOutputComplex (blockUnflatten n (mimoQuadratureCount N) x s) := by
    funext b
    simp [mimoOutputComplex, blockUnflatten_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_add, mul_assoc]
  rw [hx, map_smul]
  rfl

def receiveFlatLinearMap {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N) :
    (Fin (n * mimoQuadratureCount N) → ℝ) →ₗ[ℝ]
      (Fin (Fintype.card (layerTimeIndex (fun t => flagOutputWidth p q t * 2) n L)) → ℝ) where
  toFun := receiveFlatLinear Φ j B e
  map_add' := receiveFlatLinear_add Φ j B e
  map_smul' := receiveFlatLinear_smul Φ j B e

open Lean in
run_cmd do
  for decl in #[``receiveFlatLinear_smul, ``receiveFlatLinearMap] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
