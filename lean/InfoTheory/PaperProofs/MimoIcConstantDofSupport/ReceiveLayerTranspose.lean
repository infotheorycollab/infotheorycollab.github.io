import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTimeFlattenGaussian
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

def receiveLayerTranspose (width : ℕ → ℕ) (n L : ℕ) :
    (Fin n → (a : Fin L) → Fin (width a.val) → ℝ) ≃ᵐ
      ((a : Fin L) → Fin n → Fin (width a.val) → ℝ) where
  toFun x a t := x t a
  invFun x t a := x a t
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun (x : Fin n → (a : Fin L) → Fin (width a.val) → ℝ) a t i => x t a i)
    fun_prop
  measurable_invFun := by
    change Measurable (fun (x : (a : Fin L) → Fin n → Fin (width a.val) → ℝ) t a i => x a t i)
    fun_prop

theorem receiveLayerTranspose_add (width : ℕ → ℕ) (n L : ℕ)
    (x y : Fin n → (a : Fin L) → Fin (width a.val) → ℝ) :
    receiveLayerTranspose width n L (x+y) =
      receiveLayerTranspose width n L x + receiveLayerTranspose width n L y := by rfl

open Lean in
run_cmd do
  for decl in #[``receiveLayerTranspose_add] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
