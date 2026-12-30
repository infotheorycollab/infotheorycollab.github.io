import InfoTheory.PaperProofs.MimoIcConstantDofSupport.RealFrameVolume
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- The full real quadrature frame is a measurable equivalence, with the
inverse furnished by reconstruction in the associated orthonormal basis. -/
theorem realFrameCoordinates_measurableEquiv {N : ℕ} (F : Fin N → Fin N → ℂ)
    (hF : ∀ i k, ∑ b, star (F i b) * F k b = if i = k then (1 : ℂ) else 0) :
    ∃ e : (Fin N × Bool → ℝ) ≃ᵐ (Fin (N*2) → ℝ), ⇑e = realFrameCoordinates F := by
  let row : Fin (N*2) → EuclideanSpace ℝ (Fin N × Bool) := fun i =>
    WithLp.toLp 2 (fun u => realFrame F (Pi.single u.1 (if u.2 then Complex.I else 1)) i)
  have ho : Orthonormal ℝ row := by
    rw [orthonormal_iff_ite]
    intro i k
    have hh := realFrame_orthonormal F hF i k
    change inner ℝ (row i) (row k) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [row, dotProduct, mul_comm] using hh
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range row) := by
    have h := ho.linearIndependent.span_eq_top_of_card_eq_finrank'
    apply le_of_eq
    symm
    apply h
    simp
  let b : OrthonormalBasis (Fin (N*2)) ℝ (EuclideanSpace ℝ (Fin N × Bool)) :=
    OrthonormalBasis.mk ho hspan
  let e := (MeasurableEquiv.toLp 2 (Fin N × Bool → ℝ)).trans
    (b.repr.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin (N*2) → ℝ)).symm)
  refine ⟨e,?_⟩
  funext x i
  change b.repr (WithLp.toLp 2 x) i = realFrameCoordinates F x i
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [realFrameCoordinates, row, dotProduct, mul_comm]
open Lean in
run_cmd do
  for decl in #[``realFrameCoordinates_measurableEquiv] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
