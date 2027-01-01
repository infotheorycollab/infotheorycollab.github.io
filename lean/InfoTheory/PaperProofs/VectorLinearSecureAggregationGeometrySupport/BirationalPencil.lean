import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BirationalOrders

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open MvPolynomial ArcBounds
open scoped BigOperators Matrix IntermediateField
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {d L D K : ℕ}
    {f : Fin 3 → Binary F} {Q : Plane F}

/-- The projected multiplicity bound comes from the function field, with
no assumptions on the number or smoothness of the branches. -/
theorem birational_bezout [IsAlgClosed F] (hQ : Defines f Q L) (hl : 2 ≤ L)
    (hf : ∀ i, (f i).IsHomogeneous L) (hb : Birational f)
    (hc : ∀ z : Binary F, (∀ i, z ∣ f i) → IsUnit z)
    (x : Fin K → Fin 3 → F) (hx : ∀ i, x i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∃ u v, x i u * x j v - x i v * x j u ≠ 0)
    {R : Plane F} (hr : R.IsHomogeneous D) (hn : ¬ Q ∣ R) :
    ∑ i, mvPolyMult Q (x i) * mvPolyMult R (x i) ≤ L*D := by
  apply projected_bezout x hx hsep hc hf Q _ hr (mt (hQ.2.2 R).mp hn)
  intro i
  obtain ⟨h,hh,hd,_,hp⟩ := projected_order hQ hl hf hb (hx i)
  exact ⟨h,hh,hd,hp⟩

variable {E : Type} [Field E] [Algebra F E] [IsAlgClosed E] [Infinite E]

def parametrization (hf : ∀ i, (f i).IsHomogeneous (d+1))
    (hc : ∀ z : Binary E, (∀ i, z ∣ baseForms f E i) → IsUnit z)
    (hQ : Defines f Q (d+1))
    (he : Defines (baseForms f E) (MvPolynomial.map (algebraMap F E) Q) (d+1))
    (hb : Birational (baseForms f E)) (hd : 1 ≤ d) : Parametrized E Q d :=
  ⟨f,hf,hc,hQ,geometric_orders he hd hf hb⟩

theorem birational_pencil (hf : ∀ i, (f i).IsHomogeneous (d+1))
    (hc : ∀ z : Binary E, (∀ i, z ∣ baseForms f E i) → IsUnit z)
    (hQ : Defines f Q (d+1))
    (he : Defines (baseForms f E) (MvPolynomial.map (algebraMap F E) Q) (d+1))
    (hb : Birational (baseForms f E)) (hd : 1 ≤ d) :
    Module.finrank F (SyzVecSpace f (d+1)) = d+1 ∧
    ∀ b : Module.Basis (Fin (d+1)) F (SyzVecSpace f (d+1)),
      let A := coeffMat f b
      let B : Fin 2 → Matrix (Fin (d+1)) (Fin (d+1)) F :=
        ![(A 0)⁻¹ * A 1, (A 0)⁻¹ * A 2]
      (∃ a : F, a ≠ 0 ∧ (moving f b).det = C a * Q) ∧
      ((A 0).det ≠ 0 ↔ eval (basePoint 2) Q ≠ 0) ∧
      ((A 0).det ≠ 0 →
        (∃ a : F, a ≠ 0 ∧ (linearPencil B).det = C a * Q) ∧
        ∀ p : Fin 3 → F, p ≠ 0 →
          d+1 - ((linearPencil B).map (eval p)).rank = mvPolyMult Q p) :=
  ⟨dimension_geom E f hf hc Q hQ hd,fun b =>
    thm_syzygy_d E f Q b hc hd hf hQ (geometric_orders he hd hf hb)⟩
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
