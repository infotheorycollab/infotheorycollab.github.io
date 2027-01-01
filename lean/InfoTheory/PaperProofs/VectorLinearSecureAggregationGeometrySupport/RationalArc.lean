import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ProjectedBezout
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Balanced

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
open MvPolynomial MovingLines VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {E : Type} [Field E] [Algebra F E]
    {K M d : ℕ} {Q : Plane F}

lemma map_subst {σ τ : Type} (u : σ → MvPolynomial τ F) (R : MvPolynomial σ F) :
    MvPolynomial.map (algebraMap F E) (aeval u R) =
      aeval (fun i => MvPolynomial.map (algebraMap F E) (u i))
        (MvPolynomial.map (algebraMap F E) R) := by
  induction R using MvPolynomial.induction_on with
  | C => simp
  | add p q h k => simp only [map_add,h,k]
  | mul_X p i h => simp only [map_mul,aeval_X,map_X,h]

lemma mult_map (R : Plane F) (p : Fin 3 → F) :
    mvPolyMult (MvPolynomial.map (algebraMap F E) R) (algebraMap F E ∘ p) =
      mvPolyMult R p := by
  have he : shiftPoly (MvPolynomial.map (algebraMap F E) R) (algebraMap F E ∘ p) =
      MvPolynomial.map (algebraMap F E) (shiftPoly R p) := by
    unfold shiftPoly
    rw [map_subst]
    simp
  refine congrArg (fun S : Finset (Fin 3 →₀ ℕ) => if hs : S.Nonempty then (S.image monomDeg).min' (hs.image monomDeg) else 0) (show (shiftPoly (MvPolynomial.map (algebraMap F E) R) (algebraMap F E ∘ p)).support = (shiftPoly R p).support from ?_)
  rw [he,support_map_of_injective _ (algebraMap F E).injective]

structure Parametrized (E : Type) [Field E] [Algebra F E] (Q : Plane F) (d : ℕ) where
  f : Fin 3 → Binary F
  forms : ∀ i, (f i).IsHomogeneous (d+1)
  coprime : ∀ z : Binary E, (∀ i, z ∣ baseForms f E i) → IsUnit z
  defines : Defines f Q (d+1)
  orders : GeometricOrders E f Q d

variable (x : Fin K → Fin 3 → F)
    (hx : ∀ i, x i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∃ u v, x i u * x j v - x i v * x j u ≠ 0)

include hx hsep in
theorem rational_curve (A : Parametrized E Q d)
    (m : Fin K → ℕ) (hm : ∀ i, mvPolyMult Q (x i) = m i) :
    Curve x Q m (d+1) := by
  refine ⟨Nat.succ_pos _,A.defines.1,A.defines.2.1,hm,?_⟩
  intro R L _ hR hnd
  let φ := algebraMap F E
  let y (i : Fin K) := φ ∘ x i
  have hn (i : Fin K) : y i ≠ 0 := by
    intro hz; apply hx i
    ext j; exact φ.injective ((congrFun hz j).trans (map_zero φ).symm)
  have hs (i j : Fin K) (hij : i ≠ j) : ∃ u v, y i u * y j v - y i v * y j u ≠ 0 := by
    obtain ⟨u,v,hu⟩ := hsep i j hij
    refine ⟨u,v,?_⟩
    simpa [y] using (map_ne_zero_iff φ φ.injective).mpr hu
  have hf : ∀ i, (baseForms A.f E i).IsHomogeneous (d+1) := fun i => (A.forms i).map φ
  have ho (i : Fin K) : ∃ h : Binary E, h ≠ 0 ∧
      h.IsHomogeneous (mvPolyMult (MvPolynomial.map φ Q) (y i)) ∧ Projects (baseForms A.f E) (y i) h := by
    rw [mult_map]
    by_cases h : eval (x i) Q = 0
    · obtain ⟨g,hg,hg',_,hd⟩ := A.orders (x i) (hx i) h
      exact ⟨g,hg',hg,hd⟩
    · have hz : mvPolyMult Q (x i) = 0 := by
        by_contra hh
        exact h ((mvPolyMult_pos_iff A.defines.1).mp (Nat.pos_of_ne_zero hh))
      rw [hz]
      exact ⟨1,one_ne_zero,by simpa using isHomogeneous_C (Fin 2) (1:E),fun _ _ => one_dvd _⟩
  have he : aeval (baseForms A.f E) (MvPolynomial.map φ R) ≠ 0 := by
    intro hz
    apply hnd
    apply (A.defines.2.2 R).mp
    apply MvPolynomial.map_injective φ φ.injective
    rw [map_zero,map_subst]
    exact hz
  have hb := projected_bezout y hn hs A.coprime hf (MvPolynomial.map φ Q) ho (hR.map φ) he
  simpa only [φ,y,mult_map,hm] using hb

variable [Infinite E]
theorem Parametrized.pencil (A : Parametrized E Q d) (hd : 1 ≤ d)
    (hoff : eval (basePoint 2) Q ≠ 0) :
    ∃ B : Fin 2 → Matrix (Fin (d+1)) (Fin (d+1)) F, ∀ p : Fin 3 → F, p ≠ 0 →
      d+1 - ((linearPencil B).map (eval p)).rank = mvPolyMult Q p := by
  have he := dimension_geom E A.f A.forms A.coprime Q A.defines hd
  let b := Module.finBasisOfFinrankEq F _ he
  obtain ⟨_,hiff,hb⟩ := thm_syzygy_d E A.f Q b A.coprime hd A.forms A.defines A.orders
  exact ⟨_,(hb (hiff.mpr hoff)).2⟩

theorem bertini [Fintype F] [DecidableEq F]
    {inst : VLSAInstance F M 1 8} (H : AdaptedBasis inst 2)
    {S : Fin 8 → Plane F} (hS : ∀ j, Parametrized E (S j) 5)
    (hp : ∀ i, point H i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∃ u v,
      point H i u * point H j v - point H i v * point H j u ≠ 0)
    (hprofile : ∀ j i, mvPolyMult (S j) (point H i) = if i = j then 3 else 2)
    (hoff : ∀ j, eval (basePoint 2) (S j) ≠ 0) :
    (fun _ => 31/48) ∈ inst.R_lin_single 48 ∧ inst.R_Z_lin_star = 31/48 ∧
    3/4 ≤ inst.R_Z_lin_cap 1 ∧ 11/16 ≤ inst.R_Z_lin_cap 2 ∧
    2/3 ≤ inst.R_Z_lin_cap 3 ∧ 21/32 ≤ inst.R_Z_lin_cap 4 ∧
    13/20 ≤ inst.R_Z_lin_cap 5 ∧ 31/48 ≤ inst.R_Z_lin_cap 6 := by
  have hq (j : Fin 8) : Curve (point H) (S j) (fun i => if i = j then 3 else 2) 6 :=
    rational_curve _ hp hsep (hS j) _ (hprofile j)
  obtain ⟨h₁,h₂⟩ := eight_exact H hq (fun j => (hS j).pencil (by decide) (hoff j)) hp
  exact ⟨h₁,h₂,six_levels H hq⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
