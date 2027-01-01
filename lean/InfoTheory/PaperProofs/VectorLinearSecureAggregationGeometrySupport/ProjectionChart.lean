import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FiberDegree

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open MvPolynomial
open scoped BigOperators Matrix IntermediateField
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {L : ℕ}

def value : Binary F →ₐ[F] RatFunc F :=
  (IsScalarTower.toAlgHom F (Polynomial F) (RatFunc F)).comp (aeval ![Polynomial.X,1])

lemma value_ne {U : Binary F} (hu : U.IsHomogeneous L) (hn : U ≠ 0) : value U ≠ 0 :=
  RatFunc.algebraMap_ne_zero (chart_ne hu hn)

variable {f : Fin 3 → Binary F} {Q : Plane F}

/-- The coordinate ratios generate the rational function field on each
nonempty affine chart. This is the function-field definition of birationality. -/
def Birational (f : Fin 3 → Binary F) : Prop :=
  ∀ i, f i ≠ 0 → IntermediateField.adjoin F (Set.range fun j => value (f j) / value (f i)) = ⊤

lemma degree_one_ne (hQ : Defines f Q L) (hl : 2 ≤ L)
    {R : Plane F} (hr : R.IsHomogeneous 1) (hn : R ≠ 0) : aeval f R ≠ 0 := by
  intro hz
  obtain ⟨P,hp⟩ := (hQ.2.2 _).mp hz
  have hne : P ≠ 0 := fun h => hn (by rw [hp,h,mul_zero])
  have hd := hr.totalDegree hn
  rw [hp,totalDegree_mul_eq hQ.1 hne,hQ.2.1.totalDegree hQ.1] at hd;omega

lemma coordinate_ne (hQ : Defines f Q L) (hl : 2 ≤ L) (i : Fin 3) : f i ≠ 0 := by
  simpa using degree_one_ne hQ hl (isHomogeneous_X F i) (X_ne_zero i)

def difference (f : Fin 3 → Binary F) (p : Fin 3 → F) (e : Equiv.Perm (Fin 3)) (j : Fin 3) :=
  f (e j) - C (p (e j)/p (e 0))*f (e 0)

lemma diff_hom (hf : ∀ i, (f i).IsHomogeneous L) (p : Fin 3 → F) (e : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (difference f p e j).IsHomogeneous L :=
  (hf _).sub ((hf _).C_mul _)

lemma diff_ne (hQ : Defines f Q L) (hl : 2 ≤ L) (p : Fin 3 → F) (e : Equiv.Perm (Fin 3))
    (j : Fin 3) (hj : j ≠ 0) : difference f p e j ≠ 0 := by
  let R : Plane F := X (e j)-C (p (e j)/p (e 0))*X (e 0)
  have hr : R.IsHomogeneous 1 := (isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)
  have hn : R ≠ 0 := by
    intro h
    have he := congrArg (eval (Pi.single (e j) (1:F))) h
    simp [R,Pi.single_apply,hj.symm] at he
  simpa [R,difference] using degree_one_ne hQ hl hr hn

lemma slope_transcendental (hQ : Defines f Q L) (hl : 2 ≤ L)
    (hf : ∀ i, (f i).IsHomogeneous L) (p : Fin 3 → F) (e : Equiv.Perm (Fin 3)) :
    Transcendental F (value (difference f p e 2) / value (difference f p e 1)) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c,hc⟩
  have hu := value_ne (diff_hom hf p e 1) (diff_ne hQ hl p e 1 (by decide))
  have he : value (difference f p e 2) = algebraMap F (RatFunc F) c * value (difference f p e 1) :=
    (div_eq_iff hu).mp hc
  let R : Plane F := X (e 2)-C (p (e 2)/p (e 0))*X (e 0) -
    C c*(X (e 1)-C (p (e 1)/p (e 0))*X (e 0))
  have hr : R.IsHomogeneous 1 :=
    ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)).sub
      (((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)).C_mul _)
  have hn : R ≠ 0 := by
    intro h
    have ht := congrArg (eval (Pi.single (e 2) (1:F))) h
    simp [R,Pi.single_apply] at ht
  have hz := value_ne (show (difference f p e 2-C c*difference f p e 1).IsHomogeneous L from
    (diff_hom hf p e 2).sub ((diff_hom hf p e 1).C_mul c))
    (by simpa [R,difference] using degree_one_ne hQ hl hr hn)
  have hv : value (C c) = algebraMap F (RatFunc F) c := value.commutes c
  exact hz (by rw [map_sub,map_mul,hv];exact sub_eq_zero.mpr he)
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
