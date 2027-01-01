import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ProjectedBezout
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Homogenize

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open Polynomial
open scoped BigOperators Matrix IntermediateField
set_option maxHeartbeats 1800000
noncomputable section
variable {F E : Type} [Field F] [Field E] {L : ℕ}

lemma restriction_degree [Algebra F E] {n : ℕ} {P : MvPolynomial (Fin n) F}
    (hP : P.IsHomogeneous L) (u : Fin n → E[X]) (hu : ∀ i, (u i).natDegree ≤ 1) :
    (MvPolynomial.aeval u P).natDegree ≤ L := by
  unfold MvPolynomial.IsHomogeneous at hP
  induction hP using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [map_add];exact natDegree_add_le_of_degree_le hp hq
  | monomial d r hd =>
    rw [show (1 : Fin n → ℕ) = fun _ => 1 from rfl,← Finsupp.degree_eq_weight_one] at hd
    have he : d.degree = ∑ i : Fin n, d i :=
      Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)
    rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype d _ (by simp),map_mul,
      MvPolynomial.aeval_C,map_prod,← hd,he]
    refine (natDegree_mul_le.trans ?_)
    have hc : (algebraMap F E[X] r).natDegree = 0 := by
      rw [IsScalarTower.algebraMap_apply F E E[X],← C_eq_algebraMap,natDegree_C]
    rw [hc,zero_add]
    refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_pow,MvPolynomial.aeval_X,natDegree_pow]
    simpa [mul_comm] using Nat.mul_le_mul_left (d i) (hu i)

def affineChart (U : Binary F) : F[X] := MvPolynomial.aeval ![X,1] U

lemma chart_degree {U : Binary F} (hu : U.IsHomogeneous L) : (affineChart U).natDegree ≤ L :=
  restriction_degree hu _ (by intro i;fin_cases i <;> simp)

lemma chart_ne {U : Binary F} (hu : U.IsHomogeneous L) (hn : U ≠ 0) : affineChart U ≠ 0 := by
  intro hz
  have he := homogenize_eq_of_isHomogeneous hu (show MvPolynomial.aeval ![X,1] U = 0 from hz)
  exact hn (by simpa using he.symm)

/-- Projecting to the slope cancels precisely a common homogeneous factor,
including a possible factor supported at infinity. -/
lemma shared_factor {U V : Binary F} (hu : U.IsHomogeneous L) (hv : V.IsHomogeneous L)
    (hn : U ≠ 0) (hn' : V ≠ 0) {g : RatFunc F}
    (hg : g = algebraMap F[X] (RatFunc F) (affineChart V) /
      algebraMap F[X] (RatFunc F) (affineChart U)) :
    ∃ h : Binary F, h ≠ 0 ∧ h.IsHomogeneous (L - Module.finrank F⟮g⟯ (RatFunc F)) ∧
      h ∣ U ∧ h ∣ V := by
  have ha := chart_ne hu hn
  have hb := chart_ne hv hn'
  have he := (RatFunc.num_mul_eq_mul_denom_iff ha).mpr hg
  have hd : g.denom ∣ affineChart U := g.isCoprime_num_denom.symm.dvd_of_dvd_mul_left
    (by rw [he];exact dvd_mul_left _ _)
  obtain ⟨w,hw⟩ := hd
  have hw' : w ≠ 0 := fun h => ha (by rw [hw,h,mul_zero])
  have hwv : affineChart V = g.num * w := by
    apply mul_right_cancel₀ g.denom_ne_zero
    rw [← he,hw];ring
  have hnum : g.num ≠ 0 := fun h => hb (by rw [hwv,h,zero_mul])
  let D := max g.num.natDegree g.denom.natDegree
  have hle : w.natDegree + D ≤ L := by
    have h1 := chart_degree hu
    have h2 := chart_degree hv
    rw [hw,natDegree_mul g.denom_ne_zero hw'] at h1
    rw [hwv,natDegree_mul hnum hw'] at h2
    unfold D;omega
  rw [RatFunc.finrank_eq_max_natDegree]
  have he' : L-D+D = L := by omega
  have hdeg : w.natDegree ≤ L-D := by omega
  refine ⟨w.homogenize (L-D),mt (eq_zero_of_homogenize_eq_zero hdeg) hw',
    isHomogeneous_homogenize w,⟨g.denom.homogenize D,?_⟩,⟨g.num.homogenize D,?_⟩⟩
  · rw [← homogenize_mul _ _ hdeg (show g.denom.natDegree ≤ D from le_max_right _ _),
      he',mul_comm,← hw]
    exact (homogenize_eq_of_isHomogeneous hu rfl).symm
  · rw [← homogenize_mul _ _ hdeg (show g.num.natDegree ≤ D from le_max_left _ _),
      he',mul_comm,← hwv]
    exact (homogenize_eq_of_isHomogeneous hv rfl).symm

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
