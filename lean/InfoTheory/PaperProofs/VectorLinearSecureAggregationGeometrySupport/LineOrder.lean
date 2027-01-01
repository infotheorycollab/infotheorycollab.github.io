import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FiberDegree

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open Polynomial
open scoped BigOperators Matrix IntermediateField
set_option maxHeartbeats 1800000
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] {L : ℕ}

def line (Q : Plane F) (p : Fin 3 → F) (v : Fin 3 → E) : E[X] :=
  MvPolynomial.aeval (fun i => X * C (v i) + algebraMap F E[X] (p i)) Q

lemma line_degree {Q : Plane F} (hq : Q.IsHomogeneous L) (p : Fin 3 → F) (v : Fin 3 → E) :
    (line Q p v).natDegree ≤ L := by
  apply restriction_degree hq
  intro i
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_mul_le.trans (by simp))
  · rw [IsScalarTower.algebraMap_apply F E E[X],← C_eq_algebraMap];simp

lemma line_power {Q : Plane F} (hn : Q ≠ 0) (p : Fin 3 → F) (v : Fin 3 → E) :
    X ^ mvPolyMult Q p ∣ line Q p v := by
  let w (i : Fin 3) := (X : E[X])*C (v i)
  have he : line Q p v = MvPolynomial.aeval w (shiftPoly Q p) := by
    unfold shiftPoly;rw [MvPolynomial.comp_aeval_apply];simp [line,w]
  rw [he,(shiftPoly Q p).as_sum,map_sum]
  apply Finset.dvd_sum
  intro m hm
  have hd := (le_mvPolyMult_iff hn).mp le_rfl m hm
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype m _ (by simp),map_mul,map_prod]
  apply dvd_mul_of_dvd_right
  refine dvd_trans (pow_dvd_pow X hd) ?_
  have hd' : monomDeg m = ∑ i : Fin 3, m i :=
    Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)
  rw [hd',← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [map_pow,MvPolynomial.aeval_X]
  exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _

lemma line_eval {A : Type} [Field A] [Algebra E A] [Algebra F A] [IsScalarTower F E A]
    (Q : Plane F) (p : Fin 3 → F) (v : Fin 3 → E) (x : A) :
    aeval x (line Q p v) = MvPolynomial.aeval
      (fun i => x * algebraMap E A (v i) + algebraMap F A (p i)) Q := by
  let φ : E[X] →ₐ[F] A := (aeval x).restrictScalars F
  change φ _ = _
  unfold line
  rw [MvPolynomial.comp_aeval_apply]
  simp [φ,IsScalarTower.algebraMap_apply F E E[X],
    IsScalarTower.algebraMap_apply F E A]
  congr 2;funext i;rw [mul_comm x]

/-- A nonzero point on the generic line away from the center generates an
extension of degree at most the degree left after removing the center. -/
lemma order_bound {A : Type} [Field A] [Algebra E A]
    {Q : Plane F} (hn : Q ≠ 0) (hq : Q.IsHomogeneous L) {p : Fin 3 → F} {v : Fin 3 → E}
    (h : line Q p v ≠ 0) {x : A} (hx : x ≠ 0) (hz : aeval x (line Q p v) = 0)
    (hb : E⟮x⟯ = ⊤) : mvPolyMult Q p + Module.finrank E A ≤ L := by
  obtain ⟨R,hR⟩ := line_power hn p v
  have hr : R ≠ 0 := fun he => h (by rw [hR,he,mul_zero])
  have he : aeval x R = 0 := by
    rw [hR,map_mul,map_pow,aeval_X] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hx)
  have hi : IsAlgebraic E x := ⟨R,hr,he⟩
  have hd := IntermediateField.adjoin.finrank hi.isIntegral
  rw [hb,IntermediateField.finrank_top'] at hd
  have ht : Module.finrank E A ≤ R.natDegree := hd.trans_le
    (natDegree_le_of_dvd (minpoly.dvd _ _ he) hr)
  have hu := line_degree hq p v
  rw [hR,natDegree_mul (pow_ne_zero _ X_ne_zero) hr,natDegree_X_pow] at hu
  omega

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
