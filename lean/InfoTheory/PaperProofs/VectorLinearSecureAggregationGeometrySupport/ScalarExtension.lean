import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.MovingLines
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Moving-line determinant at arbitrary base points, including finite fields
where no rational point is known to be off the curve. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section

variable {E : Type} [Field E] [Infinite E]

/-- A generic projection away from the third coordinate is coprime. Each
irreducible factor of the third form excludes at most one scalar. -/
lemma projection (g : Fin 3 → Binary E) (hne : g 2 ≠ 0)
    (hc : ∀ z : Binary E, (∀ i, z ∣ g i) → IsUnit z) :
    ∃ c : E, IsRelPrime (g 2) (g 1 - C c * g 0) := by
  classical
  let bad (z : Binary E) : Set E := {c | z ∣ g 1 - C c * g 0}
  have finite (z : Binary E) (hz : z ∈ factors (g 2)) : (bad z).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra hxy
    have hu : IsUnit (C (x-y) : Binary E) :=
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy)).map C
    have h0 : z ∣ g 0 := by
      apply hu.dvd_mul_left.mp
      rw [map_sub,show (C x - C y) * g 0 =
        (g 1 - C y * g 0) - (g 1 - C x * g 0) by ring]
      exact dvd_sub hy hx
    have h1 : z ∣ g 1 := by simpa using dvd_add hx (dvd_mul_of_dvd_right h0 (C x))
    apply (irreducible_of_factor z hz).not_isUnit
    apply hc
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact dvd_of_mem_factors hz
  let T := (factors (g 2)).toFinset
  have ht : (⋃ z ∈ (T : Set (Binary E)), bad z).Finite :=
    T.finite_toSet.biUnion fun z hz => finite z (Multiset.mem_toFinset.mp hz)
  obtain ⟨c,hh⟩ := ht.exists_notMem
  refine ⟨c,(isRelPrime_iff_no_prime_factors hne).mpr ?_⟩
  intro z hz hd hp
  obtain ⟨v,hv,ha⟩ := exists_mem_factors_of_dvd hne hp.irreducible hz
  exact hh (Set.mem_biUnion (Multiset.mem_toFinset.mpr hv) (ha.dvd_iff_dvd_left.mp hd : c ∈ bad v))

variable {d : ℕ}
omit [Infinite E] in
lemma projective_inj (g : Fin 3 → Binary E) (hd : (g 2).IsHomogeneous (d+1))
    (hn : g 2 ≠ 0) (c : E) (hc : IsRelPrime (g 2) (g 1 - C c * g 0))
    (z : SyzVecSpace g (d+1)) (hz : z.val 0 + c • z.val 1 = 0) : z = 0 := by
  have he := syz_eq g z
  have h0 := eq_neg_of_add_eq_zero_left hz
  rw [Fin.sum_univ_three,h0,map_neg,map_smul,smul_eq_C_mul] at he
  have h : homBivarOfVec d (z.val 1) * (g 1 - C c * g 0) +
      homBivarOfVec d (z.val 2) * g 2 = 0 := by linear_combination he
  have hdv : g 2 ∣ homBivarOfVec d (z.val 1) :=
    hc.dvd_of_dvd_mul_right (by rw [eq_neg_of_add_eq_zero_left h]; exact dvd_neg.mpr (dvd_mul_left _ _))
  have h1 : homBivarOfVec d (z.val 1) = 0 := by
    by_contra hne
    obtain ⟨w,hw⟩ := hdv
    have hw' : w ≠ 0 := fun h => hne (by rw [hw,h,mul_zero])
    have he := (homBivarOfVec_isHomogeneous d (z.val 1)).totalDegree hne
    rw [hw,totalDegree_mul_eq hn hw',hd.totalDegree hn] at he
    omega
  rw [h1,zero_mul,zero_add] at h
  have h2 := (mul_eq_zero.mp h).resolve_right hn
  have hz1 : z.val 1 = 0 := homBivarOfVec_injective d (h1.trans (map_zero _).symm)
  apply Subtype.ext
  funext i; fin_cases i
  · change z.val 0 = 0; rw [h0,hz1,smul_zero,neg_zero]
  · exact hz1
  · exact homBivarOfVec_injective d (h2.trans (map_zero _).symm)

variable {F : Type} [Field F] [Algebra F E] (f : Fin 3 → Binary F)

def baseForms (E : Type) [Field E] [Algebra F E] (i : Fin 3) : Binary E :=
  MvPolynomial.map (algebraMap F E) (f i)

omit [Infinite E] in
def liftSyz (E : Type) [Field E] [Algebra F E] (z : SyzVecSpace f (d+1)) :
    SyzVecSpace (baseForms f E) (d+1) := by
  refine ⟨fun i j => algebraMap F E (z.val i j),?_⟩
  rw [← syzMap_ker,LinearMap.mem_ker]
  have he := congrArg (MvPolynomial.map (algebraMap F E)) (syz_eq f z)
  simpa [syzMap,homBivarOfVec,baseForms,map_sum] using he

variable (E) in
omit [Infinite E] in
lemma lift_independent {m : ℕ} (z : Fin m → SyzVecSpace f (d+1)) (hz : LinearIndependent F z) :
    LinearIndependent E (fun i => liftSyz f E (z i)) := by
  let v (i : Fin m) (u : Fin 3 × Fin (d+1)) := (z i).val u.1 u.2
  have hv : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff] at hz ⊢
    intro a ha
    apply hz
    apply Subtype.ext
    ext j k
    simpa [v,Finset.sum_apply] using congrFun ha (j,k)
  have he : LinearIndependent E (fun i => algebraMap F E ∘ v i) :=
    linearIndependent_algebraMap_comp_iff.mpr hv
  rw [Fintype.linearIndependent_iff] at he ⊢
  intro a ha
  apply he
  ext u
  have h := congrArg (fun x : SyzVecSpace (baseForms f E) (d+1) => x.val u.1 u.2) ha
  simpa [v,liftSyz,Finset.sum_apply] using h

def evalAt (d : ℕ) (c : E) (g : Fin 3 → Binary E) :
    SyzVecSpace g (d+1) →ₗ[E] (Fin (d+1) → E) where
  toFun z := z.val 0 + c • z.val 1
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp; ring

variable (E)
    (hf : ∀ i, (f i).IsHomogeneous (d+1))
    (hc : ∀ z : Binary E, (∀ i, z ∣ baseForms f E i) → IsUnit z)
    (Q : Plane F) (hQ : Defines f Q (d+1)) (hd : 1 ≤ d)

include hf hc hQ hd in
lemma existence_projection :
    ∃ c : E, Function.Injective (evalAt d c (baseForms f E)) := by
  have hne : f 2 ≠ 0 := by
    intro hz
    have he : aeval f (X 2 : Plane F) = 0 := by simp [hz]
    obtain ⟨g,hg⟩ := (hQ.2.2 _).mp he
    have hg0 : g ≠ 0 := by
      intro h; rw [h,mul_zero] at hg; exact X_ne_zero _ hg
    have ht : (X 2 : Plane F).totalDegree = 1 := totalDegree_X _
    rw [hg,totalDegree_mul_eq hQ.1 hg0,hQ.2.1.totalDegree hQ.1] at ht
    omega
  have hn : baseForms f E 2 ≠ 0 := by
    intro he
    exact hne ((MvPolynomial.map_injective (algebraMap F E) (algebraMap F E).injective)
      (he.trans (map_zero _).symm))
  obtain ⟨c,hs⟩ := projection (baseForms f E) hn hc
  refine ⟨c,?_⟩
  rw [injective_iff_map_eq_zero]
  exact projective_inj _ ((hf 2).map (algebraMap F E)) hn c hs

include hf hc hQ hd in
theorem dimension_geom : Module.finrank F (SyzVecSpace f (d+1)) = d+1 := by
  refine le_antisymm ?_ (dimension_lower f hf)
  obtain ⟨c,hin⟩ := existence_projection E f hf hc Q hQ hd
  let b := Module.finBasis F (SyzVecSpace f (d+1))
  have hl := lift_independent E f b b.linearIndependent
  have hs := (hl.map' (evalAt d c (baseForms f E)) (LinearMap.ker_eq_bot.mpr hin)).fintype_card_le_finrank
  simpa using hs

include hf hc hQ hd in
theorem determinant_geom (b : Module.Basis (Fin (d+1)) F (SyzVecSpace f (d+1))) :
    ∃ a : F, a ≠ 0 ∧ (moving f b).det = C a * Q := by
  have hdet : (moving f b).det ≠ 0 := by
    intro h
    obtain ⟨c,hin⟩ := existence_projection E f hf hc Q hQ hd
    let φ : Plane F →+* E := (aeval (R := F) ![1,c,0]).toRingHom
    let M := (moving f b).map φ
    have he : M.det = 0 := by
      have he : φ (moving f b).det = M.det := by simpa [M] using RingHom.map_det φ (moving f b)
      rw [← he,h,map_zero]
    obtain ⟨x,hx,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
    have hl := lift_independent E f b b.linearIndependent
    have hs : ∑ i, x i • liftSyz f E (b i) = 0 := by
      apply hin
      rw [map_zero,map_sum]; simp_rw [map_smul]
      ext j
      simpa [Finset.sum_apply,evalAt,liftSyz,Matrix.vecMul,dotProduct,M,φ,moving,
        coeffMat,smul_eq_mul,mul_add] using congrFun hz j
    exact hx (funext (Fintype.linearIndependent_iff.mp hl x hs))
  obtain ⟨P,hP⟩ := (hQ.2.2 _).mp (implicit_zero f b)
  have hp0 : P ≠ 0 := fun h => hdet (by rw [hP,h,mul_zero])
  have ht := (homogeneous f b).totalDegree hdet
  rw [hP,totalDegree_mul_eq hQ.1 hp0,hQ.2.1.totalDegree hQ.1] at ht
  have he := totalDegree_eq_zero_iff_eq_C.mp (show P.totalDegree = 0 by omega)
  refine ⟨P.coeff 0,fun h => hp0 (by rw [he,h,map_zero]),?_⟩
  rw [hP,mul_comm Q,← he]

omit [Infinite E] in
lemma rank_le_lift {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    A.rank ≤ (A.map (algebraMap F E)).rank := by
  obtain ⟨V,U,e,_,_,h⟩ := A.exists_rank_normal_form
  let φ := algebraMap F E
  let s := e.symm ∘ Sum.inl
  have hsub : ((V.map φ * A.map φ * U.map φ).submatrix s s) = 1 := by
    have he : (V * A * U).map φ = V.map φ * A.map φ * U.map φ := by
      ext i j; simp [Matrix.mul_apply, map_sum]
    rw [← he,h]
    ext i j
    simp [s, Matrix.one_apply]
  have hle := Matrix.rank_submatrix_le (V.map φ * A.map φ * U.map φ) s s
  rw [hsub, Matrix.rank_one,Fintype.card_fin] at hle
  exact hle.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
