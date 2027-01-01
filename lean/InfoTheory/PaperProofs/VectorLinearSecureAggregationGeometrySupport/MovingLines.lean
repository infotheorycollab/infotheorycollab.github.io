import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SyzygyPencilsB
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Elementary moving-line argument. The evaluation at [1:0:0] injects the
syzygy space into binary forms of degree L−1 whenever the two projected forms
are relatively prime. A dimension count then gives a nonsingular matrix at
that point. Its determinant vanishes on the parametrization. -/

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open MvPolynomial
open scoped BigOperators Matrix
set_option maxHeartbeats 1600000
noncomputable section
variable {F : Type} [Field F] {d : ℕ}
abbrev Binary (F : Type) [Field F] := MvPolynomial (Fin 2) F
abbrev Plane (F : Type) [Field F] := MvPolynomial (Fin 3) F

variable (f : Fin 3 → Binary F) (hf : ∀ i, (f i).IsHomogeneous (d+1))
    (hne : f 2 ≠ 0) (hp : IsRelPrime (f 2) (f 1))

def syzMap (d : ℕ) : (Fin 3 → Fin (d+1) → F) →ₗ[F] Binary F where
  toFun g := ∑ i, homBivarOfVec d (g i) * f i
  map_add' g h := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a g := by simp [Finset.smul_sum]

lemma syzMap_ker : LinearMap.ker (syzMap f d) = SyzVecSpace f (d+1) := by
  ext g
  rw [LinearMap.mem_ker,SyzVecSpace,LinearMap.mem_ker]
  simp [syzMap,homBivarOfVec]

lemma syz_eq (g : SyzVecSpace f (d+1)) :
    ∑ i, homBivarOfVec d (g.val i) * f i = 0 := by
  have h : g.val ∈ LinearMap.ker (syzMap f d) := by simpa only [syzMap_ker] using g.property
  exact h

include hf in
lemma dimension_lower : d+1 ≤ Module.finrank F (SyzVecSpace f (d+1)) := by
  have hs : LinearMap.range (syzMap f d) ≤ LinearMap.range (homBivarOfVec (Fq := F) (d+(d+1))) := by
    rintro _ ⟨g,rfl⟩
    apply exists_homBivarOfVec
    exact IsHomogeneous.sum _ _ _ (fun i _ => (homBivarOfVec_isHomogeneous d _).mul (hf i))
  have hle := (Submodule.finrank_mono hs).trans (LinearMap.finrank_range_le _)
  have hdim := (syzMap f d).finrank_range_add_finrank_ker
  rw [syzMap_ker,Module.finrank_pi_fintype] at hdim
  simp only [Module.finrank_fin_fun,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at hle hdim
  omega

def proj (d : ℕ) : SyzVecSpace f (d+1) →ₗ[F] (Fin (d+1) → F) where
  toFun g := g.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hf hne hp in
lemma proj_inj : Function.Injective (proj f d) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hg0 : g.val 0 = 0 := hg
  have h := syz_eq f g
  rw [Fin.sum_univ_three,hg0,map_zero,zero_mul,zero_add] at h
  have hd : f 2 ∣ homBivarOfVec d (g.val 1) := by
    apply hp.dvd_of_dvd_mul_right
    rw [eq_neg_of_add_eq_zero_left h]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hg1 : homBivarOfVec d (g.val 1) = 0 := by
    by_contra hn
    obtain ⟨w,hw⟩ := hd
    have hw' : w ≠ 0 := fun hw' => hn (by rw [hw,hw',mul_zero])
    have he := (homBivarOfVec_isHomogeneous d (g.val 1)).totalDegree hn
    rw [hw,totalDegree_mul_eq hne hw',(hf 2).totalDegree hne] at he
    omega
  rw [hg1, zero_mul, zero_add] at h
  have hg2 := (mul_eq_zero.mp h).resolve_right hne
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hg0
  · exact homBivarOfVec_injective d (hg1.trans (map_zero _).symm)
  · exact homBivarOfVec_injective d (hg2.trans (map_zero _).symm)

include hf hne hp in
theorem dimension : Module.finrank F (SyzVecSpace f (d+1)) = d+1 := by
  refine le_antisymm ?_ (dimension_lower f hf)
  simpa using LinearMap.finrank_le_finrank_of_injective (proj_inj f hf hne hp)

variable (b : Module.Basis (Fin (d+1)) F (SyzVecSpace f (d+1)))

def coeffMat (i : Fin 3) : Matrix (Fin (d+1)) (Fin (d+1)) F :=
  Matrix.of fun r j => (b r).val i j

include hf hne hp in
lemma base_det : (coeffMat f b 0).det ≠ 0 := by
  intro h
  obtain ⟨x,hx,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have he : ∑ r, x r • b r = 0 := by
    apply proj_inj f hf hne hp
    rw [map_zero,map_sum]; simp_rw [map_smul]
    ext i
    simpa [Finset.sum_apply,proj,Matrix.vecMul,dotProduct,coeffMat] using congrFun hz i
  exact hx (funext (Fintype.linearIndependent_iff.mp b.linearIndependent x he))

def moving : Matrix (Fin (d+1)) (Fin (d+1)) (Plane F) :=
  (X 0 : Plane F) • (coeffMat f b 0).map C +
  (X 1 : Plane F) • (coeffMat f b 1).map C +
  (X 2 : Plane F) • (coeffMat f b 2).map C

lemma implicit_zero : aeval f (moving f b).det = 0 := by
  let φ : Plane F →+* Binary F := (aeval (R := F) f).toRingHom
  change φ (moving f b).det = 0
  rw [RingHom.map_det]
  let v : Fin (d+1) → Binary F := fun j => X 0 ^ (d-j.val) * X 1 ^ j.val
  have h : ((moving f b).map φ).mulVec v = 0 := by
    ext1 r
    have hs := syz_eq f (b r)
    rw [Fin.sum_univ_three] at hs
    simp only [homBivarOfVec,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,
      ← Finset.sum_add_distrib] at hs
    change ∑ j, φ (moving f b r j) * v j = 0
    rw [← hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [φ,moving,coeffMat,v,smul_eq_mul]
    ring
  have hne : v 0 ≠ 0 := by simp [v, pow_ne_zero _ (X_ne_zero _)]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors h
    (mem_nonZeroDivisors_of_ne_zero hne)


lemma homogeneous : (moving f b).det.IsHomogeneous (d+1) := by
  have hent (i j : Fin (d+1)) : (moving f b i j).IsHomogeneous 1 := by
    have term (k : Fin 3) : (X k * C (coeffMat f b k i j)).IsHomogeneous 1 := by
      simpa only [add_zero] using (isHomogeneous_X F k).mul (isHomogeneous_C _ (coeffMat f b k i j))
    simpa only [moving, Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
      using ((term 0).add (term 1)).add (term 2)
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod : (∏ i : Fin (d+1), moving f b (σ i) i).IsHomogeneous (∑ _i : Fin (d+1), 1) :=
    IsHomogeneous.prod Finset.univ (fun i => moving f b (σ i) i)
      (fun _ => 1) (fun i _ => hent (σ i) i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hprod
  rw [Units.smul_def,zsmul_eq_mul]
  simpa only [zero_add,C_eq_algebraMap,map_intCast] using
    (isHomogeneous_C (Fin 3) (((Equiv.Perm.sign σ : ℤ) : F))).mul hprod

/-- Defining equation of the parametrized projective curve. -/
def Defines (Q : Plane F) (L : ℕ) : Prop :=
  Q ≠ 0 ∧ Q.IsHomogeneous L ∧ ∀ R : Plane F, aeval f R = 0 ↔ Q ∣ R

include hf hne hp in
theorem determinant (Q : Plane F) (hQ : Defines f Q (d+1)) :
    ∃ a : F, a ≠ 0 ∧ (moving f b).det = C a * Q := by
  have hdet : (moving f b).det ≠ 0 := by
    intro h
    have he : (moving f b).map (eval (basePoint 2)) = coeffMat f b 0 := by
      ext i j
      simp [moving,basePoint,smul_eq_mul]
    apply base_det f hf hne hp b
    rw [← he]
    have hv : eval (basePoint 2) (moving f b).det = ((moving f b).map (eval (basePoint 2))).det := by
      simpa using RingHom.map_det (eval (basePoint (Fq := F) 2)) (moving f b)
    rw [← hv,h,map_zero]
  obtain ⟨P,hP⟩ := (hQ.2.2 _).mp (implicit_zero f b)
  have hp0 : P ≠ 0 := fun h => hdet (by rw [hP,h,mul_zero])
  have ht := (homogeneous f b).totalDegree hdet
  rw [hP,totalDegree_mul_eq hQ.1 hp0,hQ.2.1.totalDegree hQ.1] at ht
  have he := totalDegree_eq_zero_iff_eq_C.mp (show P.totalDegree = 0 by omega)
  refine ⟨P.coeff 0,fun h => hp0 (by rw [he,h,map_zero]),?_⟩
  rw [hP,mul_comm Q,← he]

/-- If a binary form divides all projective fiber equations, it divides the
evaluation of every syzygy at that point. No squarefreeness is needed. -/
lemma fiber_dvd (p : Fin 3 → F) (hn : p ≠ 0) (h : Binary F)
    (hd : ∀ i j, h ∣ C (p j) * f i - C (p i) * f j)
    (hcop : ∀ z : Binary F, (∀ i, z ∣ f i) → IsUnit z)
    (g : SyzVecSpace f (d+1)) :
    h ∣ ∑ i, p i • homBivarOfVec d (g.val i) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  have hu : IsUnit (C (p k) : Binary F) := (isUnit_iff_ne_zero.mpr hk).map C
  have hrel : IsRelPrime h (f k) := by
    intro z zh zk
    apply hcop z
    intro i
    have hz := dvd_trans zh (hd i k)
    have hl : z ∣ C (p k) * f i := by
      simpa using dvd_add hz (dvd_mul_of_dvd_right zk (C (p i)))
    exact hu.dvd_mul_left.mp hl
  apply hrel.dvd_of_dvd_mul_left
  have hsum := syz_eq f g
  have he : f k * (∑ i, p i • homBivarOfVec d (g.val i)) =
      ∑ i, (C (p i) * f k - C (p k) * f i) * homBivarOfVec d (g.val i) := by
    conv_lhs => rw [← sub_zero (f k * _), ← mul_zero (C (p k)), ← hsum]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul]; ring
  rw [he]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hd k i) _

/-- Algebraic fiber multiplicity input, including repeated roots. For a
basepoint-free birational parametrization the projected gcd has this degree
(Cox–Kustin–Polini–Ulrich, Data 1.1, (1.6), Lemma 1.7 over the algebraic
closure). The premise here is stated over the field of coefficients. -/
def FiberOrders (Q : Plane F) (d : ℕ) : Prop :=
  ∀ p : Fin 3 → F, p ≠ 0 → eval p Q = 0 →
    ∃ h : Binary F, h ≠ 0 ∧ h.IsHomogeneous (mvPolyMult Q p) ∧
      mvPolyMult Q p ≤ d ∧ ∀ i j, h ∣ C (p j) * f i - C (p i) * f j

include hf hne hp in
theorem normalized (hd : 1 ≤ d) (Q : Plane F) (hQ : Defines f Q (d+1))
    (hord : FiberOrders f Q d) :
    let A := coeffMat f b
    let B : Fin 2 → Matrix (Fin (d+1)) (Fin (d+1)) F :=
      ![(A 0)⁻¹ * A 1, (A 0)⁻¹ * A 2]
    (A 0).det ≠ 0 ∧
    (∃ a : F, a ≠ 0 ∧ (linearPencil B).det = C a * Q) ∧
    ∀ p : Fin 3 → F, p ≠ 0 →
      (d+1) - ((linearPencil B).map (eval p)).rank = mvPolyMult Q p := by
  intro A B
  have ha := base_det f hf hne hp b
  obtain ⟨scale,hscale,hdet⟩ := determinant f hf hne hp b Q hQ
  obtain ⟨hB,hr⟩ := (thm_syzygy_d_pencil (L := d+1) (by omega) f b Q scale hscale hdet).2 ha
  refine ⟨ha,⟨_,mul_ne_zero (inv_ne_zero ha) hscale,hB⟩,fun p hn => ?_⟩
  apply hr
  by_cases hq : eval p Q = 0
  · obtain ⟨h,hh,hh',hm,hdv⟩ := hord p hn hq
    refine ⟨h,_,hh,hh',le_rfl,by simpa using hm,fun r => ?_⟩
    have hcop : ∀ z : Binary F, (∀ i, z ∣ f i) → IsUnit z :=
      fun _ hz => hp (hz 2) (hz 1)
    simpa [Fin.sum_univ_three] using fiber_dvd f p hn h hdv hcop (b r)
  · have hm : mvPolyMult Q p = 0 := by
      by_contra hh
      exact hq ((mvPolyMult_pos_iff hQ.1).mp (by omega))
    exact ⟨1,0,one_ne_zero,by simpa using (isHomogeneous_C (Fin 2) (1:F)),
      hm.le,Nat.zero_le _,fun _ => one_dvd _⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
