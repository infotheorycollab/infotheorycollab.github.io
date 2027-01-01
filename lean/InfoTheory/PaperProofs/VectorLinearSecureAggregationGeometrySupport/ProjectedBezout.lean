import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ArcBounds
import Mathlib.RingTheory.Coprime.Lemmas

/-! A version of the rational Bézout inequality that uses projected gcds
directly. It does not need a list of preimages over a splitting field. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open MvPolynomial
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {L D : ℕ}

lemma coordinates (p : Fin 3 → F) (hp : p ≠ 0) :
    ∃ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 ∧ T.mulVec ![0,0,1] = p := by
  have hc (a b c d e f : F) :
      (!![a,b,p 0;c,d,p 1;e,f,p 2] : Matrix (Fin 3) (Fin 3) F).mulVec ![0,0,1] = p := by
    ext i; fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  by_cases h2 : p 2 = 0
  · by_cases h1 : p 1 = 0
    · have h0 : p 0 ≠ 0 := fun hz => hp (by ext i;fin_cases i <;> assumption)
      exact ⟨_,by simp [Matrix.det_fin_three,h0],hc 0 0 1 0 0 1⟩
    · exact ⟨_,by simp [Matrix.det_fin_three,h1],hc 1 0 0 0 0 1⟩
  · exact ⟨_,by simp [Matrix.det_fin_three,h2],hc 1 0 0 1 0 0⟩

def Projects (f : Fin 3 → Binary F) (p : Fin 3 → F) (h : Binary F) : Prop :=
  ∀ i j, h ∣ C (p j) * f i - C (p i) * f j

variable {f : Fin 3 → Binary F} {p q : Fin 3 → F} {h g : Binary F}

lemma projected_power (hd : Projects f p h) (hp : p ≠ 0)
    {R : Plane F} (hR : R.IsHomogeneous D) (hne : aeval f R ≠ 0) :
    h ^ mvPolyMult R p ∣ aeval f R := by
  obtain ⟨T,ht,htp⟩ := coordinates p hp
  have hu := isUnit_iff_ne_zero.mpr ht
  have htt := Matrix.mul_nonsing_inv T hu
  have htt' := Matrix.nonsing_inv_mul T hu
  have he : (T⁻¹).mulVec p = ![0,0,1] := by
    rw [← htp, Matrix.mulVec_mulVec,htt',Matrix.one_mulVec]
  let v (i : Fin 3) := ∑ j : Fin 3, C (T⁻¹ i j) * f j
  have hv (i : Fin 3) (hi : i ≠ 2) : h ∣ v i := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hp
    have hunit : IsUnit (C (p k) : Binary F) := (isUnit_iff_ne_zero.mpr hk).map C
    apply hunit.dvd_mul_left.mp
    have hz : ∑ j, T⁻¹ i j * p j = 0 := by
      change (T⁻¹).mulVec p i = 0
      rw [he]; fin_cases i <;> simp_all
    have hv' : C (p k) * v i = ∑ j, C (T⁻¹ i j) * (C (p k) * f j - C (p j) * f k) := by
      conv_lhs => rw [← sub_zero (C (p k) * _), ← zero_mul (f k), ← map_zero C, ← hz]
      simp only [v,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hv']
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hd j k) _
  obtain ⟨hx,heq⟩ := pullback_expansion R hR f hne p T T⁻¹ htt htt' htp
  rw [heq]
  refine Finset.dvd_sum fun m hm => dvd_mul_of_dvd_left ?_ _
  rw [mul_assoc]
  refine dvd_mul_of_dvd_right ?_ _
  refine (pow_dvd_pow h (hx m hm)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (hv 0 (by decide)) _)
    (pow_dvd_pow_of_dvd (hv 1 (by decide)) _)

lemma coprime_fibers (hc : ∀ z : Binary F, (∀ i, z ∣ f i) → IsUnit z)
    (hh : Projects f p h) (hg : Projects f q g)
    (hne : ∃ i j, p i * q j - p j * q i ≠ 0) : IsRelPrime h g := by
  obtain ⟨i,j,hij⟩ := hne
  have hu : IsUnit (C (p i*q j-p j*q i) : Binary F) := (isUnit_iff_ne_zero.mpr hij).map C
  intro z zh zg
  apply hc
  intro k
  apply hu.dvd_mul_left.mp
  have hv : C (p i*q j-p j*q i) * f k =
      C (q j) * (C (p i)*f k-C (p k)*f i) - C (q i) * (C (p j)*f k-C (p k)*f j) +
      C (p k) * (C (q j)*f i-C (q i)*f j) := by rw [map_sub,map_mul,map_mul]; ring
  rw [hv]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (zh.trans (hh k i)) _)
    (dvd_mul_of_dvd_right (zh.trans (hh k j)) _)) (dvd_mul_of_dvd_right (zg.trans (hg i j)) _)

theorem projected_bezout {K : ℕ} (x : Fin K → Fin 3 → F)
    (hx : ∀ i, x i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∃ u v, x i u * x j v - x i v * x j u ≠ 0)
    (hc : ∀ z : Binary F, (∀ i, z ∣ f i) → IsUnit z)
    (hf : ∀ i, (f i).IsHomogeneous L)
    (Q : Plane F)
    (hord : ∀ i, ∃ h : Binary F, h ≠ 0 ∧ h.IsHomogeneous (mvPolyMult Q (x i)) ∧ Projects f (x i) h)
    {R : Plane F} (hR : R.IsHomogeneous D) (hn : aeval f R ≠ 0) :
    ∑ i, mvPolyMult Q (x i) * mvPolyMult R (x i) ≤ L * D := by
  classical
  choose H hnz hh hp using hord
  let g (i : Fin K) := H i ^ mvPolyMult R (x i)
  have hdv : ∏ i, g i ∣ aeval f R := by
    apply Fintype.prod_dvd_of_isRelPrime
    · intro i j hij
      exact (coprime_fibers hc (hp i) (hp j) (hsep i j hij)).pow
    · intro i; exact projected_power (hp i) (hx i) hR hn
  have hhom : (∏ i, g i).IsHomogeneous (∑ i, mvPolyMult Q (x i) * mvPolyMult R (x i)) := by
    refine IsHomogeneous.prod Finset.univ g _ fun i _ => ?_
    simpa [Nat.mul_comm] using (hh i).pow (mvPolyMult R (x i))
  obtain ⟨W,hW⟩ := hdv
  have hw : W ≠ 0 := fun hz => hn (by rw [hW,hz,mul_zero])
  have hg : ∏ i, g i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hnz i)
  have he := (hR.aeval f hf).totalDegree hn
  rw [hW,totalDegree_mul_eq hg hw,hhom.totalDegree hg] at he
  omega
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
