import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ScalarExtension

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open MvPolynomial
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {E : Type} [Field E] {d m : ℕ}

/-- Project onto the degree d-m component of an arbitrary quotient. -/
lemma quotient_form {σ : Type} (h q : MvPolynomial σ E) (hh : h.IsHomogeneous m) (hm : m ≤ d)
    (hq : (h*q).IsHomogeneous d) : h*q = h * homogeneousComponent (d-m) q := by
  classical
  ext u
  by_cases hu : u.degree = d
  · rw [coeff_mul,coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hx1 : x.1 ∈ h.support
    · have hw1 : x.1.degree = m := by
        rw [Finsupp.degree_eq_weight_one]; exact hh (mem_support_iff.mp hx1)
      have hadd : (x.1 + x.2).degree = x.1.degree + x.2.degree := by
        simp only [Finsupp.degree_eq_weight_one,map_add]
      rw [Finset.mem_antidiagonal.mp hx,hu,hw1] at hadd
      rw [coeff_homogeneousComponent,if_pos (show x.2.degree = d-m by omega)]
    · rw [mem_support_iff,not_not] at hx1; simp [hx1]
  · have hz (g : MvPolynomial σ E) (hg : g.IsHomogeneous d) : g.coeff u = 0 := by
      by_contra he
      apply hu
      rw [Finsupp.degree_eq_weight_one]; exact hg he
    have hh' := hh.mul (homogeneousComponent_isHomogeneous (d-m) q)
    rw [Nat.add_sub_of_le hm] at hh'
    rw [hz _ hq,hz _ hh']

lemma rank_le_of_rows (A : Matrix (Fin (d+1)) (Fin (d+1)) E)
    (h : Binary E) (hh : h.IsHomogeneous m) (hm : m ≤ d)
    (ha : ∀ i, h ∣ homBivarOfVec d (A i)) : A.rank ≤ d+1-m := by
  let ψ := homBivarOfVec (Fq := E) d
  let θ := (LinearMap.mulLeft E h).comp (homBivarOfVec (d-m))
  have hrow_mem (i : Fin (d+1)) : ψ (A i) ∈ LinearMap.range θ := by
    obtain ⟨q,hq⟩ := ha i
    obtain ⟨v,hv⟩ := exists_homBivarOfVec (homogeneousComponent_isHomogeneous (d-m) q)
    refine ⟨v,?_⟩
    change h * homBivarOfVec (d-m) v = homBivarOfVec d (A i)
    rw [hv,hq]
    exact (quotient_form h q hh hm (by rw [← hq]; exact homBivarOfVec_isHomogeneous _ _)).symm
  have hψ_inj := homBivarOfVec_injective (Fq := E) d
  rw [← Matrix.rank_transpose]
  have hmap_le : (LinearMap.range Aᵀ.mulVecLin).map ψ ≤ LinearMap.range θ := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    have hmv : Aᵀ.mulVec v =
        ∑ r : Fin (d+1), v r • A r := by
      funext c; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, mul_comm]
    change ψ (Aᵀ.mulVec v) ∈ LinearMap.range θ
    rw [hmv, map_sum]
    exact Submodule.sum_mem _ fun r _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hrow_mem r)
  have hdim_eq : Module.finrank E ((LinearMap.range Aᵀ.mulVecLin).map ψ) =
      Aᵀ.rank := by
    let S := LinearMap.range Aᵀ.mulVecLin
    have hrange : LinearMap.range (ψ.domRestrict S) = S.map ψ := by
      ext y; simp [Submodule.mem_map]
    rw [show S.map ψ = LinearMap.range (ψ.domRestrict S) from hrange.symm]
    exact (LinearEquiv.ofInjective (ψ.domRestrict S) (fun x y h => Subtype.ext (hψ_inj h))).finrank_eq.symm
  have hdim_θ : Module.finrank E (LinearMap.range θ) ≤ d+1-m := by
    have h1 := LinearMap.finrank_range_le θ
    rw [Module.finrank_fin_fun] at h1; omega
  rw [← hdim_eq]
  exact (Submodule.finrank_mono hmap_le).trans hdim_θ

variable {F : Type} [Field F] (E : Type) [Field E] [Algebra F E]
    (f : Fin 3 → Binary F) (Q : Plane F)

/-- Geometric multiplicity input in the extension field. It suffices to
take the degree-m factor of the projected binary forms, with repetitions.
See Cox–Kustin–Polini–Ulrich, Data 1.1, (1.6) and Lemma 1.7. -/
def GeometricOrders (d : ℕ) : Prop :=
  ∀ p : Fin 3 → F, p ≠ 0 → eval p Q = 0 →
    ∃ h : Binary E, h.IsHomogeneous (mvPolyMult Q p) ∧ h ≠ 0 ∧
      mvPolyMult Q p ≤ d ∧ ∀ i j,
        h ∣ C (algebraMap F E (p j)) * baseForms f E i -
          C (algebraMap F E (p i)) * baseForms f E j

variable (b : Module.Basis (Fin (d+1)) F (SyzVecSpace f (d+1)))
    (hc : ∀ z : Binary E, (∀ i, z ∣ baseForms f E i) → IsUnit z)

include hc in
lemma rank_upper (hQ : Defines f Q (d+1)) (hord : GeometricOrders E f Q d)
    (p : Fin 3 → F) (hp : p ≠ 0) :
    mvPolyMult Q p ≤ d+1 - ((moving f b).map (eval p)).rank := by
  by_cases he : eval p Q = 0
  · obtain ⟨h,hh,_,hm,hdiv⟩ := hord p hp he
    let A := (moving f b).map (eval p)
    let φ := algebraMap F E
    have hn : φ ∘ p ≠ 0 := by
      intro hz
      apply hp
      ext i
      exact φ.injective ((congrFun hz i).trans (map_zero φ).symm)
    have hrow (i : Fin (d+1)) : h ∣ homBivarOfVec d ((A.map φ) i) := by
      let g := liftSyz f E (b i)
      have heq : (A.map φ) i = ∑ k, (φ ∘ p) k • g.val k := by
        funext j
        simp [A,moving,coeffMat,Fin.sum_univ_three,g,liftSyz,φ,smul_eq_mul]
        simp only [Algebra.smul_def]
      rw [heq,map_sum]; simp_rw [map_smul]
      exact fiber_dvd (baseForms f E) _ hn h hdiv hc g
    have hle := (rank_le_lift E A).trans (rank_le_of_rows _ h hh hm hrow)
    change mvPolyMult Q p ≤ d+1-A.rank
    omega
  · by_contra h
    exact he ((mvPolyMult_pos_iff hQ.1).mp (by omega))

variable [Infinite E]
include hc in
theorem thm_syzygy_d (hd : 1 ≤ d) (hf : ∀ i, (f i).IsHomogeneous (d+1))
    (hQ : Defines f Q (d+1)) (hord : GeometricOrders E f Q d) :
    let A := coeffMat f b
    let B : Fin 2 → Matrix (Fin (d+1)) (Fin (d+1)) F :=
      ![(A 0)⁻¹ * A 1, (A 0)⁻¹ * A 2]
    (∃ a : F, a ≠ 0 ∧ (moving f b).det = C a * Q) ∧
    ((A 0).det ≠ 0 ↔ eval (basePoint 2) Q ≠ 0) ∧
    ((A 0).det ≠ 0 →
      (∃ a : F, a ≠ 0 ∧ (linearPencil B).det = C a * Q) ∧
      ∀ p : Fin 3 → F, p ≠ 0 →
        d+1 - ((linearPencil B).map (eval p)).rank = mvPolyMult Q p) := by
  intro A B
  obtain ⟨a,ha,hdet⟩ := determinant_geom E f hf hc Q hQ hd b
  obtain ⟨hiff,himp⟩ := thm_syzygy_d_pencil (L := d+1) (by omega) f b Q a ha hdet
  refine ⟨⟨a,ha,hdet⟩,hiff,fun h0 => ?_⟩
  have hB : (linearPencil B).det = C ((A 0).det⁻¹ * a) * Q := (himp h0).1
  have hn := mul_ne_zero (inv_ne_zero h0) ha
  refine ⟨⟨_,hn,hB⟩,fun p hp => le_antisymm ?_ ?_⟩
  · have h := (thm_syzygy_a B).2.2 p
    have hC : (C ((A 0).det⁻¹ * a) : Plane F) ≠ 0 := by simpa using hn
    have hz : mvPolyMult (C ((A 0).det⁻¹ * a) : Plane F) p = 0 := by
      by_contra he
      exact hn (by simpa using (mvPolyMult_pos_iff (p := p) hC).mp (Nat.pos_of_ne_zero he))
    rw [hB,mvPolyMult_mul hC hQ.1,hz,zero_add] at h
    exact h
  · have he : (moving f b).map (eval p) = p 0 • A 0 + p 1 • A 1 + p 2 • A 2 := by
      ext i j; simp [A,moving,smul_eq_mul]
    have he' : (linearPencil B).map (eval p) = (A 0)⁻¹ * (moving f b).map (eval p) := by
      rw [linearPencil_eval,Fin.sum_univ_two,he,Matrix.mul_add,Matrix.mul_add,
        Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h0),add_assoc]
      rfl
    rw [he']
    exact (rank_upper E f Q b hc hQ hord p hp).trans
      (Nat.sub_le_sub_left (Matrix.rank_mul_le_right _ _) _)

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
