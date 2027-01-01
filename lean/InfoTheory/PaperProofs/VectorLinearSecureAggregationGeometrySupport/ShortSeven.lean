import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Auxiliary

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 2200000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M K L : ℕ}
    {inst : VLSAInstance F M 1 7} (H : AdaptedBasis inst 2)

lemma short_component {x : Fin K → Fin 3 → F} {Q P : Plane F} {m : Fin K → ℕ}
    (hc : Curve x Q m 2) (hp : P ≠ 0) (hl : P.IsHomogeneous L) (hu : L ≤ 2) (hd : Q ∣ P) :
    L = 2 ∧ ∀ i, mvPolyMult P (x i) = m i := by
  obtain ⟨R,_,h,rfl,hr,hh⟩ := divide _ hc hp hl hd
  refine ⟨by omega,fun i => ?_⟩
  have ht := (mvPolyMult_le_totalDegree (p := x i) hr).trans_eq (hh.totalDegree hr)
  rw [mvPolyMult_mul hc.ne hr,hc.profile];omega

def weight7 (i : Fin 7) : ℕ := if i = 6 then 2 else 1

lemma four_sum (a : Fin 7 → ℕ) (hu : L ≤ 2) (hl : 0 < L) (h : a 6 = L)
    (hb : ∀ j, ∑ i, conics7 j i * a i ≤ 2*L) :
    ∑ i, weight7 i*a i ≤ 3*L := by
  have h01 := hb 0
  have h02 := hb 1
  have h03 := hb 2
  have h12 := hb 5
  have h13 := hb 6
  have h23 := hb 9
  have h45 := hb 14
  norm_num [Fin.sum_univ_succ,conics7,weight7] at h01 h02 h03 h12 h13 h23 h45 ⊢
  by_cases h0 : a 0 = 0 <;> omega

lemma short_ineq (ha : Arc (point H)) (hs : Secants H) {Q : Plane F}
    (hc : Curve (point H) Q (omitted 6) 2)
    (P : Plane F) (hp : P ≠ 0) (hl : P.IsHomogeneous L) (hL : 0 < L) (hu : L ≤ 2) :
    ∑ i, weight7 i * mvPolyMult P (point H i) ≤ 3*L := by
  by_cases hd : Q ∣ P
  · obtain ⟨h,he⟩ := short_component hc hp hl hu hd
    simp_rw [he,h];decide
  have hb := hc.bezout P L hp hl hd
  let a (i : Fin 7) := mvPolyMult P (point H i)
  have h6 : a 6 ≤ L := (mvPolyMult_le_totalDegree hp).trans_eq (hl.totalDegree hp)
  by_cases hh : a 6 = L
  · apply four_sum a hu hL hh
    intro j
    obtain ⟨T,_,ht⟩ := auxiliary H ha hs (by decide) hc (conics7 j)
      (by revert j;decide) (by revert j;decide) (by revert j;decide)
    apply ht.bezout _ _ hp hl
    intro hd'
    obtain ⟨he,hf⟩ := short_component ht hp hl hu hd'
    have h : a 6 = 1 := (hf _).trans ((show ∀ k, conics7 k 6 = 1 by decide) j)
    omega
  change ∑ i, weight7 i * a i ≤ 3*L
  change ∑ i, omitted 6 i * a i ≤ 2*L at hb
  norm_num [Fin.sum_univ_succ,omitted,weight7] at hb ⊢
  omega

theorem mixed_cap (ha : Arc (point H)) (hs : Secants H) {Q : Plane F}
    (hc : Curve (point H) Q (omitted 6) 2) : 5/8 ≤ inst.R_Z_lin_cap 2 := by
  let S := ⋃ (ℓ : ℕ) (_ : 1 ≤ ℓ ∧ ℓ ≤ 2), inst.R_lin_single ℓ
  let f (R : Fin 7 → ℝ) := ∑ i, (weight7 i:ℝ)*R i
  have hb : convexHull ℝ S ⊆ {R | 5 ≤ f R} := by
    apply convexHull_min
    · intro R hR
      obtain ⟨ℓ,h⟩ := Set.mem_iUnion.mp hR
      obtain ⟨⟨hl,hu⟩,hr⟩ := Set.mem_iUnion.mp h
      obtain ⟨P,hp,hh,_,_,hd⟩ := single_deficit H hr
      have hm : ∑ i, (weight7 i:ℝ)*mvPolyMult P (point H i) ≤ 3*ℓ := by
        exact_mod_cast short_ineq H ha hs hc P hp hh hl hu
      have hl' : (0:ℝ) < ℓ := Nat.cast_pos.mpr hl
      have hle : ∑ i, (weight7 i:ℝ)*(1-R i) ≤ 3 := by
        apply le_of_mul_le_mul_left _ hl'
        rw [Finset.mul_sum,mul_comm _ (3:ℝ)]
        refine (Finset.sum_le_sum (fun i _ => ?_)).trans hm
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
          (le_max_right _ _) hl'.le).trans (hd i)) (Nat.cast_nonneg _)
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← Nat.cast_sum,
        show ∑ i, weight7 i = 8 by decide] at hle
      change 5 ≤ ∑ i, (weight7 i:ℝ)*R i
      norm_num at hle;linarith
    · apply convex_halfSpace_ge (f := f)
      constructor
      · intro u v; simp [f,mul_add,Finset.sum_add_distrib]
      · intro t v; simp [f,Finset.mul_sum,mul_left_comm]
  apply le_csInf
  · exact ⟨1,subset_convexHull ℝ S (Set.mem_iUnion.mpr ⟨1,Set.mem_iUnion.mpr
      ⟨by decide,ones_single H⟩⟩)⟩
  · intro r hr
    have h : 5 ≤ ∑ i, (weight7 i:ℝ)*r := hb hr
    rw [← Finset.sum_mul,← Nat.cast_sum,show ∑ i, weight7 i = 8 by decide] at h
    norm_num at h;linarith

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
