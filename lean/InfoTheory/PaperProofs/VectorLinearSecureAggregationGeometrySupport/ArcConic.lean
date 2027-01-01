import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicFrame

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K M : ℕ}
    {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

def Secants : Prop := ∀ i j, i ≠ j →
  H.H2 i 0 * H.H2 j 1 - H.H2 i 1 * H.H2 j 0 ≠ 0

lemma secants_valid (hs : Secants H) (hk : 2 ≤ K) (I : Finset (Fin K))
    (hI : I.card = K-2) : inst.rho I = 1 := by
  have hcard : Fintype.card (↥(Iᶜ : Finset (Fin K))) = 2 := by
    rw [Fintype.card_coe, Finset.card_compl,Fintype.card_fin]; omega
  let e := Fintype.equivFinOfCardEq hcard
  let f (i : Fin 2) := (e.symm i).val
  let W := H.H2.submatrix f id
  have hw : W.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    exact hs (f 0) (f 1) fun h => zero_ne_one (e.symm.injective (Subtype.ext h))
  let y (i : Fin 2) := -H.H1 (f i) 0
  let v := W⁻¹.mulVec y
  have hv : W.mulVec v = y := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hw), Matrix.one_mulVec]
  let V : Matrix (Fin 2) (Fin 1) F := Matrix.of fun j _ => v j
  refine rho_eq_N_of_supported_right_inv inst I (H.H1 + H.H2 * V) ?_ ?_ ?_
  · rw [Matrix.mul_add,← Matrix.mul_assoc,H.FH1,H.FH2,Matrix.zero_mul,add_zero]
  · rw [Matrix.mul_add,← Matrix.mul_assoc,H.GH1,H.GH2,Matrix.zero_mul,add_zero]
  · intro k hk i; rw [Subsingleton.elim i (0 : Fin 1)]
    let u : (Iᶜ : Finset (Fin K)) := ⟨k,Finset.mem_compl.mpr hk⟩
    have he : f (e u) = k := by simp [f,u]
    have hsum : (∑ j : Fin 2, H.H2 k j * v j) = -H.H1 k 0 := by
      simpa [W,Matrix.mulVec,dotProduct,y,he] using congrFun hv (e u)
    simp only [Matrix.add_apply,Matrix.mul_apply,V,Matrix.of_apply,hsum,add_neg_cancel]

lemma secants_sep (hs : Secants H) : Separate (point H) :=
  fun i j hij => ⟨1,2,hs i j hij⟩

lemma secants_ne (hs : Secants H) (hk : 2 ≤ K) (i : Fin K) : point H i ≠ 0 := by
  haveI : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.mpr hk
  intro hz
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨u,v,h⟩ := secants_sep H hs i j hj.symm
  simp [hz] at h

/-- Theorem 5(a). Only the secant determinants and one noncollinear triple
are needed, even in characteristic two. -/
theorem arc_conic (hs : Secants H) (hk : 5 ≤ K)
    (e : Fin 3 → Fin K) (hr : (Matrix.of fun i j => point H (e j) i).det ≠ 0)
    {P : Plane F} (hp : Irreducible P) (hh : P.IsHomogeneous 2)
    (hon : ∀ i, eval (point H i) P = 0) :
    (eval (basePoint 2) P = 0 →
      inst.R_lin = inst.P_bin ∧ inst.P_bin = uniformRegion K 2 ∧ inst.R_Z_lin_star = 1-2/K) ∧
    (eval (basePoint 2) P ≠ 0 →
      inst.R_lin = conicSet K False ∧
      inst.R_lin = upwardHull (convexHull ℝ (insert (half K) inst.P_bin)) ∧
      inst.R_lin = closure (convexHull ℝ (insert (half K) inst.P_bin)) ∧
      inst.R_Z_lin_star = 1/2 ∧ half K ∈ inst.R_lin_single 2) := by
  obtain ⟨T,ht,he⟩ := frame hp hh hr (fun j => hon (e j))
  have ha (i : Fin K) := (he _).mpr (hon i)
  have hq := split_image (secants_ne H hs (by omega)) (secants_sep H hs) ht
    (fun _ => 1) (fun i => Or.inl ⟨rfl,ha i⟩)
  have hv := secants_valid H hs (by omega)
  refine ⟨fun h => conic_inside H hq ((he _).mpr h) (by omega) hv, fun h => ?_⟩
  have ho := mt (he _).mp h
  have hm : half K ∈ inst.R_lin_single 2 :=
    split_single H T ho (fun _ => 1) (fun i => Or.inr ⟨rfl,ha i⟩)
  obtain ⟨h1,h2,h3,h4⟩ := conic_outside H hq ho hk hv hm
  exact ⟨h1,h2,h3,h4,hm⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
