import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Conic

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
open MvPolynomial MovingLines VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K M : ℕ}
    {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

lemma square_achieves {L : ℕ} (hL : 0 < L) (B : Fin 2 → Matrix (Fin L) (Fin L) F)
    (R : Fin K → ℝ)
    (h : ∀ i, (((linearPencil B).map (eval (point H i))).rank : ℝ) / L ≤ R i) :
    R ∈ inst.R_lin_single L := by
  rw [single_pencil inst H L]
  let e : Fin 1 × Fin L ≃ Fin L :=
    { toFun := Prod.snd, invFun := fun i => (0,i)
      left_inv := fun i => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
  let A (j : Fin 2) := (B j).submatrix id e
  refine ⟨_,⟨hL,A,fun i => rfl⟩,fun i => ?_⟩
  have he : pencilMatrix (H.H1 i) (H.H2 i) A =
      ((linearPencil B).map (eval (point H i))).submatrix (Equiv.refl _) e := by
    rw [linearPencil_eval]
    ext j k
    simp [A,pencilMatrix,point,Matrix.one_apply,Matrix.sum_apply,e,
      Subsingleton.elim k.1 (0 : Fin 1),smul_eq_mul]
  rw [he,Matrix.rank_submatrix]
  exact h i

lemma conic_inside {Q : Plane F} (hQ : Curve (point H) Q (fun _ => 1) 2)
    (hon : eval (basePoint 2) Q = 0) (hK : 2 < K)
    (hvalid : ∀ I : Finset (Fin K), I.card = K-2 → inst.rho I = 1) :
    inst.R_lin = inst.P_bin ∧ inst.P_bin = uniformRegion K 2 ∧
      inst.R_Z_lin_star = 1-2/K := by
  have hs : inst.R_lin ⊆ uniformRegion K 2 := by
    intro R hr
    obtain ⟨t,_,ht,hle,hh⟩ := conic_outer H hQ hr
    simpa [uniformRegion,ht hon] using And.intro hle hh
  have hp := uniformRegion_sub_bin inst hK hvalid
  have hb := P_bin_sub_R_lin inst
  refine ⟨Set.Subset.antisymm (hs.trans hp) hb, Set.Subset.antisymm (hb.trans hs) hp,?_⟩
  simpa [R_Z_lin_star,VLSAInstance.R_Z_lin_star] using uniform_symmetric inst hK (Set.Subset.antisymm hs (hp.trans hb))

def half (K : ℕ) : Fin K → ℝ := fun _ => 1/2

lemma raw {R : Fin K → ℝ} (hK : 2 < K)
    (hvalid : ∀ I : Finset (Fin K), I.card = K-2 → inst.rho I = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/2)
    (hle : ∀ i, t ≤ R i) (hh : ∑ i, max 0 (1-R i-t) ≤ 2*(1-2*t)) :
    R ∈ convexHull ℝ (insert (half K) inst.P_bin) := by
  let u (i : Fin K) := (R i-t)/(1-2*t)
  have hpos : 0 < 1-2*t := by linarith
  have hu : u ∈ inst.P_bin := by
    apply uniformRegion_sub_bin inst hK hvalid
    refine ⟨fun i => div_nonneg (sub_nonneg.mpr (hle i)) hpos.le,?_⟩
    apply le_of_mul_le_mul_left _ hpos
    rw [Finset.mul_sum,Nat.cast_ofNat,mul_comm _ 2]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hh
    rw [mul_max_of_nonneg _ _ hpos.le,mul_zero,mul_sub,mul_one,show u i = (R i-t)/(1-2*t) from rfl,
      mul_div_cancel₀ _ hpos.ne']
    apply le_of_eq; congr 1; ring
  have he : R = (2*t) • half K + (1-2*t) • u := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,half,u,mul_div_cancel₀ _ hpos.ne']
    ring
  rw [he]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_insert _ _))
    (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hu)) (by positivity) hpos.le (by ring)

lemma conic_outside {Q : Plane F} (hQ : Curve (point H) Q (fun _ => 1) 2)
    (hoff : eval (basePoint 2) Q ≠ 0) (hK : 5 ≤ K)
    (hvalid : ∀ I : Finset (Fin K), I.card = K-2 → inst.rho I = 1)
    (half_ok : half K ∈ inst.R_lin_single 2) :
    inst.R_lin = conicSet K False ∧
    inst.R_lin = upwardHull (convexHull ℝ (insert (half K) inst.P_bin)) ∧
    inst.R_lin = closure (convexHull ℝ (insert (half K) inst.P_bin)) ∧
    inst.R_Z_lin_star = 1/2 := by
  let C := convexHull ℝ (insert (half K) inst.P_bin)
  have hm : half K ∈ inst.R_lin := subset_closure (Set.mem_iUnion.mpr ⟨2,half_ok⟩)
  obtain ⟨hup,hconv,_⟩ := R_lin_structure inst
  have hc : C ⊆ inst.R_lin := convexHull_min (Set.insert_subset hm (P_bin_sub_R_lin inst)) hconv
  have ho : inst.R_lin ⊆ conicSet K False := by simpa [hoff] using conic_outer H hQ
  have ht : 2 < K := by omega
  have hin : conicSet K False ⊆ upwardHull C ∩ closure C := by
    rintro R ⟨t,⟨ht0,ht1⟩,_,hl,hs⟩
    rcases ht1.eq_or_lt with rfl|h
    · refine ⟨⟨_,subset_convexHull ℝ _ (Set.mem_insert _ _),hl⟩,?_⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε/2) (1/2)
      have hd : 0 < δ := by unfold δ; positivity
      have hd1 : δ ≤ 1/2 := min_le_right _ _
      have hd2 : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨fun i => R i + δ,raw ht hvalid (t := 1/2-δ) (by linarith)
        (by linarith) (fun i => by linarith [hl i]) ?_,?_⟩
      · have hz (i : Fin K) : max 0 (1-(R i+δ)-(1/2-δ)) = 0 :=
          max_eq_left (by linarith [hl i])
        simp only [hz,Finset.sum_const_zero]; linarith
      · rw [dist_pi_lt_iff hε]
        intro i; simp [Real.dist_eq, abs_of_pos hd,hd2]
    · have hu := raw ht hvalid ht0 h hl hs
      exact ⟨⟨R,hu,fun _ => le_rfl⟩,subset_closure hu⟩
  have h1 : upwardHull C ⊆ inst.R_lin := by rintro R ⟨u,hu,hl⟩; exact hup u (hc hu) R hl
  have h2 : closure C ⊆ inst.R_lin := closure_minimal hc isClosed_closure
  refine ⟨Set.Subset.antisymm ho (fun _ h => h1 (hin h).1),
    Set.Subset.antisymm (fun _ h => (hin (ho h)).1) h1,
    Set.Subset.antisymm (fun _ h => (hin (ho h)).2) h2,?_⟩
  have hl (r : ℝ) (hr : (fun _ => r) ∈ inst.R_lin) : 1/2 ≤ r := by
    obtain ⟨t,⟨_,ht⟩,_,_,hs⟩ := ho hr
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    have hk : (5:ℝ) ≤ K := by exact_mod_cast hK
    have hu := (mul_le_mul_of_nonneg_right hk (le_max_left 0 (1-r-t))).trans hs
    linarith [le_max_right 0 (1-r-t)]
  exact le_antisymm (csInf_le ⟨1/2,fun r h => hl r h⟩ hm)
    (le_csInf ⟨1/2,hm⟩ fun r h => hl r h)
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
