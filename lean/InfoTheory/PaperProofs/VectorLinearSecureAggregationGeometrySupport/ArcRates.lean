import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ArcBounds

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
open MvPolynomial MovingLines VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K M : ℕ}
    {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

def point (i : Fin K) : Fin 3 → F := Fin.cons (H.H1 i 0) (H.H2 i)

/-- The total rate deficit at length L is bounded by the determinant's
multiplicities at the actual rows of the adapted basis. -/
theorem single_deficit {L : ℕ} {R : Fin K → ℝ} (h : R ∈ inst.R_lin_single L) :
    ∃ P : Plane F, P ≠ 0 ∧ P.IsHomogeneous L ∧ 0 < L ∧ eval (basePoint 2) P = 1 ∧
      ∀ i, (L : ℝ) * max 0 (1-R i) ≤ mvPolyMult P (point H i) := by
  rw [single_pencil inst H L] at h
  obtain ⟨x,⟨hL,A,hx⟩,hle⟩ := h
  let B (j : Fin 2) := (A j).submatrix id (fun i => (0,i))
  obtain ⟨hh,he,hn⟩ := thm_syzygy_a B
  refine ⟨(linearPencil B).det,fun hz => one_ne_zero (he.symm.trans (by rw [hz,map_zero])),
    hh,hL,he,fun i => ?_⟩
  let U := pencilMatrix (H.H1 i) (H.H2 i) A
  let W := (linearPencil B).map (eval (point H i))
  have hw : W = U.submatrix id (fun j => (0,j)) := by
    unfold W
    rw [linearPencil_eval]
    ext j k
    simp [point,B,U,pencilMatrix,Matrix.sum_apply,Matrix.one_apply,smul_eq_mul]
  have hr : W.rank ≤ U.rank := by rw [hw]; exact Matrix.rank_submatrix_le _ _ _
  have hu : W.rank ≤ L := Matrix.rank_le_height _
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hhx : (U.rank : ℝ) / L ≤ R i := by rw [← show x i = (U.rank:ℝ) / L from hx i]; exact hle i
  have hmul := (div_le_iff₀ hl).mp hhx
  have hr' : (W.rank:ℝ) ≤ U.rank := by exact_mod_cast hr
  calc
    _ ≤ ((L - W.rank : ℕ) : ℝ) := by
      rw [mul_max_of_nonneg _ _ hl.le]
      refine max_le (by simp) ?_
      rw [Nat.cast_sub hu]
      nlinarith
    _ ≤ _ := by exact_mod_cast hn (point H i)

lemma single_sum {L : ℕ} {R : Fin K → ℝ} (h : R ∈ inst.R_lin_single L)
    (c : ℝ) (hB : ∀ P : Plane F, P ≠ 0 → P.IsHomogeneous L →
      (∑ i, (mvPolyMult P (point H i) : ℝ)) ≤ c * L) :
    ∑ i, (1 - R i) ≤ c := by
  obtain ⟨P,hP,hL,hl,_,hh⟩ := single_deficit H h
  have hpos : (0:ℝ) < L := by exact_mod_cast hl
  apply le_of_mul_le_mul_left _ hpos
  rw [Finset.mul_sum,mul_comm _ c]
  exact (Finset.sum_le_sum (fun i _ =>
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hpos.le).trans (hh i))).trans (hB P hP hL)

lemma total_bound (c : ℝ) (hB : ∀ L : ℕ, ∀ P : Plane F, P ≠ 0 → P.IsHomogeneous L →
    (∑ i, (mvPolyMult P (point H i) : ℝ)) ≤ c * L) :
    ∀ R ∈ inst.R_lin, (K:ℝ) - c ≤ ∑ i, R i := by
  have hc : IsClosed {R : Fin K → ℝ | (K:ℝ) - c ≤ ∑ i, R i} :=
    isClosed_le continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)
  apply show inst.R_lin ⊆ {R : Fin K → ℝ | (K:ℝ) - c ≤ ∑ i, R i} from
    closure_minimal ?_ hc
  intro R h
  obtain ⟨L,hL⟩ := Set.mem_iUnion.mp h
  have ht := single_sum H hL c (hB L)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  change (K:ℝ)-c ≤ ∑ i, R i
  linarith

include H in
lemma ones_single : (fun _ => (1 : ℝ)) ∈ inst.R_lin_single 1 := by
  rw [single_pencil inst H 1]
  let A : Fin 2 → Matrix (Fin 1) (Fin 1 × Fin 1) F := 0
  let y (i : Fin K) := (pencilMatrix (H.H1 i) (H.H2 i) A).rank
  have hy (i : Fin K) : y i ≤ 1 := (Matrix.rank_le_card_height (pencilMatrix (H.H1 i) (H.H2 i) A)).trans (Fintype.card_fin 1).le
  refine ⟨fun i => (y i : ℝ), ⟨by decide,A,fun i => ?_⟩,fun i => ?_⟩
  · rw [Nat.cast_one,div_one]
  · simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (hy i)

include H in
lemma symm_bound (c : ℝ) (hK : 0 < K) (hB : ∀ R ∈ inst.R_lin, (K:ℝ)-c ≤ ∑ i, R i) :
    1-c/K ≤ inst.R_Z_lin_star := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  apply le_csInf
  · exact ⟨1,subset_closure (Set.mem_iUnion.mpr ⟨1,ones_single H⟩)⟩
  · intro r hr
    have he := hB (fun _ => r) hr
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    have hh : 1-r ≤ c/K := (le_div_iff₀ hk).mpr (by nlinarith)
    linarith

theorem six_rates {inst : VLSAInstance F M 1 6} (H : AdaptedBasis inst 2)
    {Q : Fin 6 → Plane F}
    (hQ : ∀ j, Curve (point H) (Q j) (fun i => if i = j then 0 else 1) 2) :
    (∀ R ∈ inst.R_lin, 7/2 ≤ ∑ i, R i) ∧ 7/12 ≤ inst.R_Z_lin_star := by
  have hb := total_bound H (5/2) (by
    intro L P hP hL
    have h := six _ hQ L P hP hL
    have hr : (2:ℝ) * ∑ i, (mvPolyMult P (point H i) : ℝ) ≤ 5 * L := by exact_mod_cast h
    linarith)
  constructor
  · norm_num at hb ⊢; exact hb
  · convert symm_bound H (5/2) (by decide) hb using 1; norm_num

theorem seven_rates {inst : VLSAInstance F M 1 7} (H : AdaptedBasis inst 2)
    {Q : Fin 7 → Plane F}
    (hQ : ∀ j, Curve (point H) (Q j) (fun i => if i = j then 2 else 1) 3) :
    (∀ R ∈ inst.R_lin, 13/3 ≤ ∑ i, R i) ∧ 13/21 ≤ inst.R_Z_lin_star := by
  have hb := total_bound H (8/3) (by
    intro L P hP hL
    have h := seven _ hQ L P hP hL
    have hr : (3:ℝ) * ∑ i, (mvPolyMult P (point H i) : ℝ) ≤ 8 * L := by exact_mod_cast h
    linarith)
  constructor
  · norm_num at hb ⊢; exact hb
  · convert symm_bound H (8/3) (by decide) hb using 1; norm_num

theorem eight_rates {inst : VLSAInstance F M 1 8} (H : AdaptedBasis inst 2)
    {Q : Fin 8 → Plane F}
    (hQ : ∀ j, Curve (point H) (Q j) (fun i => if i = j then 3 else 2) 6) :
    (∀ R ∈ inst.R_lin, 31/6 ≤ ∑ i, R i) ∧ 31/48 ≤ inst.R_Z_lin_star := by
  have hb := total_bound H (17/6) (by
    intro L P hP hL
    have h := eight _ hQ L P hP hL
    have hr : (6:ℝ) * ∑ i, (mvPolyMult P (point H i) : ℝ) ≤ 17 * L := by exact_mod_cast h
    linarith)
  constructor
  · norm_num at hb ⊢; exact hb
  · convert symm_bound H (17/6) (by decide) hb using 1; norm_num

theorem cubic_rates {Q : Plane F} (hK : 9 ≤ K)
    (hQ : Curve (point H) Q (fun _ => 1) 3) :
    (∀ R ∈ inst.R_lin, 2*(K:ℝ)/3 ≤ ∑ i, R i) ∧ 2/3 ≤ inst.R_Z_lin_star := by
  have hb := total_bound H ((K:ℝ)/3) (by
    intro L P hP hL
    have h := smooth_cubic _ hQ hK L P hP hL
    have hr : (3:ℝ) * ∑ i, (mvPolyMult P (point H i) : ℝ) ≤ (K:ℝ) * L := by exact_mod_cast h
    linarith)
  constructor
  · intro R hr; linarith [hb R hr]
  · convert symm_bound H ((K:ℝ)/3) (by omega) hb using 1
    have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    field_simp; ring

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
