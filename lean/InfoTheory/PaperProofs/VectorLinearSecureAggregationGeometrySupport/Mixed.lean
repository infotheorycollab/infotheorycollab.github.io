import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Balanced

/-! Mixed conic/cubic regimes. Certificate multipliers are natural
numbers, so both the incidence identities and the inequalities are exact. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
open MvPolynomial MovingLines VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section

variable {F : Type} [Field F] {K M : ℕ} {ι : Type} [Fintype ι]
    {p : Fin K → Fin 3 → F} {Q : ι → Plane F} {m : ι → Fin K → ℕ} {D : ι → ℕ}

lemma weighted (hQ : ∀ j, Curve p (Q j) (m j) (D j)) (w : Fin K → ℕ) (b : ℕ)
    (c : ι → ℕ) (u : ℕ) (hu : 0 < u)
    (hown : ∀ j, ∑ i, w i * m j i ≤ b * D j)
    (hcol : ∀ i, ∑ j, c j * m j i = u * w i) (hs : ∑ j, c j * D j ≤ u*b)
    (L : ℕ) (P : Plane F) (hP : P ≠ 0) (hL : P.IsHomogeneous L) :
    ∑ i, w i * mvPolyMult P (p i) ≤ b * L := by
  refine components p hQ w b hown ?_ L P hP hL
  intro n a h
  apply Nat.le_of_mul_le_mul_left _ hu
  calc
    _ = ∑ i, ∑ j, c j * m j i * a i := by
      simp_rw [← Finset.sum_mul,hcol,Nat.mul_assoc]
      rw [Finset.mul_sum]
    _ = ∑ j, c j * ∑ i, m j i * a i := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum,Nat.mul_assoc]
    _ ≤ ∑ j, c j * (D j*n) := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h j)
    _ ≤ u*(b*n) := by simp_rw [← Nat.mul_assoc,← Finset.sum_mul]; exact Nat.mul_le_mul_right n hs

variable [Fintype F] [DecidableEq F] {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

lemma weighted_rates (w : Fin K → ℕ) (b : ℕ)
    (hb : ∀ L : ℕ, ∀ P : Plane F, P ≠ 0 → P.IsHomogeneous L →
      ∑ i, w i * mvPolyMult P (point H i) ≤ b * L) :
    ∀ R ∈ inst.R_lin, ∑ i, (w i:ℝ)*(1-R i) ≤ b := by
  have hc : IsClosed {R : Fin K → ℝ | ∑ i, (w i:ℝ)*(1-R i) ≤ b} :=
    isClosed_le (by fun_prop) continuous_const
  apply show inst.R_lin ⊆ {R : Fin K → ℝ | ∑ i, (w i:ℝ)*(1-R i) ≤ b} from
    closure_minimal ?_ hc
  intro R hr
  obtain ⟨L,hL⟩ := Set.mem_iUnion.mp hr
  obtain ⟨P,hP,hh,hl,_,hd⟩ := single_deficit H hL
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  change ∑ i, (w i:ℝ)*(1-R i) ≤ b
  apply le_of_mul_le_mul_left _ hl'
  rw [Finset.mul_sum,mul_comm (L:ℝ) b]
  have ht : ∑ i, (w i:ℝ)*mvPolyMult P (point H i) ≤ (b:ℝ)*L := by exact_mod_cast hb L P hP hh
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ht
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (le_max_right _ _) hl'.le).trans (hd i)) (Nat.cast_nonneg _)

include H in
lemma weighted_symmetric (w : Fin K → ℕ) (b : ℕ) (hp : 0 < ∑ i, w i)
    (hb : ∀ R ∈ inst.R_lin, ∑ i, (w i:ℝ)*(1-R i) ≤ b) :
    1 - (b:ℝ) / ((∑ i, w i : ℕ) : ℝ) ≤ inst.R_Z_lin_star := by
  apply le_csInf
  · exact ⟨1,subset_closure (Set.mem_iUnion.mpr ⟨1,ones_single H⟩)⟩
  · intro r hr
    have he := hb (fun _ => r) hr
    rw [← Finset.sum_mul,← Nat.cast_sum,mul_comm] at he
    have hu := (le_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr hp)).mpr he
    linarith

/-- Each auxiliary conic passes through point 6 and four of points 0–5.
The rows below are indexed by the two omitted indices. -/
def conics7 (j : Fin 15) (i : Fin 7) : ℕ :=
  let omitted : Fin 15 → Fin 7 × Fin 7 :=
    ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
  if i = (omitted j).1 ∨ i = (omitted j).2 then 0 else 1

theorem mixed_seven {inst : VLSAInstance F M 1 7} (H : AdaptedBasis inst 2)
    {Q : Fin 15 → Plane F} (hQ : ∀ j, Curve (point H) (Q j) (conics7 j) 2) :
    3/5 ≤ inst.R_Z_lin_star := by
  let w (i : Fin 7) : ℕ := if i = 6 then 3 else 2
  have hb := weighted_rates H w 6 (weighted (D := fun _ => 2) hQ w 6 (fun _ => 1) 5
    (by decide) (by unfold w; decide) (by unfold w; decide) (by decide))
  have hs := weighted_symmetric H w 6 (by unfold w; decide) hb
  rw [show ∑ i, w i = 15 by unfold w; decide] at hs
  norm_num at hs ⊢; exact hs

def degrees8 (j : Fin 8) : ℕ := if j = 7 then 2 else 3

def curves8 (j i : Fin 8) : ℕ :=
  if i = j then 0 else if i = 7 then 2 else 1

theorem mixed_eight {inst : VLSAInstance F M 1 8} (H : AdaptedBasis inst 2)
    {Q : Fin 8 → Plane F} (hQ : ∀ j, Curve (point H) (Q j) (curves8 j) (degrees8 j)) :
    (∀ R ∈ inst.R_lin, 23 ≤ 9 * R 7 + 4 * ∑ i : Fin 7, R i.castSucc) ∧
    23/37 ≤ inst.R_Z_lin_star := by
  let w (i : Fin 8) : ℕ := if i = 7 then 9 else 4
  have hb := weighted_rates H w 14 (weighted hQ w 14 (fun i => if i = 7 then 2 else 9) 14
    (by decide) (by unfold w; decide) (by unfold w; decide) (by decide))
  constructor
  · intro R hr
    have he := hb R hr
    rw [Fin.sum_univ_castSucc] at he
    have hne (i : Fin 7) : i.castSucc ≠ 7 := by revert i; decide
    simp only [w,hne,if_false,Fin.last,show (⟨7,by decide⟩ : Fin 8) = 7 by rfl,
      if_true,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at he
    norm_num at he; linarith
  · have hs := weighted_symmetric H w 14 (by unfold w; decide) hb
    rw [show ∑ i, w i = 37 by unfold w; decide] at hs
    norm_num at hs ⊢; exact hs

theorem seven_cap {inst : VLSAInstance F M 1 7} (H : AdaptedBasis inst 2)
    {Q : Fin 7 → Plane F}
    (hQ : ∀ j, Curve (point H) (Q j) (fun i => if i = j then 2 else 1) 3) :
    9/14 ≤ inst.R_Z_lin_cap 2 := by
  have hb := cap_bound H (L := 2) (by decide) (5/2) (by decide) (by
    intro ℓ hl hu R hr
    have hs := single_sum H hr (5/2) (by
      intro P hP hL
      have he := seven _ hQ ℓ P hP hL
      have hmul : 2 * ∑ i, mvPolyMult P (point H i) ≤ 5 * ℓ := by omega
      have hr' : (2:ℝ) * ∑ i, (mvPolyMult P (point H i) : ℝ) ≤ 5 * ℓ := by exact_mod_cast hmul
      linarith)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at hs
    linarith)
  norm_num at hb ⊢; exact hb

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
