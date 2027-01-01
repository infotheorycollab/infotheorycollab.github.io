import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicPencil

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
open MvPolynomial MovingLines VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M : ℕ}
    {inst : VLSAInstance F M 1 8} (H : AdaptedBasis inst 2)

/-- The eight cyclic pencils realize the prescribed aggregate ranks. -/
def aggregate (L b : ℕ) : Prop :=
  ∃ A : Fin 8 → Fin 2 → Matrix (Fin L) (Fin L) F, ∀ i,
    ∑ j, ((linearPencil (A j)).map (eval (point H i))).rank = b

lemma cap_upper {L b : ℕ} (hl : 0 < L) (h : aggregate H L b) :
    inst.R_Z_lin_cap L ≤ (b:ℝ)/(8*L) := by
  let S := ⋃ (ℓ : ℕ) (_ : 1 ≤ ℓ ∧ ℓ ≤ L), inst.R_lin_single ℓ
  have hc : convexHull ℝ S ⊆ inst.R_lin := by
    apply convexHull_min _ (R_lin_structure inst).2.1
    intro R hR
    obtain ⟨ℓ,hℓ⟩ := Set.mem_iUnion.mp hR
    obtain ⟨_,h⟩ := Set.mem_iUnion.mp hℓ
    exact subset_closure (Set.mem_iUnion.mpr ⟨ℓ,h⟩)
  refine csInf_le (show BddBelow {r : ℝ | (fun _ => r) ∈ convexHull ℝ S} from ?_) ?_
  · exact ⟨0,fun _ hr => (prop_foundations_b inst (R_lin_sub_R_ind inst (hc hr))).1 0⟩
  obtain ⟨A,hA⟩ := h
  let R (j i : Fin 8) := (((linearPencil (A j)).map (eval (point H i))).rank : ℝ)/L
  have hx (j : Fin 8) (_ : j ∈ Finset.univ) : R j ∈ convexHull ℝ S := by
    apply subset_convexHull
    exact Set.mem_iUnion.mpr ⟨L,Set.mem_iUnion.mpr ⟨⟨hl,le_rfl⟩,
      square_achieves H hl (A j) _ (fun i => le_rfl)⟩⟩
  have he : ∑ j : Fin 8, (1/8 : ℝ) • R j = fun _ => (b:ℝ)/(8*L) := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,R,← Finset.mul_sum,
      ← Finset.sum_div,← Nat.cast_sum,hA]
    ring
  change (fun _ => (b:ℝ)/(8*L)) ∈ convexHull ℝ S
  rw [← he]
  exact (convex_convexHull ℝ S).sum_mem (fun _ _ => by norm_num : ∀ _j : Fin 8,
    _j ∈ Finset.univ → 0 ≤ (1/8:ℝ)) (by norm_num) hx

theorem exact_levels {Q : Fin 8 → Plane F}
    (hQ : ∀ j, Curve (point H) (Q j) (fun i => if i = j then 3 else 2) 6)
    (h1 : aggregate H 1 6) (h2 : aggregate H 2 11) (h3 : aggregate H 3 16)
    (h4 : aggregate H 4 21) (h5 : aggregate H 5 26) (h6 : aggregate H 6 31) :
    inst.R_Z_lin_cap 1 = 3/4 ∧ inst.R_Z_lin_cap 2 = 11/16 ∧
    inst.R_Z_lin_cap 3 = 2/3 ∧ inst.R_Z_lin_cap 4 = 21/32 ∧
    inst.R_Z_lin_cap 5 = 13/20 ∧ inst.R_Z_lin_cap 6 = 31/48 := by
  obtain ⟨a,b,c,d,e,f⟩ := six_levels H hQ
  exact ⟨le_antisymm ((cap_upper H (by decide) h1).trans_eq (by norm_num)) a,
    le_antisymm ((cap_upper H (by decide) h2).trans_eq (by norm_num)) b,
    le_antisymm ((cap_upper H (by decide) h3).trans_eq (by norm_num)) c,
    le_antisymm ((cap_upper H (by decide) h4).trans_eq (by norm_num)) d,
    le_antisymm ((cap_upper H (by decide) h5).trans_eq (by norm_num)) e,
    le_antisymm ((cap_upper H (by decide) h6).trans_eq (by norm_num)) f⟩
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
