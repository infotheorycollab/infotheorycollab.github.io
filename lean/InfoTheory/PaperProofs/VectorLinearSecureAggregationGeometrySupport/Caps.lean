import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ArcRates

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
open MvPolynomial MovingLines VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K M : ℕ}
    {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

include H in
lemma cap_bound {L : ℕ} (hl : 1 ≤ L) (c : ℝ) (hK : 0 < K)
    (hb : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L → ∀ R ∈ inst.R_lin_single ℓ, (K:ℝ)-c ≤ ∑ i, R i) :
    1 - c/K ≤ inst.R_Z_lin_cap L := by
  let S := ⋃ (ℓ : ℕ) (_ : 1 ≤ ℓ ∧ ℓ ≤ L), inst.R_lin_single ℓ
  have hsub : convexHull ℝ S ⊆ {R : Fin K → ℝ | (K:ℝ)-c ≤ ∑ i, R i} := by
    apply convexHull_min
    · intro R hr
      obtain ⟨ℓ,hℓ⟩ := Set.mem_iUnion.mp hr
      obtain ⟨hh,hh'⟩ := Set.mem_iUnion.mp hℓ
      exact hb ℓ hh.1 hh.2 R hh'
    · apply convex_halfSpace_ge (f := fun R : Fin K → ℝ => ∑ i, R i)
      constructor
      · intro u v; simp [Finset.sum_add_distrib]
      · intro t v; simp [Finset.mul_sum]
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  apply le_csInf
  · refine ⟨1,subset_convexHull ℝ S (Set.mem_iUnion.mpr ⟨1,?_⟩)⟩
    exact Set.mem_iUnion.mpr ⟨⟨le_rfl,hl⟩,ones_single H⟩
  · intro r hr
    have he : (K:ℝ)-c ≤ ∑ _i : Fin K, r := hsub hr
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    have hh : 1-r ≤ c/K := (le_div_iff₀ hk).mpr (by nlinarith)
    linarith

theorem eight_cap {inst : VLSAInstance F M 1 8} (H : AdaptedBasis inst 2)
    {Q : Fin 8 → Plane F}
    (hQ : ∀ j, Curve (point H) (Q j) (fun i => if i = j then 3 else 2) 6)
    (L : ℕ) (hl : 1 ≤ L) (hu : L ≤ 5) :
    1 - (((48*L)/17 : ℕ):ℝ)/(8*L) ≤ inst.R_Z_lin_cap L := by
  have he : (1:ℝ) - (((48*L)/17 : ℕ):ℝ)/(8*L) = 1 - ((((48*L)/17 : ℕ):ℝ)/L)/(8:ℕ) := by
    norm_num; ring
  rw [he]
  apply cap_bound H hl _ (by decide)
  intro ℓ hℓ hℓ' R hr
  have hs := single_sum H hr ((((48*L)/17 : ℕ):ℝ)/L) (by
    intro P hP hL
    have hB := eight_small _ hQ ℓ P hP hL (by omega)
    have hh : ((48*ℓ)/17) * L ≤ ((48*L)/17) * ℓ := by
      interval_cases L <;> interval_cases ℓ <;> decide
    have hp : (0:ℝ) < L := Nat.cast_pos.mpr hl
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact_mod_cast (Nat.mul_le_mul_right L hB).trans hh)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hs
  linarith

theorem six_levels {inst : VLSAInstance F M 1 8} (H : AdaptedBasis inst 2)
    {Q : Fin 8 → Plane F}
    (hQ : ∀ j, Curve (point H) (Q j) (fun i => if i = j then 3 else 2) 6) :
    3/4 ≤ inst.R_Z_lin_cap 1 ∧ 11/16 ≤ inst.R_Z_lin_cap 2 ∧
    2/3 ≤ inst.R_Z_lin_cap 3 ∧ 21/32 ≤ inst.R_Z_lin_cap 4 ∧
    13/20 ≤ inst.R_Z_lin_cap 5 ∧ 31/48 ≤ inst.R_Z_lin_cap 6 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · convert eight_cap H hQ 1 (by decide) (by decide) using 1; norm_num
  · convert eight_cap H hQ 2 (by decide) (by decide) using 1; norm_num
  · convert eight_cap H hQ 3 (by decide) (by decide) using 1; norm_num
  · convert eight_cap H hQ 4 (by decide) (by decide) using 1; norm_num
  · convert eight_cap H hQ 5 (by decide) (by decide) using 1; norm_num
  · have h := cap_bound H (L := 6) (by decide) (17/6) (by decide) (by
      intro ℓ _ _ R hr
      have ht := (eight_rates H hQ).1 R (subset_closure (Set.mem_iUnion.mpr ⟨ℓ,hr⟩))
      norm_num at ht ⊢; exact ht)
    convert h using 1; norm_num

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
