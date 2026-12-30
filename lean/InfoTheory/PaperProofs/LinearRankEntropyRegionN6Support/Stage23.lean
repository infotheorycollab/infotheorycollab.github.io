import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Stage1
import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Eval

/-!
# Repair, Stages 2 and 3, and the uniform repair theorem (Theorem 1)
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

section Upstairs

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Two full graphs with the same first map are close when their other maps are. -/
theorem sdist_graphOf_le (f f' : Fin 4 → (W ≃ₗ[K] W)) (h0 : f 0 = f' 0) :
    sdist (graphOf f) (graphOf f') ≤
      2 * (rho (f 1) (f' 1) + rho (f 2) (f' 2) + rho (f 3) (f' 3)) := by
  let d (i : Fin 4) : W →ₗ[K] W := (f i : W →ₗ[K] W) - (f' i : W →ₗ[K] W)
  have cut (A : Submodule K W) (i : Fin 4) :
      rdim A - rho (f i) (f' i) ≤ rdim (A ⊓ LinearMap.ker (d i)) := by
    have h1 := rdim_eq_inf_ker_add_map (d i) A
    have h2 : rdim (A.map (d i)) ≤ rho (f i) (f' i) := rdim_mono (LinearMap.map_le_range)
    linarith
  have h1 := cut ⊤ 1
  have h2 := cut (⊤ ⊓ LinearMap.ker (d 1)) 2
  have h3 := cut (⊤ ⊓ LinearMap.ker (d 1) ⊓ LinearMap.ker (d 2)) 3
  set Q := ⊤ ⊓ LinearMap.ker (d 1) ⊓ LinearMap.ker (d 2) ⊓ LinearMap.ker (d 3) with hQ
  have hinj : Function.Injective (LinearMap.pi fun i => (f i : W →ₗ[K] W)) := fun x y h =>
    (f 0).injective (congrFun h 0)
  have h4 : Q.map (LinearMap.pi fun i => (f i : W →ₗ[K] W)) ≤ graphOf f ⊓ graphOf f' := by
    rintro _ ⟨w, ⟨⟨⟨-, w1⟩, w2⟩, w3⟩, rfl⟩
    refine ⟨mem_graphOf.2 ⟨w, fun _ => rfl⟩, mem_graphOf.2 ⟨w, fun i => ?_⟩⟩
    have e (i : Fin 4) (hi : w ∈ LinearMap.ker (d i)) : f' i w = f i w := by
      have : f i w - f' i w = 0 := hi
      exact (sub_eq_zero.1 this).symm
    fin_cases i
    · change f' 0 w = f 0 w; rw [h0]
    · exact e 1 w1
    · exact e 2 w2
    · exact e 3 w3
  have h5 := rdim_mono h4
  rw [rdim_map_inj _ hinj] at h5
  rw [rdim_top] at h1
  rw [sdist_eq, rdim_graphOf, rdim_graphOf]
  linarith

theorem sdist_box (Z Z' : Fin 4 → Submodule K W) :
    sdist (box Z) (box Z') = ∑ i, sdist (Z i) (Z' i) := by
  simp only [sdist_eq, box_inf, rdim_box, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, Pi.inf_apply]

theorem tupleDist_arr (f f' : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z Z' : Submodule K (Fin 4 → W)) :
    tupleDist (arr f Z) (arr f' Z') =
      ∑ g, sdist (graphOf (f g)) (graphOf (f' g)) + sdist Z Z' := by
  rw [tupleDist, Fin.sum_univ_castSucc (n := 9), Fin.sum_univ_castSucc (n := 8),
    Fin.sum_univ_castSucc (n := 7), Fin.sum_univ_castSucc (n := 6), Fin.sum_univ_castSucc (n := 5),
    Fin.sum_univ_castSucc (n := 4), Fin.sum_univ_four, Fin.sum_univ_five]
  have e0 : sdist (axis 0 : Submodule K (Fin 4 → W)) (axis 0) = 0 := sdist_self _
  have e1 : sdist (axis 1 : Submodule K (Fin 4 → W)) (axis 1) = 0 := sdist_self _
  have e2 : sdist (axis 2 : Submodule K (Fin 4 → W)) (axis 2) = 0 := sdist_self _
  have e3 : sdist (axis 3 : Submodule K (Fin 4 → W)) (axis 3) = 0 := sdist_self _
  change sdist (axis 0 : Submodule K (Fin 4 → W)) (axis 0)
    + sdist (axis 1 : Submodule K (Fin 4 → W)) (axis 1)
    + sdist (axis 2 : Submodule K (Fin 4 → W)) (axis 2)
    + sdist (axis 3 : Submodule K (Fin 4 → W)) (axis 3)
    + sdist (graphOf (f 0)) (graphOf (f' 0)) + sdist (graphOf (f 1)) (graphOf (f' 1))
    + sdist (graphOf (f 2)) (graphOf (f' 2)) + sdist (graphOf (f 3)) (graphOf (f' 3))
    + sdist (graphOf (f 4)) (graphOf (f' 4)) + sdist Z Z' = _
  rw [e0, e1, e2, e3]; ring

/-- The axis parts of `Z`. -/
def parts (Z : Submodule K (Fin 4 → W)) (i : Fin 4) : Submodule K W :=
  Z.comap (LinearMap.single K (fun _ => W) i)

theorem box_parts_le (Z : Submodule K (Fin 4 → W)) : box (parts Z) ≤ Z := by
  intro x hx
  have : x = ∑ j, LinearMap.single K (fun _ => W) j (x j) := by
    simp only [LinearMap.single_apply]; exact (Finset.univ_sum_single x).symm
  rw [this]
  exact Submodule.sum_mem _ fun j _ => mem_box.1 hx j

theorem arrow_one {h : Fin 4 → (W ≃ₗ[K] W)} (h0 : h 0 = LinearEquiv.refl K W) (j : Fin 4) :
    arrow h 0 j = h j := by
  have : h 0 = 1 := h0
  rw [arrow, this]; group

/-- `η` on an arrangement of full graphs, split into its two nonnegative parts. -/
theorem etaF_arr (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W)) :
    etaF (rankVec (arr f Z)) =
      rho (arrow (f 0) 0 1) (arrow (f 4) 0 1) + rho (arrow (f 1) 0 2) (arrow (f 4) 0 2)
      + rho (arrow (f 2) 0 2) (arrow (f 3) 0 2) + rho (arrow (f 0) 0 3) (arrow (f 2) 0 3)
      + rho (arrow (f 1) 0 3) (arrow (f 3) 0 3) + rho (arrow (f 1) 2 3) (arrow (f 0) 2 3)
      + rho (arrow (f 3) 1 2) (arrow (f 0) 1 2) + (rdim Z - rdim (box (parts Z))) := by
  have hz : (ev {9}) (rankVec (arr f Z)) = rdim Z := by rw [ev_apply, rankVec_singleton]; rfl
  simp only [etaF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, hz, pF_arr]
  rw [qF_arr f Z (by decide), qF_arr f Z (by decide), qF_arr f Z (by decide),
    qF_arr f Z (by decide), qF_arr f Z (by decide), qF_arr f Z (by decide),
    qF_arr f Z (by decide), rdim_box]
  rfl

theorem etaF_arr_nonneg (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W)) :
    0 ≤ etaF (rankVec (arr f Z)) := by
  rw [etaF_arr]
  have := rdim_mono (box_parts_le Z)
  have := rho_nonneg (arrow (f 0) 0 1) (arrow (f 4) 0 1)
  have := rho_nonneg (arrow (f 1) 0 2) (arrow (f 4) 0 2)
  have := rho_nonneg (arrow (f 2) 0 2) (arrow (f 3) 0 2)
  have := rho_nonneg (arrow (f 0) 0 3) (arrow (f 2) 0 3)
  have := rho_nonneg (arrow (f 1) 0 3) (arrow (f 3) 0 3)
  have := rho_nonneg (arrow (f 1) 2 3) (arrow (f 0) 2 3)
  have := rho_nonneg (arrow (f 3) 1 2) (arrow (f 0) 1 2)
  linarith

/-- **Stage 2.** Repeated matrix symbols are identified and `Z` is split along the axes, at cost
at most `4 η`. -/
theorem stage_two (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W))
    (h0 : ∀ g, f g 0 = LinearEquiv.refl K W) (hG : ∀ i, f 0 i = LinearEquiv.refl K W) :
    tupleDist (arr f Z) (arr (opTable (f 1 1) (f 2 1) (f 3 2) (f 1 2) (f 4 3)) (box (parts Z)))
      ≤ 4 * etaF (rankVec (arr f Z)) := by
  rw [tupleDist_arr, etaF_arr, Fin.sum_univ_five, sdist_comm Z, sdist_of_le (box_parts_le Z)]
  set t := opTable (f 1 1) (f 2 1) (f 3 2) (f 1 2) (f 4 3)
  have hG' (i j : Fin 4) : arrow (f 0) i j = 1 := by
    have h1 : f 0 i = 1 := hG i
    have h2 : f 0 j = 1 := hG j
    rw [arrow, h1, h2]; group
  have hd (h : Fin 4 → (W ≃ₗ[K] W)) (i j : Fin 4) : rho (arrow h i j) 1 = rho (h j) (h i) := by
    rw [← rho_mul_right _ _ (h i), arrow]; congr 1 <;> group
  rw [hG', hG', hG', hG', hd, hd, rho_symm 1, rho_symm 1, arrow_one (h0 4), arrow_one (h0 1),
    arrow_one (h0 4), arrow_one (h0 2), arrow_one (h0 3), arrow_one (h0 2), arrow_one (h0 1),
    arrow_one (h0 3)]
  have s0 := sdist_graphOf_le (f 0) (t 0) (h0 0)
  have s1 := sdist_graphOf_le (f 1) (t 1) (h0 1)
  have s2 := sdist_graphOf_le (f 2) (t 2) (h0 2)
  have s3 := sdist_graphOf_le (f 3) (t 3) (h0 3)
  have s4 := sdist_graphOf_le (f 4) (t 4) (h0 4)
  rw [hG, hG, hG] at s0
  change _ ≤ 2 * (rho (1 : W ≃ₗ[K] W) 1 + rho (1 : W ≃ₗ[K] W) 1 + rho (1 : W ≃ₗ[K] W) 1) at s0
  change _ ≤ 2 * (rho (f 1 1) (f 1 1) + rho (f 1 2) (f 1 2) + rho (f 1 3) (f 1 2)) at s1
  change _ ≤ 2 * (rho (f 2 1) (f 2 1) + rho (f 2 2) (f 3 2) + rho (f 2 3) 1) at s2
  change _ ≤ 2 * (rho (f 3 1) (f 3 2) + rho (f 3 2) (f 3 2) + rho (f 3 3) (f 1 2)) at s3
  change _ ≤ 2 * (rho (f 4 1) 1 + rho (f 4 2) (f 1 2) + rho (f 4 3) (f 4 3)) at s4
  simp only [rho_self] at s0 s1 s2 s3 s4
  have tri := rho_triangle (f 3 3) (f 1 3) (f 1 2)
  rw [rho_symm (f 3 1)] at s3
  rw [rho_symm (f 3 3) (f 1 3)] at tri
  rw [rho_symm (f 4 2)] at s4
  have n1 := rho_nonneg (f 4 1) (1 : W ≃ₗ[K] W)
  have n2 := rho_nonneg (f 1 2) (f 4 2)
  have n3 := rho_nonneg (f 2 2) (f 3 2)
  have n4 := rho_nonneg (f 2 3) (1 : W ≃ₗ[K] W)
  have n5 := rho_nonneg (f 1 3) (f 3 3)
  have n6 := rho_nonneg (f 1 3) (f 1 2)
  have n7 := rho_nonneg (f 3 2) (f 3 1)
  have n8 := rdim_mono (box_parts_le Z)
  linarith

/-- `θ` on an arrangement whose first graph is the diagonal and whose `Z` is a box. -/
theorem thetaF_box (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Fin 4 → Submodule K W)
    (hG : ∀ i, f 0 i = LinearEquiv.refl K W) :
    thetaF (rankVec (arr f (box Z))) = sdist (Z 0) (Z 1) + sdist (Z 2) (Z 3) := by
  have hG' (i j : Fin 4) : (arrow (f 0) i j : W →ₗ[K] W) = LinearMap.id := by
    have h1 : f 0 i = 1 := hG i
    have h2 : f 0 j = 1 := hG j
    rw [arrow, h1, h2]; ext x; simp
  simp only [thetaF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    pF_box]
  rw [wF_box f Z (by decide), wF_box f Z (by decide), hG', hG', Submodule.map_id,
    Submodule.map_id, sdist_eq, sdist_eq]

/-- **Stage 3.** The paired blocks of `Z` are equated, at cost `θ`. -/
theorem stage_three (T U M X Y : W ≃ₗ[K] W) (Z : Fin 4 → Submodule K W) :
    tupleDist (arr (opTable T U M X Y) (box Z)) (packed T U M X Y (Z 0) (Z 2))
      = thetaF (rankVec (arr (opTable T U M X Y) (box Z))) := by
  rw [packed, tupleDist_arr, sdist_box, Fin.sum_univ_four, thetaF_box]
  · simp [sdist_comm]
  · intro i; fin_cases i <;> rfl

end Upstairs

variable {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- **Theorem 1(1): uniform repair.** Every arrangement of ten subspaces is within `B₃` of an
exact-format packed arrangement in the same ambient space. The two intermediate inequalities are
the ones that exhibit the format faces as exposed. -/
theorem repair_full (V : Fin 10 → Submodule K W) :
    0 ≤ etaF (rankVec V) + 1365 * deltaF (rankVec V) ∧
    0 ≤ thetaF (rankVec V) + 40 * (4 * etaF (rankVec V) + 5495 * deltaF (rankVec V)) ∧
    ∃ V' : Fin 10 → Submodule K W, ExactFormat V' ∧ tupleDist V V' ≤ B3 (rankVec V) := by
  obtain ⟨W', _, _, _, ψ, f, Z, hψ, h0, hG, h1⟩ := stage_one V
  have r1 : rankVec (fun i => (arr f Z i).map ψ) = rankVec (arr f Z) := rankVec_map ψ hψ _
  have l1 (S) := abs_rankVec_sub_le V (fun i => (arr f Z i).map ψ) S
  rw [r1] at l1
  have e1 := abs_le.1 (lip_etaF _ _ _ fun S => (l1 S).trans h1)
  have n1 := etaF_arr_nonneg f Z
  have h2 := stage_two f Z h0 hG
  set t := opTable (f 1 1) (f 2 1) (f 3 2) (f 1 2) (f 4 3)
  have h2' : tupleDist V (fun i => (arr t (box (parts Z)) i).map ψ) ≤
      4 * etaF (rankVec V) + 5495 * deltaF (rankVec V) := by
    refine (tupleDist_triangle _ (fun i => (arr f Z i).map ψ) _).trans ?_
    rw [tupleDist_map ψ hψ]
    linarith
  have r2 : rankVec (fun i => (arr t (box (parts Z)) i).map ψ) = rankVec (arr t (box (parts Z))) :=
    rankVec_map ψ hψ _
  have l2 (S) := abs_rankVec_sub_le V (fun i => (arr t (box (parts Z)) i).map ψ) S
  rw [r2] at l2
  have e2 := abs_le.1 (lip_thetaF _ _ _ fun S => (l2 S).trans h2')
  have h3 := stage_three (f 1 1) (f 2 1) (f 3 2) (f 1 2) (f 4 3) (parts Z)
  have n2 : 0 ≤ thetaF (rankVec (arr t (box (parts Z)))) := h3 ▸ tupleDist_nonneg _ _
  refine ⟨by linarith, by linarith, fun i => (packed (f 1 1) (f 2 1) (f 3 2) (f 1 2) (f 4 3)
    (parts Z 0) (parts Z 2) i).map ψ, ⟨W', _, _, ‹_›, _, _, _, _, _, _, _, ψ, hψ, fun _ => rfl⟩, ?_⟩
  refine (tupleDist_triangle _ (fun i => (arr t (box (parts Z)) i).map ψ) _).trans ?_
  rw [tupleDist_map ψ hψ, h3]
  simp only [B3, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
