import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Format

/-!
# Rank evaluations on arrangements of axes and graphs (Lemma 2)
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-! ### The rank distance on invertible operators -/

/-- `ρ(A, B) = rank (A - B)`. -/
noncomputable def rho (A B : W ≃ₗ[K] W) : ℝ :=
  rdim (LinearMap.range ((A : W →ₗ[K] W) - (B : W →ₗ[K] W)))

theorem rho_nonneg (A B : W ≃ₗ[K] W) : 0 ≤ rho A B := rdim_nonneg _

@[simp] theorem rho_self (A : W ≃ₗ[K] W) : rho A A = 0 := by simp [rho]

theorem rho_symm (A B : W ≃ₗ[K] W) : rho A B = rho B A := by
  unfold rho
  rw [← neg_sub, LinearMap.range_neg]

theorem rho_mul_left (L A B : W ≃ₗ[K] W) : rho (L * A) (L * B) = rho A B := by
  unfold rho
  have : ((L * A : W ≃ₗ[K] W) : W →ₗ[K] W) - ((L * B : W ≃ₗ[K] W) : W →ₗ[K] W)
      = (L : W →ₗ[K] W) ∘ₗ ((A : W →ₗ[K] W) - (B : W →ₗ[K] W)) := by
    ext x; simp
  rw [this, LinearMap.range_comp, rdim_map_equiv]

theorem rho_mul_right (A B Q : W ≃ₗ[K] W) : rho (A * Q) (B * Q) = rho A B := by
  unfold rho
  have : ((A * Q : W ≃ₗ[K] W) : W →ₗ[K] W) - ((B * Q : W ≃ₗ[K] W) : W →ₗ[K] W)
      = ((A : W →ₗ[K] W) - (B : W →ₗ[K] W)) ∘ₗ (Q : W →ₗ[K] W) := by
    ext x; simp
  rw [this, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range Q)]

theorem rho_inv (A B : W ≃ₗ[K] W) : rho A⁻¹ B⁻¹ = rho A B := by
  rw [← rho_mul_left A, ← rho_mul_right _ _ B, rho_symm]
  congr 1 <;> group

/-- Any two sides of the comparison `ρ` may be rewritten by group identities. -/
theorem rho_congr {A B A' B' : W ≃ₗ[K] W} (h : A = A') (h' : B = B') : rho A B = rho A' B' := by
  rw [h, h']

variable [FiniteDimensional K W]

theorem rho_triangle (A B C : W ≃ₗ[K] W) : rho A C ≤ rho A B + rho B C := by
  unfold rho
  refine le_trans (rdim_mono ?_) (rdim_sup_le _ _)
  rintro _ ⟨x, rfl⟩
  have : ((A : W →ₗ[K] W) - (C : W →ₗ[K] W)) x =
      ((A : W →ₗ[K] W) - (B : W →ₗ[K] W)) x + ((B : W →ₗ[K] W) - (C : W →ₗ[K] W)) x := by simp
  rw [this]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)

/-! ### Axes -/

theorem arr_ax (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W)) (i : Fin 4) :
    arr f Z (ax i) = axis i := by fin_cases i <;> rfl

theorem arr_gr (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W)) (g : Fin 5) :
    arr f Z (gr g) = graphOf (f g) := by fin_cases g <;> rfl

theorem arr_nine (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W)) :
    arr f Z 9 = Z := rfl

theorem mem_supN_arr {f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)} {Z : Submodule K (Fin 4 → W)} {i j : Fin 4}
    {x : Fin 4 → W} : x ∈ supN (arr f Z) i j ↔ x i = 0 ∧ x j = 0 := by
  rw [supN_eq]; simp only [arr_ax]
  rw [show (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j).sup (fun i => (axis i : Submodule K _))
    = (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j).sup axis from rfl, mem_finsetSup_axis]
  constructor
  · exact fun h => ⟨h i (by simp), h j (by simp)⟩
  · rintro ⟨h1, h2⟩ k hk
    by_cases h : k = i
    · rw [h, h1]
    · by_cases h' : k = j
      · rw [h', h2]
      · simp [h, h'] at hk

theorem rdim_axis (i : Fin 4) : rdim (axis i : Submodule K (Fin 4 → W)) = finrank K W := by
  unfold rdim axis
  rw [LinearMap.finrank_range_of_inj (single_inj i)]

/-! ### Arrows -/

/-- The arrow `H_j H_i⁻¹` read off the graph `H`. -/
def arrow (h : Fin 4 → (W ≃ₗ[K] W)) (i j : Fin 4) : W ≃ₗ[K] W := h j * (h i)⁻¹

/-- The linear map `x ↦ x_j - R x_i`. -/
def arrowMap (R : W ≃ₗ[K] W) (i j : Fin 4) : (Fin 4 → W) →ₗ[K] W :=
  LinearMap.proj j - (R : W →ₗ[K] W) ∘ₗ (LinearMap.proj i : (Fin 4 → W) →ₗ[K] W)

@[simp] theorem arrowMap_apply (R : W ≃ₗ[K] W) (i j : Fin 4) (x : Fin 4 → W) :
    arrowMap R i j x = x j - R (x i) := rfl

theorem graph_sup_supN (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W))
    (h : Fin 4 → (W ≃ₗ[K] W)) (i j : Fin 4) :
    graphOf h ⊔ supN (arr f Z) i j = LinearMap.ker (arrowMap (arrow h i j) i j) := by
  apply le_antisymm
  · refine sup_le (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨w, hw⟩ := mem_graphOf.1 hx
      rw [LinearMap.mem_ker, arrowMap_apply, ← hw i, ← hw j]
      simp [arrow]
    · obtain ⟨h1, h2⟩ := mem_supN_arr.1 hx
      rw [LinearMap.mem_ker, arrowMap_apply, h1, h2]; simp
  · intro x hx
    rw [LinearMap.mem_ker, arrowMap_apply, sub_eq_zero] at hx
    set w := (h i)⁻¹ (x i) with hw
    have e : x = (fun k => h k w) + (x - fun k => h k w) := by abel
    rw [e]
    refine Submodule.add_mem_sup (mem_graphOf.2 ⟨w, fun _ => rfl⟩) (mem_supN_arr.2 ⟨?_, ?_⟩)
    · have : h i w = x i := by rw [hw]; exact (h i).apply_symm_apply _
      simp [this]
    · have : h j w = x j := by rw [hx, hw]; rfl
      simp [this]

theorem arrowMap_range (R : W ≃ₗ[K] W) {i j : Fin 4} (hij : i ≠ j) :
    LinearMap.range (arrowMap R i j) = ⊤ := by
  refine LinearMap.range_eq_top.2 fun y => ⟨Pi.single j y, ?_⟩
  rw [arrowMap_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij]; simp

theorem rdim_ker_arrowMap (R : W ≃ₗ[K] W) {i j : Fin 4} (hij : i ≠ j) :
    rdim (LinearMap.ker (arrowMap R i j)) = 3 * finrank K W := by
  have h := LinearMap.finrank_range_add_finrank_ker (arrowMap R i j)
  rw [arrowMap_range R hij, finrank_top, Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have h' : ((finrank K W + finrank K (LinearMap.ker (arrowMap R i j)) : ℕ) : ℝ)
      = ((4 * finrank K W : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  unfold rdim; linarith

theorem map_arrowMap_graph (R : W ≃ₗ[K] W) (h : Fin 4 → (W ≃ₗ[K] W)) (i j : Fin 4) :
    rdim ((graphOf h).map (arrowMap R i j)) = rho (arrow h i j) R := by
  rw [← rho_mul_right _ _ (h i)]
  unfold rho
  congr 1
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, mem_graphOf]
  constructor
  · rintro ⟨x, ⟨w, hw⟩, rfl⟩
    refine ⟨w, ?_⟩
    simp [arrow, ← hw]
  · rintro ⟨w, rfl⟩
    refine ⟨fun k => h k w, ⟨w, fun _ => rfl⟩, ?_⟩
    simp [arrow]

/-- **Lemma 2(1), first half.** `q_{ij}(H, K) = ρ(H_j H_i⁻¹, K_j K_i⁻¹)`. -/
theorem qF_arr (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W)) {i j : Fin 4}
    (hij : i ≠ j) (a b : Fin 5) :
    qF i j a b (rankVec (arr f Z)) = rho (arrow (f a) i j) (arrow (f b) i j) := by
  rw [qF_rankVec, arr_gr, arr_gr, sup_comm (graphOf (f a)), sup_assoc, graph_sup_supN, rdim_sup_ker,
    rdim_ker_arrowMap _ hij, map_arrowMap_graph, rho_symm]
  have : rdim (arr f Z 0) = finrank K W := rdim_axis 0
  rw [this]; ring

theorem pF_arr (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W)) (m : Fin 4) :
    pF m (rankVec (arr f Z)) = rdim (Z.comap (LinearMap.single K (fun _ => W) m)) := by
  have h := rdim_map_inj (LinearMap.single K (fun _ : Fin 4 => W) m) (single_inj m)
    (Z.comap (LinearMap.single K (fun _ => W) m))
  rw [Submodule.map_comap_eq, inf_comm] at h
  rw [pF_rankVec, arr_ax, arr_nine]
  exact h

theorem comap_single_box (Z : Fin 4 → Submodule K W) (m : Fin 4) :
    (box Z).comap (LinearMap.single K (fun _ => W) m) = Z m := by
  ext x
  simp only [Submodule.mem_comap, LinearMap.single_apply, mem_box]
  constructor
  · intro h; simpa using h m
  · intro h k
    by_cases hk : k = m
    · subst hk; simpa using h
    · rw [Pi.single_eq_of_ne hk]; exact Submodule.zero_mem _

theorem pF_box (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Fin 4 → Submodule K W) (m : Fin 4) :
    pF m (rankVec (arr f (box Z))) = rdim (Z m) := by rw [pF_arr, comap_single_box]

/-- **Lemma 2(1), second half.** `w_{ij}(H) = dim (H_j H_i⁻¹ Z_i ∩ Z_j)`. -/
theorem wF_box (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Fin 4 → Submodule K W) {i j : Fin 4}
    (hij : i ≠ j) (a : Fin 5) : wF i j a (rankVec (arr f (box Z))) =
      rdim ((Z i).map (arrow (f a) i j : W →ₗ[K] W) ⊓ Z j) := by
  rw [wF_rankVec, arr_nine, arr_gr, graph_sup_supN]
  set R := arrow (f a) i j
  have h1 := rdim_eq_inf_ker_add_map (arrowMap R i j) (box Z)
  have h2 : (box Z).map (arrowMap R i j) = (Z i).map (R : W →ₗ[K] W) ⊔ Z j := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hx' := mem_box.1 hx
      rw [arrowMap_apply, sub_eq_neg_add]
      exact Submodule.add_mem_sup (Submodule.neg_mem _ (Submodule.mem_map_of_mem (hx' i))) (hx' j)
    · refine sup_le ?_ fun y hy => ?_
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨Pi.single i (-y), mem_box.2 fun k => ?_, ?_⟩
        · by_cases hk : k = i
          · subst hk; simpa using hy
          · rw [Pi.single_eq_of_ne hk]; exact Submodule.zero_mem _
        · rw [arrowMap_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]; simp
      · refine ⟨Pi.single j y, mem_box.2 fun k => ?_, ?_⟩
        · by_cases hk : k = j
          · subst hk; simpa using hy
          · rw [Pi.single_eq_of_ne hk]; exact Submodule.zero_mem _
        · rw [arrowMap_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij]; simp
  have h3 := rdim_sup_add_inf ((Z i).map (R : W →ₗ[K] W)) (Z j)
  rw [rdim_map_equiv] at h3
  rw [h2, rdim_box] at h1
  have h4 : ∑ l ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), rdim (box Z ⊓ arr f (box Z) (ax l))
      = ∑ l ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), rdim (Z l) :=
    Finset.sum_congr rfl fun l _ => by
      have := pF_box f Z l
      rwa [pF_rankVec, arr_nine] at this
  have h5 : ∑ l, rdim (Z l) = rdim (Z i) + rdim (Z j)
      + ∑ l ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), rdim (Z l) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]
    congr 2
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp; tauto
  rw [h4]; linarith

/-! ### The functional `δ` vanishes on graph arrangements -/

theorem supE_arr (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W)) :
    supE (arr f Z) = ⊤ := by
  rw [supE_eq]; simp only [arr_ax]
  refine eq_top_iff.2 fun x _ => ?_
  exact mem_finsetSup_axis.2 fun k hk => absurd (Finset.mem_univ k) hk

theorem mem_supOff_arr {f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)} {Z : Submodule K (Fin 4 → W)} {i : Fin 4}
    {x : Fin 4 → W} : x ∈ supOff (arr f Z) i ↔ x i = 0 := by
  rw [supOff_eq]; simp only [arr_ax]
  rw [show (Finset.univ.filter fun k => k ≠ i).sup (fun i => (axis i : Submodule K _))
    = (Finset.univ.filter fun k => k ≠ i).sup axis from rfl, mem_finsetSup_axis]
  constructor
  · exact fun h => h i (by simp)
  · intro h k hk
    have : k = i := by simpa using hk
    rw [this, h]

theorem deltaF_arr (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W)) :
    deltaF (rankVec (arr f Z)) = 0 := by
  rw [deltaF_rankVec]
  simp only [supE_arr, sup_top_eq, arr_ax, arr_gr, rdim_axis, rdim_graphOf, sub_self,
    Finset.sum_const_zero, add_zero]
  have htop : rdim (⊤ : Submodule K (Fin 4 → W)) = 4 * finrank K W := by
    rw [rdim_top, Module.finrank_pi_fintype]; simp
  have h1 (g : Fin 5) (i : Fin 4) : graphOf (f g) ⊔ supOff (arr f Z) i = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have e : x = (fun k => f g k ((f g i)⁻¹ (x i))) + (x - fun k => f g k ((f g i)⁻¹ (x i))) := by
      abel
    rw [e]
    refine Submodule.add_mem_sup (mem_graphOf.2 ⟨_, fun _ => rfl⟩) (mem_supOff_arr.2 ?_)
    have : f g i ((f g i)⁻¹ (x i)) = x i := (f g i).apply_symm_apply _
    simp [this]
  have h2 (i : Fin 4) : rdim (supOff (arr f Z) i) = 3 * finrank K W := by
    have h3 := rdim_eq_inf_ker_add_map (LinearMap.proj i : (Fin 4 → W) →ₗ[K] W) ⊤
    have h4 : (⊤ : Submodule K (Fin 4 → W)) ⊓ LinearMap.ker (LinearMap.proj i) =
        supOff (arr f Z) i := by
      ext x; rw [mem_supOff_arr]; simp
    have h5 : (⊤ : Submodule K (Fin 4 → W)).map (LinearMap.proj i : (Fin 4 → W) →ₗ[K] W) = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top]
      exact fun y => ⟨fun _ => y, rfl⟩
    rw [h4, h5, htop, rdim_top] at h3
    linarith
  simp only [h1, h2, htop]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
