import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Format

/-!
# Repair, Stage 1: independent axes and full graphs

The injective part of the first graph `G` serves as the common space `W'`, and its coordinate
projections give four independent axes of the same dimension. The other four graphs are restricted
to the new ambient space and completed to full graphs. The total cost is at most `35 δ`.
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

variable {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Shrinking `B` so that it becomes independent of `A` without changing the sum. -/
theorem exists_indep (A B : Submodule K W) :
    ∃ B' ≤ B, A ⊔ B' = A ⊔ B ∧ A ⊓ B' = ⊥ := by
  obtain ⟨B', h1, h2, h3, -⟩ := exists_compl_in (inf_le_right : A ⊓ B ≤ B)
  refine ⟨B', h1, le_antisymm (sup_le_sup_left h1 A) (sup_le le_sup_left ?_), ?_⟩
  · calc B = (A ⊓ B) ⊔ B' := h2.symm
      _ ≤ A ⊔ B' := sup_le_sup_right inf_le_left _
  · rw [← le_bot_iff, ← h3]
    exact le_inf (le_inf inf_le_left (inf_le_right.trans h1)) inf_le_right

/-- The addition map `(xᵢ) ↦ ∑ xᵢ` of four subspaces. -/
def addMap (E : Fin 4 → Submodule K W) : (∀ i, E i) →ₗ[K] W :=
  ∑ i, (E i).subtype ∘ₗ LinearMap.proj i

@[simp] theorem addMap_apply (E : Fin 4 → Submodule K W) (x : ∀ i, E i) :
    addMap E x = ∑ i, (x i : W) := by simp [addMap]

/-- Four subspaces can be shrunk to independent ones with the same sum. -/
theorem exists_indep_axes (E : Fin 4 → Submodule K W) :
    ∃ E' : Fin 4 → Submodule K W, (∀ i, E' i ≤ E i) ∧ Function.Injective (addMap E') ∧
      LinearMap.range (addMap E') = Finset.univ.sup E := by
  obtain ⟨B1, l1, s1, d1⟩ := exists_indep (E 0) (E 1)
  obtain ⟨B2, l2, s2, d2⟩ := exists_indep (E 0 ⊔ E 1) (E 2)
  obtain ⟨B3, l3, s3, d3⟩ := exists_indep (E 0 ⊔ E 1 ⊔ E 2) (E 3)
  refine ⟨![E 0, B1, B2, B3], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact le_rfl
    · exact l1
    · exact l2
    · exact l3
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [addMap_apply, Fin.sum_univ_four] at hx
    have m0 : (x 0 : W) ∈ E 0 := (x 0).2
    have m1 : (x 1 : W) ∈ B1 := (x 1).2
    have m2 : (x 2 : W) ∈ B2 := (x 2).2
    have m3 : (x 3 : W) ∈ B3 := (x 3).2
    have n01 : (x 0 : W) + x 1 ∈ E 0 ⊔ E 1 := Submodule.add_mem_sup m0 (l1 m1)
    have n012 : (x 0 : W) + x 1 + x 2 ∈ E 0 ⊔ E 1 ⊔ E 2 := Submodule.add_mem_sup n01 (l2 m2)
    have z3 : (x 3 : W) = 0 := by
      have : (x 3 : W) ∈ (E 0 ⊔ E 1 ⊔ E 2) ⊓ B3 := by
        refine ⟨?_, m3⟩
        rw [eq_neg_of_add_eq_zero_right hx]
        exact Submodule.neg_mem _ n012
      rw [d3] at this; exact (Submodule.mem_bot K).1 this
    rw [z3, add_zero] at hx
    have z2 : (x 2 : W) = 0 := by
      have : (x 2 : W) ∈ (E 0 ⊔ E 1) ⊓ B2 := by
        refine ⟨?_, m2⟩
        rw [eq_neg_of_add_eq_zero_right hx]
        exact Submodule.neg_mem _ n01
      rw [d2] at this; exact (Submodule.mem_bot K).1 this
    rw [z2, add_zero] at hx
    have z1 : (x 1 : W) = 0 := by
      have : (x 1 : W) ∈ E 0 ⊓ B1 := by
        refine ⟨?_, m1⟩
        rw [eq_neg_of_add_eq_zero_right hx]
        exact Submodule.neg_mem _ m0
      rw [d1] at this; exact (Submodule.mem_bot K).1 this
    rw [z1, add_zero] at hx
    funext i; apply Subtype.ext; fin_cases i
    · exact hx
    · exact z1
    · exact z2
    · exact z3
  · have hs : (Finset.univ.sup E : Submodule K W) = E 0 ⊔ B1 ⊔ B2 ⊔ B3 := by
      have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := rfl
      rw [this, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton,
        s1, s2, s3]
      ac_rfl
    rw [hs]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [addMap_apply, Fin.sum_univ_four]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup
        (x 0).2 (x 1).2) (x 2).2) (x 3).2
    · have key (i : Fin 4) (y : (![E 0, B1, B2, B3] : Fin 4 → Submodule K W) i) :
          (y : W) ∈ LinearMap.range (addMap (![E 0, B1, B2, B3] : Fin 4 → Submodule K W)) := by
        refine ⟨Pi.single i y, ?_⟩
        rw [addMap_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; rw [Pi.single_eq_of_ne hj]; rfl
        · simp
      exact sup_le (sup_le (sup_le (fun y hy => key 0 ⟨y, hy⟩) fun y hy => key 1 ⟨y, hy⟩)
        fun y hy => key 2 ⟨y, hy⟩) fun y hy => key 3 ⟨y, hy⟩

/-- The common space and the embedding of `W'⁴`, built from the injective part of `G`. -/
theorem exists_frame (V : Fin 10 → Submodule K W) :
    ∃ (W' : Type v) (_ : AddCommGroup W') (_ : Module K W') (_ : FiniteDimensional K W')
      (ψ : (Fin 4 → W') →ₗ[K] W), Function.Injective ψ ∧
      (∀ i, (axis i).map ψ ≤ V (ax i)) ∧ LinearMap.range ψ ≤ supE V ∧
      (graphOf fun _ => LinearEquiv.refl K W').map ψ ≤ V 4 ∧
      rdim (V 4 ⊓ supE V) - ∑ i, rdim (V 4 ⊓ supOff V i) ≤ finrank K W' := by
  obtain ⟨E', hle, hinj, hran⟩ := exists_indep_axes fun i => V (ax i)
  rw [← supE_eq] at hran
  set σ := addMap E' with hσ
  obtain ⟨B, hB, hBinj, hBd⟩ := exists_injective_part
    (fun i => (LinearMap.proj i : (∀ i, E' i) →ₗ[K] E' i)) ((V 4).comap σ)
  -- the embedding
  let ψ : (Fin 4 → B) →ₗ[K] W :=
    ∑ i, (E' i).subtype ∘ₗ (LinearMap.proj i : (∀ i, E' i) →ₗ[K] E' i) ∘ₗ B.subtype ∘ₗ
      (LinearMap.proj i : (Fin 4 → B) →ₗ[K] B)
  have hψ (x : Fin 4 → B) : ψ x = σ (fun i => (x i).1 i) := by simp [ψ, hσ]
  have hψi : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [hψ] at hx
    have h0 := (injective_iff_map_eq_zero _).1 hinj _ hx
    funext i
    exact Subtype.ext (hBinj i _ (x i).2 (congrFun h0 i))
  refine ⟨B, inferInstance, inferInstance, inferInstance, ψ, hψi, ?_, ?_, ?_, ?_⟩
  · rintro i _ ⟨_, ⟨b, rfl⟩, rfl⟩
    rw [hψ, addMap_apply, Finset.sum_eq_single i]
    · exact hle i (Subtype.prop _)
    · intro j _ hj
      rw [LinearMap.single_apply, Pi.single_eq_of_ne hj]; rfl
    · simp
  · rintro _ ⟨x, rfl⟩
    rw [hψ, ← hran]
    exact LinearMap.mem_range_self _ _
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := mem_graphOf.1 hx
    have : (fun i => (x i).1 i) = w.1 := by
      funext i; rw [← hw i]; rfl
    rw [hψ, this]
    exact hB w.2
  · refine le_trans ?_ hBd
    have h1 : rdim ((V 4).comap σ) = rdim (V 4 ⊓ supE V) := by
      rw [← rdim_map_inj σ hinj, Submodule.map_comap_eq, hran, inf_comm]
    have h2 (i : Fin 4) : rdim ((V 4).comap σ ⊓
        LinearMap.ker (LinearMap.proj i : (∀ i, E' i) →ₗ[K] E' i)) ≤ rdim (V 4 ⊓ supOff V i) := by
      rw [← rdim_map_inj σ hinj]
      refine rdim_mono ?_
      rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
      refine ⟨hx, ?_⟩
      rw [hσ, addMap_apply, supOff_eq]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j = i
      · subst hj
        have : x j = 0 := hx0
        rw [this]; exact Submodule.zero_mem _
      · exact Finset.le_sup (f := fun i => V (ax i)) (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
          (hle j (x j).2)
    rw [h1]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    linarith

/-- Cutting `U` down to a subspace `R ≤ E`. -/
theorem rdim_cut {U R E : Submodule K W} (h : R ≤ E) :
    rdim U + rdim R - rdim (U ⊔ E) ≤ rdim (U ⊓ R) := by
  have h1 := rdim_sup_add_inf U R
  have h2 : rdim (U ⊔ R) ≤ rdim (U ⊔ E) := rdim_mono (sup_le_sup_left h U)
  linarith

/-- **Stage 1.** Every arrangement is within `35 δ` of one with independent axes of equal
dimension and five full graphs, the first of which is the diagonal. -/
theorem stage_one (V : Fin 10 → Submodule K W) :
    ∃ (W' : Type v) (_ : AddCommGroup W') (_ : Module K W') (_ : FiniteDimensional K W')
      (ψ : (Fin 4 → W') →ₗ[K] W) (f : Fin 5 → Fin 4 → (W' ≃ₗ[K] W')) (Z : Submodule K (Fin 4 → W')),
      Function.Injective ψ ∧ (∀ g, f g 0 = LinearEquiv.refl K W') ∧
      (∀ i, f 0 i = LinearEquiv.refl K W') ∧
      tupleDist V (fun i => (arr f Z i).map ψ) ≤ 35 * deltaF (rankVec V) := by
  obtain ⟨W', _, _, _, ψ, hψ, hax, hran, hdiag, hD⟩ := exists_frame V
  choose f hf0 hf using fun g : Fin 5 => exists_graph_near ((V (gr g)).comap ψ)
  let F : Fin 5 → Fin 4 → (W' ≃ₗ[K] W') := fun g => if g = 0 then fun _ => .refl K W' else f g
  refine ⟨W', _, _, ‹_›, ψ, F, (V 9).comap ψ, hψ, ?_, fun i => by simp [F], ?_⟩
  · intro g; by_cases hg : g = 0
    · simp [F, hg]
    · simp [F, hg, hf0]
  set D : ℝ := (finrank K W' : ℝ) with hDdef
  have hR : rdim (LinearMap.range ψ) = 4 * D := by
    unfold rdim
    rw [LinearMap.finrank_range_of_inj hψ, Module.finrank_pi_fintype]
    simp [hDdef]
  have hcomap (U : Submodule K W) : (U.comap ψ).map ψ = U ⊓ LinearMap.range ψ := by
    rw [Submodule.map_comap_eq, inf_comm]
  have hrc (U : Submodule K W) : rdim (U.comap ψ) = rdim (U ⊓ LinearMap.range ψ) := by
    rw [← rdim_map_inj ψ hψ, hcomap]
  -- axes
  have c1 (i : Fin 4) : sdist (V (ax i)) ((axis i : Submodule K (Fin 4 → W')).map ψ)
      = rdim (V (ax i)) - D := by
    rw [sdist_comm, sdist_of_le (hax i), rdim_map_inj ψ hψ]
    unfold rdim axis
    rw [LinearMap.finrank_range_of_inj (single_inj i)]
  -- first graph
  have c2 : sdist (V 4) ((graphOf (F 0)).map ψ) = rdim (V 4) - D := by
    rw [sdist_comm, sdist_of_le (by simpa [F] using hdiag), rdim_map_inj ψ hψ, rdim_graphOf]
  -- kernels
  have hk (g : Fin 5) (i : Fin 4) : rdim ((V (gr g)).comap ψ ⊓
      LinearMap.ker (LinearMap.proj i : (Fin 4 → W') →ₗ[K] W')) ≤ rdim (V (gr g) ⊓ supOff V i) := by
    rw [← rdim_map_inj ψ hψ]
    refine rdim_mono ?_
    rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨hx, ?_⟩
    have : x = ∑ j, LinearMap.single K (fun _ => W') j (x j) := by
      simp only [LinearMap.single_apply]; exact (Finset.univ_sum_single x).symm
    rw [this, map_sum, supOff_eq]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      have : x j = 0 := hx0
      rw [this]; simp
    · exact Finset.le_sup (f := fun i => V (ax i)) (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
        (hax j (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)))
  -- remaining graphs
  have c3 (g : Fin 5) (hg : g ≠ 0) : sdist (V (gr g)) ((graphOf (F g)).map ψ) ≤
      rdim (V (gr g)) + D - 2 * rdim (V (gr g) ⊓ LinearMap.range ψ)
        + 2 * ∑ i, rdim (V (gr g) ⊓ supOff V i) := by
    refine (sdist_triangle _ (((V (gr g)).comap ψ).map ψ) _).trans ?_
    rw [sdist_map ψ hψ, hcomap, sdist_comm (V (gr g)), sdist_of_le inf_le_left]
    have h1 := hf g
    have h2 : F g = f g := by simp [F, hg]
    rw [h2]
    rw [hrc] at h1
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hk g i
    linarith
  -- packed subspace
  have c4 : sdist (V 9) (((V 9).comap ψ).map ψ) = rdim (V 9) - rdim (V 9 ⊓ LinearMap.range ψ) := by
    rw [hcomap, sdist_comm, sdist_of_le inf_le_left]
  have hcut (U : Submodule K W) := rdim_cut (U := U) hran
  -- total
  have htot : tupleDist V (fun i => (arr F ((V 9).comap ψ) i).map ψ) =
      ∑ i, sdist (V (ax i)) ((axis i : Submodule K (Fin 4 → W')).map ψ)
        + ∑ g, sdist (V (gr g)) ((graphOf (F g)).map ψ)
        + sdist (V 9) (((V 9).comap ψ).map ψ) := by
    rw [tupleDist, Fin.sum_univ_castSucc (n := 9), Fin.sum_univ_castSucc (n := 8),
      Fin.sum_univ_castSucc (n := 7), Fin.sum_univ_castSucc (n := 6), Fin.sum_univ_castSucc (n := 5),
      Fin.sum_univ_castSucc (n := 4), Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_five]
    simp only [← add_assoc]
    rfl
  have hoff : ∑ i, rdim (supOff V i) ≤ 3 * ∑ i, rdim (V (ax i)) := by
    have h1 (i : Fin 4) : rdim (supOff V i) ≤
        ∑ j ∈ Finset.univ.filter (· ≠ i), rdim (V (ax j)) := by
      rw [supOff_eq]; exact rdim_finsetSup_le _ _
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    norm_num [Fin.ext_iff]
    ring
  have hoff1 : rdim (supOff V 0) ≤ rdim (V (ax 1)) + rdim (V (ax 2)) + rdim (V (ax 3)) := by
    rw [supOff_eq]
    refine (rdim_finsetSup_le _ _).trans (le_of_eq ?_)
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    norm_num [Fin.ext_iff]
  have hI (g : Fin 5) (i : Fin 4) := rdim_sup_add_inf (V (gr g)) (supOff V i)
  have hG := rdim_sup_add_inf (V 4) (supE V)
  have hInn (g : Fin 5) (i : Fin 4) : 0 ≤ rdim (V (gr g) ⊓ supOff V i) := rdim_nonneg _
  have hleE (g : Fin 5) (i : Fin 4) : rdim (V (gr g) ⊔ supOff V i) ≤ rdim (V (gr g) ⊔ supE V) := by
    refine rdim_mono (sup_le_sup_left ?_ _)
    rw [supOff_eq, supE_eq]
    exact Finset.sup_mono (Finset.filter_subset _ _)
  have hEle (U : Submodule K W) : rdim (supE V) ≤ rdim (U ⊔ supE V) := rdim_mono le_sup_right
  have hEs : rdim (supE V) ≤ ∑ i, rdim (V (ax i)) := by
    rw [supE_eq]; exact rdim_finsetSup_le _ _
  have b1 := c3 1 (by decide); have b2 := c3 2 (by decide)
  have b3 := c3 3 (by decide); have b4 := c3 4 (by decide)
  have d1 := hcut (V (gr 1)); have d2 := hcut (V (gr 2))
  have d3 := hcut (V (gr 3)); have d4 := hcut (V (gr 4)); have d9 := hcut (V 9)
  have e1 := hEle (V (gr 1)); have e2 := hEle (V (gr 2)); have e3 := hEle (V (gr 3))
  have e4 := hEle (V (gr 4)); have e0 := hEle (V (gr 0)); have e9 := hEle (V 9)
  have g4 : V 4 = V (gr 0) := rfl
  rw [htot, c4, deltaF_rankVec, Fin.sum_univ_five (f := fun g => sdist _ _)]
  simp only [c1]
  rw [show sdist (V (gr 0)) ((graphOf (F 0)).map ψ) = rdim (V 4) - D from c2]
  rw [g4] at hD hG ⊢
  rw [hR] at d1 d2 d3 d4 d9
  simp only [Fin.sum_univ_four, Fin.sum_univ_five] at *
  have i0 := hI 0; have i1 := hI 1; have i2 := hI 2; have i3 := hI 3; have i4 := hI 4
  have n0 := hInn 0; have n1 := hInn 1; have n2 := hInn 2; have n3 := hInn 3; have n4 := hInn 4
  have l0 := hleE 0; have l1 := hleE 1; have l2 := hleE 2; have l3 := hleE 3; have l4 := hleE 4
  have i00 := i0 0; have i01 := i0 1; have i02 := i0 2; have i03 := i0 3
  have i10 := i1 0; have i11 := i1 1; have i12 := i1 2; have i13 := i1 3
  have i20 := i2 0; have i21 := i2 1; have i22 := i2 2; have i23 := i2 3
  have i30 := i3 0; have i31 := i3 1; have i32 := i3 2; have i33 := i3 3
  have i40 := i4 0; have i41 := i4 1; have i42 := i4 2; have i43 := i4 3
  have n00 := n0 0; have n01 := n0 1; have n02 := n0 2; have n03 := n0 3
  have n10 := n1 0; have n11 := n1 1; have n12 := n1 2; have n13 := n1 3
  have n20 := n2 0; have n21 := n2 1; have n22 := n2 2; have n23 := n2 3
  have n30 := n3 0; have n31 := n3 1; have n32 := n3 2; have n33 := n3 3
  have n40 := n4 0; have n41 := n4 1; have n42 := n4 2; have n43 := n4 3
  have l00 := l0 0; have l01 := l0 1; have l02 := l0 2; have l03 := l0 3
  have l10 := l1 0; have l11 := l1 1; have l12 := l1 2; have l13 := l1 3
  have l20 := l2 0; have l21 := l2 1; have l22 := l2 2; have l23 := l2 3
  have l30 := l3 0; have l31 := l3 1; have l32 := l3 2; have l33 := l3 3
  have l40 := l4 0; have l41 := l4 1; have l42 := l4 2; have l43 := l4 3
  clear hI hInn hleE i0 i1 i2 i3 i4 n0 n1 n2 n3 n4 l0 l1 l2 l3 l4 hEle hcut c3 hk hf c1 hf0 hrc
    hcomap
  linarith

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
