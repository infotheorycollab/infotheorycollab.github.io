import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Doubling

/-!
# Linear algebra tools: rank--nullity on subspaces, boxes in `W⁴`, injective parts, completion
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

section RankNullity

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {W' : Type*} [AddCommGroup W'] [Module K W']

/-- Rank--nullity for the restriction of a linear map to a subspace. -/
theorem rdim_eq_inf_ker_add_map (φ : W →ₗ[K] W') (B : Submodule K W) :
    rdim B = rdim (B ⊓ LinearMap.ker φ) + rdim (B.map φ) := by
  have h := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict B)
  have h1 : LinearMap.range (φ.domRestrict B) = B.map φ := by
    ext y; simp [LinearMap.mem_range, Submodule.mem_map]
  have h2 : finrank K ↥(LinearMap.ker (φ.domRestrict B)) = finrank K ↥(B ⊓ LinearMap.ker φ) := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective B.subtype B.injective_subtype
      (LinearMap.ker (φ.domRestrict B)))]
    have : (LinearMap.ker (φ.domRestrict B)).map B.subtype = B ⊓ LinearMap.ker φ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
      · rintro ⟨hy, hy'⟩; exact ⟨⟨y, hy⟩, hy', rfl⟩
    rw [this]
  rw [h1, h2] at h
  unfold rdim; rw [← h]; push_cast; ring

theorem rdim_sup_ker (φ : W →ₗ[K] W') (B : Submodule K W) :
    rdim (B ⊔ LinearMap.ker φ) = rdim (LinearMap.ker φ) + rdim (B.map φ) := by
  rw [rdim_eq_inf_ker_add_map φ, inf_eq_right.2 le_sup_right, Submodule.map_sup,
    LinearMap.le_ker_iff_map.1 le_rfl, sup_bot_eq]

theorem rdim_top : rdim (⊤ : Submodule K W) = finrank K W := by simp [rdim]

theorem rdim_le_finrank (U : Submodule K W) : rdim U ≤ finrank K W := by
  unfold rdim; exact_mod_cast Submodule.finrank_le U

end RankNullity

section Box

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

/-- The product `⨁ᵢ Z i` of coordinate subspaces inside `∏ᵢ E i`. -/
def box (Z : ∀ i, Submodule K (E i)) : Submodule K (∀ i, E i) := Submodule.pi Set.univ Z

@[simp] theorem mem_box {Z : ∀ i, Submodule K (E i)} {x : ∀ i, E i} :
    x ∈ box Z ↔ ∀ i, x i ∈ Z i := by simp [box, Submodule.mem_pi]

theorem box_inf (Z Z' : ∀ i, Submodule K (E i)) : box Z ⊓ box Z' = box (Z ⊓ Z') := by
  ext x; simp [forall_and]

theorem box_mono {Z Z' : ∀ i, Submodule K (E i)} (h : ∀ i, Z i ≤ Z' i) : box Z ≤ box Z' :=
  fun _ hx => mem_box.2 fun i => h i (mem_box.1 hx i)

theorem box_sup (Z Z' : ∀ i, Submodule K (E i)) : box Z ⊔ box Z' = box (Z ⊔ Z') := by
  apply le_antisymm
  · exact sup_le (box_mono fun _ => le_sup_left) (box_mono fun _ => le_sup_right)
  · intro x hx
    choose y hy z hz h using fun i => Submodule.mem_sup.1 (mem_box.1 hx i)
    have : x = y + z := funext fun i => (h i).symm
    rw [this]
    exact Submodule.add_mem_sup (mem_box.2 hy) (mem_box.2 hz)

theorem box_bot : box (fun i => (⊥ : Submodule K (E i))) = ⊥ := by
  ext x; simp [funext_iff]

theorem box_finsetSup {κ : Type*} (S : Finset κ) (Z : κ → ∀ i, Submodule K (E i)) :
    S.sup (fun k => box (Z k)) = box (fun i => S.sup fun k => Z k i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [box_bot]
  | insert a s ha ih =>
    rw [Finset.sup_insert, ih, box_sup]
    congr 1; funext i; simp [Finset.sup_insert]

/-- The box is the product of its factors. -/
def boxEquiv (Z : ∀ i, Submodule K (E i)) : box Z ≃ₗ[K] ∀ i, Z i where
  toFun x i := ⟨x.1 i, mem_box.1 x.2 i⟩
  invFun y := ⟨fun i => y i, mem_box.2 fun i => (y i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem rdim_box [∀ i, FiniteDimensional K (E i)] (Z : ∀ i, Submodule K (E i)) :
    rdim (box Z) = ∑ i, rdim (Z i) := by
  unfold rdim
  rw [LinearEquiv.finrank_eq (boxEquiv Z), Module.finrank_pi_fintype]
  push_cast; rfl

/-- The `i`-th coordinate axis. -/
def axis (i : ι) : Submodule K (∀ i, E i) := LinearMap.range (LinearMap.single K E i)

theorem axis_eq_box (i : ι) :
    (axis i : Submodule K (∀ i, E i)) = box (fun k => if k = i then ⊤ else ⊥) := by
  ext x
  simp only [axis, LinearMap.mem_range, LinearMap.single_apply, mem_box]
  constructor
  · rintro ⟨y, rfl⟩ k
    by_cases h : k = i
    · simp [h]
    · simp [h]
  · intro h
    refine ⟨x i, funext fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; simp
    · have := h k
      rw [if_neg hk] at this
      rw [Pi.single_eq_of_ne hk, (Submodule.mem_bot K).1 this]

theorem finsetSup_axis (S : Finset ι) :
    (S.sup axis : Submodule K (∀ i, E i)) = box (fun k => if k ∈ S then ⊤ else ⊥) := by
  have : (axis : ι → Submodule K (∀ i, E i)) = fun i => box (fun k => if k = i then ⊤ else ⊥) :=
    funext axis_eq_box
  rw [this, box_finsetSup]
  congr 1; funext i
  apply le_antisymm
  · refine Finset.sup_le fun k hk => ?_
    by_cases h : i = k
    · subst h; simp [hk]
    · simp [h]
  · by_cases h : i ∈ S
    · rw [if_pos h]
      refine le_trans ?_ (Finset.le_sup (f := fun k => if i = k then (⊤ : Submodule K (E i)) else ⊥) h)
      simp
    · simp [h]

theorem mem_finsetSup_axis {S : Finset ι} {x : ∀ i, E i} :
    x ∈ (S.sup axis : Submodule K (∀ i, E i)) ↔ ∀ k ∉ S, x k = 0 := by
  rw [finsetSup_axis, mem_box]
  refine forall_congr' fun k => ?_
  by_cases h : k ∈ S <;> simp [h]

end Box

section InjectivePart

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

theorem rdim_finsetSup_le {κ : Type*} (S : Finset κ) (V : κ → Submodule K W) :
    rdim (S.sup V) ≤ ∑ i ∈ S, rdim (V i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (rdim_sup_le _ _).trans (by linarith)

/-- Every subspace `B` has a part on which finitely many linear maps are all injective, losing at
most the sum of the dimensions of their kernels on `B`. -/
theorem exists_injective_part (p : ∀ i, W →ₗ[K] E i) (B : Submodule K W) :
    ∃ B' ≤ B, (∀ i, ∀ x ∈ B', p i x = 0 → x = 0) ∧
      rdim B - ∑ i, rdim (B ⊓ LinearMap.ker (p i)) ≤ rdim B' := by
  obtain ⟨B', h1, -, h3, h4⟩ := exists_compl_in
    (Finset.sup_le fun i _ => inf_le_left :
      (Finset.univ.sup fun i => B ⊓ LinearMap.ker (p i)) ≤ B)
  refine ⟨B', h1, fun i x hx h0 => ?_, ?_⟩
  · have : x ∈ (Finset.univ.sup fun i => B ⊓ LinearMap.ker (p i)) ⊓ B' :=
      ⟨Finset.le_sup (f := fun i => B ⊓ LinearMap.ker (p i)) (Finset.mem_univ i) ⟨h1 hx, h0⟩, hx⟩
    rw [h3] at this
    exact (Submodule.mem_bot K).1 this
  · rw [h4]
    have := rdim_finsetSup_le Finset.univ (fun i => B ⊓ LinearMap.ker (p i))
    linarith

/-- Two injective maps into the same space differ by an automorphism. -/
theorem exists_equiv_comp {B : Type*} [AddCommGroup B] [Module K B] (a b : B →ₗ[K] W)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ e : W ≃ₗ[K] W, ∀ x, e (a x) = b x := by
  let ea := LinearEquiv.ofInjective a ha
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq
    (ea.symm.trans (LinearEquiv.ofInjective b hb))
  refine ⟨e, fun x => ?_⟩
  have := he (ea x)
  simpa [ea] using this.symm

end InjectivePart

section Graphs

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-- The full graph `{(f₀ w, f₁ w, f₂ w, f₃ w)}` in `W⁴`. -/
def graphOf (f : Fin 4 → (W ≃ₗ[K] W)) : Submodule K (Fin 4 → W) :=
  LinearMap.range (LinearMap.pi fun i => (f i : W →ₗ[K] W))

theorem mem_graphOf {f : Fin 4 → (W ≃ₗ[K] W)} {x : Fin 4 → W} :
    x ∈ graphOf f ↔ ∃ w, ∀ i, f i w = x i := by
  simp [graphOf, LinearMap.mem_range, funext_iff]

variable [FiniteDimensional K W]

theorem rdim_graphOf (f : Fin 4 → (W ≃ₗ[K] W)) : rdim (graphOf f) = finrank K W := by
  unfold rdim graphOf
  rw [LinearMap.finrank_range_of_inj]
  intro x y h
  exact (f 0).injective (congrFun h 0)

/-- **Completion to a full graph.** Any subspace `B ≤ W⁴` is close to the graph of four
isomorphisms, the first of which is the identity. -/
theorem exists_graph_near (B : Submodule K (Fin 4 → W)) :
    ∃ f : Fin 4 → (W ≃ₗ[K] W), f 0 = LinearEquiv.refl K W ∧
      sdist B (graphOf f) ≤ finrank K W - rdim B
        + 2 * ∑ i, rdim (B ⊓ LinearMap.ker (LinearMap.proj i : (Fin 4 → W) →ₗ[K] W)) := by
  obtain ⟨B', h1, h2, h3⟩ := exists_injective_part
    (fun i => (LinearMap.proj i : (Fin 4 → W) →ₗ[K] W)) B
  have hinj (i : Fin 4) : Function.Injective
      ((LinearMap.proj i : (Fin 4 → W) →ₗ[K] W) ∘ₗ B'.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    exact Subtype.ext (h2 i x.1 x.2 hx)
  choose e he using fun i => exists_equiv_comp _ _ (hinj 0) (hinj i)
  refine ⟨fun i => if i = 0 then LinearEquiv.refl K W else e i, by simp, ?_⟩
  have h4 : B' ≤ B ⊓ graphOf (fun i => if i = 0 then LinearEquiv.refl K W else e i) := by
    refine fun x hx => ⟨h1 hx, mem_graphOf.2 ⟨x 0, fun i => ?_⟩⟩
    by_cases hi : i = 0
    · subst hi; simp
    · simpa [hi] using he i ⟨x, hx⟩
  have h5 := rdim_mono h4
  rw [sdist_eq, rdim_graphOf]
  linarith

end Graphs

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
