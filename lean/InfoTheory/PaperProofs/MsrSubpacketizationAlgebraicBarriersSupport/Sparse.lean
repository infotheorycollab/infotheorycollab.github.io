module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Dense

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Relations.Config
open Module Finset Submodule
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {J : Type} [Fintype J] [DecidableEq J] (D : Config F V J)


theorem supplement (i j : J) (hne : i ≠ j) :
    ∃ z : D.H j, ∀ M : Module.End F V,
      (∀ x ∈ D.G i, M (x.val j).val = 0) → M z.val = 0 → D.H j ≤ LinearMap.ker M := by
  let U := (D.G i).map (D.component j)
  have hn : U ≠ ⊥ := by
    intro h
    apply D.G_ne i j hne
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((D.G_dim i).trans (D.G_dim j).symm)
    intro x hx
    have hh : D.component j x ∈ U := ⟨x,hx,rfl⟩
    rw [h,Submodule.mem_bot] at hh
    exact hh
  have hz : ∃ z : D.H j, U ⊔ Submodule.span F {z} = ⊤ := by
    by_cases ht : U = ⊤
    · exact ⟨0,by rw [ht,top_sup_eq]⟩
    obtain ⟨z,_,hz⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
    refine ⟨z,Submodule.eq_top_of_finrank_eq ?_⟩
    have h1 := Submodule.one_le_finrank_iff.mpr hn
    have h2 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
    rw [finrank_top,D.rank] at h2
    rw [Submodule.finrank_sup_span_singleton hz,D.rank]
    omega
  obtain ⟨z,hz⟩ := hz
  refine ⟨z,?_⟩
  intro M hx hm v hv
  have ht : U ⊔ Submodule.span F {z} ≤ LinearMap.ker (M.comp (D.H j).subtype) := by
    refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
    rintro _ ⟨x,hx',rfl⟩
    exact hx x hx'
  rw [hz] at ht
  exact ht (show (⟨v,hv⟩ : D.H j) ∈ ⊤ from mem_top)

theorem turn_kernel (i : J) :
    finrank F (LinearMap.ker (D.turn i)) ≤ (D.near i).card * 2 := by
  have hn (j : D.near i) := D.supplement i j.val ((D.near_iff _ _).mp j.property).1.symm
  choose z hz using hn
  let f : LinearMap.ker (D.turn i) →ₗ[F] (∀ j : D.near i, D.H j.val) :=
    { toFun := fun M j => ⟨M.val.val (z j).val, D.preserves M.val j.val
        (mem_erase.mpr ⟨((D.near_iff _ _).mp j.property).1,mem_univ _⟩) _ (z j).property⟩
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M hm
    have hh : (univ.erase i).sup D.H ≤ LinearMap.ker M.val.val := by
      apply Finset.sup_le
      intro j hj
      have hx (x : D.Rel) (hx : x ∈ D.G i) : M.val.val (x.val j).val = 0 := by
        have he : D.turn i M.val = 0 := M.property
        exact congrArg (fun y : D.G i => (y.val.val j).val) (LinearMap.congr_fun he ⟨x,hx⟩)
      by_cases hn : j ∈ D.near i
      · apply hz ⟨j,hn⟩ _ hx
        exact congrArg Subtype.val (congrFun hm ⟨j,hn⟩)
      have hd : Disjoint (D.G i) (D.G j) := by
        by_contra h
        exact hn ((D.near_iff i j).mpr ⟨(mem_erase.mp hj).1,h⟩)
      intro v hv
      obtain ⟨x,hx',rfl⟩ := D.component_mem i j hd v hv
      exact hx x hx'
    rw [D.span4] at hh
    exact Subtype.ext (Subtype.ext (LinearMap.ker_eq_top.mp (top_unique hh)))
  have hr := LinearMap.finrank_le_finrank_of_injective hf
  simpa [Module.finrank_pi_fintype,D.rank] using hr

theorem square_rank {U W : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (f : U →ₗ[F] Module.End F W) :
    finrank F (LinearMap.range f) + finrank F (LinearMap.ker f) = finrank F U ∧
    finrank F (LinearMap.range f) ≤ finrank F W * finrank F W := by
  refine ⟨f.finrank_range_add_finrank_ker,?_⟩
  have h := (LinearMap.range f).finrank_le
  simpa [Module.End,finrank_linearMap] using h

theorem prod_rank {U W Z : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] (f : U →ₗ[F] W × Z) :
    finrank F U ≤ finrank F W + finrank F Z + finrank F (LinearMap.ker f) := by
  have h := (LinearMap.range f).finrank_le
  rw [finrank_prod] at h
  exact f.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add_right h _)

theorem turn_range (i j k : J) (hj : j ∈ D.near i) (hk : k ∈ D.near i) (hne : j ≠ k) :
    finrank F (LinearMap.range (D.turn i)) ≤ 2 := by
  let R := D.Four i
  let L := fun l => D.G i ⊓ D.G l
  have hp (l : J) (M : R) (x : L l) : (D.turn i M ⟨x.val,x.property.1⟩).val ∈ L l := by
    exact ⟨Subtype.property _,D.turn_preserves i M l _ x.property.2⟩
  have hn (l : J) (hl : l ∈ D.near i) : ∃ x : L l, x ≠ 0 := by
    have : Nontrivial (L l) := Module.finrank_pos_iff.mp (show 0 < finrank F (L l) from (D.line i l hl).symm ▸ Nat.zero_lt_one)
    exact exists_ne 0
  obtain ⟨u,hu⟩ := hn j hj
  obtain ⟨v,hv⟩ := hn k hk
  let f (l : J) (x : L l) : R →ₗ[F] L l :=
    { toFun := fun M => ⟨_,hp l M x⟩
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  let g := (f j u).prod (f k v)
  have hf : LinearMap.ker g ≤ LinearMap.ker (D.turn i) := by
    intro M hm
    change g M = 0 at hm
    have h (l : J) (hl : l ∈ D.near i) (w : L l) (hw : w ≠ 0) (he : f l w M = 0)
        (x : D.Rel) (hx : x ∈ L l) : D.turn i M ⟨x,hx.1⟩ = 0 := by
      obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one (D.line i l hl) hw (⟨x,hx⟩ : L l)
      have he' : D.turn i M ⟨w.val,w.property.1⟩ = 0 := Subtype.ext (congrArg (fun v : L l => v.val) he)
      have he'' : (⟨x,hx.1⟩ : D.G i) = c • ⟨w.val,w.property.1⟩ :=
        Subtype.ext (congrArg (fun v : L l => v.val) hc.symm)
      rw [he'',map_smul,he',smul_zero]
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp
      (show x.val ∈ (D.G i ⊓ D.G j) ⊔ (D.G i ⊓ D.G k) by rw [D.two_span i j k hj hk hne];exact x.property)
    have hx : x = (⟨y,hy.1⟩ : D.G i) + ⟨z,hz.1⟩ := Subtype.ext he.symm
    change D.turn i M x = 0
    rw [hx,map_add,h j hj u hu (congrArg Prod.fst hm) y hy,h k hk v hv (congrArg Prod.snd hm) z hz,add_zero]
  have h1 := Submodule.finrank_mono hf
  have h2 := prod_rank (U := R) (W := L j) (Z := L k) (F := F) g
  have h3 := (square_rank (U := D.Four i) (W := D.G i) (F := F) (D.turn i)).1
  apply Nat.le_of_add_le_add_right (b := finrank F (LinearMap.ker (D.turn i)))
  exact h3.le.trans (h2.trans (Nat.add_le_add (Nat.add_le_add (D.line i j hj).le
    (D.line i k hk).le) h1))

theorem four_bound (i : J) : finrank F (D.Four i) ≤ 8 := by
  obtain ⟨j,hij,hj⟩ := D.disjoint_near i
  have hsub : D.near i ⊆ (univ.erase i).erase j := by
    intro k hk
    obtain ⟨hne,hd⟩ := (D.near_iff _ _).mp hk
    exact mem_erase.mpr ⟨fun he => hd (he.symm ▸ hj),mem_erase.mpr ⟨hne,mem_univ _⟩⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (by simp [hij.symm]),card_erase_of_mem (mem_univ i),card_univ,D.size] at h1
  have h2 := D.turn_kernel i
  obtain ⟨h3,h5⟩ := square_rank (U := D.Four i) (W := D.G i) (F := F) (D.turn i)
  by_cases h : 1 < (D.near i).card
  · obtain ⟨u,hu,v,hv,hn⟩ := Finset.one_lt_card.mp h
    have h4 := D.turn_range i u v hu hv hn
    omega
  rw [D.G_dim] at h5
  omega

theorem faithful (i : J) (hi : (D.near i).card ≤ 1) :
    ∃ j, Disjoint (D.Stab univ) (sends (D.H j) ⊥) := by
  obtain ⟨j,_,hj⟩ := D.disjoint_near i
  have hn : ∃ n, n ≠ i ∧ ∀ k ∈ D.near i, k = n := by
    by_cases h : (D.near i).Nonempty
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,((D.near_iff _ _).mp hn).1,fun k hk => card_le_one.mp hi k hk n hn⟩
    obtain ⟨n,hn,_⟩ := D.disjoint_near i
    exact ⟨n,hn.symm,fun k hk => False.elim (h ⟨k,hk⟩)⟩
  obtain ⟨n,hni,hn⟩ := hn
  refine ⟨j,Submodule.disjoint_def.mpr ?_⟩
  intro M hM hz
  let N : D.Stab univ := ⟨M,hM⟩
  have hk (k : J) (hki : k ≠ i) (hkn : k ≠ n) : D.H k ≤ LinearMap.ker M := by
    have hd : Disjoint (D.G i) (D.G k) := by
      by_contra hh
      exact hkn (hn _ ((D.near_iff _ _).mpr ⟨hki,hh⟩))
    intro v hv
    obtain ⟨x,hx,rfl⟩ := D.component_mem i k hd v hv
    have h : D.act N x ∈ D.G j := by
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      exact hz _ (x.val j).property
    have he := Submodule.disjoint_def.mp hj _ (D.act_preserves N i x hx) h
    exact congrArg (fun y : D.Rel => (y.val k).val) he
  have hr : (univ.erase i).sup D.H ≤ (D.H n).comap M := by
    apply Finset.sup_le
    intro k h v hv
    by_cases he : k = n
    · subst k;exact D.preserves N _ (mem_univ _) v hv
    rw [mem_comap,show M v = 0 from hk k (mem_erase.mp h).1 he hv]
    exact zero_mem _
  rw [D.span4] at hr
  have ht : (univ.erase n).sup D.H ≤ LinearMap.ker M := by
    apply Finset.sup_le
    intro k h
    by_cases he : k = i
    · subst k
      intro v hv
      exact Submodule.disjoint_def.mp (D.pair i n hni.symm) _
        (D.preserves N _ (mem_univ _) v hv) (hr (show v ∈ ⊤ from mem_top))
    exact hk k he (mem_erase.mp h).1
  rw [D.span4] at ht
  exact LinearMap.ker_eq_top.mp (top_unique ht)

theorem five_bound (T : J → Fin 3 → V ≃ₗ[F] V)
    (hs : ∀ i, iSupIndep fun t => (D.H i).map (T i t).toLinearMap)
    (hf : ∀ i j, i ≠ j → ∀ t, (D.H j).map (T i t).toLinearMap = D.H j) :
    finrank F (D.Stab univ) ≤ 2 := by
  by_cases hd : D.Dense
  · exact D.dense_bound hd
  unfold Dense at hd
  push Not at hd
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,hj⟩ := D.faithful i (by omega)
  have hL (t : Fin 3) (M : Module.End F V) (hM : M ∈ D.Four j) :
      (T j t).toLinearMap.comp M ∈ D.Four j := by
    simp only [Four,Stab,Finset.inf_eq_iInf,Submodule.mem_iInf] at hM ⊢
    intro k hk v hv
    have he := hf j k (mem_erase.mp hk).1.symm t
    exact he.le (show (T j t).toLinearMap (M v) ∈ (D.H k).map (T j t).toLinearMap from
      ⟨_,hM k hk v hv,rfl⟩)
  have he : D.Four j ⊓ sends (D.H j) (D.H j) = D.Stab univ := by
    unfold Four Stab
    rw [inf_comm,← Finset.inf_insert (f := fun i => sends (D.H i) (D.H i)),insert_erase (mem_univ _)]
  have h1 := restriction_packing (D.Four j) (D.H j) (T j) hL (hs j)
  rw [he] at h1
  have h2 := rank_image (restrictTo (D.H j)) (D.Stab univ)
  rw [restrict_ker,hj.eq_bot,finrank_bot,add_zero] at h2
  rw [h2] at h1
  have h3 := rank_image (restrictTo (D.H j)) (D.Four j)
  have h4 : 3 * finrank F (D.Stab univ) ≤ 8 :=
    h1.trans ((Nat.le_add_right _ _).trans (h3.le.trans (D.four_bound j)))
  omega

