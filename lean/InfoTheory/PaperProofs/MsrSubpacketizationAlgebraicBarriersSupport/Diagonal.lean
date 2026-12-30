module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Star

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Family
open Module Submodule Finset
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {J : Type} (C : Family F V J 2 3)


open _root_.InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Small
abbrev R (i : J) : Module.End F V := (C.A i 1).toLinearMap
theorem stableR {i : J} {W : Submodule F V} (h : ∀ x ∈ W, C.R i x ∈ W) : C.Stable i W := by
  apply (C.stable_iff_nonzero).mpr
  intro t ht
  have he : t = 1 := by omega
  subst t
  rintro _ ⟨x,hx,rfl⟩
  exact h _ hx

theorem on_line (L : Submodule F V) (h : finrank F L = 1) (M : Module.End F V)
    (hp : ∀ x ∈ L, M x ∈ L) : ∃ a : F, L ≤ M.eigenspace a := by
  have : Nontrivial L := Module.finrank_pos_iff.mp (show 0 < finrank F L by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : L)
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one h hx (⟨_,hp x.val x.property⟩ : L)
  refine ⟨a,?_⟩
  intro y hy
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one h hx (⟨y,hy⟩ : L)
  rw [Module.End.mem_eigenspace_iff,← show b • x.val = y from congrArg Subtype.val hb,
    map_smul,← show a • x.val = M x.val from congrArg Subtype.val ha,smul_comm]

variable {C}
namespace Four
variable (D : C.Four)

theorem off_edge (u : J) (hu : u ∉ D.S) (i : J) (hi : i ∈ D.S) (j : J)
    (hj : j ∈ D.S) (hij : i ≠ j) :
    ∃ a : F, C.H i ⊓ C.H j ≤ (C.R u).eigenspace a :=
  on_line _ (D.line _ hi _ hj hij) _ (fun x hx =>
    ⟨C.keeps u i (fun he => hu (he.symm ▸ hi)) x hx.1,
      C.keeps u j (fun he => hu (he.symm ▸ hj)) x hx.2⟩)

theorem off_comm (u v : J) (hu : u ∉ D.S) (hv : v ∉ D.S) : Commute (C.R u) (C.R v) := by
  have h (i : J) (hi : i ∈ D.S) : C.H i ≤ LinearMap.ker (bracket (C.R u) (C.R v)) := by
    apply D.generated i hi
    intro j hj hij
    obtain ⟨a,ha⟩ := D.off_edge u hu i hi j hj hij
    obtain ⟨b,hb⟩ := D.off_edge v hv i hi j hj hij
    intro x hx
    change C.R u (C.R v x) - C.R v (C.R u x) = 0
    rw [Module.End.mem_eigenspace_iff.mp (hb hx),map_smul,Module.End.mem_eigenspace_iff.mp (ha hx),
      map_smul,Module.End.mem_eigenspace_iff.mp (hb hx),smul_comm,sub_self]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < D.S.card by rw [D.size];decide)
  obtain ⟨j,k,_,hj,hk,_,hij,hik,_,hjk,_⟩ := D.order i hi
  have ht := sup_le (h _ hi) (sup_le (h _ hj) (h _ hk))
  rw [C.triple_full i j k hij hik (D.line _ hj _ hk hjk)] at ht
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique ht))

theorem invariant (i u : J) (hu : u ∉ D.S ∨ u = i) : C.Stable u (D.P i) := by
  apply C.stableR
  suffices h : D.P i ≤ (D.P i).comap (C.R u) from fun _ hx => h hx
  unfold P
  refine iSup_le fun j => iSup_le fun hj => iSup_le fun hji =>
    iSup_le fun k => iSup_le fun hk => iSup_le fun hki => iSup_le fun hjk => ?_
  have hn (l : J) (hl : l ∈ D.S) (hli : l ≠ i) : u ≠ l := by
    rcases hu with h | h
    · exact fun he => h (he.symm ▸ hl)
    exact h ▸ hli.symm
  intro x hx
  exact D.edge hj hk hji.symm hki.symm hjk
    ⟨C.keeps u j (hn j hj hji) x hx.1,C.keeps u k (hn k hk hki) x hx.2⟩

theorem kills (i u : J) (hu : u ∉ D.S) :
    D.P i ≤ LinearMap.ker (bracket (C.R i) (C.R u)) := by
  unfold P
  refine iSup_le fun j => iSup_le fun hj => iSup_le fun hji =>
    iSup_le fun k => iSup_le fun hk => iSup_le fun hki => iSup_le fun hjk => ?_
  obtain ⟨a,ha⟩ := D.off_edge u hu j hj k hk hjk
  obtain ⟨b,hb⟩ := on_line _ (D.line _ hj _ hk hjk) (C.R i) (fun x hx =>
    ⟨C.keeps i j hji.symm x hx.1,C.keeps i k hki.symm x hx.2⟩)
  intro x hx
  change C.R i (C.R u x) - C.R u (C.R i x) = 0
  rw [Module.End.mem_eigenspace_iff.mp (hb hx),map_smul,Module.End.mem_eigenspace_iff.mp (ha hx),
    map_smul,Module.End.mem_eigenspace_iff.mp (hb hx),smul_comm,sub_self]

theorem intoP (i u : J) (hi : i ∈ D.S) (hu : u ∉ D.S) :
    LinearMap.range (bracket (C.R i) (C.R u)) ≤ D.P i := by
  let B := bracket (C.R i) (C.R u)
  have h : C.H i ≤ (D.P i).comap B := by
    apply D.generated i hi
    intro j hj hij
    obtain ⟨a,ha⟩ := D.off_edge u hu i hi j hj hij
    intro x hx
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp
      (D.cover _ hi _ hj hij (C.keeps _ _ hij x hx.2))
    have he' : C.R i x = y+z := he.symm
    change C.R i (C.R u x) - C.R u (C.R i x) ∈ D.P i
    rw [Module.End.mem_eigenspace_iff.mp (ha hx),map_smul,he',map_add,smul_add,
      Module.End.mem_eigenspace_iff.mp (ha hy),add_sub_add_left_eq_sub]
    exact (D.P i).sub_mem ((D.P i).smul_mem _ hz)
      (D.invariant i u (.inl hu) 1 (Submodule.mem_map_of_mem hz))
  have ht : C.H i ⊔ D.P i ≤ (D.P i).comap B :=
    sup_le h ((D.kills i u hu).trans (fun x hx => by
      rw [mem_comap,show B x = 0 from hx];exact zero_mem _))
  rw [(D.complement i hi).1.sup_eq_top] at ht
  rintro _ ⟨x,rfl⟩
  exact ht (show x ∈ ⊤ from mem_top)

theorem crossed (i u v : J) (hi : i ∈ D.S) (hu : u ∉ D.S) (hv : v ∉ D.S)
    (huv : u ≠ v) (hd : Disjoint (C.H u) (D.P i)) : Commute (C.R i) (C.R v) := by
  have ht : C.H u ⊔ D.P i = ⊤ := Submodule.eq_top_of_disjoint _ _
    (by rw [C.dimH,(D.complement i hi).2,C.ambient]) hd
  have h : C.H u ≤ LinearMap.ker (bracket (C.R i) (C.R v)) := by
    have hne : i ≠ u := fun he => hu (he ▸ hi)
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact Submodule.disjoint_def.mp hd _
      ((C.H u).sub_mem (C.keeps i u hne _ (C.keeps v u huv.symm x hx))
        (C.keeps v u huv.symm _ (C.keeps i u hne x hx)))
      (D.intoP i v hi hv ⟨x,rfl⟩)
  have hm := sup_le h (D.kills i v hv)
  rw [ht] at hm
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hm))

end Four

variable (C)
theorem eigen_clear (u : J) (a : F) : Disjoint (C.H u) ((C.R u).eigenspace a) := by
  apply Submodule.disjoint_def.mpr
  intro x hx he
  have h : C.R u x = 0 := Submodule.disjoint_def.mp (C.moves_disjoint u) _
    (by rw [Module.End.mem_eigenspace_iff.mp he];exact (C.H u).smul_mem _ hx) ⟨x,hx,rfl⟩
  exact (C.A u 1).injective (by rw [map_zero];exact h)

theorem cut (i v : J) (hiv : i ≠ v) (hc : Commute (C.R i) (C.R v)) (a : F) :
    let E := (C.R v).eigenspace a
    let K := C.H i ⊓ E
    finrank F K ≤ 1 ∧ E = K ⊔ K.map (C.R i) := by
  let E := (C.R v).eigenspace a
  let K := C.H i ⊓ E
  have hs : C.Stable i E := C.stableR (fun x hx => by
    rw [Module.End.mem_eigenspace_iff,← show C.R i (C.R v x) = C.R v (C.R i x) from LinearMap.congr_fun hc.eq x,
      Module.End.mem_eigenspace_iff.mp hx,map_smul])
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint (C.eigen_clear v a)
  rw [C.dimH,C.ambient] at h1
  have h2 := C.contraction hs
  refine ⟨by unfold E at h2; omega,?_⟩
  apply le_antisymm _ (sup_le inf_le_right ((Submodule.map_mono inf_le_right).trans (hs 1)))
  have ht : C.H i ⊔ (C.H i).map (C.R i) = ⊤ := Submodule.eq_top_of_disjoint _ _
    (by rw [C.ambient,C.dimH,(C.A i 1).finrank_map_eq,C.dimH]) (C.moves_disjoint i)
  intro x hx
  obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ C.H i ⊔ (C.H i).map (C.R i) by rw [ht];exact mem_top)
  have he := Module.End.mem_eigenspace_iff.mp hx
  rw [map_add,smul_add,← show C.R i (C.R v z) = C.R v (C.R i z) from LinearMap.congr_fun hc.eq z,
    ← map_smul] at he
  have hy' : C.R v y - a • y = C.R i (a • z - C.R v z) := by
    rw [map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  have hzero := Submodule.disjoint_def.mp (C.moves_disjoint i) _
    ((C.H i).sub_mem (C.keeps v i hiv.symm _ hy) ((C.H i).smul_mem a hy))
    (show C.R v y - a • y ∈ (C.H i).map (C.R i) from ⟨_,(C.H i).sub_mem ((C.H i).smul_mem a hz)
      (C.keeps v i hiv.symm _ hz),hy'.symm⟩)
  have hz' := (C.A i 1).injective (show C.A i 1 (a • z - C.R v z) = C.A i 1 0 by
    rw [map_zero];exact hy'.symm.trans hzero)
  exact Submodule.mem_sup.mpr ⟨_,⟨hy,Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hzero)⟩,
    _,⟨z,⟨hz,Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hz').symm⟩,rfl⟩,rfl⟩

variable {C}
namespace Four
variable (D : C.Four)
theorem avoids (u v : J) (hu : u ∉ D.S) (hv : v ∉ D.S) (huv : u ≠ v) :
    ∃ i ∈ D.S, Disjoint (C.H u) (D.P i) := by
  by_contra! h
  let L := fun i : D.S => C.H u ⊓ D.P i.val
  have hr (i : D.S) : finrank F (L i) = 1 := by
    have hn := h i i.property
    rw [disjoint_iff,← Submodule.finrank_eq_zero (R := F)] at hn
    have ht := C.contraction (D.invariant i.val u (.inl hu))
    rw [(D.complement i.val i.property).2] at ht
    unfold L;omega
  have he (i : D.S) : ∃ a : F, L i ≤ (C.R v).eigenspace a :=
    on_line _ (hr i) _ (fun x hx => ⟨C.keeps v u huv.symm _ hx.1,
      D.invariant i.val v (.inl hv) 1 (Submodule.mem_map_of_mem hx.2)⟩)
  choose a ha using he
  have hi : Function.Injective a := by
    intro i j hij
    by_contra hn
    have hd : Disjoint (L i) (L j) := Submodule.disjoint_def.mpr (fun x hx hy =>
      Submodule.disjoint_def.mp (D.common hu i.property j.property (fun h => hn (Subtype.ext h)))
        x hx.1 ⟨hx.2,hy.2⟩)
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (L i) (L j)
    rw [hd.eq_bot,finrank_bot,hr,hr] at hh
    have hl : L i ⊔ L j ≤ C.H u ⊓ (C.R v).eigenspace (a j) :=
      sup_le (le_inf inf_le_left (hij ▸ ha i)) (le_inf inf_le_left (ha j))
    have ht := (Submodule.finrank_mono hl).trans ((C.cut u v huv (D.off_comm u v hu hv) (a j)).1)
    omega
  have hind : iSupIndep L := ((C.R v).eigenspaces_iSupIndep.comp hi).mono ha
  have h1 := rank_sum L hind univ
  have h2 := Submodule.finrank_mono (show univ.sup L ≤ C.H u from Finset.sup_le fun _ _ => inf_le_left)
  rw [h1,C.dimH] at h2
  simp [hr,D.size] at h2

theorem eigen_inj (i u v : J) (hi : i ∈ D.S) (hu : u ∉ D.S) (hv : v ∉ D.S) (huv : u ≠ v)
    (hc : Commute (C.R i) (C.R v)) (a : F) (x : V) (hx : x ∈ C.H i)
    (he : x ∈ (C.R v).eigenspace a) (hz : bracket (C.R i) (C.R u) x = 0) : x = 0 := by
  by_contra hx0
  let E := (C.R v).eigenspace a
  let L := C.H i ⊓ E
  have hiv : i ≠ v := fun h => hv (h ▸ hi)
  obtain ⟨hl,hE⟩ := C.cut i v hiv hc a
  have hc' := D.off_comm u v hu hv
  have hL : finrank F L = 1 := by
    have hn : L ≠ ⊥ := by
      intro h
      have hh : x ∈ L := ⟨hx,he⟩
      rw [h,Submodule.mem_bot] at hh
      contradiction
    exact le_antisymm hl (Submodule.one_le_finrank_iff.mpr hn)
  obtain ⟨b,hb⟩ := on_line L hL (C.R u) (fun y hy => by
    refine ⟨C.keeps u i (fun h => hu (h.symm ▸ hi)) _ hy.1,?_⟩
    change C.R u y ∈ (C.R v).eigenspace a
    rw [Module.End.mem_eigenspace_iff,← show C.R u (C.R v y) = C.R v (C.R u y) from LinearMap.congr_fun hc'.eq y,
      Module.End.mem_eigenspace_iff.mp hy.2,map_smul])
  have hE' : E ≤ (C.R u).eigenspace b := by
    unfold E
    rw [hE]
    refine sup_le hb ?_
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hL (show (⟨x,hx,he⟩ : L) ≠ 0 from
      fun h => hx0 (congrArg Subtype.val h)) (⟨y,hy⟩ : L)
    change C.R i (C.R u x) - C.R u (C.R i x) = 0 at hz
    rw [Module.End.mem_eigenspace_iff.mp (hb ⟨hx,he⟩),map_smul] at hz
    rw [Module.End.mem_eigenspace_iff,← show c • x = y from congrArg Subtype.val hc,
      map_smul,map_smul,← sub_eq_zero.mp hz,smul_comm]
  have hk : C.H u ⊓ E = ⊥ := ((C.eigen_clear u b).mono_right hE').eq_bot
  have hh : E = (C.H u ⊓ E) ⊔ (C.H u ⊓ E : Submodule F V).map (C.R u) :=
    (C.cut u v huv hc' a).2
  rw [hk,Submodule.map_bot,bot_sup_eq] at hh
  exact hx0 (show x ∈ (⊥ : Submodule F V) from hh ▸ (show x ∈ E from he))

omit [FiniteDimensional F V] in
theorem strip (T B : Module.End F V) (hc : Commute T B) (U L : Submodule F V)
    (hu : ∀ x ∈ U, T x ∈ U) (a : F) (hl : L ≤ T.eigenspace a)
    (hi : Disjoint U (LinearMap.ker B))
    (he : ∀ x ∈ U ⊔ L, x ∈ T.eigenspace a → B x = 0 → x = 0) :
    Disjoint (U ⊔ L) (LinearMap.ker B) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hz
  apply he x hx _ hz
  rw [Module.End.mem_eigenspace_iff,← sub_eq_zero]
  apply Submodule.disjoint_def.mp hi
  · obtain ⟨y,hy,z,hzz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,smul_add,Module.End.mem_eigenspace_iff.mp (hl hzz),add_sub_add_right_eq_sub]
    exact U.sub_mem (hu y hy) (U.smul_mem a hy)
  rw [LinearMap.mem_ker,map_sub,map_smul,← show T (B x) = B (T x) from LinearMap.congr_fun hc.eq x,
    show B x = 0 from hz,map_zero,smul_zero,sub_zero]

theorem entire (i u v : J) (hi : i ∈ D.S) (hu : u ∉ D.S) (hv : v ∉ D.S) (huv : u ≠ v)
    (hc : Commute (C.R i) (C.R v)) :
    LinearMap.ker (bracket (C.R i) (C.R u)) = D.P i := by
  let B := bracket (C.R i) (C.R u)
  have hcom : Commute (C.R v) B :=
    (hc.symm.mul_right (D.off_comm v u hv hu)).sub_right ((D.off_comm v u hv hu).mul_right hc.symm)
  let L := fun j => C.H i ⊓ C.H j
  have step (U : Submodule F V) (hU : U ≤ C.H i) (j : J) (hj : j ∈ D.S) (hij : i ≠ j)
      (h : C.Stable v U ∧ Disjoint U (LinearMap.ker B)) :
      C.Stable v (U ⊔ L j) ∧ Disjoint (U ⊔ L j) (LinearMap.ker B) := by
    obtain ⟨a,ha⟩ := D.off_edge v hv _ hi _ hj hij
    refine ⟨?_,strip _ _ hcom U (L j) (fun x hx => h.1 1 (Submodule.mem_map_of_mem hx)) a ha h.2
      (fun x hx => D.eigen_inj i u v hi hu hv huv hc a x ((sup_le hU (show L j ≤ C.H i from inf_le_left)) hx))⟩
    intro t
    rw [Submodule.map_sup]
    have h1 : v ≠ i := fun h => hv (h.symm ▸ hi)
    have h2 : v ≠ j := fun h => hv (h.symm ▸ hj)
    exact sup_le_sup (h.1 t) (le_inf ((Submodule.map_mono inf_le_left).trans (C.fix _ _ h1 t).le)
      ((Submodule.map_mono inf_le_right).trans (C.fix _ _ h2 t).le))
  obtain ⟨j,k,l,hj,hk,hl,hij,hik,hil,hjk,hjl,hkl,_⟩ := D.order i hi
  have h1 := step ⊥ bot_le j hj hij ⟨fun t => by simp,disjoint_bot_left⟩
  rw [bot_sup_eq] at h1
  have h2 := step (L j) inf_le_left k hk hik h1
  have h3 := (step _ (sup_le inf_le_left inf_le_left) l hl hil h2).2
  unfold L at h3
  rw [C.star i j k l hij hik hil hjk hjl hkl (D.line _ hi _ hj hij) (D.line _ hi _ hk hik)
    (D.line _ hi _ hl hil) (D.line _ hj _ hk hjk) (D.line _ hj _ hl hjl) (D.line _ hk _ hl hkl)] at h3
  have hr := Submodule.finrank_add_finrank_le_of_disjoint h3
  rw [C.dimH,C.ambient] at hr
  have hl' : D.P i ≤ LinearMap.ker B := D.kills i u hu
  symm
  exact Submodule.eq_of_le_of_finrank_eq hl' (le_antisymm (Submodule.finrank_mono hl')
    (by rw [(D.complement i hi).2];unfold B at hr;omega))

theorem rigid (u v : J) (hu : u ∉ D.S) (hv : v ∉ D.S) : u = v := by
  by_contra huv
  obtain ⟨i,hi,hd⟩ := D.avoids u v hu hv huv
  have hc := D.crossed i u v hi hu hv huv hd
  have he := D.entire i u v hi hu hv huv hc
  let B := bracket (C.R i) (C.R u)
  have h : (C.H v).map B ≤ C.H v ⊓ D.P i := by
    rintro _ ⟨x,hx,rfl⟩
    have hiv : i ≠ v := fun h => hv (h ▸ hi)
    exact ⟨(C.H v).sub_mem (C.keeps i v hiv _ (C.keeps u v huv x hx))
      (C.keeps u v huv _ (C.keeps i v hiv x hx)),D.intoP i u hi hu ⟨x,rfl⟩⟩
  have hm := Submodule.finrank_mono h
  have hr := rank_image B (C.H v)
  rw [show LinearMap.ker B = D.P i from he,C.dimH] at hr
  have h1 := C.contraction (D.invariant i v (.inl hv))
  rw [(D.complement i hi).2] at h1
  omega

include D in
theorem upper [Fintype J] : Fintype.card J ≤ 5 := by
  classical
  suffices h : D.Sᶜ.card ≤ 1 by rw [card_compl,D.size] at h;omega
  exact card_le_one.mpr fun x hx y hy => D.rigid x y (mem_compl.mp hx) (mem_compl.mp hy)

