module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Relations

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Relations.Config
open Module Finset Submodule
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {J : Type} [Fintype J] [DecidableEq J] (D : Config F V J)

open scoped Classical in
def near (i : J) := (univ.erase i).filter (fun j => ¬Disjoint (D.G i) (D.G j))

theorem near_iff (i j : J) : j ∈ D.near i ↔ j ≠ i ∧ ¬Disjoint (D.G i) (D.G j) := by
  classical
  simp [near]

theorem line (i j : J) (h : j ∈ D.near i) :
    finrank F ↥(D.G i ⊓ D.G j) = 1 := by
  obtain ⟨hne,hn⟩ := (D.near_iff _ _).mp h
  rw [disjoint_iff,← Submodule.finrank_eq_zero (R := F)] at hn
  have hl : D.G i ⊓ D.G j < D.G i := by
    refine lt_of_le_of_ne inf_le_left fun he => D.G_ne _ _ hne.symm ?_
    exact Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp he)
      ((D.G_dim i).trans (D.G_dim j).symm)
  have hh := Submodule.finrank_lt_finrank_of_lt hl
  rw [D.G_dim] at hh
  omega

theorem two_span (i j k : J) (hj : j ∈ D.near i) (hk : k ∈ D.near i) (h : j ≠ k) :
    (D.G i ⊓ D.G j) ⊔ (D.G i ⊓ D.G k) = D.G i := by
  apply Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left)
  have hd : Disjoint (D.G i ⊓ D.G j) (D.G i ⊓ D.G k) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact D.triple i j k ((D.near_iff _ _).mp hj).1.symm ((D.near_iff _ _).mp hk).1.symm h x hx.1 hx.2 hy.2
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (D.G i ⊓ D.G j) (D.G i ⊓ D.G k)
  rw [hd.eq_bot,finrank_bot,D.line _ _ hj,D.line _ _ hk] at hr
  rw [D.G_dim];omega

abbrev CharMap := D.Stab univ →ₗ[F] F

def E (a : D.CharMap) : Submodule F D.Rel where
  carrier := {x | ∀ M, D.act M x = a M • x}
  zero_mem' := by intro M;simp
  add_mem' := by intro x y hx hy M;rw [map_add,hx M,hy M,smul_add]
  smul_mem' := by intro c x hx M;rw [map_smul,hx M,smul_comm]

theorem edge_eigen (i j : J) (h : j ∈ D.near i) :
    ∃ a : D.CharMap, D.G i ⊓ D.G j ≤ D.E a := by
  let L := D.G i ⊓ D.G j
  have hd : finrank F L = 1 := D.line i j h
  have : Nontrivial L := Module.finrank_pos_iff.mp (show 0 < finrank F L by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : L)
  obtain ⟨p,hp,_⟩ := Submodule.exists_le_ker_of_notMem
    (show x.val ∉ (⊥ : Submodule F D.Rel) by
      rw [Submodule.mem_bot];exact fun h => hx (Subtype.ext h))
  let a : D.CharMap :=
    { toFun := fun M => p (D.act M x.val) / p x.val
      map_add' := by intros;simp [add_div]
      map_smul' := by intros;simp [mul_div_assoc] }
  refine ⟨a,?_⟩
  intro y hy M
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one hd hx (⟨y,hy⟩ : L)
  have hy' : b • x.val = y := congrArg Subtype.val hb
  have hm : D.act M x.val ∈ L :=
    ⟨D.act_preserves M i _ x.property.1,D.act_preserves M j _ x.property.2⟩
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hd hx (⟨_,hm⟩ : L)
  have hc' : c • x.val = D.act M x.val := congrArg Subtype.val hc
  have ha : a M = c := by
    change p (D.act M x.val) / p x.val = c
    rw [← hc',map_smul,smul_eq_mul,mul_div_cancel_right₀ _ hp]
  rw [← hy',map_smul,← hc',ha,smul_comm]

theorem independent : iSupIndep D.E := by
  classical
  suffices h : ∀ (S : Finset D.CharMap) (a : D.CharMap), a ∉ S →
      Disjoint (D.E a) (S.sup D.E) by
    rw [iSupIndep_iff_supIndep]
    intro S
    rw [Finset.supIndep_iff_disjoint_erase]
    exact fun a _ => h _ _ (notMem_erase _ _)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S _ ih =>
    intro a ha
    rw [Finset.mem_insert,not_or] at ha
    rw [Finset.sup_insert]
    obtain ⟨M,hM⟩ : ∃ M, a M ≠ b M := by
      by_contra! hh
      exact ha.1 (LinearMap.ext hh)
    let P := D.act M - b M • (LinearMap.id : Module.End F D.Rel)
    have he (c : D.CharMap) (v : D.Rel) (hv : v ∈ D.E c) : P v = (c M - b M) • v := by
      simp [P,hv M];exact (sub_smul (c M) (b M) v).symm
    have hb : D.E b ⊔ S.sup D.E ≤ (S.sup D.E).comap P := by
      refine sup_le ?_ (Finset.sup_le ?_)
      · intro v hv
        rw [mem_comap,he b v hv,sub_self,zero_smul]
        exact zero_mem _
      intro c hc v hv
      rw [mem_comap,he c v hv]
      exact (S.sup D.E).smul_mem _ (Finset.le_sup (f := D.E) hc hv)
    apply Submodule.disjoint_def.mpr
    intro v hv hw
    have hh : P v ∈ S.sup D.E := hb hw
    rw [he a v hv] at hh
    exact (smul_eq_zero.mp (Submodule.disjoint_def.mp (ih a ha.2) _
      ((D.E a).smul_mem _ hv) hh)).resolve_left (sub_ne_zero.mpr hM)

def Dense := ∀ i, 2 ≤ (D.near i).card

theorem generated (hd : D.Dense) (i : J) {W : Submodule F D.Rel}
    (h : ∀ j ∈ D.near i, D.G i ⊓ D.G j ≤ W) : D.G i ≤ W := by
  obtain ⟨j,hj,k,hk,hne⟩ := Finset.one_lt_card.mp (hd i)
  exact (D.two_span _ _ _ hj hk hne).symm.le.trans (sup_le (h j hj) (h k hk))

theorem edge_char (hd : D.Dense) (hr : 2 < finrank F (D.Stab univ)) (a b : D.CharMap) :
    ∃ c : D.CharMap, c ≠ a ∧ c ≠ b ∧ 1 ≤ finrank F (D.E c) := by
  by_contra! hh
  have h : Function.Injective (a.prod b) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M hM
    apply D.act_injective
    rw [map_zero,← LinearMap.ker_eq_top]
    have hg (i : J) : D.G i ≤ LinearMap.ker (D.act M) := by
      apply D.generated hd
      intro j hj
      obtain ⟨c,hc⟩ := D.edge_eigen i j hj
      have h1 := Submodule.finrank_mono hc
      rw [D.line i j hj] at h1
      have hz : c M = 0 := by
        by_cases ha : c = a
        · rw [ha];exact congrArg Prod.fst hM
        by_cases hb : c = b
        · rw [hb];exact congrArg Prod.snd hM
        exact False.elim ((hh c ha hb).not_ge h1)
      intro v hv
      rw [LinearMap.mem_ker,(show v ∈ D.E c from hc hv) M,hz,zero_smul]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by rw [D.size];omega)
    obtain ⟨j,_,hj⟩ := D.disjoint_near i
    have ht := sup_le (hg i) (hg j)
    rw [Submodule.eq_top_of_disjoint _ _ (by rw [D.relation_dim,D.G_dim,D.G_dim]) hj] at ht
    exact top_unique ht
  have hh' := LinearMap.finrank_le_finrank_of_injective h
  rw [finrank_prod,finrank_self] at hh'
  omega

theorem simple_pair (hd : D.Dense) (hr : 2 < finrank F (D.Stab univ)) :
    ∃ a b : D.CharMap, a ≠ b ∧ finrank F (D.E a) = 1 ∧ finrank F (D.E b) = 1 := by
  obtain ⟨a,_,_,ha⟩ := D.edge_char hd hr 0 0
  obtain ⟨b,hba,_,hb⟩ := D.edge_char hd hr a a
  obtain ⟨c,hca,hcb,hc⟩ := D.edge_char hd hr a b
  have hab : Disjoint (D.E a) (D.E b) := (D.independent a).mono_right
    (le_iSup₂_of_le b hba le_rfl)
  have hcab : Disjoint (D.E c) (D.E a ⊔ D.E b) := (D.independent c).mono_right
    (sup_le (le_iSup₂_of_le a hca.symm le_rfl) (le_iSup₂_of_le b hcb.symm le_rfl))
  have hp := Submodule.finrank_add_finrank_le_of_disjoint hcab
  rw [D.relation_dim] at hp
  have hq := Submodule.finrank_sup_add_finrank_inf_eq (D.E a) (D.E b)
  rw [hab.eq_bot,finrank_bot] at hq
  by_cases h1 : finrank F (D.E a) = 1
  · by_cases h2 : finrank F (D.E b) = 1
    · exact ⟨b,a,hba,h2,h1⟩
    exact ⟨c,a,hca,by omega,h1⟩
  exact ⟨c,b,hcb,by omega,by omega⟩

open scoped Classical in
def hit (a : D.CharMap) := univ.filter (fun i => D.E a ≤ D.G i)

theorem hit_iff (i : J) (a : D.CharMap) : i ∈ D.hit a ↔ D.E a ≤ D.G i := by
  classical
  simp [hit]

theorem hit_bound (a : D.CharMap) (ha : finrank F (D.E a) = 1) :
    (D.hit a).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp h
  have hh : D.E a = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    exact D.triple _ _ _ hij hik hjk v ((D.hit_iff _ _).mp hi hv)
      ((D.hit_iff _ _).mp hj hv) ((D.hit_iff _ _).mp hk hv)
  rw [hh,finrank_bot] at ha
  contradiction

theorem misses (hd : D.Dense) (a : D.CharMap) (ha : finrank F (D.E a) = 1)
    (i : J) (hi : i ∉ D.hit a) : D.G i ≤ ⨆ c, ⨆ (_ : c ≠ a), D.E c := by
  apply D.generated hd
  intro j hj
  obtain ⟨c,hc⟩ := D.edge_eigen i j hj
  have hn : c ≠ a := by
    rintro rfl
    apply hi
    rw [D.hit_iff,← Submodule.eq_of_le_of_finrank_eq hc ((D.line _ _ hj).trans ha.symm)]
    exact inf_le_left
  exact le_iSup₂_of_le c hn hc

theorem hit_partner (hd : D.Dense) (a : D.CharMap) (ha : finrank F (D.E a) = 1)
    (i j : J) (hi : i ∉ D.hit a) (hj : Disjoint (D.G i) (D.G j)) : j ∈ D.hit a := by
  by_contra hn
  have h := (D.independent a).mono_right (sup_le (D.misses hd a ha i hi) (D.misses hd a ha j hn))
  rw [Submodule.eq_top_of_disjoint _ _ (by rw [D.relation_dim,D.G_dim,D.G_dim]) hj,
    disjoint_top,← Submodule.finrank_eq_zero (R := F)] at h
  omega

theorem dense_bound (hd : D.Dense) : finrank F (D.Stab univ) ≤ 2 := by
  by_contra! hr
  obtain ⟨a,b,hab,ha,hb⟩ := D.simple_pair hd hr
  let S := D.hit a ∪ D.hit b
  have hu : S.card + (D.hit a ∩ D.hit b).card ≤ 4 := by
    unfold S
    rw [card_union_add_card_inter]
    exact Nat.add_le_add (D.hit_bound _ ha) (D.hit_bound _ hb)
  have hc : Sᶜ.card = 5 - S.card := by rw [card_compl,D.size]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Sᶜ.card by omega)
  obtain ⟨j,_,hj⟩ := D.disjoint_near i
  have hn : i ∉ D.hit a ∧ i ∉ D.hit b := by simpa [S] using hi
  have ht : j ∈ D.hit a ∩ D.hit b :=
    mem_inter.mpr ⟨D.hit_partner hd a ha i j hn.1 hj,D.hit_partner hd b hb i j hn.2 hj⟩
  have hpos := card_pos.mpr (show (D.hit a ∩ D.hit b).Nonempty from ⟨j,ht⟩)
  obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp (show 1 < Sᶜ.card by omega)
  let W := D.G k ⊔ D.G l
  have hmiss (c : D.CharMap) (h1 : finrank F (D.E c) = 1) (h2 : D.hit c ⊆ S) :
      W ≤ ⨆ t, ⨆ (_ : t ≠ c), D.E t :=
    sup_le (D.misses hd c h1 k fun h => mem_compl.mp hk (h2 h))
      (D.misses hd c h1 l fun h => mem_compl.mp hl (h2 h))
  have hbw := (D.independent b).mono_right (hmiss b hb subset_union_right)
  have haw := (D.independent a).mono_right
    (sup_le (le_iSup₂_of_le b hab.symm le_rfl) (hmiss a ha subset_union_left))
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint haw
  rw [D.relation_dim] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (D.E b) W
  rw [hbw.eq_bot,finrank_bot] at h2
  have h3 : finrank F W ≤ 2 := by omega
  have h4 : D.G k ≤ W := le_sup_left
  have h5 : D.G l ≤ W := le_sup_right
  have h6 := Submodule.finrank_mono h4
  rw [D.G_dim] at h6
  exact D.G_ne k l hkl ((Submodule.eq_of_le_of_finrank_eq h4 (by rw [D.G_dim];omega)).trans
    (Submodule.eq_of_le_of_finrank_eq h5 (by rw [D.G_dim];omega)).symm)

