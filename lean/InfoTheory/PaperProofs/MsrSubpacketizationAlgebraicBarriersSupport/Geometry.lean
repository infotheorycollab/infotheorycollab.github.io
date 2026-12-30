module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Sparse
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Cliques

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Family
open Module Finset Submodule
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ι J : Type} {s b : ℕ}

def pull (C : Family F V ι s b) (e : J ↪ ι) : Family F V J s b where
  hs := C.hs
  hb := C.hb
  ambient := C.ambient
  H j := C.H (e j)
  dimH j := C.dimH (e j)
  A j := C.A (e j)
  identity j := C.identity (e j)
  split j := C.split (e j)
  full j := C.full (e j)
  fix _ _ h := C.fix _ _ (e.injective.ne h)

theorem repair_indep (C : Family F V ι s b) (i : ι) (R : Submodule F (V →ₗ[F] V))
    (h : ∀ t, (C.A i t).toLinearMap ∈ R) :
    LinearIndependent F (fun t => (⟨_,h t⟩ : R)) := by
  have : Nontrivial (C.H i) :=
    Module.finrank_pos_iff.mp (show 0 < finrank F (C.H i) by rw [C.dimH];exact C.hb)
  obtain ⟨x,hx⟩ := exists_ne (0 : C.H i)
  let f : R →ₗ[F] V :=
    { toFun := fun M => M.val x.val
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  apply LinearIndependent.of_comp f
  apply (C.split i).linearIndependent _ (fun t => ⟨x.val,x.property,rfl⟩)
  intro t ht
  apply hx
  apply Subtype.ext
  exact (C.A i t).injective (by simpa using ht)

variable (C : Family F V J 3 2)

theorem pair_rank (i j : J) (h : i ≠ j) :
    finrank F ↥(C.H i ⊔ C.H j) = 4 := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (C.H i) (C.H j)
  rw [(C.disjoint_of_small (by decide) h).eq_bot,finrank_bot,C.dimH,C.dimH] at he
  omega

theorem triple_rank (i j k : J) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    5 ≤ finrank F ↥(C.H i ⊔ (C.H j ⊔ C.H k)) := by
  have h := C.contraction (i := i) (W := C.H j ⊔ C.H k) (fun t => by
    rw [Submodule.map_sup,C.fix i j hij,C.fix i k hik])
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (C.H i) (C.H j ⊔ C.H k)
  rw [C.dimH,C.pair_rank j k hjk] at hr
  rw [C.pair_rank j k hjk] at h
  omega

theorem avoid_pair (i j k : J) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ C.H i ≤ C.H j ⊔ C.H k := by
  intro h
  have hr := C.triple_rank i j k hij hik hjk
  rw [sup_eq_right.mpr h,C.pair_rank j k hjk] at hr
  omega

theorem quad (i j k l : J) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    C.H i ⊔ (C.H j ⊔ (C.H k ⊔ C.H l)) = ⊤ ∧
    (C.H i ⊔ (C.H j ⊔ C.H k) = ⊤ ∨ C.H i ⊔ (C.H j ⊔ C.H l) = ⊤ ∨
     C.H i ⊔ (C.H k ⊔ C.H l) = ⊤ ∨ C.H j ⊔ (C.H k ⊔ C.H l) = ⊤) := by
  let W := C.H j ⊔ (C.H k ⊔ C.H l)
  have hs : C.Stable i W := fun t => by
    unfold W
    rw [Submodule.map_sup,Submodule.map_sup,C.fix i j hij,C.fix i k hik,C.fix i l hil]
  have hd : finrank F V = 6 := C.ambient
  have h5 : 5 ≤ finrank F W := C.triple_rank j k l hjk hjl hkl
  have hc := C.codim_contraction hs
  have hfull : C.H i ⊔ W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hh := Submodule.finrank_le (C.H i ⊔ W : Submodule F V)
    omega
  refine ⟨hfull,?_⟩
  by_contra! hn
  have hw := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (show W ≠ ⊤ from hn.2.2.2))
  rw [finrank_top] at hw
  have h6 := Submodule.finrank_sup_add_finrank_inf_eq (C.H i) W
  rw [hfull,finrank_top,C.dimH] at h6
  have h1 : finrank F ↥(C.H i ⊓ W) = 1 := by omega
  have hle (U : Submodule F V) (hu : U ≤ W) (hu4 : finrank F U = 4)
      (hb : C.H i ⊔ U ≠ ⊤) : C.H i ⊓ W ≤ U := by
    have hh := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hb)
    rw [finrank_top] at hh
    have ht := Submodule.finrank_sup_add_finrank_inf_eq (C.H i) U
    rw [C.dimH] at ht
    have he : C.H i ⊓ U ≤ C.H i ⊓ W := inf_le_inf_left _ hu
    have hh' := Submodule.finrank_mono he
    rw [← Submodule.eq_of_le_of_finrank_eq he (by omega)]
    exact inf_le_right
  let R := (C.H j ⊔ C.H k) ⊓ (C.H j ⊔ C.H l)
  let P := R ⊓ (C.H k ⊔ C.H l)
  have hp : C.H i ⊓ W ≤ P :=
    le_inf (le_inf (hle _ (sup_le_sup_left le_sup_left _) (C.pair_rank _ _ hjk) hn.1)
      (hle _ (sup_le_sup_left le_sup_right _) (C.pair_rank _ _ hjl) hn.2.1))
      (hle _ le_sup_right (C.pair_rank _ _ hkl) hn.2.2.1)
  have hr : finrank F R = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (C.H j ⊔ C.H k) (C.H j ⊔ C.H l)
    rw [C.pair_rank _ _ hjk,C.pair_rank _ _ hjl,
      show (C.H j ⊔ C.H k) ⊔ (C.H j ⊔ C.H l) = W by unfold W;simp [sup_assoc,sup_left_comm]] at h
    unfold R
    omega
  have hlt : P < R := by
    refine lt_of_le_of_ne inf_le_left fun he => C.avoid_pair j k l hjk hjl hkl ?_
    exact (show C.H j ≤ R from le_inf le_sup_left le_sup_left).trans (inf_eq_left.mp he)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hgen (x : J) (hx : i ≠ x) : C.Generated {i}ᶜ (C.H x) := .basic x hx.symm
  have hg : C.Generated {i}ᶜ P := .inf (.inf (.sup (hgen j hij) (hgen k hik))
    (.sup (hgen j hij) (hgen l hil))) (.sup (hgen k hik) (hgen l hil))
  have hcon := C.contraction (C.generated_stable (i := i) (by simp) hg)
  have hv := Submodule.finrank_mono (le_inf (show C.H i ⊓ W ≤ C.H i from inf_le_left) hp)
  omega

theorem quad_set [DecidableEq J] (S : Finset J) (hS : S.card = 4) :
    S.sup C.H = ⊤ ∧ ∃ j ∈ S, (S.erase j).sup C.H = ⊤ := by
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩ := card_eq_four.mp hS
  obtain ⟨h1,h2⟩ := C.quad i j k l hij hik hil hjk hjl hkl
  refine ⟨by simpa using h1,?_⟩
  rcases h2 with h | h | h | h
  · exact ⟨l,by simp,by simpa [Finset.erase_insert_of_ne,hil,hjl,hkl] using h⟩
  · exact ⟨k,by simp,by simpa [Finset.erase_insert_of_ne,hik,hjk,hkl] using h⟩
  · exact ⟨j,by simp,by simpa [Finset.erase_insert_of_ne,hij,hjk,hjl] using h⟩
  exact ⟨i,by simp,by simpa [hij,hik,hil] using h⟩

variable [Fintype J] [DecidableEq J]

def config (h : Fintype.card J = 5) : Relations.Config F V J where
  size := h
  dim := C.ambient
  H := C.H
  rank := C.dimH
  avoid := C.avoid_pair
  pair _ _ := C.disjoint_of_small (by decide)
  span4 i := (C.quad_set _ (by rw [card_erase_of_mem (mem_univ i),card_univ,h])).1
  frame i := by
    obtain ⟨j,hj,he⟩ := (C.quad_set (univ.erase i)
      (by rw [card_erase_of_mem (mem_univ i),card_univ,h])).2
    exact ⟨j,(mem_erase.mp hj).1.symm,he⟩

theorem five_stab (h : Fintype.card J = 5) : finrank F (C.stab univ) ≤ 2 :=
  (C.config h).five_bound C.A C.split C.fix

include C in
theorem six_three_upper : Fintype.card J ≤ 5 := by
  by_contra! h
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (s := (univ : Finset J)) (n := 5) (by rw [card_univ];omega)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card (show S.card < (univ : Finset J).card by
    rw [hs,card_univ];exact h)
  let B := C.pull (Function.Embedding.subtype (· ∈ S))
  have ht (t : Fin 3) : (C.A i t).toLinearMap ∈ B.stab univ := by
    rw [B.mem_stab]
    intro j _
    exact (sends_iff _ _ _).mpr (C.fix i j.val (fun he => hi (he.symm ▸ j.property)) t).le
  have h1 := (C.repair_indep i _ ht).fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  have h2 := B.five_stab (by rw [Fintype.card_coe];exact hs)
  omega

omit [Fintype J] [DecidableEq J] in
theorem commuting_off_frame (B : Family F V J s b) (R : B.Frame) (i : J) (hi : i ∉ R.indices)
    (hc : ∀ t u x, B.A i t (B.A i u x) = B.A i u (B.A i t x)) :
    s ≤ b ^ 2 / 4 + 1 := by
  classical
  let H := B.H R.diag
  let A := B.stab R.indices
  have h (t : Fin s) : (B.A i t).toLinearMap ∈ A := by
    rw [show A = B.stab R.indices from rfl,B.mem_stab]
    intro j hj
    exact (sends_iff _ _ _).mpr (B.fix i j (fun he => hi (he.symm ▸ hj)) t).le
  have hs : A ≤ sends H H := B.stab_at (mem_insert_self ..)
  let f : A →ₗ[F] (H →ₗ[F] H) :=
    { toFun := fun M => (M.val.comp H.subtype).codRestrict H (fun x => hs M.property _ x.property)
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have hf : LinearMap.ker f = ⊥ := by
    apply eq_bot_iff.mpr
    intro M hM
    apply Subtype.ext
    apply Submodule.disjoint_def.mp R.faithful _ M.property
    intro x hx
    have he : f M = 0 := hM
    exact congrArg Subtype.val (LinearMap.congr_fun he ⟨x,hx⟩)
  let P := fun t => f ⟨_,h t⟩
  have hp : LinearIndependent F P := (B.repair_indep i _ h).map' f hf
  have ht (t u : Fin s) : P t ∈ central (P u) := fun x => Subtype.ext (hc t u x.val)
  have hr := Schur.bound (A := Submodule.span F (Set.range P)) (span_comm ht)
  rw [finrank_span_eq_card hp,Fintype.card_fin,show finrank F H = b from B.dimH _] at hr
  exact hr

omit [Fintype J] [DecidableEq J] in
theorem no_frame_power (R : C.Frame) (i : J) (hi : i ∉ R.indices)
    (T : V →ₗ[F] V) (n : Fin 3 → ℕ) (h : ∀ t, (C.A i t).toLinearMap = T ^ n t) : False := by
  have hc (t u : Fin 3) (x : V) : C.A i t (C.A i u x) = C.A i u (C.A i t x) := by
    change ((C.A i t).toLinearMap * (C.A i u).toLinearMap) x =
      ((C.A i u).toLinearMap * (C.A i t).toLinearMap) x
    rw [h,h,← pow_add,← pow_add,add_comm]
  exact (by decide : ¬ 3 ≤ 2 ^ 2 / 4 + 1) (C.commuting_off_frame R i hi hc)

/-- Applied after the known k−1-family extraction for a punctured linear MSR code. -/
theorem extracted_bound (B : Family F V J 3 b) (h : 6 ≤ Fintype.card J) :
    9 ≤ finrank F V := by
  rw [B.ambient]
  have h0 := B.hb
  by_cases hb1 : b = 1
  · subst b
    have ht := B.line_upper
    omega
  by_cases hb2 : b = 2
  · subst b
    have ht := B.six_three_upper
    omega
  omega

