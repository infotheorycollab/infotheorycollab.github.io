module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Avoid
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Sigma
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Rado
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Optimizer

@[expose] public section
noncomputable section

/-! Coordinate placement for simultaneous staggered conversion.
An arbitrary integral optimal solution suffices. Hidden sets need not
have equal sizes and they need only cover the subsymbol coordinates. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {m a d f : ℕ} {y : Fin m → ℕ}

structure Cover (a : ℕ) (y : Fin m → ℕ) where
  H : Fin m → Finset (Fin a)
  size : ∀ i, (H i).card = y i
  all : ∀ c, ∃ i, c ∈ H i

private theorem cover_aux (hy : ∀ i, y i ≤ a) (s : Finset (Fin m))
    (T : Finset (Fin a)) (ht : T.card ≤ ∑ i ∈ s, y i) :
    ∃ H : Fin m → Finset (Fin a), (∀ i ∈ s, (H i).card = y i) ∧
      ∀ c ∈ T, ∃ i ∈ s, c ∈ H i := by
  induction s using Finset.induction_on generalizing T with
  | empty =>
    simp at ht
    exact ⟨fun _ => ∅,by simp,by simp [ht]⟩
  | @insert j s hj ih =>
    rw [sum_insert hj] at ht
    obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (min_le_left T.card (y j))
    obtain ⟨C,hC,_,hc⟩ := exists_subsuperset_card_eq (subset_univ B)
      (hb.trans_le (min_le_right _ _)) (by simpa using hy j)
    obtain ⟨H,hH,hH'⟩ := ih (T \ B) (by rw [card_sdiff_of_subset hB]; omega)
    refine ⟨Function.update H j C,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rwa [Function.update_self]
      rw [Function.update_of_ne (show i ≠ j from fun he => hj (he ▸ hi))]
      exact hH i hi
    intro c hc
    by_cases h : c ∈ B
    · exact ⟨j,mem_insert_self _ _,by rw [Function.update_self]; exact hC h⟩
    obtain ⟨i,hi,hci⟩ := hH' c (mem_sdiff.mpr ⟨hc,h⟩)
    exact ⟨i,mem_insert_of_mem hi,by
      rw [Function.update_of_ne (show i ≠ j from fun he => hj (he ▸ hi))]
      exact hci⟩

theorem cover_exists (hy : ∀ i, y i ≤ a) (h : a ≤ ∑ i, y i) : Nonempty (Cover a y) := by
  obtain ⟨H,hH,hC⟩ := cover_aux hy univ univ (by simpa using h)
  exact ⟨H,fun i => hH i (mem_univ _),fun c => by simpa using hC c (mem_univ _)⟩

namespace Cover

variable (R : Cover a y) {K : Type} [Field K] {x : K}

def hidden (i : Fin m) : Fin (y i) ≃ ↥(R.H i) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,R.size])).symm

def seen (i : Fin m) : Fin (a-y i) ≃ ↥((R.H i)ᶜ : Finset (Fin a)) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card_compl,Fintype.card_fin,R.size])).symm

abbrev Wide (K : Type) (a m d : ℕ) := Fin a → Fin (m*d) → K
abbrev Narrow (K : Type) (d a : ℕ) (y : Fin m → ℕ) := Forms K 0 a (fun _ => d) y

def weaveFun (v : Wide K a m d) : Narrow K d a y
  | none => 0
  | some (.inl t) => fun j => v (R.hidden t.1 t.2) (finProdFinEquiv (t.1,j))
  | some (.inr t) => fun j => v (R.seen t.1 t.2) (finProdFinEquiv (t.1,j))

def weave (K : Type) [Field K] (d : ℕ) : Wide K a m d →ₗ[K] Narrow K d a y where
  toFun := R.weaveFun
  map_add' := by intro x y; funext b; cases b with
                 | none => exact (zero_add _).symm
                 | some t => cases t <;> rfl
  map_smul' := by intro x y; funext b; cases b with
                  | none => funext j; exact Fin.elim0 (Fin.cast (Nat.zero_mul a) j)
                  | some t => cases t <;> rfl

theorem injective (K : Type) [Field K] (d : ℕ) : Function.Injective (R.weave K d) := by
  intro v w h
  funext c z
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
  by_cases hi : c ∈ R.H i
  · obtain ⟨t,ht⟩ := (R.hidden i).surjective ⟨c,hi⟩
    have he : v (R.hidden i t) (finProdFinEquiv (i,j)) =
        w (R.hidden i t) (finProdFinEquiv (i,j)) :=
      congrFun (congrFun h (some (.inl ⟨i,t⟩))) j
    rwa [ht] at he
  obtain ⟨t,ht⟩ := (R.seen i).surjective ⟨c,mem_compl.mpr hi⟩
  have he : v (R.seen i t) (finProdFinEquiv (i,j)) =
      w (R.seen i t) (finProdFinEquiv (i,j)) :=
    congrFun (congrFun h (some (.inr ⟨i,t⟩))) j
  rwa [ht] at he

def full (R : Cover a y) (x : K) (d f : ℕ) : Submodule K (Narrow K d a y) :=
  (block (fun _ : Fin a => rows K (parity x (m*d)) (univ : Finset (Fin f)))).map (R.weave K d)

theorem full_dim (x : K) (d f : ℕ) : finrank K (R.full x d f) ≤ f*a := by
  unfold full
  refine (Submodule.finrank_map_le _ _).trans ?_
  rw [block_dim]
  have h := rows_dim K (parity x (m*d)) (univ : Finset (Fin f))
  rw [card_univ,Fintype.card_fin] at h
  simpa [Nat.mul_comm] using sum_le_sum (s := (univ : Finset (Fin a))) (fun _ _ => h)

private theorem local_parity (i : Fin m) (x : K)
    {v : Fin (m*d) → K} (hv : v ∈ rows K (parity x (m*d)) (univ : Finset (Fin f))) :
    (fun j : Fin d => v (finProdFinEquiv (i,j))) ∈ rows K (parity x d) (univ : Finset (Fin f)) := by
  let g : (Fin (m*d) → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun z j => z (finProdFinEquiv (i,j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices h : rows K (parity x (m*d)) (univ : Finset (Fin f)) ≤
      (rows K (parity x d) (univ : Finset (Fin f))).comap g from h hv
  apply Submodule.span_le.mpr
  rintro _ ⟨l,_,rfl⟩
  have he : g (parity x (m*d) l) = (x ^ (l.val*(d*i.val))) • parity x d l := by
    funext j
    change x ^ (l.val * (j.val+d*i.val)) = x ^ (l.val*(d*i.val)) * x ^ (l.val*j.val)
    rw [Nat.add_comm j.val,translate]
  change g (parity x (m*d) l) ∈ rows K (parity x d) (univ : Finset (Fin f))
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,mem_univ _,rfl⟩)

theorem nested_full (x : K) (d f : ℕ) :
    R.full x d f ≤ block (visible K 0 a (fun _ => d) y) ⊔
      block (payload x f 0 a (fun _ => d) y) := by
  rw [block_sup]
  rintro _ ⟨v,hv,rfl⟩ b
  cases b with
  | none => exact Submodule.zero_mem _
  | some t =>
    cases t with
    | inl t => exact Submodule.mem_sup_right (local_parity t.1 x (hv (R.hidden t.1 t.2)))
    | inr t => exact Submodule.mem_sup_left (Submodule.mem_top)

private theorem parity_disjoint {k : ℕ} (hx : Good K f k x) (S : Finset (Fin k))
    (hs : f ≤ S.card) :
    Disjoint (known K S) (rows K (parity x k) (univ : Finset (Fin f))) := by
  let A := rows K (parity x k) (univ : Finset (Fin f))
  have he := Submodule.finrank_sup_add_finrank_inf_eq (known K S) A
  have h := parity_rank hx le_rfl S univ
  rw [card_univ,Fintype.card_fin,min_eq_right hs] at h
  have hA : finrank K A ≤ f := by
    simpa using rows_dim K (parity x k) (univ : Finset (Fin f))
  apply disjoint_iff_inf_le.mpr
  apply le_of_eq
  apply Eq.symm
  apply same_dim bot_le
  rw [finrank_bot]
  unfold A at *
  omega

theorem full_rank (hx : Good K f (m*d) x) (hf : f ≤ m*d) :
    finrank K (R.full x d f) = f*a := by
  apply le_antisymm (R.full_dim _ _ _)
  have h := parity_rank hx le_rfl univ univ
  rw [card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,min_eq_right hf] at h
  have hk := Submodule.finrank_add_le_finrank_add_finrank
    (known K (univ : Finset (Fin (m*d)))) (rows K (parity x (m*d)) (univ : Finset (Fin f)))
  have hp : f ≤ finrank K (rows K (parity x (m*d)) (univ : Finset (Fin f))) := by omega
  unfold full
  rw [← (Submodule.equivMapOfInjective _ (R.injective K d) _).finrank_eq,block_dim]
  simpa [Nat.mul_comm] using sum_le_sum (s := (univ : Finset (Fin a))) (fun _ _ => hp)

theorem full_independent (hx : Good K f (m*d) x) (hf : f ≤ d) :
    Disjoint (block (visible K 0 a (fun _ => d) y)) (R.full x d f) := by
  apply disjoint_iff_inf_le.mpr
  rintro _ ⟨hw,v,hv,rfl⟩
  have hzero : v = 0 := by
    funext c
    obtain ⟨i,hi⟩ := R.all c
    obtain ⟨t,ht⟩ := (R.hidden i).surjective ⟨c,hi⟩
    have he : (fun j : Fin d => v (R.hidden i t) (finProdFinEquiv (i,j))) = 0 :=
      (Submodule.mem_bot K).mp (hw (some (.inl ⟨i,t⟩)))
    rw [ht] at he
    let g (j : Fin d) := finProdFinEquiv (i,j)
    have hg : Function.Injective g := fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2
    have hcard : f ≤ (univ.image g).card := by simpa [card_image_of_injective _ hg] using hf
    have hmem : v c ∈ known K (univ.image g) := by
      apply LinearMap.mem_ker.mpr
      funext j
      obtain ⟨l,_,hl⟩ := mem_image.mp j.property
      change v c j.val = 0
      rw [← hl]
      exact congrFun he l
    exact (Submodule.mem_bot K).mp
      (disjoint_iff_inf_le.mp (parity_disjoint hx _ hcard) ⟨hmem,hv c⟩)
  rw [hzero,map_zero]
  exact Submodule.zero_mem _

theorem full_visible (hx : Good K f (m*d) x) (hf : f ≤ d) (hm : 0 < m) :
    finrank K (block (visible K 0 a (fun _ => d) y)) + f*a =
      finrank K (block (visible K 0 a (fun _ => d) y) ⊔ R.full x d f :
        Submodule K (Narrow K d a y)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (block (visible K 0 a (fun _ => d) y)) (R.full x d f)
  rw [(R.full_independent hx hf).eq_bot,finrank_bot,add_zero,
    R.full_rank hx (hf.trans (Nat.le_mul_of_pos_left d hm))] at h
  exact h.symm

def erased (C : Fin m → Finset (Fin d)) : Finset (Fin (m*d)) :=
  (univ.sigma C).image (fun z => finProdFinEquiv (z.1,z.2))

theorem erased_card (C : Fin m → Finset (Fin d)) :
    (erased C).card = ∑ i, (C i).card := by
  unfold erased
  rw [card_image_of_injective,card_sigma]
  rintro ⟨i,j⟩ ⟨v,w⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
  rfl

theorem full_survive (hx : Good K f (m*d) x) (C : Fin m → Finset (Fin d)) :
    m*d*a ≤ finrank K (block (survives K 0 a (fun _ => d) y C) ⊔ R.full x d f :
      Submodule K (Narrow K d a y)) +
      ((∑ i, (C i).card)-min (∑ i, (C i).card) f)*a := by
  let A := block (fun _ : Fin a => known K (erased C))
  let B := block (fun _ : Fin a => rows K (parity x (m*d)) (univ : Finset (Fin f)))
  have hA : A.map (R.weave K d) ≤ block (survives K 0 a (fun _ => d) y C) := by
    rintro _ ⟨v,hv,rfl⟩
    have he (c : Fin a) (i : Fin m) : (fun j => v c (finProdFinEquiv (i,j))) ∈ known K (C i) := by
      apply LinearMap.mem_ker.mpr
      funext j
      have h := LinearMap.mem_ker.mp (show v c ∈ known K (erased C) from hv c)
      exact congrFun h ⟨finProdFinEquiv (i,j.val),mem_image.mpr
        ⟨⟨i,j.val⟩,mem_sigma.mpr ⟨mem_univ i,j.property⟩,rfl⟩⟩
    intro b
    cases b with
    | none => exact Submodule.zero_mem _
    | some t =>
      cases t with
      | inl t => exact he (R.hidden t.1 t.2) t.1
      | inr t => exact he (R.seen t.1 t.2) t.1
  have hle : finrank K (A ⊔ B : Submodule K (Wide K a m d)) ≤
      finrank K (block (survives K 0 a (fun _ => d) y C) ⊔ R.full x d f :
        Submodule K (Narrow K d a y)) := by
    rw [(Submodule.equivMapOfInjective _ (R.injective K d) _).finrank_eq,Submodule.map_sup]
    exact mono_dim (sup_le_sup hA le_rfl)
  refine le_trans ?_ (Nat.add_le_add_right hle _)
  unfold A B
  rw [block_sup,block_dim,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm a,
    ← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have hh := known_rank K (erased C)
  have hp := parity_rank hx le_rfl (erased C) univ
  rw [card_univ,Fintype.card_fin,erased_card] at hp
  rw [erased_card] at hh
  omega

end Cover
end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! The staggered profile and the unsplit profile share one initial
encoder. The set of downloaded parity slots can be nonuniform. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {m r a d f z : ℕ} {y : Fin m → ℕ} {K : Type} [Field K] [Fintype K] {x : K}

abbrev pieces (m d : ℕ) := fun _ : Fin m => d
abbrev SplitPattern (m d r : ℕ) := Pattern r 0 (pieces m d)
abbrev Packet (r a : ℕ) := Slots r 0 a

def kept (T : Finset (Packet r a)) (p : SplitPattern m d r) : Finset ↥T :=
  (selected a p).subtype (· ∈ T)

theorem kept_card (T : Finset (Packet r a)) (p : SplitPattern m d r) :
    (kept T p).card = (selected a p ∩ T).card := by
  rw [kept,card_subtype,filter_mem_eq_inter]

theorem kept_sum (T : Finset (Packet r a)) (p : SplitPattern m d r) :
    (kept T p).card + (kept Tᶜ p).card = (∑ j, (p.val.1 j).card)*a := by
  simp only [kept,card_subtype,mem_compl,card_filter_add_card_filter_not,selected_card,zero_add]

theorem kept_diff {C T : Finset (Packet r a)} (h : C ⊆ T) (p : SplitPattern m d r) :
    (kept C p).card + (kept (T \ C) p).card = (kept T p).card := by
  rw [kept_card,kept_card,kept_card]
  have he : selected a p ∩ (T \ C) = (selected a p ∩ T) \ (selected a p ∩ C) := by
    ext
    simp
    tauto
  rw [he,add_comm,card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl _) h)]

def Staggered (R : Cover a y) (x : K) (d f : ℕ) (T : Finset (Packet r a)) : Prop :=
  ∃ C : Finset (Packet r a), C ⊆ T ∧ C.card = f*a ∧
    ∃ (b : ↥C → Cover.Narrow K d a y) (c : ↥(T \ C) → Cover.Narrow K d a y)
      (w : ↥(Tᶜ : Finset (Packet r a)) → Cover.Narrow K d a y),
      rows K b univ = R.full x d f ∧
      block (payload x f 0 a (pieces m d) y) ≤
        block (visible K 0 a (pieces m d) y) ⊔ rows K b univ ⊔ rows K c univ ∧
      ∀ p : SplitPattern m d r,
        (block (survives K 0 a (pieces m d) y p.val.1) ⊔ rows K b (kept C p) ⊔
          rows K c (kept (T \ C) p) ⊔ rows K w (kept Tᶜ p) :
          Submodule K (Cover.Narrow K d a y)) = ⊤

set_option maxHeartbeats 600000 in
theorem staggered (R : Cover a y) (hx : Good K f (m*d) x) (hm : 0 < m)
    (hf : f ≤ d) (T : Finset (Packet r a)) (pad : ℕ)
    (hq : 2*Fintype.card (SplitPattern m d r) + 2 < Fintype.card K)
    (hT : f*a ≤ T.card) (hroom : (∑ j, f*y j) + pad ≤ T.card)
    (hbudget : ∀ p : SplitPattern m d r, (∑ j, ((p.val.1 j).card - min (p.val.1 j).card f)*y j)
      ≤ pad + (kept Tᶜ p).card) : Staggered R x d f T := by
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq hT
  have hy (i) : y i ≤ a := by simpa [R.size] using card_le_univ (R.H i)
  have he (p : SplitPattern m d r) :
      (kept C p).card + (kept (T \ C) p).card + (kept Tᶜ p).card =
        (∑ j, (p.val.1 j).card)*a := by rw [kept_diff hC,kept_sum]
  refine ⟨C,hC,hc,nested (block (visible K 0 a (pieces m d) y))
    (block (payload x f 0 a (pieces m d) y)) (R.full x d f)
    (fun p : SplitPattern m d r => block (survives K 0 a (pieces m d) y p.val.1))
    (kept C) (kept (T \ C)) (kept Tᶜ) pad hq (R.nested_full x d f) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [Fintype.card_coe,hc]
    exact R.full_dim x d f
  · rw [Fintype.card_coe,hc]
    exact (R.full_visible hx hf hm).le
  · have h := payload_dim x f 0 a (pieces m d) y
    simp only [pieces,min_eq_right hf,zero_mul,zero_add] at h
    rw [Fintype.card_coe,Fintype.card_coe,add_assoc,add_comm C.card,card_sdiff_add_card_eq_card hC]
    exact (Nat.add_le_add_right h _).trans (by rw [add_assoc]; exact Nat.add_le_add_left hroom _)
  · intro p
    rw [add_assoc _ _ (kept (T \ C) p).card,add_assoc,he]
    simpa using survives_dim K 0 hy p.val.1
  · intro p
    let e := ∑ j, (p.val.1 j).card
    have hs : (kept C p).card ≤ min e f * a := by
      rcases le_total e f with h | h
      · rw [min_eq_left h]
        exact le_trans (Nat.le_add_right _ (kept (T \ C) p).card)
          (le_trans (Nat.le_add_right _ (kept Tᶜ p).card) (he p).le)
      rw [min_eq_right h]
      simpa [hc] using card_le_univ (kept C p)
    have hmin : min e f * a ≤ e*a := Nat.mul_le_mul_right _ (min_le_left _ _)
    have H : (e-min e f)*a ≤ (kept (T \ C) p).card+(kept Tᶜ p).card := by
      rw [Nat.sub_mul]
      have hh := he p
      change _ = e*a at hh
      omega
    rw [forms_dim K 0 a (pieces m d) y hy]
    simp only [pieces,zero_mul,zero_add,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← Nat.mul_assoc]
    rw [add_assoc]
    exact (R.full_survive hx p.val.1).trans (Nat.add_le_add_left H _)
  intro p
  rw [add_assoc]
  exact (residual_dim hx (fun _ => Nat.le_mul_of_pos_left d hm) 0 a y p.val.1).trans
    (Nat.add_le_add_left (hbudget p) _)

theorem rectangle (Z : Finset (Fin a)) (p : SplitPattern m d r) :
    (kept (univ ×ˢ Z : Finset (Packet r a)) p).card =
      (∑ j, (p.val.1 j).card)*Z.card := by
  rw [kept_card,selected]
  have he : (p.val.2 ×ˢ (univ : Finset (Fin a))) ∩ (univ ×ˢ Z) = p.val.2 ×ˢ Z := by
    ext; simp
  rw [he,card_product,p.property.2,zero_add]

theorem uniform_staggered (R : Cover a y) (hx : Good K f (m*d) x) (hm : 0 < m)
    (hf : f ≤ d) (F : Integral r f 0 a z (pieces m d) y)
    (hq : 2*Fintype.card (SplitPattern m d r) + 2 < Fintype.card K)
    (ha : a ≤ ∑ j, y j) :
    ∃ Z : Finset (Fin a), Z.card = a-z ∧
      Staggered R x d f (univ ×ˢ Z : Finset (Packet r a)) := by
  obtain ⟨Z,_,hZ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin a))) (n := a-z)
    (by simp)
  let T : Finset (Packet r a) := univ ×ˢ Z
  let pad := Integral.pad r f 0 a z (pieces m d) y
  have hroom : (∑ j, f*y j)+pad = T.card := by
    have he := F.room
    simp only [pieces,min_eq_right hf,zero_mul,zero_add,add_zero] at he
    rw [show T = _ from rfl,card_product,card_univ,Fintype.card_fin,hZ,add_zero]
    exact he
  refine ⟨Z,hZ,staggered R hx hm hf T pad hq ?_ hroom.le ?_⟩
  · rw [← hroom,← mul_sum]
    exact (Nat.mul_le_mul_left _ ha).trans (Nat.le_add_right _ _)
  intro p
  have he := kept_sum T p
  have hT : (kept T p).card = (∑ j, (p.val.1 j).card)*(a-z) := by rw [rectangle,hZ]
  rw [hT,Nat.mul_sub] at he
  have hz := Nat.mul_le_mul_left (∑ j, (p.val.1 j).card) F.residual
  have hw : (kept Tᶜ p).card = (∑ j, (p.val.1 j).card)*z := by omega
  rw [hw]
  simpa only [zero_add] using F.rank_budget (fun j => (p.val.1 j).card)
    (fun j => by simpa using card_le_univ (p.val.1 j)) p.property.1

end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset
variable {m r a d f z : ℕ} {y : Fin m → ℕ}

theorem split_baseline (hm : 0 < m) (hf : 0 < f) (hfd : f ≤ d) (hr : f ≤ r) :
    rLP r f (pieces m d) (pieces m d) ≤ (m : ℝ)*d-((d : ℝ)-f) := by
  let j : Fin m := ⟨0,hm⟩
  let g (i : Fin m) : ℝ := if i = j then 1 else 0
  let b := 1-(f : ℝ)/r
  have hfr : (f : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (hf.trans_le hr)
  have hb : b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hr').mpr hfr),sub_le_self _ (by positivity)⟩
  have he : (r : ℝ)*(1-b) = f := by
    unfold b
    rw [sub_sub_cancel,mul_div_cancel₀ _ hr'.ne']
  have G : Feasible r f (pieces m d) (pieces m d) b g := by
    apply single_high j hb
    · intro i
      by_cases hi : i = j <;> simp [g,hi]
    · intro i hi; simpa [g,hi] using hb.1
    · simp [pieces,g,min_eq_right hfd]
      linarith only [he]
    have hz : (∑ i ∈ univ.erase j, ((min (pieces m d i) f : ℕ) : ℝ) * g i) = 0 :=
      sum_eq_zero fun i hi => by simp [g,(mem_erase.mp hi).1]
    rw [hz,add_zero,show g j = 1 by simp [g]]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (sub_nonneg.mpr hb.2)
  refine (lp_le G).trans_eq ?_
  rw [read_loss,retired_self]
  simp [pieces,g]
  linarith only [he]

theorem enough_hidden (hm : 0 < m) (hf : 0 < f) (hfd : f < d) (hr : f ≤ r)
    (F : Integral r f 0 a z (pieces m d) y)
    (he : rLP r f (pieces m d) (pieces m d)*a = readSymbols r 0 a z (pieces m d) y) :
    a ≤ ∑ i, y i := by
  have h := mul_le_mul_of_nonneg_right (split_baseline hm hf hfd.le hr)
    (Nat.cast_nonneg (α := ℝ) a)
  rw [he] at h
  have hsum : readSymbols r 0 a z (pieces m d) y + d*(∑ i, y i) = r*(a-z)+m*d*a := by
    have haux (i) : d*(a-y i) + d*y i = d*a := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (F.hidden i)]
    unfold readSymbols
    rw [add_zero,add_assoc,mul_sum,← sum_add_distrib]
    simp only [pieces,haux,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_assoc]
  have hroom := F.room
  simp only [pieces,min_eq_right hfd.le,zero_mul,zero_add,add_zero,← mul_sum] at hroom
  have ht : f*(∑ i, y i) ≤ r*(a-z) := (Nat.le_add_right _ _).trans_eq hroom
  have he' : (readSymbols r 0 a z (pieces m d) y : ℝ)+d*((∑ i, y i : ℕ) : ℝ) =
      ((r*(a-z) : ℕ) : ℝ)+m*(d : ℝ)*a := by exact_mod_cast hsum
  have ht' : (f : ℝ)*((∑ i, y i : ℕ) : ℝ) ≤ ((r*(a-z) : ℕ) : ℝ) := by exact_mod_cast ht
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (Nat.cast_lt.mpr hfd : (f : ℝ) < d))
  linarith only [h,he',ht']

theorem Good.shorten {K : Type} [Field K] {x : K} {u k : ℕ} (hx : Good K f k x)
    (hu : u ≤ k) : Good K f u x :=
  ⟨hx.1,fun n hn b c hb hc => hx.2 n hn b (fun i => Fin.castLE hu (c i)) hb
    (fun _ _ h => hc h)⟩

/-- One encoder for any number of unsplit rows and the split row.
The field and subpacketization are common to all occurrences. -/
theorem staggered_optimum {k : ℕ} (hk : m*d ≤ k) (hm : 0 < m) (hf : 0 < f) (hfd : f < d) (hr : f ≤ r) :
    ∃ a z : ℕ, ∃ y : Fin m → ℕ, ∃ R : Cover a y, 0 < a ∧
      Integral r f 0 a z (pieces m d) y ∧
      rLP r f (pieces m d) (pieces m d)*a = readSymbols r 0 a z (pieces m d) y ∧
      ∀ (K : Type) [Field K] [Fintype K],
        max (fieldBound f k) (2*Fintype.card (SplitPattern m d r)+2) < Fintype.card K →
        ∃ x : K, Good K f k x ∧ ∃ Z : Finset (Fin a), Z.card = a-z ∧
          Staggered R x d f (univ ×ˢ Z : Finset (Packet r a)) := by
  obtain ⟨a,z,y,ha,F,he⟩ := optimum_data r f (p := pieces m d) (u := pieces m d)
    (fun _ => le_rfl)
  rw [show retiredCount (pieces m d) (pieces m d) = 0 by simp [retiredCount]] at F he
  have h := enough_hidden hm hf hfd hr F he
  obtain ⟨R⟩ := cover_exists F.hidden h
  refine ⟨a,z,y,R,ha,F,he,?_⟩
  intro K _ _ hq
  obtain ⟨x,hx⟩ := geometric K (max_lt_iff.mp hq).1
  exact ⟨x,hx,uniform_staggered R (hx.shorten hk) hm hfd.le F (max_lt_iff.mp hq).2 h⟩

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Balanced downloads. A single rectangle and part of its next
column suffice in both the high- and low-redundancy regimes. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {r a m d f N q h : ℕ}

def load (T : Finset (Packet r a)) (A : Finset (Fin (r+0))) :=
  ((A ×ˢ univ) ∩ T).card

def Balanced (T : Finset (Packet r a)) (N : ℕ) :=
  T.card = N ∧ ∀ A : Finset (Fin (r+0)),
    A.card*(N/r) ≤ load T A ∧ load T A ≤ A.card*(N/r+1)

theorem load_rectangle (Z : Finset (Fin a)) (A : Finset (Fin (r+0))) :
    load (univ ×ˢ Z : Finset (Packet r a)) A = A.card*Z.card := by
  unfold load
  rw [show (A ×ˢ (univ : Finset (Fin a))) ∩ (univ ×ˢ Z) = A ×ˢ Z by ext; simp,card_product]

theorem load_mono {S T : Finset (Packet r a)} (hs : S ⊆ T) (A : Finset (Fin (r+0))) :
    load S A ≤ load T A := card_le_card (inter_subset_inter (Subset.refl _) hs)

theorem balanced (hr : 0 < r) (hN : N ≤ r*a) :
    ∃ T : Finset (Packet r a), Balanced T N := by
  let q := N/r
  have hq : r*q ≤ N := Nat.mul_div_le _ _
  have hq' : q ≤ a := Nat.le_of_mul_le_mul_left (hq.trans hN) hr
  obtain ⟨Z,_,hz⟩ := exists_subset_card_eq (s := (univ : Finset (Fin a))) (n := q)
    (by simpa using hq')
  obtain ⟨Y,hzy,_,hy⟩ := exists_subsuperset_card_eq (subset_univ Z) (n := min (q+1) a)
    (by rw [hz]; omega) (by simp)
  have hst : (univ ×ˢ Z : Finset (Packet r a)) ⊆ univ ×ˢ Y := by
    intro p hp
    exact mem_product.mpr ⟨mem_univ _,hzy (mem_product.mp hp).2⟩
  have ht : N ≤ r*min (q+1) a := by
    rcases le_total (q+1) a with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_mul_div_succ N hr).le
    rwa [min_eq_right h]
  obtain ⟨T,hT,hU,hc⟩ := exists_subsuperset_card_eq hst (n := N)
    (by simpa [hz] using hq) (by simpa [hy] using ht)
  refine ⟨T,hc,fun A => ⟨?_,?_⟩⟩
  · have he := load_mono hT A
    rwa [load_rectangle,hz] at he
  have he := load_mono hU A
  rw [load_rectangle,hy] at he
  exact he.trans (Nat.mul_le_mul_left _ (min_le_left _ _))

theorem load_compl (T : Finset (Packet r a)) (A : Finset (Fin (r+0))) :
    load T A + load T Aᶜ = T.card := by
  have hs (B : Finset (Fin (r+0))) :
      (B ×ˢ univ) ∩ T = T.filter (fun v => v.1 ∈ B) := by ext; simp [and_comm]
  simp only [load,hs,mem_compl,card_filter_add_card_filter_not]

theorem load_upper {T : Finset (Packet r a)} (H : Balanced T N)
    (A : Finset (Fin (r+0))) {k rem : ℕ}
    (hb : N ≤ r*k+rem) (hrem : rem < r) : load T A ≤ A.card*k+rem := by
  have hq : r*(N/r) ≤ N := Nat.mul_div_le _ _
  have hle : N/r ≤ k := by
    by_contra! hh
    have ht := Nat.mul_le_mul_left r hh
    rw [Nat.mul_succ] at ht
    omega
  rcases hle.eq_or_lt with he | he
  · have hc := load_compl T A
    rw [H.1] at hc
    have h₀ := (H.2 Aᶜ).1
    rw [he] at h₀
    have hcard : A.card+Aᶜ.card = r := by simp
    have hs := congrArg (· * k) hcard
    rw [add_mul] at hs
    omega
  exact ((H.2 A).2.trans (Nat.mul_le_mul_left _ he)).trans (Nat.le_add_right _ _)

theorem load_le (T : Finset (Packet r a)) (A : Finset (Fin (r+0))) :
    load T A ≤ A.card*a := by
  have hh := card_le_card (show (A ×ˢ univ) ∩ T ⊆ A ×ˢ univ from inter_subset_left)
  simpa [load] using hh

private theorem group_charge {c : Fin m → ℕ} {u : ℕ}
    (hc : ∀ i, c i ≤ d) (hda : d*q+u ≤ f*a) (hqa : q ≤ a)
    (L : ℕ) (hl : L ≤ (∑ i, c i)*a) (hk : L ≤ (∑ i, c i)*q+u) :
    L ≤ ∑ i, min (c i) f*a := by
  by_cases h : ∃ i, f < c i
  · obtain ⟨j,hj⟩ := h
    apply hk.trans
    rw [sum_mul,← sum_erase_add _ _ (mem_univ j),
      ← sum_erase_add _ (fun i => min (c i) f*a) (mem_univ j),add_assoc]
    refine Nat.add_le_add (sum_le_sum ?_) ?_
    · intro i _
      rcases le_total (c i) f with hi | hi
      · rw [min_eq_left hi]
        exact Nat.mul_le_mul_left _ hqa
      rw [min_eq_right hi]
      exact (Nat.mul_le_mul_right _ (hc i)).trans
        ((Nat.le_add_right _ _).trans hda)
    rw [min_eq_right hj.le]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hc j)) _).trans hda
  push Not at h
  simpa only [min_eq_left (h _),← sum_mul] using hl

theorem high_load {T : Finset (Packet r a)} (H : Balanced T (m*(f*a)))
    (hd : 0 < d) (hf : f ≤ d) (hr : d ≤ r)
    (hfloor : (m-1)*(f*a) ≤ (r-d)*(f*a/d)) (p : SplitPattern m d r) :
    (kept T p).card ≤ ∑ j, min (p.val.1 j).card f*a := by
  let q := f*a/d
  let u := f*a%d
  have hq : q ≤ a := Nat.le_of_mul_le_mul_left
    ((Nat.mul_div_le _ _).trans (Nat.mul_le_mul_right _ hf)) hd
  have he : d*q+u = f*a := Nat.div_add_mod _ _
  have hrem : u < r := (Nat.mod_lt _ hd).trans_le hr
  have hN : m*(f*a) ≤ r*q+u := by
    have h := hfloor
    change (m-1)*(f*a) ≤ (r-d)*q at h
    rw [Nat.sub_mul,Nat.sub_mul,one_mul] at h
    have hh := Nat.mul_le_mul_right q hr
    omega
  have h₀ := load_le T p.val.2
  have h₁ := load_upper H p.val.2 hN hrem
  rw [p.property.2,zero_add] at h₀ h₁
  rw [kept_card]
  exact group_charge (c := fun j => (p.val.1 j).card)
    (fun j => by simpa [pieces] using card_le_univ (p.val.1 j)) he.le hq _ h₀ h₁

theorem high_staggered {K : Type} [Field K] [Fintype K] {x : K}
    (hx : Good K f (m*d) x) (hm : 0 < m) (hd : 0 < d) (hf : f ≤ d)
    (hr : m*d ≤ r) (hfloor : (m-1)*(f*a) ≤ (r-d)*(f*a/d))
    (hq : 2*Fintype.card (SplitPattern m d r) + 2 < Fintype.card K) :
    ∃ (R : Cover a (pieces m a)) (T : Finset (Packet r a)), Balanced T (m*(f*a)) ∧
      Staggered R x d f T := by
  have hn : m*(f*a) ≤ r*a := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hf).trans hr)
  obtain ⟨T,H⟩ := balanced ((Nat.mul_pos hm hd).trans_le hr) hn
  obtain ⟨R⟩ := cover_exists (y := pieces m a) (fun _ => le_rfl) (by
    simpa [pieces] using Nat.le_mul_of_pos_left a hm)
  refine ⟨R,T,H,staggered R hx hm hf T 0 hq ?_ ?_ ?_⟩
  · rw [H.1]; exact Nat.le_mul_of_pos_left _ hm
  · rw [H.1]; simp [pieces]
  intro p
  have hl := high_load H hd hf ((Nat.le_mul_of_pos_left _ hm).trans hr) hfloor p
  have hs := kept_sum T p
  have he (n : ℕ) : (n-min n f)*a+min n f*a = n*a := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (min_le_left _ _)]
  have hsum := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => he (p.val.1 i).card)
  rw [sum_add_distrib] at hsum
  rw [sum_mul] at hs
  simp only [pieces,zero_add]
  omega

end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {r a m d f h : ℕ}

theorem balance_denominator (hr : 0 < r) {s : ℕ} (h : (r+s)/Nat.gcd r s ∣ a) :
    ∃ b : ℕ, (r+s)*b = r*a ∧ b ≤ a := by
  obtain ⟨c,rfl⟩ := h
  let g := Nat.gcd r s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hr
  have hdiv : g ∣ r+s := dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have he : (r+s)*(r/g*c) = r*((r+s)/g*c) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_left_comm g,Nat.mul_left_comm g r,← Nat.mul_assoc g,
      ← Nat.mul_assoc g,Nat.mul_div_cancel' hdiv,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    ring
  refine ⟨_,he,?_⟩
  exact Nat.mul_le_mul_right c (Nat.div_le_div_right (Nat.le_add_right r s))

theorem min_sum_bound {c : Fin m → ℕ} (h : f ≤ ∑ j, c j) :
    f ≤ ∑ j, min (c j) f := by
  by_cases hh : ∃ j, f ≤ c j
  · obtain ⟨j,hj⟩ := hh
    have he := single_le_sum (f := fun i => min (c i) f) (fun _ _ => Nat.zero_le _)
      (mem_univ j)
    rwa [min_eq_right hj] at he
  push Not at hh
  simpa only [min_eq_left (hh _).le] using h

theorem low_load (hm : 0 < m) (hr : 0 < r) (ha : h ≤ a)
    (he : (r+(m-1)*f)*h = r*a) {T : Finset (Packet r a)}
    (H : Balanced T (m*(f*h))) (p : SplitPattern m d r) :
    (∑ j, ((p.val.1 j).card-min (p.val.1 j).card f)*h) ≤ (kept Tᶜ p).card := by
  let e := ∑ j, (p.val.1 j).card
  by_cases hs : e ≤ f
  · have hsm (j) : (p.val.1 j).card ≤ f :=
      (single_le_sum (fun i _ => Nat.zero_le (p.val.1 i).card) (mem_univ j)).trans hs
    simp [min_eq_left (hsm _)]
  have hf := min_sum_bound (c := fun i => (p.val.1 i).card) (le_of_not_ge hs)
  have heq : m*(f*h) = r*(a-h)+f*h := by
    rw [Nat.add_mul,Nat.mul_assoc (m-1)] at he
    rw [Nat.mul_sub]
    have hx := Nat.mul_le_mul_left r ha
    have hh := congrArg (· * (f*h)) (Nat.sub_add_cancel (show 1 ≤ m from hm))
    rw [Nat.add_mul,one_mul] at hh
    omega
  have hq : a-h ≤ m*(f*h)/r :=
    (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.mul_comm,heq]; exact Nat.le_add_right _ _)
  have h₁ := (H.2 p.val.2ᶜ).1
  have h₂ := load_compl T p.val.2
  rw [H.1] at h₂
  have h₃ := (Nat.mul_le_mul_left _ hq).trans h₁
  have hc : (p.val.2ᶜ.card+e)*(a-h) = r*(a-h) := by
    rw [show e = p.val.2.card by rw [p.property.2,zero_add]]
    simp
  rw [add_mul] at hc
  have hload : (kept T p).card ≤ e*(a-h)+f*h := by
    rw [kept_card]
    change load T p.val.2 ≤ _
    omega
  have hsum := kept_sum T p
  change _ = e*a at hsum
  have hw : (∑ j, ((p.val.1 j).card-min (p.val.1 j).card f)*h) +
      (∑ j, min (p.val.1 j).card f)*h = e*h := by
    rw [← sum_mul,← Nat.add_mul,← sum_add_distrib]
    simp [e]
  have hf' := Nat.mul_le_mul_right h hf
  rw [Nat.mul_sub] at hload
  have := Nat.mul_le_mul_left e ha
  omega

theorem low_staggered {K : Type} [Field K] [Fintype K] {x : K}
    (hx : Good K f (m*d) x) (hm : 0 < m) (hf : f ≤ d) (hr : f < r)
    (hdiv : (r+(m-1)*f)/Nat.gcd r ((m-1)*f) ∣ a)
    (hq : 2*Fintype.card (SplitPattern m d r) + 2 < Fintype.card K) :
    ∃ h : ℕ, (r+(m-1)*f)*h = r*a ∧ h ≤ a ∧
      ∃ (R : Cover a (pieces m h)) (T : Finset (Packet r a)), Balanced T (m*(f*h)) ∧
        Staggered R x d f T := by
  have hr' := (Nat.zero_le f).trans_lt hr
  obtain ⟨h,he,ha⟩ := balance_denominator hr' hdiv
  have hN : m*(f*h) ≤ r*a := by
    rw [← he,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have hx := congrArg (· * f) (Nat.sub_add_cancel (show 1 ≤ m from hm))
    rw [add_mul,one_mul] at hx
    omega
  have hh : a ≤ m*h := by
    apply Nat.le_of_mul_le_mul_left _ hr'
    rw [← he,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have hw := Nat.mul_le_mul_left (m-1) hr.le
    have he' := congrArg (r*·) (Nat.sub_add_cancel (show 1 ≤ m from hm))
    rw [mul_add,mul_one,Nat.mul_comm r (m-1)] at he'
    omega
  obtain ⟨T,H⟩ := balanced hr' hN
  obtain ⟨R⟩ := cover_exists (y := pieces m h) (fun _ => ha) (by simpa [pieces] using hh)
  refine ⟨h,he,ha,R,T,H,staggered R hx hm hf T 0 hq ?_ ?_ ?_⟩
  · rw [H.1,Nat.mul_left_comm m]; exact Nat.mul_le_mul_left _ hh
  · rw [H.1]; simp [pieces]
  intro p
  rw [zero_add]
  exact low_load hm hr' ha he H p

end InfoTheory.PaperProofs.MdsConvertibleCodes
