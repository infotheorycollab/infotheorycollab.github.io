module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Avoid
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

/-! Simultaneous conversion and MDS with prescribed shared, private,
and unread parity slots. E i consists of the surviving systematic
forms in pattern i. Thus dim(E i + A) - dim(E i) is the rank of A
on the erased systematic positions. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {K V ι L M N P : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] [Fintype ι] [DecidableEq L] [Fintype L] [DecidableEq M] [Fintype M]
  [DecidableEq N] [Fintype N] [DecidableEq P] [Fintype P]

def Reach (E A : Submodule K V) (x : L → V) (S : Finset L) : Prop :=
  min (finrank K (E ⊔ A : Submodule K V)) (finrank K E + S.card) ≤
    finrank K (E ⊔ rows K x S : Submodule K V)

private theorem choose_against (A W U : Submodule K V)
    (E : ι → Submodule K V) (S : ι → Finset L)
    (hq : Fintype.card ι + 2 < Fintype.card K) :
    ∃ x : L → V, (∀ l, x l ∈ A) ∧ Reach W A x univ ∧ Reach U A x univ ∧
      ∀ i, Reach (E i) A x (S i) := by
  let Z (o : Option (Option ι)) := Option.elim o W fun v => Option.elim v U E
  let T (o : Option (Option ι)) := Option.elim o univ fun v => Option.elim v univ S
  obtain ⟨x,hx,h⟩ := choose_all A Z T (by simp [Fintype.card_option]; omega)
  exact ⟨x,hx,h none,h (some none),fun i => h (some (some i))⟩

omit [Fintype K] [DecidableEq L] [DecidableEq M] in
private theorem convert_rows {W A I : Submodule K V}
    {x : L → V} {y : M → V} (hw : W ≤ A) (hi : I ≤ A)
    (hx : ∀ l, x l ∈ I) (hy : ∀ m, y m ∈ A)
    (h₀ : Reach W I x univ) (h₁ : Reach (W ⊔ rows K x univ) A y univ)
    (hc : finrank K A ≤ min (finrank K (W ⊔ I : Submodule K V))
      (finrank K W + Fintype.card L) + Fintype.card M) :
    (W ⊔ rows K x univ ⊔ rows K y univ : Submodule K V) = A := by
  have hle := sup_le hw ((rows_le univ hx).trans hi)
  apply same_dim (sup_le hle (rows_le univ hy))
  unfold Reach at h₀ h₁
  rw [card_univ] at h₀
  rw [card_univ,sup_eq_right.mpr hle] at h₁
  exact le_trans (le_min le_rfl (hc.trans (Nat.add_le_add_right h₀ _))) h₁

omit [Fintype K] [DecidableEq L] [DecidableEq M] [Fintype L] [Fintype M] in
private theorem extend_rank (E : Submodule K V) (x : L → V) (s : Finset L) :
    finrank K (E ⊔ rows K x s : Submodule K V) ≤ finrank K E + s.card :=
  (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left (rows_dim K x s) _)

omit [Fintype K] [DecidableEq L] [DecidableEq M] in
private theorem convert_bound {W A I : Submodule K V} {x : L → V} {y : M → V}
    (hx : ∀ l, x l ∈ I)
    (he : (W ⊔ rows K x univ ⊔ rows K y univ : Submodule K V) = A) :
    finrank K A ≤ min (finrank K (W ⊔ I : Submodule K V))
      (finrank K W + Fintype.card L) + Fintype.card M := by
  have hs := extend_rank W x univ
  have ht := extend_rank (W ⊔ rows K x univ) y univ
  rw [card_univ] at hs
  rw [he,card_univ] at ht
  exact ht.trans (Nat.add_le_add_right
    (le_min (mono_dim (sup_le_sup le_rfl (rows_le _ hx))) hs) _)

/-- A row count in the intersection, two private row counts, and
unread rows. These counts may vary with the survivor pattern. -/
def Hall (E I A B : Submodule K V) (s t u v : ℕ) : Prop :=
  finrank K V ≤ finrank K (E ⊔ I : Submodule K V) + t + u + v ∧
  finrank K V ≤ finrank K (E ⊔ A : Submodule K V) + u + v ∧
  finrank K V ≤ finrank K (E ⊔ B : Submodule K V) + t + v ∧
  finrank K V ≤ finrank K (E ⊔ A ⊔ B : Submodule K V) + v ∧
  finrank K V ≤ finrank K E + s + t + u + v

omit [Fintype K] [DecidableEq L] [DecidableEq M] [DecidableEq N] [DecidableEq P]
  [Fintype L] [Fintype M] [Fintype N] [Fintype P] in
private theorem hall_necessary {E I A B : Submodule K V}
    {x : L → V} {y : M → V} {z : N → V} {w : P → V}
    {S : Finset L} {T : Finset M} {U : Finset N} {D : Finset P}
    (hi : I ≤ A) (hj : I ≤ B) (hx : ∀ l, x l ∈ I) (hy : ∀ m, y m ∈ A) (hz : ∀ n, z n ∈ B)
    (he : (E ⊔ rows K x S ⊔ rows K y T ⊔ rows K z U ⊔ rows K w D : Submodule K V) = ⊤) :
    Hall E I A B S.card T.card U.card D.card := by
  let X := rows K x S
  let Y := rows K y T
  let Z := rows K z U
  have hX := rows_le S hx
  have hY := rows_le T hy
  have hZ := rows_le U hz
  have ht : finrank K V ≤ finrank K (E ⊔ X ⊔ Y ⊔ Z : Submodule K V) + D.card := by
    have h := extend_rank (E ⊔ rows K x S ⊔ rows K y T ⊔ rows K z U) w D
    rwa [he,finrank_top] at h
  have h₀ := extend_rank E x S
  have h₁ := extend_rank (E ⊔ X) y T
  have h₂ := extend_rank (E ⊔ X ⊔ Y) z U
  have h₃ := extend_rank (E ⊔ X ⊔ Z) y T
  change finrank K (E ⊔ X : Submodule K V) ≤ _ at h₀
  change finrank K (E ⊔ X ⊔ Y : Submodule K V) ≤ _ at h₁
  change finrank K (E ⊔ X ⊔ Y ⊔ Z : Submodule K V) ≤ _ at h₂
  change finrank K (E ⊔ X ⊔ Z ⊔ Y : Submodule K V) ≤ _ at h₃
  rw [sup_right_comm] at h₃
  have hx' : E ⊔ X ≤ E ⊔ I := sup_le_sup le_rfl hX
  have hy' : E ⊔ X ⊔ Y ≤ E ⊔ A :=
    sup_le (sup_le_sup le_rfl (hX.trans hi)) (hY.trans le_sup_right)
  have hz' : E ⊔ X ⊔ Z ≤ E ⊔ B :=
    sup_le (sup_le_sup le_rfl (hX.trans hj)) (hZ.trans le_sup_right)
  have h₄ := mono_dim hx'
  have h₅ := mono_dim hy'
  have h₆ := mono_dim hz'
  have h₇ := mono_dim (show E ⊔ X ⊔ Y ⊔ Z ≤ E ⊔ A ⊔ B from sup_le_sup hy' hZ)
  unfold Hall
  omega

omit [Fintype K] [DecidableEq L] [DecidableEq M] [DecidableEq N] [DecidableEq P]
  [Fintype L] [Fintype M] [Fintype N] [Fintype P] in
private theorem hall_sufficient {E I A B : Submodule K V}
    {x : L → V} {y : M → V} {z : N → V} {w : P → V}
    {S : Finset L} {T : Finset M} {U : Finset N} {D : Finset P}
    (hi : I ≤ A) (hj : I ≤ B) (hx : ∀ l, x l ∈ I)
    (h₀ : Reach E I x S)
    (h₁ : Reach (E ⊔ rows K x S) A y T)
    (h₂ : Reach (E ⊔ rows K x S ⊔ B) A y T)
    (h₃ : Reach (E ⊔ rows K x S ⊔ rows K y T) B z U)
    (h₄ : Reach (E ⊔ rows K x S ⊔ rows K y T ⊔ rows K z U) ⊤ w D)
    (h : Hall E I A B S.card T.card U.card D.card) :
    (E ⊔ rows K x S ⊔ rows K y T ⊔ rows K z U ⊔ rows K w D : Submodule K V) = ⊤ := by
  have hA : E ⊔ rows K x S ⊔ A = E ⊔ A := by
    rw [sup_assoc,sup_eq_right.mpr ((rows_le S hx).trans hi)]
  have hB : E ⊔ rows K x S ⊔ B = E ⊔ B := by
    rw [sup_assoc,sup_eq_right.mpr ((rows_le S hx).trans hj)]
  unfold Reach at *
  rw [hA] at h₁
  rw [sup_right_comm _ B A,hA,sup_right_comm _ B (rows K y T),hB] at h₂
  rw [sup_top_eq,finrank_top] at h₄
  apply same_dim le_top
  rw [finrank_top]
  unfold Hall at h
  omega

/-- Exact test for the specified architecture. For MDS patterns with
e surviving parity nodes, S,T,U,D contain respectively e times the
shared, first-only, second-only and unread slot counts. Conversion
uses all parity nodes. The field bound is independent of the spaces. -/
theorem rado (W W' A B : Submodule K V) (hW : W ≤ A) (hW' : W' ≤ B)
    (E : ι → Submodule K V) (S : ι → Finset L) (T : ι → Finset M)
    (U : ι → Finset N) (D : ι → Finset P)
    (hq : 2*Fintype.card ι + 2 < Fintype.card K) :
    (∃ (x : L → V) (y : M → V) (z : N → V) (w : P → V),
      (∀ l, x l ∈ A ⊓ B) ∧ (∀ m, y m ∈ A) ∧ (∀ n, z n ∈ B) ∧
      (W ⊔ rows K x univ ⊔ rows K y univ : Submodule K V) = A ∧
      (W' ⊔ rows K x univ ⊔ rows K z univ : Submodule K V) = B ∧
      ∀ i, (E i ⊔ rows K x (S i) ⊔ rows K y (T i) ⊔ rows K z (U i) ⊔ rows K w (D i) :
        Submodule K V) = ⊤) ↔
      (finrank K A ≤ min (finrank K (W ⊔ (A ⊓ B) : Submodule K V))
        (finrank K W + Fintype.card L) + Fintype.card M ∧
       finrank K B ≤ min (finrank K (W' ⊔ (A ⊓ B) : Submodule K V))
        (finrank K W' + Fintype.card L) + Fintype.card N ∧
       ∀ i, Hall (E i) (A ⊓ B) A B (S i).card (T i).card (U i).card (D i).card) := by
  constructor
  · rintro ⟨x,y,z,w,hx,hy,hz,he,he',h⟩
    exact ⟨convert_bound hx he,convert_bound hx he',fun i =>
      hall_necessary inf_le_left inf_le_right hx hy hz (h i)⟩
  rintro ⟨hfirst,hsecond,hall⟩
  have hq' : Fintype.card ι + 2 < Fintype.card K := by omega
  obtain ⟨x,hx,h₀,h₀',hx'⟩ := choose_against (A ⊓ B) W W' E S hq'
  let F (i : ι) := E i ⊔ rows K x (S i)
  let G : ι ⊕ ι → Submodule K V := Sum.elim F (fun i => F i ⊔ B)
  let H : ι ⊕ ι → Finset M := Sum.elim T T
  obtain ⟨y,hy,h₁,_,hy'⟩ := choose_against A (W ⊔ rows K x univ) W G H
    (by rw [Fintype.card_sum]; omega)
  let J (i : ι) := F i ⊔ rows K y (T i)
  obtain ⟨z,hz,h₂,_,hz'⟩ := choose_against B (W' ⊔ rows K x univ) W' J U hq'
  obtain ⟨w,_,hw⟩ := choose_all (⊤ : Submodule K V) (fun i => J i ⊔ rows K z (U i)) D
    (by omega)
  exact ⟨x,y,z,w,hx,hy,hz,convert_rows hW inf_le_left hx hy h₀ h₁ hfirst,
    convert_rows hW' inf_le_right hx hz h₀' h₂ hsecond,fun i =>
    hall_sufficient inf_le_left inf_le_right hx (hx' i) (hy' (.inl i)) (hy' (.inr i))
      (hz' i) (hw i) (hall i)⟩

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Two nested conversions with padding. The first profile reads
only a set of shared slots. The second profile additionally reads W
and a private set of slots. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {K V ι L N P : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] [Fintype ι] [DecidableEq L] [Fintype L]
  [DecidableEq N] [Fintype N] [DecidableEq P] [Fintype P]

theorem nested (W Q A : Submodule K V) (E : ι → Submodule K V)
    (S : ι → Finset L) (U : ι → Finset N) (D : ι → Finset P) (pad : ℕ)
    (hq : 2*Fintype.card ι + 2 < Fintype.card K)
    (ha : A ≤ W ⊔ Q) (had : finrank K A ≤ Fintype.card L)
    (hi : finrank K W + Fintype.card L ≤ finrank K (W ⊔ A : Submodule K V))
    (hroom : finrank K (W ⊔ Q : Submodule K V) + pad ≤
      finrank K W + Fintype.card L + Fintype.card N)
    (hslots : ∀ i, finrank K V ≤ finrank K (E i) + (S i).card + (U i).card + (D i).card)
    (hshared : ∀ i, finrank K V ≤
      finrank K (E i ⊔ A : Submodule K V) + (U i).card + (D i).card)
    (hfull : ∀ i, finrank K V ≤
      finrank K (E i ⊔ (W ⊔ Q) : Submodule K V) + pad + (D i).card) :
    ∃ (x : L → V) (z : N → V) (w : P → V), rows K x univ = A ∧
      Q ≤ W ⊔ rows K x univ ⊔ rows K z univ ∧
      ∀ i, (E i ⊔ rows K x (S i) ⊔ rows K z (U i) ⊔ rows K w (D i) :
        Submodule K V) = ⊤ := by
  classical
  obtain ⟨b,_,hb⟩ := choose_all (⊤ : Submodule K V) (fun i => E i ⊔ (W ⊔ Q))
    (fun _ => (univ : Finset (Fin pad))) (by omega)
  let B := W ⊔ Q ⊔ rows K b univ
  have hAB : A ≤ B := ha.trans le_sup_left
  have hW : W ≤ B := le_sup_left.trans le_sup_left
  have hB : finrank K B ≤ finrank K W + Fintype.card L + Fintype.card N := by
    have hd := rows_dim K b univ
    rw [card_univ,Fintype.card_fin] at hd
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      ((Nat.add_le_add_left hd _).trans hroom)
  have hall (i : ι) : Hall (E i) (A ⊓ B) A B (S i).card
      (∅ : Finset (Fin 0)).card (U i).card (D i).card := by
    have h : finrank K V ≤ finrank K (E i ⊔ B : Submodule K V) + (D i).card := by
      have ht := hb i
      rw [sup_top_eq,finrank_top,card_univ,Fintype.card_fin] at ht
      unfold B
      rw [← sup_assoc]
      have := hfull i
      omega
    unfold Hall
    rw [inf_eq_left.mpr hAB,card_empty,sup_assoc,sup_eq_right.mpr hAB]
    simpa using And.intro (hshared i) (And.intro (hshared i) (And.intro h (And.intro h (hslots i))))
  have test := rado (⊥ : Submodule K V) W A B bot_le hW E S
    (fun _ => (∅ : Finset (Fin 0))) U D hq
  have hnone (y : Fin 0 → V) (s : Finset (Fin 0)) : rows K y s = ⊥ := by
    exact bot_unique (rows_le s (fun i => Fin.elim0 i))
  obtain ⟨x,y,z,w,_,_,_,hx,hz,hw⟩ := test.mpr ⟨by
    rw [inf_eq_left.mpr hAB,bot_sup_eq,finrank_bot,Fintype.card_fin]; omega,by
    rw [inf_eq_left.mpr hAB,min_eq_right hi]; exact hB,hall⟩
  rw [hnone,bot_sup_eq,sup_bot_eq] at hx
  refine ⟨x,z,w,hx,?_,?_⟩
  · rw [hz]; exact le_sup_right.trans le_sup_left
  intro i
  simpa only [hnone,sup_bot_eq] using hw i

/-- Partition read slots into a prescribed total number of shared rows
and all remaining private rows. Any e surviving nodes retain at most
min(e,f)*a shared rows. -/
theorem shared_set {r a f z : ℕ} (h : f*a ≤ r*(a-z)) :
    ∃ C : Finset (Slots r 0 (a-z)), C.card = f*a := by
  obtain ⟨C,_,he⟩ := exists_subset_card_eq (s := (univ : Finset (Slots r 0 (a-z))))
    (n := f*a) (by simpa [Slots] using h)
  exact ⟨C,he⟩

theorem cut_slots {J : Type} [Fintype J] {u : J → ℕ} {r a f z : ℕ}
    (C : Finset (Slots r 0 (a-z))) (hc : C.card = f*a)
    (p : Pattern r 0 u) :
    (C.subtype (· ∈ C)).card = f*a ∧
    ((selected (a-z) p).subtype (· ∈ C)).card ≤ min (∑ j, (p.val.1 j).card) f * a ∧
    ((selected (a-z) p).subtype (· ∈ C)).card +
      ((selected (a-z) p).subtype (· ∉ C)).card = (∑ j, (p.val.1 j).card)*(a-z) := by
  have hS := selected_card (a-z) p
  rw [zero_add] at hS
  let T := selected (a-z) p
  have ha : (T.filter (· ∈ C)).card ≤ T.card := card_filter_le _ _
  have hb : (T.filter (· ∈ C)).card ≤ C.card := card_le_card
    (fun _ h => (mem_filter.mp h).2)
  simp only [card_subtype]
  refine ⟨by simpa using hc,?_,?_⟩
  · rcases le_total (∑ j, (p.val.1 j).card) f with he | he
    · rw [min_eq_left he]
      exact (ha.trans_eq hS).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    rw [min_eq_right he]
    exact hb.trans_eq hc
  · rw [card_filter_add_card_filter_not]
    exact hS

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Split each geometric parity row along a prescribed subset.
Modularity of dimension yields the two-block erasure bound. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Tie
open Finset Module

variable {K : Type} [Field K] {k f : ℕ} {x : K}

def mask (K : Type) [Field K] (T : Finset (Fin k)) :
    (Fin k → K) →ₗ[K] (Fin k → K) where
  toFun v i := if i ∈ T then v i else 0
  map_add' := by intro a b; funext i; by_cases hi : i ∈ T <;> simp [hi]
  map_smul' := by intro a b; funext i; by_cases hi : i ∈ T <;> simp [hi]

def both (A : Submodule K (Fin k → K)) (T : Finset (Fin k)) := A ⊔ A.map (mask K T)

theorem other (A : Submodule K (Fin k → K)) (T : Finset (Fin k)) :
    A.map (mask K Tᶜ) ≤ both A T := by
  rintro _ ⟨v,hv,rfl⟩
  have h : mask K Tᶜ v = v-mask K T v := by
    funext i
    by_cases hi : i ∈ T <;> simp [mask,hi]
  rw [h]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hv)
    (Submodule.mem_sup_right ⟨v,hv,rfl⟩)

theorem combine (A : Submodule K (Fin k → K)) (S T : Finset (Fin k)) :
    (known K (S ∩ T) ⊔ A) ⊓ (known K (S \ T) ⊔ A) ≤ known K S ⊔ both A T := by
  intro v hv
  obtain ⟨a,ha,b,hb,h₁⟩ := Submodule.mem_sup.mp hv.1
  obtain ⟨c,hc,d,hd,h₂⟩ := Submodule.mem_sup.mp hv.2
  let u := d+mask K T (b-d)
  refine Submodule.mem_sup.mpr ⟨v-u,?_,u,Submodule.mem_sup.mpr
    ⟨d,hd,_,⟨b-d,A.sub_mem hb hd,rfl⟩,rfl⟩,sub_add_cancel _ _⟩
  apply LinearMap.mem_ker.mpr
  funext j
  change v j.val - u j.val = 0
  by_cases hj : j.val ∈ T
  · have h : a j.val = 0 := congrFun (LinearMap.mem_ker.mp ha)
      ⟨j.val,mem_inter.mpr ⟨j.property,hj⟩⟩
    rw [← h₁]
    simp [u,mask,h,hj]
  · have h : c j.val = 0 := congrFun (LinearMap.mem_ker.mp hc)
      ⟨j.val,mem_sdiff.mpr ⟨j.property,hj⟩⟩
    rw [← h₂]
    simp [u,mask,h,hj]

abbrev checkRows (x : K) (f k : ℕ) := rows K (parity x k) (univ : Finset (Fin f))

theorem check_dim (hx : Good K f k x) (hf : f ≤ k) :
    finrank K (checkRows x f k) = f := by
  have h := parity_rank hx le_rfl univ univ
  rw [card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,min_eq_right hf] at h
  have hh := Submodule.finrank_add_le_finrank_add_finrank (known K (univ : Finset (Fin k)))
    (checkRows x f k)
  have hh' := rows_dim K (parity x k) (univ : Finset (Fin f))
  rw [card_univ,Fintype.card_fin] at hh'
  unfold checkRows at *
  omega

theorem both_dim (x : K) (f : ℕ) (T : Finset (Fin k)) :
    finrank K (both (checkRows x f k) T) ≤ 2*f := by
  have h : finrank K (checkRows x f k) ≤ f := by
    simpa using rows_dim K (parity x k) (univ : Finset (Fin f))
  apply (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
  rw [two_mul]
  exact Nat.add_le_add h ((Submodule.finrank_map_le _ _).trans h)

theorem one_rank (hx : Good K f k x) (S : Finset (Fin k)) :
    k + min S.card f ≤
      finrank K (known K S ⊔ checkRows x f k : Submodule K (Fin k → K)) + S.card := by
  have h := parity_rank hx le_rfl S univ
  rw [card_univ,Fintype.card_fin] at h
  unfold checkRows
  have := known_rank K S
  omega

theorem both_rank (hx : Good K f k x) (S T : Finset (Fin k)) :
    k + min (S ∩ T).card f + min (S \ T).card f ≤
      finrank K (known K S ⊔ both (checkRows x f k) T : Submodule K (Fin k → K)) + S.card := by
  let A := checkRows x f k
  let L := known K (S ∩ T) ⊔ A
  let R := known K (S \ T) ⊔ A
  have hL : k+min (S ∩ T).card f ≤ finrank K L + (S ∩ T).card := one_rank hx _
  have hR : k+min (S \ T).card f ≤ finrank K R + (S \ T).card := one_rank hx _
  have he := Submodule.finrank_sup_add_finrank_inf_eq L R
  have hh := Submodule.finrank_mono (show L ⊓ R ≤ known K S ⊔ both A T from combine A S T)
  have hU : finrank K (L ⊔ R : Submodule K (Fin k → K)) ≤ k := by
    simpa using (L ⊔ R : Submodule K (Fin k → K)).finrank_le
  have := card_sdiff_add_card_inter S T
  unfold A at hh
  omega

end InfoTheory.PaperProofs.MdsConvertibleCodes.Tie

/-! One initial code for the high-redundancy three-way tie. A packet
has r field symbols. Read f per parity node for the whole profile
and 2f for the unequal two-group profile. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Tie
open Finset Module

variable {K : Type} [Field K] {x : K} {k d r f : ℕ}

abbrev Wide (K : Type) (k r : ℕ) := Fin r → Fin k → K

def stack (r : ℕ) (A : Submodule K (Fin k → K)) : Submodule K (Wide K k r) :=
  block (fun _ : Fin r => A)

theorem stack_dim (r : ℕ) (A : Submodule K (Fin k → K)) :
    finrank K (stack r A) = r*finrank K A := by
  have h := block_dim (n := fun _ : Fin r => k) (fun _ => A)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h; exact h

theorem stack_sup (r : ℕ) (A B : Submodule K (Fin k → K)) :
    stack r A ⊔ stack r B = stack r (A ⊔ B) := block_sup _ _

theorem wide_dim : finrank K (Wide K k r) = r*k := by
  rw [finrank_pi_fintype]
  simp

abbrev Erasure (k r : ℕ) :=
  {p : Finset (Fin k) × Finset (Fin r) // p.1.card = p.2.card}

abbrev Read (r n : ℕ) := Fin r × Fin n
def useSlots (n : ℕ) (p : Erasure k r) : Finset (Read r n) := p.val.2 ×ˢ univ

theorem usage (n : ℕ) (p : Erasure k r) : (useSlots n p).card = p.val.1.card*n := by
  rw [useSlots,card_product,card_univ,Fintype.card_fin,p.property]

theorem scaled {e : ℕ} (hr : 2*d ≤ r) (hf : 2*f ≤ r) (he : e ≤ d) :
    e*(2*f) ≤ r*min e f := by
  rcases le_total e f with h|h
  · rw [min_eq_left h,mul_comm r]
    exact Nat.mul_le_mul_left _ hf
  rw [min_eq_right h,← mul_assoc,mul_comm e]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ he).trans hr)

def Simultaneous (x : K) (f k r : ℕ) (T : Finset (Fin k)) :=
  ∃ (a b : Read r f → Wide K k r) (c : Read r (r-2*f) → Wide K k r),
    rows K a univ = stack r (checkRows x f k) ∧
    stack r (both (checkRows x f k) T) ≤ rows K a univ ⊔ rows K b univ ∧
    ∀ p : Erasure k r,
      (stack r (known K p.val.1) ⊔ rows K a (useSlots f p) ⊔ rows K b (useSlots f p) ⊔
        rows K c (useSlots (r-2*f) p) : Submodule K (Wide K k r)) = ⊤

theorem unequal [Fintype K] (hx : Good K f (3*d) x) (hf : f ≤ d) (hr : 4*d ≤ r)
    (T : Finset (Fin (3*d))) (hT : T.card = d)
    (hq : 2*Fintype.card (Erasure (3*d) r)+2 < Fintype.card K) :
    Simultaneous x f (3*d) r T := by
  let A := checkRows x f (3*d)
  let B := both A T
  have ha : stack r A ≤ (⊥ : Submodule K (Wide K (3*d) r)) ⊔ stack r B := by
    rw [bot_sup_eq]
    exact fun v hv i => Submodule.mem_sup_left (hv i)
  have hd : finrank K (stack r A) = r*f := by rw [stack_dim,check_dim hx (by omega)]
  have hh := nested (⊥ : Submodule K (Wide K (3*d) r)) (stack r B) (stack r A)
    (fun p : Erasure (3*d) r => stack r (known K p.val.1))
    (useSlots f) (useSlots f) (useSlots (r-2*f)) 0 hq ha
  simp only [bot_sup_eq,finrank_bot,zero_add,Fintype.card_prod,Fintype.card_fin,hd,
    add_zero,usage,le_refl,forall_const] at hh
  have hu : finrank K (stack r B) ≤ r*f+r*f := by
    rw [stack_dim,← mul_add,← two_mul]
    exact Nat.mul_le_mul_left r (both_dim x f T)
  have hslots (p : Erasure (3*d) r) :
      p.val.1.card*f+p.val.1.card*f+p.val.1.card*(r-2*f) = r*p.val.1.card := by
    rw [← mul_add,← mul_add,← two_mul,Nat.add_sub_of_le (by omega),mul_comm]
  apply hh (by rw [bot_sup_eq,hd]) (by rw [bot_sup_eq]; exact hu)
  · intro p
    rw [wide_dim,stack_dim]
    have h := Nat.mul_le_mul_left r (known_rank K p.val.1)
    rw [mul_add] at h
    have := hslots p
    omega
  · intro p
    rw [wide_dim,stack_sup,stack_dim]
    have h := Nat.mul_le_mul_left r (one_rank hx p.val.1)
    rw [mul_add,mul_add] at h
    have he : p.val.1.card ≤ r := (by simpa using card_le_univ p.val.1 :
      p.val.1.card ≤ 3*d).trans (by omega)
    have hp : p.val.1.card*f ≤ r*min p.val.1.card f := by
      rcases le_total p.val.1.card f with h'|h'
      · rw [min_eq_left h',mul_comm r]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [min_eq_right h']; exact Nat.mul_le_mul_right _ he
    have := hslots p
    unfold A
    omega
  · intro p
    rw [bot_sup_eq,wide_dim,stack_sup,stack_dim]
    have h := Nat.mul_le_mul_left r (both_rank hx p.val.1 T)
    rw [mul_add,mul_add,mul_add] at h
    have hp := scaled (d := d) (f := f) (r := r) (by omega) (by omega)
      ((card_le_card (inter_subset_right (s₁ := p.val.1))).trans_eq hT)
    have he : (p.val.1 \ T).card ≤ 2*d := by
      have ht := card_le_card (show p.val.1 \ T ⊆ Tᶜ from
        fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2)
      rw [card_compl,Fintype.card_fin,hT] at ht
      omega
    have hp' := scaled (d := 2*d) (f := f) (r := r) (by omega) (by omega) he
    have hs := congrArg (·*f) (card_sdiff_add_card_inter p.val.1 T)
    rw [add_mul] at hs
    rw [mul_left_comm] at hp hp'
    have := hslots p
    unfold B A
    omega

end InfoTheory.PaperProofs.MdsConvertibleCodes.Tie

/-! Test the Rado criterion over the original field. Extension of
scalars commutes with intersections by modularity of dimension. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module
open scoped TensorProduct

variable {K V ι L M N P : Type} [Field K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] [Fintype ι] [DecidableEq L] [Fintype L] [DecidableEq M] [Fintype M]
  [DecidableEq N] [Fintype N] [DecidableEq P] [Fintype P]
  (F : Type) [Field F] [Algebra K F]

omit [Module.Finite K V] in
theorem lift_dim (A : Submodule K V) : finrank F (A.baseChange F) = finrank K A := by
  rw [← (Submodule.toBaseChange.toLinearEquiv F A).finrank_eq,Module.finrank_baseChange]

theorem lift_inf (A B : Submodule K V) :
    A.baseChange F ⊓ B.baseChange F = (A ⊓ B).baseChange F := by
  apply Eq.symm
  apply same_dim (le_inf (Submodule.baseChange_mono F inf_le_left)
    (Submodule.baseChange_mono F inf_le_right))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (A.baseChange F) (B.baseChange F)
  rw [← Submodule.baseChange_sup,lift_dim,lift_dim,lift_dim] at h
  rw [lift_dim]
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

omit [Module.Finite K V] in
theorem lift_sum (A B : Submodule K V) :
    finrank F (A.baseChange F ⊔ B.baseChange F : Submodule F (F ⊗[K] V)) =
      finrank K (A ⊔ B : Submodule K V) := by
  rw [← Submodule.baseChange_sup,lift_dim]

theorem lift_shared (E A B : Submodule K V) :
    finrank F (E.baseChange F ⊔ (A.baseChange F ⊓ B.baseChange F) : Submodule F (F ⊗[K] V)) =
      finrank K (E ⊔ A ⊓ B : Submodule K V) := by
  rw [lift_inf,lift_sum]

omit [Module.Finite K V] in
theorem lift_three (E A B : Submodule K V) :
    finrank F (E.baseChange F ⊔ A.baseChange F ⊔ B.baseChange F : Submodule F (F ⊗[K] V)) =
      finrank K (E ⊔ A ⊔ B : Submodule K V) := by
  rw [← Submodule.baseChange_sup,lift_sum]

def Test (W W' A B : Submodule K V) (E : ι → Submodule K V)
    (S : ι → Finset L) (T : ι → Finset M) (U : ι → Finset N) (D : ι → Finset P) :=
    finrank K A ≤ min (finrank K (W ⊔ (A ⊓ B) : Submodule K V))
      (finrank K W + Fintype.card L) + Fintype.card M ∧
    finrank K B ≤ min (finrank K (W' ⊔ (A ⊓ B) : Submodule K V))
      (finrank K W' + Fintype.card L) + Fintype.card N ∧
    ∀ i, Hall (E i) (A ⊓ B) A B (S i).card (T i).card (U i).card (D i).card

def Witness (W W' A B : Submodule K V) (E : ι → Submodule K V)
    (S : ι → Finset L) (T : ι → Finset M) (U : ι → Finset N) (D : ι → Finset P) :=
  ∃ (x : L → V) (y : M → V) (z : N → V) (w : P → V),
    (∀ l, x l ∈ A ⊓ B) ∧ (∀ m, y m ∈ A) ∧ (∀ n, z n ∈ B) ∧
    (W ⊔ rows K x univ ⊔ rows K y univ : Submodule K V) = A ∧
    (W' ⊔ rows K x univ ⊔ rows K z univ : Submodule K V) = B ∧
    ∀ i, (E i ⊔ rows K x (S i) ⊔ rows K y (T i) ⊔ rows K z (U i) ⊔ rows K w (D i) :
      Submodule K V) = ⊤

theorem extension_test [Fintype F] (W W' A B : Submodule K V) (hW : W ≤ A) (hW' : W' ≤ B)
    (E : ι → Submodule K V) (S : ι → Finset L) (T : ι → Finset M)
    (U : ι → Finset N) (D : ι → Finset P)
    (hq : 2*Fintype.card ι + 2 < Fintype.card F) :
    Witness (W.baseChange F) (W'.baseChange F) (A.baseChange F) (B.baseChange F)
      (fun i => (E i).baseChange F) S T U D ↔ Test W W' A B E S T U D := by
  unfold Witness Test
  rw [rado _ _ _ _ (Submodule.baseChange_mono F hW) (Submodule.baseChange_mono F hW')
    (fun i => (E i).baseChange F) S T U D hq]
  simp only [Hall,lift_shared,lift_three,lift_sum,lift_dim,Module.finrank_baseChange]

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Uniform shared/private slots and the quotient-rank tests of the
two-profile theorem. E records surviving systematic forms. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module Tie

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  {k r a s b c : ℕ}

def quotient (E A : Submodule K V) :=
  finrank K (E ⊔ A : Submodule K V) - finrank K E

def convertTest (r s b : ℕ) (W A I : Submodule K V) :=
  quotient W A ≤ min (r*s) (quotient W I) + r*(b-s)

def rankTest (s b c : ℕ) (E A B : Submodule K V) (e : ℕ) :=
  e*s ≤ quotient E (A ⊓ B) ∧ e*b ≤ quotient E A ∧ e*c ≤ quotient E B ∧
    e*(b+c-s) ≤ quotient E (A ⊔ B)

theorem convert_iff (r s b : ℕ) (W A I : Submodule K V) (hw : W ≤ A) :
    convertTest r s b W A I ↔
      finrank K A ≤ min (finrank K (W ⊔ I : Submodule K V)) (finrank K W+r*s) + r*(b-s) := by
  unfold convertTest quotient
  rw [sup_eq_right.mpr hw]
  have := Submodule.finrank_mono hw
  have := Submodule.finrank_mono (show W ≤ W ⊔ I from le_sup_left)
  omega

theorem hall_iff (hs : s ≤ b) (ht : s ≤ c) (hu : b+c-s ≤ a)
    (E A B : Submodule K V) (e : ℕ)
    (he : finrank K E+e*a = finrank K V) :
    Hall E (A ⊓ B) A B (e*s) (e*(b-s)) (e*(c-s)) (e*(a-(b+c-s))) ↔ rankTest s b c E A B e := by
  have add₁ : e*s+e*(b-s) = e*b := by rw [← mul_add,Nat.add_sub_of_le hs]
  have add₂ : e*s+e*(c-s) = e*c := by rw [← mul_add,Nat.add_sub_of_le ht]
  have add₃ : e*b+e*(c-s) = e*(b+c-s) := by rw [← mul_add,Nat.add_sub_assoc ht]
  have add₄ : e*(b+c-s)+e*(a-(b+c-s)) = e*a := by rw [← mul_add,Nat.add_sub_of_le hu]
  unfold Hall rankTest quotient
  rw [← sup_assoc]
  have hh (Q : Submodule K V) := Submodule.finrank_mono (show E ≤ E ⊔ Q from le_sup_left)
  have := hh (A ⊓ B)
  have := hh A
  have := hh B
  have h := hh (A ⊔ B)
  rw [← sup_assoc] at h
  omega

theorem two_profiles (F : Type) [Field F] [Algebra K F] [Fintype F]
    (hs : s ≤ b) (ht : s ≤ c) (hu : b+c-s ≤ a)
    (W W' A B : Submodule K V) (hW : W ≤ A) (hW' : W' ≤ B)
    (E : Finset (Fin k) → Submodule K V) (he : ∀ Y, finrank K (E Y)+Y.card*a = finrank K V)
    (hq : 2*Fintype.card (Erasure k r) + 2 < Fintype.card F) :
    Witness (W.baseChange F) (W'.baseChange F) (A.baseChange F) (B.baseChange F)
      (fun p : Erasure k r => (E p.val.1).baseChange F)
      (useSlots s) (useSlots (b-s)) (useSlots (c-s)) (useSlots (a-(b+c-s))) ↔
      convertTest r s b W A (A ⊓ B) ∧ convertTest r s c W' B (A ⊓ B) ∧
      ∀ Y : Finset (Fin k), 0 < Y.card → Y.card ≤ r → rankTest s b c (E Y) A B Y.card := by
  rw [extension_test F W W' A B hW hW' (fun p : Erasure k r => E p.val.1)
    (useSlots s) (useSlots (b-s)) (useSlots (c-s)) (useSlots (a-(b+c-s))) hq,
    convert_iff _ _ _ _ _ _ hW,convert_iff _ _ _ _ _ _ hW']
  unfold Test
  simp only [Read,Fintype.card_prod,Fintype.card_fin,usage,and_congr_right_iff]
  intro _ _
  constructor
  · intro h Y _ hY
    obtain ⟨T,_,hc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin r))) (n := Y.card)
      (by simpa using hY)
    exact (hall_iff hs ht hu _ _ _ _ (he Y)).mp (h ⟨(Y,T),hc.symm⟩)
  intro h p
  apply (hall_iff hs ht hu _ _ _ _ (he p.val.1)).mpr
  rcases eq_zero_or_pos p.val.1.card with h0|h0
  · simp [rankTest,h0]
  exact h _ h0 (p.property.trans_le (by simpa using card_le_univ p.val.2))

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Direct reads from three profiles. Pairwise counting is enough:
the stored vectors need not even be linearly independent. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {K V L : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [DecidableEq L] {Q W B C : Submodule K V} {x : L → V} {S T U : Finset L}

omit [DecidableEq L] [Module.Finite K V] in
theorem rows_mono (K : Type) [Field K] [Module K V] (x : L → V) (h : S ⊆ T) :
    rows K x S ≤ rows K x T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,hl,rfl⟩
  exact Submodule.subset_span ⟨l,h hl,rfl⟩

theorem direct_pair (h : Disjoint Q B)
    (hq : Q ≤ W ⊔ rows K x S) (hb : B ≤ rows K x T) :
    finrank K Q + finrank K B ≤ finrank K W + (S ∪ T).card := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq Q B
  rw [h.eq_bot,finrank_bot,add_zero] at e
  rw [← e]
  have hinc : Q ⊔ B ≤ W ⊔ rows K x (S ∪ T) := sup_le
    (hq.trans (sup_le_sup_left (rows_mono K x subset_union_left) W))
    (hb.trans ((rows_mono K x subset_union_right).trans le_sup_right))
  exact (Submodule.finrank_mono hinc).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_left (rows_dim K x _) _))

theorem direct_bound [Fintype L] (hq : Q ≤ W ⊔ rows K x S)
    (hb : B ≤ rows K x T) (hc : C ≤ rows K x U)
    (h₁ : Disjoint Q B) (h₂ : Disjoint Q C) (h₃ : Disjoint B C) :
    2*(finrank K Q+finrank K B+finrank K C) ≤
      2*finrank K W + S.card + T.card + U.card + Fintype.card L := by
  have hst := direct_pair h₁ hq hb
  have hsu := direct_pair h₂ hq hc
  have htu := direct_pair (W := ⊥) h₃ (le_sup_of_le_right hb) hc
  rw [finrank_bot] at htu
  have ht := card_union_add_card_inter S T
  have hu := card_union_add_card_inter S U
  have hv := card_union_add_card_inter S (T ∪ U)
  have hw : (S ∩ (T ∪ U)).card ≤ (S ∩ T).card+(S ∩ U).card := by
    rw [inter_union_distrib_left]
    exact card_union_le _ _
  have hh := card_le_univ (S ∪ (T ∪ U))
  omega

theorem direct_456 [Fintype L] (hq : Q ≤ W ⊔ rows K x S)
    (hb : B ≤ rows K x T) (hc : C ≤ rows K x U)
    (h₁ : Disjoint Q B) (h₂ : Disjoint Q C) (h₃ : Disjoint B C)
    (hs : S.card = 126) (ht : T.card = 132) (hu : U.card = 198)
    (hw : finrank K W ≤ 24) (hA : finrank K Q = 150)
    (hB : finrank K B = 132) (hC : finrank K C = 198) : 456 ≤ Fintype.card L := by
  have := direct_bound hq hb hc h₁ h₂ h₃
  omega

theorem direct_420 [Fintype L] (hq : Q ≤ W ⊔ rows K x S)
    (hb : B ≤ rows K x T) (hc : C ≤ rows K x U)
    (h₁ : Disjoint Q B) (h₂ : Disjoint Q C) (h₃ : Disjoint B C)
    (hs : S.card = 126) (ht : T.card = 132) (hu : U.card = 198)
    (hw : finrank K W ≤ 24) (hA : finrank K Q = 132)
    (hB : finrank K B = 132) (hC : finrank K C = 198) : 420 ≤ Fintype.card L := by
  have := direct_bound hq hb hc h₁ h₂ h₃
  omega

end InfoTheory.PaperProofs.MdsConvertibleCodes
