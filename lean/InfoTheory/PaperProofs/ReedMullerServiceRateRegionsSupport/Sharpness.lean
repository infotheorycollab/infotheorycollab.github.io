module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Inversion
import Mathlib.Tactic.Linarith

/-!
# Tightness in the systematic surcharge inequality

The low-weight systematic basis is constructed by binary Möbius inversion.
The dual monomial supported on a fixed upper interval attains the
intersection minimum, and a routing with one double demand attains the
surcharge bound.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

def low (r m : ℕ) : Object r m ↪ Cube m := ⟨Subtype.val,Subtype.val_injective⟩

def lowGen (r m : ℕ) (i : Object r m) (x : Cube m) :=
  ∑ J : Object r m, mono i.val J.val * mono J.val x

theorem low_sys (r m : ℕ) : Systematic (lowGen r m) (low r m) := by
  intro i j
  have he : univ.filter (fun J : Cube m => J.card ≤ r ∧ J ⊆ i.val) = i.val.powerset := by
    ext J
    simp only [mem_filter,mem_univ,true_and,mem_powerset]
    exact ⟨And.right,fun h => ⟨(card_le_card h).trans i.property,h⟩⟩
  have h := standard_recovery i j
  rw [← he,← filter_filter,sum_filter] at h
  rw [sum_subtype (p := fun J : Cube m => J.card ≤ r) _ (by simp)] at h
  change (∑ J : Object r m, mono j.val J.val * mono J.val i.val) = _
  simpa [monomial,mono,mul_ite] using h

theorem low_unique {c d : Cube m → ZMod 2} (hc : Degree r c) (hd : Degree r d)
    (h : ∀ i : Object r m, c i.val = d i.val) : c = d := by
  have he : anf c = anf d := by
    funext J
    by_cases hj : r < J.card
    · rw [hc _ hj,hd _ hj]
    · exact sum_congr rfl fun x hx => h ⟨x,(card_le_card (mem_powerset.mp hx)).trans
        (le_of_not_gt hj)⟩
  funext x
  rw [← anf_involution c x,he,anf_involution]

theorem low_generates (r m : ℕ) : Generates r (lowGen r m) := by
  have deg (u : Object r m → ZMod 2) : Degree r (Word (lowGen r m) u) := by
    refine degree_sum _ (c := fun i x => u i * lowGen r m i x) fun i _ => degree_smul ?_ _
    exact (degree_iff _).mpr ⟨fun J => mono i.val J.val,rfl⟩
  intro c
  refine ⟨fun hc => ?_,?_⟩
  · refine ⟨fun i => c i.val, low_unique (deg _) hc ?_⟩
    intro i
    change Word _ _ (low r m i) = _
    simp [Word,low_sys r m i,mul_ite]
  · rintro ⟨u,rfl⟩
    exact deg _

def upperFlat (A : Cube m) := univ.filter (fun x => A ⊆ x)

theorem low_set (r m : ℕ) :
    univ.image (low r m) = univ.filter (fun x : Cube m => x.card ≤ r) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,i.property⟩
  · intro hx
    exact mem_image.mpr ⟨⟨x,(mem_filter.mp hx).2⟩,mem_univ _,rfl⟩

theorem low_sharp (hm : m ≤ 2*r) (hr : r < m) {A : Cube m} (ha : A.card = m-r-1) :
    (upperFlat A ∩ univ.image (low r m)).card = B r m := by
  let T := small Aᶜ (2*r-m+1)
  have he : upperFlat A ∩ univ.image (low r m) = T.image (fun y => A ∪ y) := by
    rw [low_set]
    ext x
    simp only [upperFlat,T,small,mem_inter,mem_filter,mem_univ,true_and,mem_image,mem_powerset]
    constructor
    · rintro ⟨hs,hx⟩
      refine ⟨x \ A,⟨?_,by rw [card_sdiff_of_subset hs];omega⟩,union_sdiff_of_subset hs⟩
      exact fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    · rintro ⟨y,hy,rfl⟩
      refine ⟨subset_union_left, (card_union_le _ _).trans ?_⟩
      have := hy.2
      omega
  have hi : Set.InjOn (fun y => A ∪ y) (T : Set (Cube m)) := by
    intro x hx y hy h
    have aux (z : Cube m) (hz : z ∈ T) : (A ∪ z) \ A = z := by
      have hh : z ⊆ Aᶜ := mem_powerset.mp (mem_filter.mp hz).1
      ext
      simp only [mem_sdiff,mem_union]
      simp only [Finset.subset_iff,mem_compl] at hh
      grind
    exact (aux x hx).symm.trans (by rw [show A ∪ x = A ∪ y from h,aux y hy])
  rw [he,card_image_of_injOn hi,card_small,card_compl,Fintype.card_fin,
    show m-A.card = r+1 by omega]
  rfl

theorem sharp_route (hm : m ≤ 2*r) (hr : r < m) {A : Cube m} (ha : A.card = m-r-1)
    {i : Object r m} (hi : A ⊆ i.val) :
    Recover (lowGen r m) i ((upperFlat A).erase i.val) ∧
    (((upperFlat A).erase i.val) ∩ univ.image (low r m)).card = B r m - 1 := by
  have hx : i.val ∈ upperFlat A := mem_filter.mpr ⟨mem_univ _,hi⟩
  constructor
  · apply (systematic_coset (low_sys r m) (low_generates r m) hr i _).mpr
    have he : (fun x => bits ((upperFlat A).erase i.val) x + bits {low r m i} x) =
        mono A := by
      funext x
      change bits _ x + bits {i.val} x = mono A x
      by_cases hh : x = i.val
      · subst x
        simp [bits,mono,hi]
      · simp [bits,mono,upperFlat,hh]
    rw [he]
    exact degree_mono ha.le
  · have h : i.val ∈ univ.image (low r m) := mem_image_of_mem _ (mem_univ i)
    rw [← low_sharp hm hr ha,show (upperFlat A).erase i.val ∩ univ.image (low r m) =
       (upperFlat A ∩ univ.image (low r m)).erase i.val by ext; simp]
    exact card_erase_of_mem (mem_inter.mpr ⟨hx,h⟩)

theorem sharp_surcharge (hm : m ≤ 2*r) (hr : r < m) :
    ∃ (i : Object r m) (R : Finset (Cube m)) (a : Object r m → ℝ),
      Recover (lowGen r m) i R ∧ i.val ∉ R ∧
      (R ∩ univ.image (low r m)).card = B r m - 1 ∧
      Serves (lowGen r m) (fun _ => 1) a ∧ a i = 2 ∧
      (∀ j, j ≠ i → a j = if j.val ∈ R then 0 else 1) ∧
      (∑ j, max (a j - 1) 0) = 1 ∧
      (∑ j, a j) + (B r m - (2:ℝ)) * (∑ j, max (a j - 1) 0) =
        (Fintype.card (Object r m) : ℝ) := by
  obtain ⟨A,_,hA⟩ := exists_subset_card_eq (show m-r-1 ≤ (univ : Cube m).card by
    rw [card_univ,Fintype.card_fin];omega)
  let i : Object r m := ⟨A,by omega⟩
  let R := (upperFlat A).erase i.val
  obtain ⟨hR,hcard⟩ := sharp_route hm hr hA (i := i) (Subset.refl _)
  have hi : i.val ∉ R := notMem_erase _ _
  let μ := cost Rᶜ 1
  let a (j : Object r m) := μ j.val + request i 1 j
  have hai : a i = 2 := by norm_num [a,μ,cost,hi,request]
  have haj (j : Object r m) (hj : j ≠ i) :
      a j = if j.val ∈ R then 0 else 1 := by
    by_cases h : j.val ∈ R <;> simp [a,μ,cost,h,request,hj]
  have hex : (∑ j, max (a j - 1) 0) = 1 := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · norm_num [hai]
    · intro j _ hj
      by_cases h : j.val ∈ R <;> simp [haj j hj,h]
  refine ⟨i,R,a,hR,hi,hcard,?_,hai,haj,hex,?_⟩
  · have hμ (x) : 0 ≤ μ x := by unfold μ cost;split <;> simp
    apply ((singleton_serves (low_sys r m) hμ).add (serve_one hR zero_le_one)).mono
    intro x
    change μ x + cost R 1 x ≤ 1
    by_cases h : x ∈ R <;> simp [μ,cost,h]
  · let S := univ.image (low r m)
    have hh : ∑ j : Object r m, μ j.val = (S \ R).card := by
      change ∑ j : Object r m, μ (low r m j) = _
      rw [← sum_image (low r m).injective.injOn]
      have he : S.filter (fun x => x ∈ Rᶜ) = S \ R := by ext; simp
      change ∑ x ∈ S, (if x ∈ Rᶜ then (1:ℝ) else 0) = _
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
    have hsize : S.card = Fintype.card (Object r m) := by
      unfold S
      rw [card_image_of_injective _ (low r m).injective,card_univ]
    have hb : 1 ≤ B r m := (show 1 ≤ r+2 by omega).trans (B_lower r m)
    have he : (S \ R).card + (B r m - 1) = Fintype.card (Object r m) := by
      rw [← hcard,← hsize,inter_comm,card_sdiff_add_card_inter]
    have hreal := congrArg (fun n : ℕ => (n:ℝ)) he
    simp only [Nat.cast_add,Nat.cast_sub hb,Nat.cast_one] at hreal
    rw [hex]
    unfold a
    rw [sum_add_distrib,hh,show (∑ j, request i 1 j) = 1 by simp [request]]
    linarith

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
