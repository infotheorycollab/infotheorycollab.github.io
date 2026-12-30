module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Normal

/-! Counting reserved words, including the single-axis low words as
translates of the zero leader, in every coset of the normalized check. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
    {F : V K 31 →ₗ[K] V K 5} {P : V K 31 →ₗ[K] V K 9}
    {H : V K 9 →ₗ[K] V K 5} {x : V K 5 → V K 31}

def translated (P : V K 31 →ₗ[K] V K 9) (H : V K 9 →ₗ[K] V K 5)
    (x : V K 5 → V K 31) (s : V K 5) (i : Fin 9) :=
  P (x (s - H (axis i))) + axis i

def active (H : V K 9 →ₗ[K] V K 5) (s : V K 5) :=
  univ.filter fun i => s = 0 ∨ H (axis i) ≠ 0

def twos (H : V K 9 →ₗ[K] V K 5) (s : V K 5) :=
  (fiber9 H s).filter fun w => hammingNorm w = 2

def slots (P : V K 31 →ₗ[K] V K 9) (H : V K 9 →ₗ[K] V K 5)
    (x : V K 5 → V K 31) (s : V K 5) :=
  fiber9 H s \ (twos H s ∪ (active H s).image (translated P H x s))

def zeroColumns (H : V K 9 →ₗ[K] V K 5) :=
  (univ.filter fun i => H (axis i) = 0).card

theorem translated_inj (hq : Fintype.card K = 2) (hx : Leaders F x)
    (hp : Valid F 2 P) (H : V K 9 →ₗ[K] V K 5) (s : V K 5) :
    Function.Injective (translated P H x s) := by
  intro i j hij
  unfold translated at hij
  have h := (region_iff hq).mp hp _ _ _ (shifted_mem hx P (s-H (axis i)) i)
    (show
      P (x (s-H (axis i))) + axis i ∈ region F P (s-H (axis j)) by rw [hij];exact shifted_mem hx P _ _)
  rw [h] at hij
  exact neighbor_inj _ hij

theorem translated_not_low (hq : Fintype.card K = 2) (hx : Leaders F x)
    (hp : Valid F 2 P) (H : V K 9 →ₗ[K] V K 5) (s : V K 5) (i : Fin 9)
    (hw : hammingNorm (translated P H x s i) ≤ 2) :
    hammingNorm (translated P H x s i) = 1 := by
  have h : s-H (axis i) = 0 := (region_iff hq).mp hp _ _ _
    (shifted_mem hx P (s-H (axis i)) i)
    ⟨0,map_zero F,by rw [map_zero,hammingDist_zero_left];simpa [translated] using hw⟩
  rw [translated,h,hx.1,map_zero,zero_add,weight_axis]

theorem slot_count (hq : Fintype.card K = 2) (hx : Leaders F x) (hp : Valid F 2 P)
    (hH : H.comp P = F) (hh : Function.Surjective H) (s : V K 5) :
    (slots P H x s).card + ((twos H s).card + (active H s).card) = 16 := by
  have hd : Disjoint (twos H s) ((active H s).image (translated P H x s)) := by
    rw [disjoint_left]
    intro w hw hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have he := (mem_filter.mp hw).2
    have hh' := translated_not_low hq hx hp H s i he.le
    omega
  have hu : twos H s ∪ (active H s).image (translated P H x s) ⊆ fiber9 H s := by
    intro w hw
    rcases mem_union.mp hw with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [translated,map_add,← LinearMap.comp_apply,hH,(hx.2 _).1,sub_add_cancel]
  unfold slots
  rw [← card_image_of_injective (active H s) (translated_inj hq hx hp H s),
    ← card_union_of_disjoint hd,card_sdiff_add_card_eq_card hu,fiber_size hq hh]

theorem zero_slots (hq : Fintype.card K = 2) (hx : Leaders F x) (hp : Valid F 2 P)
    (hH : H.comp P = F) (hh : Function.Surjective H) :
    (twos H 0).card ≤ 6 := by
  have h := slot_count hq hx hp hH hh 0
  have ha : (active H 0).card = 9 := by simp [active]
  have he : 0 ∈ slots P H x 0 := by
    apply mem_sdiff.mpr
    refine ⟨by simp [fiber9],?_⟩
    intro hm
    rcases mem_union.mp hm with hm|hm
    · simp [twos] at hm
    obtain ⟨i,_,hi⟩ := mem_image.mp hm
    have hw := translated_not_low hq hx hp H 0 i (by simp [hi])
    simp [hi] at hw
  have hne := card_pos.mpr ⟨_,he⟩
  omega

theorem slot_mem (hq : Fintype.card K = 2) (hx : Leaders F x) (hp : Valid F 2 P)
    {s : V K 5} (hs : s ≠ 0) {w : V K 9} (hw : H w = s) (hm : w ∈ region F P s) :
    w ∈ slots P H x s := by
  apply mem_sdiff.mpr
  refine ⟨by simp [fiber9,hw],?_⟩
  intro hn
  rcases mem_union.mp hn with h|h
  · exact hs ((region_iff hq).mp hp _ _ _ hm ⟨0,map_zero F,by
      rw [map_zero,hammingDist_zero_left,(mem_filter.mp h).2];simp⟩)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have he := (region_iff hq).mp hp _ _ _ hm (shifted_mem hx P (s-H (axis i)) i)
  exact ((mem_filter.mp hi).2.resolve_left hs) (sub_eq_self.mp he.symm)

theorem nonzero_slots (hq : Fintype.card K = 2) (hx : Leaders F x) (hp : Valid F 2 P)
    (hH : H.comp P = F) (hh : Function.Surjective H) {s : V K 5} (hs : s ≠ 0) :
    (slots P H x s).card = 7 + zeroColumns H - (twos H s).card ∧
    1 ≤ (slots P H x s).card ∧ P (x s) ∈ slots P H x s ∧
    pairSet F P s ⊆ ↑(slots P H x s) := by
  have h := slot_count hq hx hp hH hh s
  have ha : zeroColumns H + (active H s).card = 9 := by
    unfold zeroColumns active
    simp only [hs,false_or,Ne]
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  have he := slot_mem hq hx hp hs
    (show H (P (x s)) = s by rw [← LinearMap.comp_apply,hH,(hx.2 s).1]) (leader_mem hx P s)
  refine ⟨by omega,card_pos.mpr ⟨_,he⟩,he,?_⟩
  intro w hw
  exact slot_mem hq hx hp hs (pairs_fiber hH hw) (by rw [region_nonzero hq hs];exact .inr hw)

theorem pair_slot_count (hq : Fintype.card K = 2) (H : V K 9 →ₗ[K] V K 5) (s : V K 5) :
    (twos H s).card =
      (univ.filter fun S : Finset (Fin 9) => S.card = 2 ∧ ∑ i ∈ S, H (axis i) = s).card := by
  let f (S : Finset (Fin 9)) := ∑ i ∈ S, (axis i : V K 9)
  have he (S) : supp (f S) = S := by
    ext j
    by_cases h : j ∈ S <;> simp [supp,f,Finset.sum_apply,axis,h]
  have hi : Function.Injective f := fun S T h => (he S).symm.trans ((congrArg supp h).trans (he T))
  rw [← card_image_of_injective _ hi]
  congr 1
  ext w
  simp only [twos,fiber9,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨hw,hn⟩
    have hf : f (supp w) = w := by
      funext i
      rcases binary_values hq (w i) with h|h <;> simp [f,Finset.sum_apply,axis,supp,h]
    exact ⟨supp w,⟨hn,by rw [← map_sum];exact (congrArg H hf).trans hw⟩,hf⟩
  rintro ⟨S,⟨hc,hh⟩,rfl⟩
  exact ⟨by rw [← map_sum] at hh;exact hh,show (supp (f S)).card = 2 by rw [he,hc]⟩

end InfoTheory.PaperProofs.LinearFccStructuralGaps
