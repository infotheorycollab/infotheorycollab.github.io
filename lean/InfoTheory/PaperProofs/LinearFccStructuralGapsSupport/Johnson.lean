module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Certificates

/-! Integer Johnson recursion on set systems and weight-six words. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {n d : ℕ} {K : Type} [Field K] [DecidableEq K] [Fintype K]

def johnson : ℕ → ℕ → ℕ
  | 0,m => m/3
  | d+1,m => m * johnson d (m-1) / (d+4)

theorem count_incidence {P : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (ht : ∀ A ∈ P, A ⊆ T) (hc : ∀ A ∈ P, A.card = d) :
    ∑ i ∈ T, (P.filter fun A => i ∈ A).card = P.card*d := by
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ P, d := by
      apply sum_congr rfl
      intro A ha
      rw [← card_filter,show T.filter (fun i => i ∈ A) = A by
        ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => ht A ha h),hc A ha]
    _ = _ := by simp

theorem johnson_bound (d : ℕ) {P : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (ht : ∀ A ∈ P, A ⊆ T) (hc : ∀ A ∈ P, A.card = d+3)
    (hd : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card ≤ d) : P.card ≤ johnson d T.card := by
  induction d generalizing P T with
  | zero =>
    have h (i : Fin n) : (P.filter fun A => i ∈ A).card ≤ 1 := by
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨hA,hi⟩ := mem_filter.mp ha
      obtain ⟨hB,hj⟩ := mem_filter.mp hb
      by_contra hn
      exact (Nat.not_lt_of_ge (hd A hA B hB hn)) (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩)
    rw [johnson,Nat.le_div_iff_mul_le (by decide),← count_incidence ht hc]
    simpa using sum_le_sum (s := T) (fun i _ => h i)
  | succ d ih =>
    have h (i : Fin n) (hi : i ∈ T) :
        (P.filter fun A => i ∈ A).card ≤ johnson d (T.card-1) := by
      let R := P.filter fun A => i ∈ A
      have he (A) (h : A ∈ R) : insert i (A.erase i) = A :=
        insert_erase (mem_filter.mp h).2
      have hin : Set.InjOn (fun A => A.erase i) (R : Set (Finset (Fin n))) :=
        fun A ha B hb hab => (he A ha).symm.trans ((congrArg (insert i) hab).trans (he B hb))
      rw [←card_erase_of_mem hi]
      change R.card ≤ _
      rw [←card_image_of_injOn hin]
      apply ih
      · intro A ha
        obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
        exact erase_subset_erase _ (ht _ (mem_filter.mp hA).1)
      · intro A ha
        obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
        rw [card_erase_of_mem (mem_filter.mp hA).2,hc A (mem_filter.mp hA).1]
        omega
      intro A ha B hb hn
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
      have hab := hd _ (mem_filter.mp hA).1 _ (mem_filter.mp hB).1
        (fun he => hn (by rw [he]))
      have heq : (A.erase i) ∩ (B.erase i) = (A ∩ B).erase i := by ext;simp;tauto
      rw [heq,card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hA).2,(mem_filter.mp hB).2⟩)]
      omega
    have hh := sum_le_sum h
    rw [count_incidence ht hc,sum_const,smul_eq_mul] at hh
    rw [johnson,Nat.le_div_iff_mul_le (by omega)]
    exact hh

def supp (x : V K n) := univ.filter fun i => x i ≠ 0

theorem binary_support (hq : Fintype.card K = 2) (x y : V K n) :
    hammingDist x y + 2*(supp x ∩ supp y).card = hammingNorm x + hammingNorm y := by
  have hh : supp x ∩ supp y = univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0 := by ext;simp [supp]
  rw [dist_sum,hh,hammingNorm,hammingNorm,card_filter,card_filter,card_filter,mul_sum,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases binary_values hq (x i) with hx|hx <;>
    rcases binary_values hq (y i) with hy|hy <;> simp [hx,hy]

theorem six_bound (hq : Fintype.card K = 2) {P : Finset (V K n)} (hp : Packing 3 P) :
    (P.filter fun x => hammingNorm x = 6).card ≤ johnson 3 n := by
  let R := P.filter fun x => hammingNorm x = 6
  have h₁ (x) (hx : x ∈ R) : (supp x).card = 6 := (mem_filter.mp hx).2
  have h₂ (x) (hx : x ∈ R) (y) (hy : y ∈ R) (hne : x ≠ y) :
      (supp x ∩ supp y).card ≤ 3 := by
    have he := binary_support hq x y
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at he
    have := hp.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
    omega
  have hi : Set.InjOn supp (R : Set (V K n)) := by
    intro x hx y hy he
    by_contra hn
    have h := h₂ x hx y hy hn
    rw [he,inter_self,h₁ y hy] at h
    omega
  have h : (R.image supp).card ≤ johnson 3 (univ : Finset (Fin n)).card := by
    apply johnson_bound _ (fun _ _ => subset_univ _)
    · intro A ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact h₁ x hx
    intro A ha B hb hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact h₂ _ hx _ hy (fun he => hn (by rw [he]))
  rwa [card_image_of_injOn hi,card_univ,Fintype.card_fin] at h

theorem lift_packing (hq : Fintype.card K = 2) {P : Finset (V K n)} (hp : Packing 3 P) :
    ∃ C : Finset (V K (n+1)), EvenCode C 6 ∧ 0 ∈ C ∧ C.card = P.card+1 ∧
      ((C.erase 0).filter fun y => hammingNorm y = 6).card ≤ johnson 3 n := by
  let g := extendBit K n
  have hsep : ∀ x ∈ insert 0 P, ∀ y ∈ insert 0 P, x ≠ y → 5 ≤ hammingDist x y := by
    intro x hx y hy hn
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · contradiction
    · rw [hammingDist_zero_left];exact le_trans (by decide) (hp.1 _ hy)
    · rw [hammingDist_zero_right];exact le_trans (by decide) (hp.1 _ hx)
    exact hp.2 _ hx _ hy hn
  have hi : Function.Injective g := by
    intro x y he
    have h := join_dist (LinearMap.id : V K n →ₗ[K] _) (LinearMap.pi
      (fun _ : Fin 1 => ∑ i,LinearMap.proj i)) x y
    change hammingDist (g x) (g y) = hammingDist x y + _ at h
    rw [he,hammingDist_self] at h
    exact hammingDist_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right h.symm)
  let C := (insert 0 P).image g
  have hz : (0:V K n) ∉ P := by intro h;have := hp.1 _ h;simp at this
  refine ⟨C,?_,mem_image.mpr ⟨0,mem_insert_self _ _,map_zero _⟩,?_,?_⟩
  · intro x hx y hy hn
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    exact ⟨bit_distance (a := 2) hq (hsep _ hx' _ hy' (hi.ne_iff.mp hn)),extend_even hq _ _⟩
  · exact (card_image_of_injective _ hi).trans (card_insert_of_notMem hz)
  have hh : ((C.erase 0).filter fun y => hammingNorm y = 6) ⊆
      (P.filter fun y => hammingNorm y = 6).image g := by
    intro y hy
    obtain ⟨hy,hw⟩ := mem_filter.mp hy
    obtain ⟨hn,hc⟩ := mem_erase.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    have hx' := (mem_insert.mp hx).resolve_left (fun he => hn (he ▸ map_zero g))
    have h := join_dist (LinearMap.id : V K n →ₗ[K] _) (LinearMap.pi
      (fun _ : Fin 1 => ∑ i,LinearMap.proj i)) x 0
    change hammingDist (g x) (g 0) = hammingDist x 0 + _ at h
    rw [map_zero,hammingDist_zero_right,hammingDist_zero_right,hw] at h
    have := hp.1 _ hx'
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx',by omega⟩,rfl⟩
  exact (card_le_card hh).trans (card_image_le.trans (six_bound hq hp))

theorem packing_limit {m : ℕ} (_hq : Fintype.card K = 2)
    (h : ∀ P : Finset (V K n), Packing 3 P → P.card = m → False) :
    packingNumber K n 3 ≤ m-1 := by
  classical
  unfold packingNumber
  apply Finset.sup_le
  intro P hp
  have hh := (mem_filter.mp hp).2
  by_contra! hn
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (show m ≤ P.card by omega)
  exact h T ⟨fun _ hx => hh.1 _ (hT hx),
    fun _ hx _ hy => hh.2 _ (hT hx) _ (hT hy)⟩ hc

theorem pack_13 (hq : Fintype.card K = 2) : packingNumber K 13 3 ≤ 62 := by
  apply packing_limit (m := 63) hq
  intro P hp h
  obtain ⟨C,hc,hz,hn,hj⟩ := lift_packing hq hp
  have hs := six_count hq hc hz (cs := cert14) (b := 10) (a := 16) (c := 23)
    (by unfold PositivePair;decide) (by unfold BoundTable;decide)
    (by rw [hn,h];decide) (by unfold RowTable;decide)
  rw [hn,h,show pairValue true 14 0 cert14 = 777 by decide] at hs
  change ((C.erase 0).filter _).card ≤ 41 at hj
  omega

theorem pack_14 (hq : Fintype.card K = 2) : packingNumber K 14 3 ≤ 126 := by
  apply packing_limit (m := 127) hq
  intro P hp h
  obtain ⟨C,hc,hz,hn,hj⟩ := lift_packing hq hp
  have hs := six_count hq hc hz (cs := cert15) (b := 5) (a := 16) (c := 15)
    (by unfold PositivePair;decide) (by unfold BoundTable;decide)
    (by rw [hn,h];decide) (by unfold RowTable;decide)
  rw [hn,h,show pairValue true 15 0 cert15 = 785 by decide] at hs
  change ((C.erase 0).filter _).card ≤ 53 at hj
  omega

theorem pack_15 (hq : Fintype.card K = 2) : packingNumber K 15 3 ≤ 254 := by
  apply packing_limit (m := 255) hq
  intro P hp h
  obtain ⟨C,hc,hz,hn,hj⟩ := lift_packing hq hp
  have hs := six_count hq hc hz (cs := cert16) (b := 400) (a := 1280) (c := 1100)
    (by unfold PositivePair;decide) (by unfold BoundTable;decide)
    (by rw [hn,h];decide) (by unfold RowTable;decide)
  rw [hn,h,show pairValue true 16 0 cert16 = 137140 by decide] at hs
  change ((C.erase 0).filter _).card ≤ 90 at hj
  omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
