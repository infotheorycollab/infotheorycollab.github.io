module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Interpolation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Transfer
open Finset Module
variable {F I J R : Type} [Field F] [Ring R] [Algebra F R]

omit [Field F] in
theorem union_bound [DecidableEq F] {S : Finset I} {T : I → Finset F} {d : ℕ}
    (h : ∀ i ∈ S, (T i).card ≤ d) : (S.biUnion T).card ≤ S.card * d := by
  apply Finset.card_biUnion_le.trans
  simpa using sum_le_sum h

theorem choose_scale [Fintype F] [Fintype I] {d : ℕ} (T : I → Finset F)
    (h : ∀ i, (T i).card ≤ d) (hq : Fintype.card I * d + 1 < Fintype.card F) :
    ∃ z : F, z ≠ 0 ∧ ∀ i, z ∉ T i := by
  classical
  have hs := union_bound (S := univ) (fun i _ => h i)
  have h1 := card_insert_le 0 (univ.biUnion T)
  rw [card_univ] at hs
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert 0 (univ.biUnion T)).card < (univ : Finset F).card by rw [card_univ];omega)
  exact ⟨z,fun he => hz (mem_insert.mpr (.inl he)),
    fun i hi => hz (mem_insert.mpr (.inr (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)))⟩

structure Mode (I R : Type) [Ring R] where
  P : R
  Q : I → R
  w : I → ℕ
  pp : Fits P P
  qp : ∀ i, Fits (Q i) P
  qq : ∀ i, Fits (Q i) (Q i)

namespace Mode
variable (M : Mode I R)
def valid (A : I → R) := ∀ i, IsUnit (A i) ∧ Preserves (M.Q i) (A i) ∧
  ∃ D : ℕ → R, (∀ t, Fits M.P (D t)) ∧ value (A i) (M.w i) D = M.Q i

def works (A : I → R) (S : Finset I) :=
  Interp A S (∑ i ∈ S, M.w i) M.P M.Q

theorem scale [Fintype F] [FiniteDimensional F R] [Fintype I] [DecidableEq I]
    (A : I → R) (h : M.valid A) (r : I → F) (j : I) (S : Finset I) (hj : j ∉ S)
    (hs : M.works (fun i => r i • A i) S) :
    ∃ T : Finset F, T.card ≤ (∑ i ∈ S, M.w i) * finrank F R ∧
      ∀ z : F, z ≠ 0 → z ∉ T → M.works (fun i => (Function.update r j z i) • A i) (insert j S) := by
  have : Finite R := Finite.of_injective (Module.finBasis F R).equivFun
    (Module.finBasis F R).equivFun.injective
  obtain ⟨hu,hp,D,hd,he⟩ := h j
  have ha (i : I) (_ : i ∈ S) : Preserves (M.Q i) (r i • A i) := by
    intro W hW
    rw [smul_mul_assoc]
    exact ((h i).2.1 W hW).smul _
  obtain ⟨T,hT,hb⟩ := extend (F := F) hs M.pp M.qp ha (A j) hu hp D hd he
  refine ⟨T,hT,fun z hz hz' => ?_⟩
  unfold works
  rw [sum_insert hj,add_comm]
  apply hb z hz hz'
  · intro i hi
    rw [Function.update_of_ne (show i ≠ j from fun he => hj (he ▸ hi))]
  rw [Function.update_self]

theorem simultaneous [Fintype F] [FiniteDimensional F R] [Fintype I] [Fintype J]
    (A : I → R) (B : J → Mode I R) (s : ℕ)
    (h : ∀ j, (B j).valid A) (hw : ∀ j i, (B j).w i ≤ s)
    (hq : Fintype.card J * 2 ^ Fintype.card I *
      (Fintype.card I * s * finrank F R) + 1 < Fintype.card F) :
    ∃ r : I → F, (∀ i, r i ≠ 0) ∧ ∀ j S, (B j).works (fun i => r i • A i) S := by
  classical
  suffices h1 : ∀ U : Finset I, ∃ r : I → F, (∀ i, r i ≠ 0) ∧
      ∀ j S, S ⊆ U → (B j).works (fun i => r i • A i) S by
    obtain ⟨r,hr,h'⟩ := h1 univ
    exact ⟨r,hr,fun j S => h' j S (subset_univ _)⟩
  intro U
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,fun _ => one_ne_zero,?_⟩
    intro j S hS
    rw [Finset.subset_empty.mp hS]
    exact fun _ _ => ⟨0,fun _ => Fits.zero _,by simp⟩
  | @insert i U hi ih =>
    obtain ⟨r,hr,hs⟩ := ih
    have hb (p : J × Finset I) :
        ∃ T : Finset F, T.card ≤ Fintype.card I * s * finrank F R ∧
          ∀ z : F, z ≠ 0 → z ∉ T → p.2 ⊆ U →
            (B p.1).works (fun k => (Function.update r i z k) • A k) (insert i p.2) := by
      by_cases hp : p.2 ⊆ U
      · obtain ⟨T,hT,he⟩ := (B p.1).scale A (h _) r i p.2 (fun hh => hi (hp hh)) (hs _ _ hp)
        have hu : (∑ k ∈ p.2, (B p.1).w k) ≤ p.2.card * s := by
          simpa using sum_le_sum (s := p.2) (fun k _ => hw p.1 k)
        exact ⟨T,hT.trans (Nat.mul_le_mul_right _ (hu.trans (Nat.mul_le_mul_right _ (card_le_univ _)))),
          fun z hz hz' _ => he z hz hz'⟩
      exact ⟨∅,by simp,fun _ _ _ he => False.elim (hp he)⟩
    choose T hT he using hb
    obtain ⟨z,hz,hz'⟩ := choose_scale T hT (by simpa using hq)
    refine ⟨Function.update r i z,fun k => by
      by_cases he : k = i
      · simpa [he] using hz
      simpa [he] using hr k,?_⟩
    intro j S hS
    by_cases hsi : i ∈ S
    · have hsub : S.erase i ⊆ U := fun k hk => (mem_insert.mp
        (hS (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
      simpa [insert_erase hsi] using he (j,S.erase i) z hz (hz' _) hsub
    have hsub : S ⊆ U := fun k hk => (mem_insert.mp (hS hk)).resolve_left
      (fun hh => hsi (hh ▸ hk))
    apply mono (hs j S hsub)
    intro k hk
    rw [Function.update_of_ne (show k ≠ i from fun h => hsi (h ▸ hk))]

end Mode

theorem separated [Fintype F] [Fintype I] (D : Finset F)
    (hq : Fintype.card I * (D.card * 2) + 1 < Fintype.card F) :
    ∃ r : I → F, (∀ i, r i ≠ 0) ∧ ∀ i j, i ≠ j → r i / r j ∉ D := by
  classical
  suffices H : ∀ S : Finset I, ∃ r : I → F, (∀ i, r i ≠ 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i / r j ∉ D by
    obtain ⟨r,hr,hs⟩ := H univ
    exact ⟨r,hr,fun i j => hs i (mem_univ _) j (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => one_ne_zero,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨r,hr,hs⟩ := ih
    let T := fun j => D.image (· * r j) ∪ D.image (r j / ·)
    have hT (j : I) : (T j).card ≤ D.card * 2 := by
      rw [mul_two]
      exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    obtain ⟨z,hz,he⟩ := choose_scale T hT hq
    refine ⟨Function.update r i z,?_,?_⟩
    · intro k
      by_cases hk : k = i
      · simpa [hk] using hz
      simpa [hk] using hr k
    intro k hk l hl hkl h
    rcases mem_insert.mp hk with rfl|hk
    · rw [Function.update_self,Function.update_of_ne hkl.symm] at h
      exact he l (mem_union_left _ (mem_image.mpr ⟨_,h,div_mul_cancel₀ _ (hr l)⟩))
    have hki : k ≠ i := fun he => hi (he ▸ hk)
    rw [Function.update_of_ne hki] at h
    rcases mem_insert.mp hl with rfl|hl
    · rw [Function.update_self] at h
      exact he k (mem_union_right _ (mem_image.mpr ⟨_,h,div_div_cancel₀ (hr k)⟩))
    rw [Function.update_of_ne (show l ≠ i from fun he => hi (he ▸ hl))] at h
    exact hs k hk l hl hkl h

