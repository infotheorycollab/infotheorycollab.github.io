module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Relative

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Module

variable {F I : Type*} [Field F] [Fintype I]

def schur (A B : Code F I) (π : Equiv.Perm I) : Code F I :=
  Submodule.span F {w | ∃ x ∈ A, ∃ y ∈ B, w = fun i => x (π i)*y i}

theorem schur_dual (A B : Code F I) (π : Equiv.Perm I) (r : I → F) :
    r ∈ perp (schur A (perp B) π) ↔
    ∀ x ∈ A, (fun i => r i*x (π i)) ∈ B := by
  have hid : ∀ x y : I → F, (fun i => x (π i)*y i) ⬝ᵥ r = y ⬝ᵥ (fun i => r i*x (π i)) := by
    intro x y
    apply sum_congr rfl
    intro i _
    ring
  constructor
  · intro h x hx
    rw [← dual_dual B,mem_dual]
    intro y hy
    rw [← hid]
    exact mem_dual.mp h _ (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)
  · intro h
    apply mem_dual.mpr
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hw
      rw [hid]
      exact mem_dual.mp (show (fun i => r i*x (π i)) ∈ perp (perp B) by rw [dual_dual]; exact h x hx) _ hy
    | zero => exact zero_dotProduct _
    | add x y _ _ h1 h2 => rw [add_dotProduct,h1,h2,add_zero]
    | smul a x _ h1 => rw [smul_dotProduct,h1,smul_zero]

omit [Fintype I] in
theorem avoid [Fintype F] (K : Code F I) (hk : ∀ i, ∃ x ∈ K, x i ≠ 0)
    (T : Finset I) (ht : T.card ≤ Fintype.card F) : ∃ x ∈ K, ∀ i ∈ T, x i ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0,K.zero_mem,by simp⟩
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at ht
    obtain ⟨x,hx,hx'⟩ := ih (by omega)
    by_cases ht' : x i = 0
    · obtain ⟨y,hy,hy'⟩ := hk i
      let U := T.image fun j => -(y j)/x j
      obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
        (show U.card < (univ : Finset F).card by
          rw [card_univ]
          exact card_image_le.trans_lt ht)
      refine ⟨y+a • x,K.add_mem hy (K.smul_mem _ hx),?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa [ht'] using hy'
      intro he
      have hh : y j+a*x j = 0 := he
      exact ha (mem_image.mpr ⟨j,hj, (div_eq_iff (hx' j hj)).mpr (eq_neg_of_add_eq_zero_right hh).symm⟩)
    exact ⟨x,hx,fun j hj => (mem_insert.mp hj).elim (fun e => e.symm ▸ ht') (hx' j)⟩

theorem has_weight [Fintype F] [DecidableEq I] (W : Code F I)
    (hn : Fintype.card I ≤ Fintype.card F) :
    (∃ r ∈ perp W, ∀ i, r i ≠ 0) ↔ ∀ i, Pi.single i 1 ∉ W := by
  constructor
  · rintro ⟨r,hr,hh⟩ i hi
    have h := mem_dual.mp hr _ hi
    exact hh i (by simpa using h)
  · intro h
    have hh : ∀ i, ∃ r ∈ perp W, r i ≠ 0 := by
      intro i
      by_contra! he
      apply h i
      rw [← dual_dual W,mem_dual]
      intro r hr
      simpa using he r hr
    obtain ⟨r,hr,h'⟩ := avoid _ hh univ (by rwa [card_univ])
    exact ⟨r,hr,fun i => h' i (mem_univ _)⟩

theorem schur_criterion [Fintype F] [DecidableEq I] [Nonempty I] (A B : Code F I)
    (hn : Fintype.card I ≤ Fintype.card F) :
    best A B = finrank F A ↔ ∃ π : Equiv.Perm I,
      finrank F (schur A (perp B) π) < Fintype.card I ∧ ∀ i, Pi.single i 1 ∉ schur A (perp B) π := by
  rw [ceiling]
  constructor
  · rintro ⟨π,r,hr,hx⟩
    have h := (has_weight (schur A (perp B) π) hn).mp
      ⟨r,(schur_dual A B π r).mpr hx,hr⟩
    refine ⟨π,?_,h⟩
    rw [← finrank_pi (R := F)]
    exact Submodule.finrank_lt (fun he => h (Classical.arbitrary I) (by rw [he]; trivial))
  · rintro ⟨π,_,h⟩
    obtain ⟨r,hr,hh⟩ := (has_weight _ hn).mpr h
    exact ⟨π,r,hh,(schur_dual A B π r).mp hr⟩

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
