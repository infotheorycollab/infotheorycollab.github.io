module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Ring.Parity

@[expose] public section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Cuts

open Finset
variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K] [Zero K]

def paired (K : Type*) [Fintype K] [DecidableEq K] [Zero K] (S : Finset α) : Finset (α → K) :=
  univ.filter fun f => (∀ i ∉ S, f i = 0) ∧ ∀ x, Even (S.filter fun i => f i = x).card

/-- Zeroing both members of a pair keeps all multiplicities even. For each
specified pair the deleted data comprise at most one field element. -/
theorem remove_pair {S : Finset α} {i j : α} (hi : i ∈ S) (hj : j ∈ S.erase i) :
    ((paired K S).filter fun f => f i = f j).card ≤
      Fintype.card K * (paired K ((S.erase i).erase j)).card := by
  let U := (S.erase i).erase j
  let g (f : α → K) (y : α) := if y ∈ U then f y else 0
  let F (f : α → K) := (f i,g f)
  rw [← card_univ,← card_product]
  refine card_le_card_of_injOn F ?_ ?_
  · intro f hf
    obtain ⟨hf,hij⟩ := mem_filter.mp hf
    obtain ⟨ho,hp⟩ := (mem_filter.mp hf).2
    refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · exact fun y hy => ite_eq_right hy
    intro x
    change Even (U.filter fun y => g f y = x).card
    rw [filter_congr (show ∀ y ∈ U, (g f y = x) ↔ f y = x by
      intro y hy; simp [g,hy])]
    have hh := hp x
    have h0 : i ∉ S.erase i := notMem_erase _ _
    have h1 : j ∉ U := notMem_erase _ _
    have he : S = insert i (insert j U) := by unfold U; rw [insert_erase hj,insert_erase hi]
    rw [he,filter_insert,filter_insert,hij] at hh
    by_cases hx : f j = x
    · have hn : i ∉ insert j (U.filter fun y => f y = x) := by
        exact fun h => h0 (by
          rw [← insert_erase hj]
          rcases mem_insert.mp h with h | h
          · exact mem_insert.mpr (.inl h)
          exact mem_insert.mpr (.inr (mem_filter.mp h).1))
      have hm : j ∉ U.filter fun y => f y = x := fun h => h1 (mem_filter.mp h).1
      rw [ite_eq_left hx,ite_eq_left hx,card_insert_of_notMem hn,card_insert_of_notMem hm] at hh
      rw [Nat.even_iff] at hh ⊢
      omega
    simpa [hx] using hh
  intro f hf h hh he
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  obtain ⟨hh,hh'⟩ := mem_filter.mp hh
  have hi' : f i = h i := congrArg Prod.fst he
  have he' : g f = g h := congrArg Prod.snd he
  funext y
  by_cases hy : y = i
  · rwa [hy]
  by_cases hy' : y = j
  · rw [hy',← hf',← hh',hi']
  by_cases hs : y ∈ S
  · have hu : y ∈ U := mem_erase.mpr ⟨hy',mem_erase.mpr ⟨hy,hs⟩⟩
    simpa [g,hu] using congrFun he' y
  exact ((mem_filter.mp hf).2.1 y hs).trans ((mem_filter.mp hh).2.1 y hs).symm

theorem pair_count (K : Type*) [Fintype K] [DecidableEq K] [Zero K]
    (t : ℕ) (S : Finset α) (hs : S.card = 2*t) :
    (paired K S).card ≤ (2*t * Fintype.card K)^t := by
  induction t generalizing S with
  | zero =>
    rw [pow_zero]
    exact card_le_one.mpr fun f hf g hg => by
      have he : S = ∅ := card_eq_zero.mp (by omega)
      funext y
      have hy : y ∉ S := by simp [he]
      exact ((mem_filter.mp hf).2.1 y hy).trans ((mem_filter.mp hg).2.1 y hy).symm
  | succ t ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    let H (j : α) := (paired K S).filter fun f => f i = f j
    have hc : paired K S ⊆ (S.erase i).biUnion H := by
      intro f hf
      let R := S.filter fun j => f j = f i
      have hh : Even R.card := (mem_filter.mp hf).2.2 (f i)
      have h1 : i ∈ R := mem_filter.mpr ⟨hi,rfl⟩
      have hp := card_pos.mp (show 0 < (R.erase i).card by
        rw [card_erase_of_mem h1]
        have := card_pos.mpr (show R.Nonempty from ⟨i,h1⟩)
        rw [Nat.even_iff] at hh
        omega)
      obtain ⟨j,hj⟩ := hp
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      exact mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hne,hj⟩,mem_filter.mpr ⟨hf,he.symm⟩⟩
    let M := 2*(t+1)*Fintype.card K
    refine (card_le_card hc).trans ((card_biUnion_le_card_mul (S.erase i) H
      (Fintype.card K * M^t) ?_).trans ?_)
    · intro j hj
      apply (remove_pair hi hj).trans
      apply Nat.mul_le_mul_left
      apply (ih _ (by rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega)).trans
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
    rw [card_erase_of_mem hi,← mul_assoc,pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Cuts
