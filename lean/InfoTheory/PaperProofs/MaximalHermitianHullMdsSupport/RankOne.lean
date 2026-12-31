module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.RankPoly
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Exact
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t n : ℕ}

theorem Data.rank_necessary (D : Data F q t) (hd : t ≤ finrank F D.hull) (ht : q ≤ t) :
    t+1 < 2*q ∧ q*q+1-D.length ≤ 2*q-2-t ∧ (D.length = q*q+1 → 2*q-2-t ≠ 1) := by
  classical
  obtain ⟨z,hz,hzz⟩ := D.diagonal ht
  let P := D.rankPoly z
  have hp : P ≠ 0 := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.S.card by have := D.size; omega)
    intro he
    apply (D.rank_support hd ht hz hzz x).mp _ hx
    change P.eval x = 0
    simp [he]
  have hcard : (univ \ D.S).card ≤ P.natDegree := by
    by_contra! hi
    apply hp
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (univ \ D.S) _ (by simpa using hi)
    intro x hx
    rw [eval_zero]
    exact (D.rank_support hd ht hz hzz _).mpr (mem_sdiff.mp hx).2
  rw [card_sdiff_of_subset (subset_univ _), card_univ,D.card] at hcard
  have hdeg : P.natDegree ≤ 2*q-2-t := D.rank_degree hd ht hz hzz
  have hi : P.natDegree = 2*q-2-t ↔ D.a ≠ 0 := by
    rw [ne_eq,← D.rank_inf hd ht hz hzz]
    constructor
    · intro he
      rw [← he]
      exact leadingCoeff_ne_zero.mpr hp
    · intro he
      exact le_antisymm hdeg (le_of_not_gt fun h => he (coeff_eq_zero_of_natDegree_lt h))
  refine ⟨D.rank_bound hd ht hz hzz,?_,?_⟩
  · unfold Data.length
    split
    · have : P.natDegree ≠ 2*q-2-t := mt hi.mp (not_not.mpr ‹_›)
      omega
    · omega
  · intro he he'
    have hs := card_le_univ D.S
    rw [D.card] at hs
    unfold Data.length at he
    split at he
    · omega
    · obtain ⟨x,hx⟩ := P.exists_root_of_natDegree_eq_one ((hi.mpr ‹_›).trans he')
      have heq : D.S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,D.card];omega)
      exact (D.rank_support hd ht hz hzz x).mp hx (by rw [heq];exact mem_univ _)

variable {p r : ℕ} [Fact p.Prime] [CharP F p]

theorem rank_one (hc : Fintype.card F = (p^r)*(p^r)) (hq : 3 ≤ p^r)
    (ht : p^r ≤ t) (hn : n ≤ (p^r)*(p^r)+1) :
    Exact F (p^r) t n t ↔ t+1 < 2*p^r ∧ p^r*p^r+1-n ≤ 2*p^r-2-t ∧
      (n = p^r*p^r+1 → 2*p^r-2-t ≠ 1) := by
  constructor
  · rintro ⟨⟨D,_,hl,hd⟩,_⟩
    rw [← hl]
    exact D.rank_necessary hd ht
  · rintro ⟨hb,hs,hh⟩
    have e := exact_band (F := F) hc hq (m := 1) (t := t) le_rfl (by omega)
      (by simp; omega) (by omega) hs (fun h => hh (by omega))
    rwa [Nat.sub_sub_self hn,one_mul,Nat.add_sub_cancel] at e

end InfoTheory.PaperProofs.MaximalHermitianHullMds
