module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.FitCount
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
variable {n c r : ℕ} {α β : I → F}

def term (n c r : ℕ) : ℚ := (n:ℚ) * ((n-1).choose r:ℚ) / (Nat.factorial (n-2*c+1+r) : ℚ)

def failure (n c : ℕ) := ∑ r ∈ range (c-1), term n c r

def count (n c : ℕ) := n * ∑ r ∈ range (c-1),
    (n-1).choose r * n.descFactorial (2*c-1-r)

theorem failure_count (hn : 2*c+1 ≤ n) (hc : 2 ≤ c) (h : failure n c < 1) :
    count n c < Nat.factorial n := by
  have hp := Nat.factorial_pos n
  have he : (count n c : ℚ) = failure n c * Nat.factorial n := by
    unfold count failure
    rw [Nat.cast_mul,Nat.cast_sum,mul_sum,sum_mul]
    apply sum_congr rfl
    intro r hr
    have := mem_range.mp hr
    have hh := Nat.factorial_mul_descFactorial (show 2*c-1-r ≤ n by omega)
    rw [show n-(2*c-1-r) = n-2*c+1+r by omega] at hh
    rw [← hh,Nat.cast_mul,Nat.cast_mul,term]
    have := Nat.factorial_pos (n-2*c+1+r)
    field_simp
  have hh : (count n c : ℚ) < Nat.factorial n := by
    rw [he]
    exact mul_lt_of_lt_one_left (by positivity) h
  exact_mod_cast hh

def bad (α β : I → F) (c : ℕ) : Finset (Equiv.Perm I) :=
  univ.biUnion fun i => (range (c-1)).biUnion fun r =>
    ((univ.erase i).powersetCard r).biUnion fun R => candidates α β c i R

theorem bad_card (ha : Function.Injective α) (hb : Function.Injective β)
    (hn : 2*c+1 ≤ Fintype.card I) (hc : 2 ≤ c) :
    (bad α β c).card ≤ count (Fintype.card I) c := by
  unfold bad count
  refine card_biUnion_le.trans ?_
  rw [← card_univ (α := I)]
  have hm : ∀ i : I, ((range (c-1)).biUnion fun r =>
      ((univ.erase i).powersetCard r).biUnion fun R => candidates α β c i R).card ≤
      ∑ r ∈ range (c-1), ((univ : Finset I).card-1).choose r *
        (univ : Finset I).card.descFactorial (2*c-1-r) := by
    intro i
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro r hr
    have hr' := mem_range.mp hr
    refine card_biUnion_le.trans ?_
    have hh : ((univ.erase i).powersetCard r).card = ((univ : Finset I).card-1).choose r := by
      rw [card_powersetCard,card_erase_of_mem (mem_univ _)]
    rw [← hh,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro R hR
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hR
    have hi : i ∉ R := fun h => (mem_erase.mp (hs h)).1 rfl
    rw [card_univ,← he]
    exact fits_card ha hb hn (by omega) hc hi
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum (s := (univ : Finset I)) (fun i _ => hm i))

theorem good_perm (ha : Function.Injective α) (hb : Function.Injective β)
    (hn : 2*c+1 ≤ Fintype.card I) (hc : 2 ≤ c) (hf : failure (Fintype.card I) c < 1) :
    ∃ π : Equiv.Perm I, ∀ i (P Q : F[X]), P.natDegree < c → Q.natDegree < c →
      (∀ j, j ≠ i → P.eval (β j) = α (π j) * Q.eval (β j)) →
      P.eval (β i) = α (π i) * Q.eval (β i) := by
  classical
  obtain ⟨π,_,hπ⟩ := exists_mem_notMem_of_card_lt_card
    (show (bad α β c).card < (univ : Finset (Equiv.Perm I)).card by
      rw [card_univ,Fintype.card_perm]
      exact (bad_card ha hb hn hc).trans_lt (failure_count hn hc hf))
  refine ⟨π,?_⟩
  intro i P Q hd hd' hm
  by_contra he
  obtain ⟨R,hi,hr,hh⟩ := extract_fits ha hb hn hc P Q hd hd' hm he
  apply hπ
  unfold bad
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨R.card,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨R,mem_powersetCard.mpr ⟨?_,rfl⟩,mem_filter.mpr ⟨mem_univ _,hh⟩⟩⟩⟩
  intro j hj
  exact mem_erase.mpr ⟨fun h => hi (h ▸ hj),mem_univ _⟩

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
