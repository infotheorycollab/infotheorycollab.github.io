module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.DigitSwap
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
variable {P : F[X]}

def fiber (P : F[X]) (y : F) : Finset F := univ.filter fun x => P.eval x = y

omit [Fintype F] [DecidableEq F] in
theorem pos_degree (hd : 0 < P.natDegree) : 0 < P.degree := by
  have hp : P ≠ 0 := by intro h; simp [h] at hd
  rw [degree_eq_natDegree hp]
  exact_mod_cast hd

theorem fiber_le (hd : 0 < P.natDegree) (y : F) :
    (fiber P y).card ≤ P.natDegree := by
  have he : fiber P y = (P - C y).roots.toFinset := by
    ext x
    simp [fiber, ← mem_roots_sub_C (pos_degree hd)]
  rw [he]
  exact (Multiset.toFinset_card_le _).trans (card_roots_sub_C' (pos_degree hd))

def fixedSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (q : ℕ) :=
  univ.filter fun y : F => y^q = y

theorem fixed_le (hq : 1 < q) : (fixedSet F q).card ≤ q := by
  have he : fixedSet F q = fiber (X^q-X : F[X]) 0 := by
    ext x; simp [fixedSet, fiber, sub_eq_zero]
  rw [he]
  have hd : (X^q-X : F[X]).natDegree = q := natDegree_X_pow_sub_X hq
  exact (fiber_le (P := (X^q-X : F[X])) (by omega) _).trans hd.le

theorem count_fibers (hc : Fintype.card F = q*q)
    (h : ∀ x, P.eval x ^ q = P.eval x) :
    (∑ y ∈ fixedSet F q, (fiber P y).card) = q*q := by
  have hm : Set.MapsTo (fun x => P.eval x) (↑(univ : Finset F)) (↑(fixedSet F q)) :=
    fun x _ => mem_filter.mpr ⟨mem_univ _, h x⟩
  exact (card_eq_sum_card_fiberwise hm).symm.trans (card_univ.trans hc)

theorem saturation (hc : Fintype.card F = q*q)
    (h : ∀ x, P.eval x ^ q = P.eval x) (b : F → ℕ)
    (hb : ∀ y, (fiber P y).card ≤ b y)
    (hs : (∑ y ∈ fixedSet F q, b y) ≤ q*q) :
    (fiber P 0).card = b 0 := by
  have hq : 0 < q := by
    by_contra! hn
    have hp := Fintype.card_pos (α := F)
    simp [hc, Nat.eq_zero_of_le_zero hn] at hp
  by_contra hn
  have hz : (0 : F) ∈ fixedSet F q := by simp [fixedSet, zero_pow hq.ne']
  have hlt := sum_lt_sum (s := fixedSet F q) (fun y _ => hb y)
    ⟨0, hz, lt_of_le_of_ne (hb 0) hn⟩
  rw [count_fibers hc h] at hlt
  exact hs.not_gt hlt

theorem degree_q_roots (hq : 1 < q) (hc : Fintype.card F = q*q)
    (h : ∀ x, P.eval x ^ q = P.eval x) (hd : P.natDegree = q) :
    (fiber P 0).card = q := by
  apply saturation hc h (fun _ => q) (fun y => (fiber_le (P := P) (by omega) y).trans hd.le)
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (fixed_le hq)

theorem degree_succ_roots_aux (hq : 1 < q) (hc : Fintype.card F = q*q)
    (h : ∀ x, P.eval x ^ q = P.eval x) (hd : P.natDegree = q+1)
    (r : F) (hr : fiber P (P.eval r) = {r}) :
    (fiber P 0).card = 1 ∨ (fiber P 0).card = q+1 := by
  let b := fun y : F => if y = P.eval r then 1 else q+1
  have hb : ∀ y, (fiber P y).card ≤ b y := by
    intro y
    unfold b
    split
    · subst y; simp [hr]
    · exact (fiber_le (P := P) (by omega) _).trans hd.le
  have hm : P.eval r ∈ fixedSet F q := mem_filter.mpr ⟨mem_univ _, h r⟩
  have hs : (∑ y ∈ fixedSet F q, b y) ≤ q*q := by
    rw [← sum_erase_add _ _ hm]
    have he : ∑ y ∈ (fixedSet F q).erase (P.eval r), b y =
        ∑ _y ∈ (fixedSet F q).erase (P.eval r), (q+1) :=
      sum_congr rfl fun y hy => by simp [b, (mem_erase.mp hy).1]
    rw [he, sum_const, smul_eq_mul, card_erase_of_mem hm, show b (P.eval r) = 1 by simp [b]]
    have hi := Nat.mul_le_mul_right (q+1) (Nat.sub_le_sub_right (fixed_le (F := F) hq) 1)
    have he' : (q-1)*(q+1) + 1 = q*q := by
      have e := Nat.sub_add_cancel hq.le
      calc
        _ = (q-1+1)*(q+1) - q := by rw [Nat.add_mul, one_mul]; omega
        _ = _ := by rw [e, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    omega
  rw [saturation hc h b hb hs]
  unfold b
  split <;> simp
end InfoTheory.PaperProofs.MaximalHermitianHullMds
