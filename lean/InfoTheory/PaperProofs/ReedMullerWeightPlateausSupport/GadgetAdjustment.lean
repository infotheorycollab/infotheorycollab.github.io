import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-! The integer weight adjustment used by the exact-shell reserve construction. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset
open scoped BigOperators

private theorem odd_of_exact_dyadic_factor {k a : ℕ} (h : ¬ (2:ℕ)^(k+1) ∣ 2^k*a) : Odd a := by
  apply Nat.not_even_iff_odd.1
  intro he
  obtain ⟨b,hb⟩ := even_iff_two_dvd.1 he
  exact h ⟨b,by rw [hb,pow_succ,mul_assoc]⟩

private theorem next_bit_removed {k a b : ℕ}
    (ha : 2^k ∣ a) (hb : 2^k ∣ b) (ha' : ¬ 2^(k+1) ∣ a) (hb' : ¬ 2^(k+1) ∣ b) :
    2^(k+1) ∣ a-b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨u',hu'⟩ := odd_of_exact_dyadic_factor ha'
  obtain ⟨v',hv'⟩ := odd_of_exact_dyadic_factor hb'
  have he : u-v = 2*(u'-v') := by omega
  refine ⟨u'-v',?_⟩
  rw [← Nat.mul_sub_left_distrib,he,pow_succ,mul_assoc]

theorem exists_sparse_dyadic_adjustment (g : ℕ → ℕ) {j d Δ : ℕ}
    (hjd : j ≤ d) (hΔ : 2^j ∣ Δ)
    (hbudget : (∑ i ∈ Finset.Ico j d, g i) ≤ Δ)
    (hg : ∀ i ∈ Finset.Ico j d, 2^i ∣ g i ∧ ¬ 2^(i+1) ∣ g i) :
    ∃ S : Finset ℕ, S ⊆ Finset.Ico j d ∧ (∑ i ∈ S, g i) ≤ Δ ∧
      2^d ∣ (Δ - ∑ i ∈ S, g i) := by
  induction d with
  | zero =>
      have hj : j = 0 := by omega
      subst j
      exact ⟨∅,by simp,by simp,by simpa using hΔ⟩
  | succ d ih =>
      by_cases hj' : j ≤ d
      · have hsplit : Finset.Ico j (d+1) = insert d (Finset.Ico j d) :=
          Nat.Ico_succ_right_eq_insert_Ico hj'
        have hds : d ∉ Finset.Ico j d := by simp
        have hs : Finset.Ico j d ⊆ Finset.Ico j (d+1) := by
          rw [hsplit]
          exact Finset.subset_insert _ _
        have hbd : (∑ i ∈ Finset.Ico j d, g i) ≤ Δ := by
          rw [hsplit,Finset.sum_insert hds] at hbudget
          omega
        obtain ⟨S,hS,hSd,hRem⟩ := ih hj' hbd (fun i hi => hg i (hs hi))
        by_cases hnext : 2^(d+1) ∣ Δ - ∑ i ∈ S, g i
        · exact ⟨S,hS.trans hs,hSd,hnext⟩
        have hd : d ∈ Finset.Ico j (d+1) := Finset.mem_Ico.2 ⟨hj',by omega⟩
        have hgd := hg d hd
        have hSds : d ∉ S := fun hi => hds (hS hi)
        have hsub : (∑ i ∈ S, g i) ≤ ∑ i ∈ Finset.Ico j d, g i :=
          Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)
        refine ⟨insert d S, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hd
          · exact hs (hS hi)
        · rw [hsplit,Finset.sum_insert hds] at hbudget
          rw [Finset.sum_insert hSds]
          omega
        · have hdvd := next_bit_removed hRem hgd.1 hnext hgd.2
          rw [Finset.sum_insert hSds]
          simpa only [Nat.sub_sub,add_comm (∑ i ∈ S, g i) (g d)] using hdvd
      · have he : j = d+1 := by omega
        subst j
        exact ⟨∅,by simp,by simp,by simpa using hΔ⟩

def tripleMonomialWeight (u v w : ℕ) : ℤ :=
  (2:ℤ)^(u+v) + 2^(v+w) + 2^(w+u) - 2*(2^u+2^v+2^w) + 4

/-- The bracket in the three-monomial gadget has exactly two powers of two. -/
theorem tripleMonomialWeight_exact_two {u v w : ℕ} (hu : 3 ≤ u) (hv : 3 ≤ v) (hw : 3 ≤ w) :
    (4:ℤ) ∣ tripleMonomialWeight u v w ∧ ¬ (8:ℤ) ∣ tripleMonomialWeight u v w := by
  have hpow (a : ℕ) (ha : 3 ≤ a) : (8:ℤ) ∣ (2:ℤ)^a := by
    convert pow_dvd_pow (2:ℤ) ha using 1 <;> norm_num
  have hsum := dvd_add (dvd_add (hpow _ hu) (hpow _ hv)) (hpow _ hw)
  have he : (8:ℤ) ∣ tripleMonomialWeight u v w - 4 := by
    unfold tripleMonomialWeight
    rw [add_sub_cancel_right]
    have hPairs := dvd_add (dvd_add (hpow _ (by omega : 3 ≤ u+v))
      (hpow _ (by omega : 3 ≤ v+w))) (hpow _ (by omega : 3 ≤ w+u))
    exact dvd_sub hPairs (dvd_mul_of_dvd_right hsum 2)
  obtain ⟨t,ht⟩ := he
  constructor
  · exact ⟨2*t+1,by omega⟩
  · rintro ⟨s,hs⟩
    omega

open Lean in
run_cmd do
  for name in #[``exists_sparse_dyadic_adjustment, ``tripleMonomialWeight_exact_two] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
