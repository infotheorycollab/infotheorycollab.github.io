import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Basic.Real.Basic

/-! The exact size of the candidate family in the length-two Poisson limit. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Candidate involutions on an `m`-vertex support have `⌊m/2⌋` transpositions.
This leaves exactly the parity of `m` as the number of fixed points. -/
def lengthTwoInvolutionCandidates (V : Type*) [Fintype V] (m : ℕ) : Finset (Equiv.Perm V) :=
  Finset.univ.filter (fun g => g.cycleType = Multiset.replicate (m / 2) 2)

/-- The candidate count on a prescribed support, in a multiplicative form that
avoids any truncation from natural-number division. -/
theorem lengthTwoInvolutionCandidates_count {V : Type*} [Fintype V] {m : ℕ} (hV : Fintype.card V = m) :
    (lengthTwoInvolutionCandidates V m).card * (2 ^ (m / 2) * Nat.factorial (m / 2)) = Nat.factorial m := by
  let r := m / 2
  let c := Multiset.replicate r 2
  have hsum : c.sum = 2 * r := by simp [c, mul_comm]
  have hprod : c.prod = 2 ^ r := by simp [c]
  have hfac : Nat.factorial (m - 2 * r) = 1 := by
    have hh : m - 2 * r ≤ 1 := by dsimp [r]; omega
    exact Nat.factorial_eq_one.mpr hh
  have hcycles : ∀ a ∈ c, 2 ≤ a := by
    intro a ha
    exact (Multiset.mem_replicate.mp ha).2.ge
  have hsize : c.sum ≤ Fintype.card V := by rw [hsum, hV]; dsimp [r]; omega
  have hcycleprod : ∏ j ∈ c.toFinset, Nat.factorial (c.count j) = Nat.factorial r := by
    have haux (r' : ℕ) : ∏ j ∈ (Multiset.replicate r' 2).toFinset,
        Nat.factorial ((Multiset.replicate r' 2).count j) = Nat.factorial r' := by
      cases r' with
      | zero => simp
      | succ a =>
        have h : (Multiset.replicate (a + 1) 2).toFinset = {2} := by
          ext j
          constructor
          · intro hj
            exact Finset.mem_singleton.mpr (Multiset.mem_replicate.mp
              (Multiset.mem_toFinset.mp hj)).2
          · intro hj
            exact Multiset.mem_toFinset.mpr (Multiset.mem_replicate.mpr
              ⟨by omega, Finset.mem_singleton.mp hj⟩)
        rw [h, Finset.prod_singleton, Multiset.count_replicate_self]
    exact haux r
  have H := Equiv.Perm.card_of_cycleType_mul_eq V c
  rw [if_pos ⟨hsize, hcycles⟩, hV, hsum, hfac, hprod, hcycleprod, one_mul] at H
  exact H

/-- The counted permutations are involutions with at most one fixed point. -/
theorem lengthTwoInvolutionCandidate_properties {V : Type*} [Fintype V] {m : ℕ}
    (hV : Fintype.card V = m) {g : Equiv.Perm V} (hg : g ∈ lengthTwoInvolutionCandidates V m) :
    Function.Involutive g ∧ (∀ x y, g x = x → g y = y → x = y) := by
  have hCycle := (Finset.mem_filter.mp hg).2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPow : g ^ 2 = 1 := (Equiv.Perm.pow_prime_eq_one_iff (p := 2)).mpr (by
    rw [hCycle]
    exact fun a ha => (Multiset.mem_replicate.mp ha).2)
  have hFixedCard : Fintype.card (Function.fixedPoints g) ≤ 1 := by
    rw [Equiv.Perm.card_fixedPoints, hV, hCycle, Multiset.sum_replicate]
    simp only [smul_eq_mul]
    omega
  refine ⟨?_, ?_⟩
  · intro x
    have h := congrArg (fun p : Equiv.Perm V => p x) hPow
    simpa [pow_two] using h
  · intro x y hx hy
    letI : Subsingleton (Function.fixedPoints g) := Fintype.card_le_one_iff_subsingleton.mp hFixedCard
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Function.fixedPoints g) ⟨y, hy⟩)

/-- With the support itself chosen from `n` vertices, the number of candidates is
`(n)_m / (2^⌊m/2⌋ ⌊m/2⌋!)`, as used in the theorem's Poisson mean. -/
theorem lengthTwoInvolutionCandidates_choose_support {n m : ℕ} :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ((lengthTwoInvolutionCandidates S m).card : ℝ)) =
      (n.descFactorial m : ℝ) / ((2 : ℝ) ^ (m / 2) * (Nat.factorial (m / 2) : ℝ)) := by
  have hden : 0 < (2 : ℝ) ^ (m / 2) * (Nat.factorial (m / 2) : ℝ) :=
    mul_pos (pow_pos (by norm_num) _) (by exact_mod_cast Nat.factorial_pos (m / 2))
  apply (eq_div_iff hden.ne').mpr
  rw [Finset.sum_mul]
  calc
    _ = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, (Nat.factorial m : ℝ) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hS' : Fintype.card S = m := by rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hS).2]
      exact_mod_cast lengthTwoInvolutionCandidates_count hS'
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
