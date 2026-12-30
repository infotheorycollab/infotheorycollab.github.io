import Mathlib

/-!
# Published theorems assumed (not re-proved) in the formalization

Each input is a named `Prop`, used as an explicit hypothesis of the theorems that need it.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

/-- **Size of a type class** (method of types). Source: T. M. Cover and J. A. Thomas,
*Elements of Information Theory*, 2nd ed., Wiley, 2006, Ch. 11 (size of a type class:
`(n+1)^{-|𝒳|} 2^{n H(P)} ≤ |T(P)|`); I. Csiszár and J. Körner, *Information Theory*, 2nd ed.,
Cambridge Univ. Press, 2011, Ch. 2 (type-class cardinality lemma).

Stated for sequences indexed by an arbitrary finite index set `ι` of size `N` over a finite
alphabet `β`, and an `N`-type given by its count vector `m` (`∑_b m b = N`): the number of
sequences with exactly `m b` occurrences of each letter `b` is at least
`(N+1)^{-|β|} exp(N H(m/N))`, entropy in nats. -/
def TypeClassLowerBound.{u, v} : Prop :=
  ∀ (ι : Type u) (β : Type v) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (m : β → ℕ), ∑ b, m b = Fintype.card ι →
    ((Fintype.card ι : ℝ) + 1) ^ (-(Fintype.card β : ℝ)) *
        Real.exp ((Fintype.card ι : ℝ) *
          ∑ b, Real.negMulLog ((m b : ℝ) / (Fintype.card ι : ℝ))) ≤
      ((Finset.univ.filter (fun t : ι → β =>
        ∀ b, (Finset.univ.filter (fun i => t i = b)).card = m b)).card : ℝ)

/-- Sanity instance of `TypeClassLowerBound`: one binary symbol of type `(1, 0)`;
the bound reads `1/4 ≤ 1`. -/
theorem typeClassLowerBound_instance :
    ((Fintype.card (Fin 1) : ℝ) + 1) ^ (-(Fintype.card Bool : ℝ)) *
        Real.exp ((Fintype.card (Fin 1) : ℝ) *
          ∑ b : Bool, Real.negMulLog (((if b then 1 else 0 : ℕ) : ℝ) /
            (Fintype.card (Fin 1) : ℝ))) ≤
      ((Finset.univ.filter (fun t : Fin 1 → Bool =>
        ∀ b, (Finset.univ.filter (fun i => t i = b)).card = (if b then 1 else 0))).card : ℝ) := by
  have hmem : (fun _ : Fin 1 => true) ∈ (Finset.univ.filter (fun t : Fin 1 → Bool =>
      ∀ b, (Finset.univ.filter (fun i => t i = b)).card = (if b then 1 else 0))) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro b; cases b <;> decide
  have h1 : (1 : ℝ) ≤ ((Finset.univ.filter (fun t : Fin 1 → Bool =>
      ∀ b, (Finset.univ.filter (fun i => t i = b)).card = (if b then 1 else 0))).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  refine le_trans ?_ h1
  simp only [Fintype.card_fin, Fintype.card_bool, Nat.cast_one, Fintype.univ_bool,
    Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton,
    if_true, Bool.false_eq_true, if_false, Nat.cast_zero, zero_div, div_one,
    Real.negMulLog_one, Real.negMulLog_zero, add_zero, mul_zero, Real.exp_zero, mul_one]
  rw [show ((1 : ℝ) + 1) = 2 by norm_num]
  have : (2 : ℝ) ^ (-((2 : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  simpa using this

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
