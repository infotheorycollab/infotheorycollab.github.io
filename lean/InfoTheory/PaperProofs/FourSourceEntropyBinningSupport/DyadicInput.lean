import InfoTheory.Core.Entropy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Computable dyadic input rounding for Proposition 1(b). -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- Round every probability down to a multiple of `2⁻ʳ` and assign the remaining mass to `x₀`. -/
def dyadicInputCounts {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℚ) (r : ℕ) (x₀ : X) (x : X) : ℕ :=
  let N : ℕ := 2 ^ r
  let a : X → ℕ := fun u => ⌊(N : ℚ) * p u⌋₊
  a x + if x = x₀ then N - ∑ u, a u else 0

/-- The dyadic input has `2ʳ` equally weighted representatives and total variation at most
    `|X| / 2ʳ` from the rational input table. -/
theorem dyadicInputCounts_error {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℚ) (r : ℕ) (x₀ : X) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    (∑ x, dyadicInputCounts p r x₀ x) = (2 : ℕ) ^ r ∧
    (∑ x, |(dyadicInputCounts p r x₀ x : ℚ) / (((2 : ℕ) ^ r : ℕ) : ℚ) - p x|) ≤
      2 * (Fintype.card X : ℚ) / (((2 : ℕ) ^ r : ℕ) : ℚ) := by
  let N : ℕ := 2 ^ r
  let a : X → ℕ := fun x => ⌊(N : ℚ) * p x⌋₊
  let R : ℕ := N - ∑ x, a x
  have hN : 0 < N := by dsimp only [N]; positivity
  have hNQ : 0 < (N : ℚ) := by exact_mod_cast hN
  have hfloor (x : X) : (a x : ℚ) ≤ (N : ℚ) * p x :=
    Nat.floor_le (mul_nonneg hNQ.le (hp x))
  have hcap : (∑ x, a x) ≤ N := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset X)) fun x _ => hfloor x
    rw [← Finset.mul_sum, hsum, mul_one] at hle
    exact_mod_cast hle
  have hR : (R : ℚ) = N - ∑ x, (a x : ℚ) := by
    simp only [R, Nat.cast_sub hcap, Nat.cast_sum]
  have hdef (x : X) : dyadicInputCounts p r x₀ x = a x + if x = x₀ then R else 0 := rfl
  have hdefQ (x : X) : (dyadicInputCounts p r x₀ x : ℚ) = (a x : ℚ) + if x = x₀ then (R : ℚ) else 0 := by
    rw [hdef, Nat.cast_add]
    split_ifs <;> simp
  have hsumR : (∑ x, ((N : ℚ) * p x - (a x : ℚ))) = (R : ℚ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, hR]
  have hRbound : (R : ℚ) ≤ Fintype.card X := by
    rw [← hsumR]
    calc (∑ x, ((N : ℚ) * p x - (a x : ℚ))) ≤ ∑ _ : X, (1 : ℚ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have ht : (N : ℚ) * p x < (a x : ℚ) + 1 := Nat.lt_floor_add_one _
          linarith
      _ = (Fintype.card X : ℚ) := by simp
  refine ⟨?_, ?_⟩
  · change (∑ x, dyadicInputCounts p r x₀ x) = N
    simp only [hdef, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, R]
    exact Nat.add_sub_of_le hcap
  · change (∑ x, |(dyadicInputCounts p r x₀ x : ℚ) / (N : ℚ) - p x|) ≤
        2 * (Fintype.card X : ℚ) / (N : ℚ)
    have hdiff (x : X) : |(dyadicInputCounts p r x₀ x : ℚ) / (N : ℚ) - p x| ≤
        ((if x = x₀ then (R : ℚ) else 0) + ((N : ℚ) * p x - (a x : ℚ))) / (N : ℚ) := by
      rw [hdefQ]
      have hrewrite : ((a x : ℚ) + (if x = x₀ then (R : ℚ) else 0)) / (N : ℚ) - p x =
          ((if x = x₀ then (R : ℚ) else 0) + -((N : ℚ) * p x - (a x : ℚ))) / (N : ℚ) := by
        field_simp [hNQ.ne']; ring
      rw [hrewrite, abs_div, abs_of_pos hNQ]
      apply div_le_div_of_nonneg_right _ hNQ.le
      refine (abs_add_le _ _).trans ?_
      have hrest : 0 ≤ (if x = x₀ then (R : ℚ) else 0) := by split_ifs <;> positivity
      rw [abs_of_nonneg hrest, abs_neg, abs_of_nonneg (sub_nonneg.mpr (hfloor x))]
    calc ∑ x, |(dyadicInputCounts p r x₀ x : ℚ) / (N : ℚ) - p x|
        ≤ ∑ x, ((if x = x₀ then (R : ℚ) else 0) + ((N : ℚ) * p x - (a x : ℚ))) / (N : ℚ) :=
          Finset.sum_le_sum fun x _ => hdiff x
      _ = 2 * (R : ℚ) / (N : ℚ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsumR]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      _ ≤ 2 * (Fintype.card X : ℚ) / (N : ℚ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRbound (by norm_num)) hNQ.le

/-- The rounded input law is the pushforward of the uniform law on `2ʳ` letters. -/
theorem uniformDyadicInput_error {X : Type*} [Fintype X] [DecidableEq X]
    (P : ProbDist X) {p : X → ℚ} (hp : ∀ x, (p x : ℝ) = P.pmf x) (r : ℕ) (x₀ : X) :
    let A := Σ x : X, Fin (dyadicInputCounts p r x₀ x)
    ∃ hA : Nonempty A, Fintype.card A = (2 : ℕ) ^ r ∧
      tvDistance P ((@ProbDist.uniform A _ hA).map Sigma.fst) ≤
        (Fintype.card X : ℝ) / (((2 : ℕ) ^ r : ℕ) : ℝ) := by
  intro A
  have hp0 (x : X) : 0 ≤ p x := by
    exact_mod_cast (show 0 ≤ (p x : ℝ) by rw [hp x]; exact P.nonneg x)
  have hsumR : ((∑ x, p x : ℚ) : ℝ) = 1 := by
    rw [Rat.cast_sum]; simp_rw [hp]; exact P.sum_one
  have hsum : (∑ x, p x) = 1 := by exact_mod_cast hsumR
  obtain ⟨hcount, hdist⟩ := dyadicInputCounts_error p r x₀ hp0 hsum
  let N : ℕ := 2 ^ r
  have hcard : Fintype.card A = N := by simpa [A, Fintype.card_sigma, N] using hcount
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by rw [hcard]; dsimp only [N]; positivity)
  refine ⟨hA, hcard, ?_⟩
  have hpmf (x : X) : ((ProbDist.uniform : ProbDist A).map Sigma.fst).pmf x =
      (dyadicInputCounts p r x₀ x : ℝ) / (N : ℝ) := by
    classical
    dsimp only [ProbDist.map, ProbDist.uniform]
    rw [Fintype.sum_sigma, Finset.sum_eq_single x]
    · simp [hcard, div_eq_mul_inv]
    · intro y _ hne; simp [hne]
    · intro hne; exact (hne (Finset.mem_univ x)).elim
  have hdistR : (∑ x, |(dyadicInputCounts p r x₀ x : ℝ) / (N : ℝ) - (p x : ℝ)|) ≤
      2 * (Fintype.card X : ℝ) / (N : ℝ) := by
    have hcast :
        ((∑ x, |(dyadicInputCounts p r x₀ x : ℚ) / (N : ℚ) - p x| : ℚ) : ℝ) ≤
          ((2 * (Fintype.card X : ℚ) / (N : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hdist
    push_cast at hcast
    exact hcast
  unfold tvDistance
  have heq : (∑ x : X, |P.pmf x - ((ProbDist.uniform : ProbDist A).map Sigma.fst).pmf x|) =
      ∑ x : X, |(dyadicInputCounts p r x₀ x : ℝ) / (N : ℝ) - (p x : ℝ)| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hpmf, ← hp x, abs_sub_comm]
  rw [heq]
  rw [mul_div_assoc] at hdistR
  linarith

/-- A computable dyadic depth leaving half of the variation budget for smoothing. -/
def dyadicInputDepth (size : ℕ) (δ : ℚ) : ℕ := Nat.clog 2 ⌈(2 * (size : ℚ) / δ)⌉₊

theorem dyadicInputDepth_bound (size : ℕ) {δ : ℚ} (hδ : 0 < δ) :
    (size : ℝ) / (((2 : ℕ) ^ dyadicInputDepth size δ : ℕ) : ℝ) ≤ (δ : ℝ) / 2 := by
  let n : ℕ := ⌈(2 * (size : ℚ) / δ)⌉₊
  let r := dyadicInputDepth size δ
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hscale : 2 * (size : ℚ) / δ ≤ (n : ℚ) := Nat.le_ceil _
  have hscaleR : 2 * (size : ℝ) / (δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hscale
  have hpow : n ≤ (2 : ℕ) ^ r := Nat.le_pow_clog Nat.one_lt_two n
  have hr : (n : ℝ) ≤ (((2 : ℕ) ^ r : ℕ) : ℝ) := by exact_mod_cast hpow
  have hpos : 0 < (((2 : ℕ) ^ r : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ hpos).mpr
  have hbound := (div_le_iff₀ hδR).mp (hscaleR.trans hr)
  linarith

open Lean in
run_cmd do
  for decl in [``dyadicInputCounts_error, ``uniformDyadicInput_error, ``dyadicInputDepth_bound] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
