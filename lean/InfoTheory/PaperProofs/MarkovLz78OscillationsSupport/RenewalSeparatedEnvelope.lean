import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CitedInputs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals

/-! Every increasing renewal trajectory with a uniformly positive step
has uniformly bounded total exponentially decaying reward. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem separatedWalk_steps (u : ℕ → ℝ) (δ : ℝ)
    (h : ∀ n, u n + δ ≤ u (n + 1)) (k n : ℕ) :
    u k + (n : ℝ) * δ ≤ u (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (u k + (n : ℝ) * δ) + δ := by push_cast; ring
      _ ≤ u (k + n) + δ := add_le_add ih le_rfl
      _ ≤ _ := h (k + n)

private theorem geometric_range_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ l ∈ Finset.range n, q ^ l ≤ 1 / (1 - q) := by
  rw [one_div, ← tsum_geometric_of_lt_one hq0 hq1]
  exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun l _ => pow_nonneg hq0 _)

/-- At any evaluation point, a separated increasing path contributes at
most two geometric sums, one per side of the point. -/
theorem separatedWalk_exp_envelope (u : ℕ → ℝ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hStep : ∀ n, u n + δ ≤ u (n + 1)) (x : ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range m, Real.exp (-c * |x - u n|) ≤ 2 / (1 - Real.exp (-c * δ)) := by
  let f (n : ℕ) := Real.exp (-c * |x - u n|)
  let q := Real.exp (-c * δ)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hSome : ∃ n, x ≤ u n := by
    obtain ⟨n, hn⟩ := exists_nat_ge ((x - u 0) / δ)
    have hBound := separatedWalk_steps u δ hStep 0 n
    rw [Nat.zero_add] at hBound
    have hScale := (div_le_iff₀ hδ).mp hn
    exact ⟨n, by linarith⟩
  let N := Nat.find hSome
  have hAbove : x ≤ u N := Nat.find_spec hSome
  have hBelow : ∀ n < N, u n < x := fun n hn => lt_of_not_ge (Nat.find_min hSome hn)
  have hLowerTerm (n : ℕ) (hn : n < N) : f n ≤ q ^ (N - 1 - n) := by
    have hClose := separatedWalk_steps u δ hStep n (N - 1 - n)
    rw [show n + (N - 1 - n) = N - 1 by omega] at hClose
    have hCost : (↑(N - 1 - n) : ℝ) * δ ≤ |x - u n| := by
      have hPrev := hBelow (N - 1) (by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr (hBelow n hn).le)]
      linarith
    dsimp only [f, q]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -c * ((↑(N - 1 - n) : ℝ) * δ) := mul_le_mul_of_nonpos_left hCost (neg_nonpos.mpr hc.le)
      _ = _ := by ring
  have hUpperTerm (n : ℕ) : f (N + n) ≤ q ^ n := by
    have hCost : (n : ℝ) * δ ≤ |x - u (N + n)| := by
      have hClose := separatedWalk_steps u δ hStep N n
      have hNonneg : 0 ≤ u (N + n) - x := by
        have hMul : 0 ≤ (n : ℝ) * δ := by positivity
        linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    dsimp only [f, q]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -c * ((n : ℝ) * δ) := mul_le_mul_of_nonpos_left hCost (neg_nonpos.mpr hc.le)
      _ = _ := by ring
  have hPrefix : ∑ n ∈ Finset.range N, f n ≤ 1 / (1 - q) := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, q ^ (N - 1 - n) :=
        Finset.sum_le_sum fun n hn => hLowerTerm n (Finset.mem_range.mp hn)
      _ = ∑ n ∈ Finset.range N, q ^ n := by
        exact Finset.sum_range_reflect (fun n => q ^ n) N
      _ ≤ _ := geometric_range_bound hq0 hq1 N
  change ∑ n ∈ Finset.range m, f n ≤ 2 / (1 - q)
  by_cases hm : m ≤ N
  · have hLe : (∑ n ∈ Finset.range m, f n) ≤ ∑ n ∈ Finset.range N, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun n _ _ => (Real.exp_pos _).le)
    exact hLe.trans (hPrefix.trans (div_le_div_of_nonneg_right (by norm_num) (sub_nonneg.mpr hq1.le)))
  · have hm' : N ≤ m := by omega
    rw [← Nat.add_sub_of_le hm', Finset.sum_range_add]
    have hSuffix : ∑ n ∈ Finset.range (m - N), f (N + n) ≤ 1 / (1 - q) :=
      (Finset.sum_le_sum fun n _ => hUpperTerm n).trans (geometric_range_bound hq0 hq1 _)
    exact (add_le_add hPrefix hSuffix).trans_eq (by ring)

/-- The uniform finite envelope is also a bound for the absolutely
convergent renewal reward along the full path. -/
theorem separatedWalk_exp_tsum (u : ℕ → ℝ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hStep : ∀ n, u n + δ ≤ u (n + 1)) (x : ℝ) :
    Summable (fun n => Real.exp (-c * |x - u n|)) ∧
      (∑' n, Real.exp (-c * |x - u n|)) ≤ 2 / (1 - Real.exp (-c * δ)) := by
  have hNonneg (n : ℕ) : 0 ≤ Real.exp (-c * |x - u n|) := (Real.exp_pos _).le
  exact ⟨summable_of_sum_range_le hNonneg (separatedWalk_exp_envelope u hδ hc hStep x),
    Real.tsum_le_of_sum_range_le hNonneg (separatedWalk_exp_envelope u hδ hc hStep x)⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
