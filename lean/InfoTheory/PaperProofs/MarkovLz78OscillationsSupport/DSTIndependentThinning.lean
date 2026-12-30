import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTBinomialDifferences
import Mathlib.Data.Fintype.Option

/-! Exact binomial thinning of finite product-word means. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Expectation under `n` independent finite draws, formed in draw order. -/
def weightedListMean {α : Type*} [Fintype α] (P : α → ℝ) :
    ℕ → (List α → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => ∑ a, P a * weightedListMean P n (fun xs => F (a :: xs))

private theorem binomialSampleMean_mul_const (p b : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    binomialSampleMean p (fun k => b * f k) n = b * binomialSampleMean p f n := by
  induction n generalizing f with
  | zero => simp [binomialSampleMean]
  | succ n ih =>
    simp only [binomialSampleMean, ih]
    ring

private theorem binomialSampleMean_sum {β : Type*} [Fintype β] (p : ℝ)
    (f : β → ℕ → ℝ) (n : ℕ) :
    binomialSampleMean p (fun k => ∑ b, f b k) n = ∑ b, binomialSampleMean p (f b) n := by
  induction n generalizing f with
  | zero => simp [binomialSampleMean]
  | succ n ih =>
    simp only [binomialSampleMean, ih]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]

private theorem weighted_fiber_option {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : α → ℝ) (Q : β → ℝ) (select : α → Option β) (p : ℝ)
    (hNone : (∑ a ∈ Finset.univ.filter (fun a => select a = none), P a) = 1 - p)
    (hSome : ∀ b, (∑ a ∈ Finset.univ.filter (fun a => select a = some b), P a) = p * Q b)
    (G : Option β → ℝ) :
    ∑ a, P a * G (select a) = (1 - p) * G none + p * ∑ b, Q b * G (some b) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := select) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hFiber (v : Option β) :
      (∑ a ∈ Finset.univ.filter (fun a => select a = v), P a * G (select a)) =
        (∑ a ∈ Finset.univ.filter (fun a => select a = v), P a) * G v := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  simp_rw [hFiber, Fintype.sum_option, hNone, hSome, mul_assoc, ← Finset.mul_sum]

/-- Filtering an independent stack by a child selection produces the
child's independent word law at a binomial count. The hypotheses give
only the one-word selection probabilities. -/
theorem weightedListMean_filterMap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : α → ℝ) (Q : β → ℝ) (select : α → Option β) (p : ℝ)
    (hNone : (∑ a ∈ Finset.univ.filter (fun a => select a = none), P a) = 1 - p)
    (hSome : ∀ b, (∑ a ∈ Finset.univ.filter (fun a => select a = some b), P a) = p * Q b)
    (n : ℕ) (F : List β → ℝ) :
    weightedListMean P n (fun xs => F (xs.filterMap select)) =
      binomialSampleMean p (fun k => weightedListMean Q k F) n := by
  induction n generalizing F with
  | zero => simp [weightedListMean, binomialSampleMean]
  | succ n ih =>
    let G (v : Option β) : ℝ := binomialSampleMean p
      (fun k => weightedListMean Q k (fun ys => F (v.elim ys fun b => b :: ys))) n
    have hStep (a : α) :
        weightedListMean P n (fun xs => F ((a :: xs).filterMap select)) = G (select a) := by
      cases hSel : select a with
      | none => simpa only [G, List.filterMap_cons, hSel, Option.elim] using ih F
      | some b =>
        simpa only [G, List.filterMap_cons, hSel, Option.elim] using
          (ih (fun ys => F (b :: ys)))
    rw [weightedListMean]
    simp_rw [hStep]
    rw [weighted_fiber_option P Q select p hNone hSome G, binomialSampleMean]
    have hShift :
        (∑ b, Q b * G (some b)) =
          binomialSampleMean p (fun k => weightedListMean Q (k + 1) F) n := by
      simp only [G, Option.elim, weightedListMean]
      rw [binomialSampleMean_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [binomialSampleMean_mul_const]
    rw [hShift]
    rfl

/-- The recursive mean is the usual finite array product expectation. -/
theorem weightedListMean_eq_product_sum {α : Type*} [Fintype α] (P : α → ℝ) (F : List α → ℝ)
    (n : ℕ) :
    weightedListMean P n F =
      ∑ w : Fin n → α, (∏ k, P (w k)) * F (List.ofFn w) := by
  induction n generalizing F with
  | zero => simp [weightedListMean]
  | succ n ih =>
    rw [weightedListMean, ← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => mul_assoc _ _ _ |>.symm

end InfoTheory.PaperProofs.MarkovLz78Oscillations
