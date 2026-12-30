import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The BEC mask average, unravelled from the latest symbol backwards. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

/-- Expectation of a statistic of the positions revealed among 0,...,n-1.
Each position is included independently with probability t. -/
def maskAvg (t : ℝ) : ℕ → (Finset ℕ → ℝ) → ℝ
  | 0, f => f ∅
  | n+1, f => (1-t)*maskAvg t n f + t*maskAvg t n (fun M => f (insert n M))

theorem maskAvg_lower {t c : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (n : ℕ) (f : Finset ℕ → ℝ) (hf : ∀ M, c ≤ f M) : c ≤ maskAvg t n f := by
  induction n generalizing f with
  | zero => exact hf ∅
  | succ n ih =>
    rw [maskAvg]
    linarith only [mul_le_mul_of_nonneg_left (ih f hf) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left (ih (fun M => f (insert n M)) (fun M => hf _)) ht]

theorem maskAvg_gap (t L : ℝ) (n : ℕ) (f g : Finset ℕ → ℝ) :
    maskAvg t n (fun M => L + f M - g M) = L + maskAvg t n f - maskAvg t n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [maskAvg]
    rw [ih f g, ih (fun M => f (insert n M)) (fun M => g (insert n M))]
    ring

/-- If a revealed lag j+1 alone guarantees gain F j, the actual expected gain
over the independent erasures has this lower bound. B is the gain without data.
Peeling the newest mask bit first avoids conditioning on null events. -/
theorem maskAvg_pair {t B : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hB : 0 ≤ B)
    (n K : ℕ) (hK : K ≤ n) (f : Finset ℕ → ℝ) (F : ℕ → ℝ)
    (hbase : ∀ M, B ≤ f M) (hF : ∀ j < K, F j ≤ 1)
    (hpair : ∀ j < K, ∀ M, n - (j+1) ∈ M → F j ≤ f M) :
    (1-(K:ℝ)*t)*B + t*(∑ j ∈ range K, F j) - (K:ℝ)^2*t^2 ≤ maskAvg t n f := by
  induction K generalizing n F with
  | zero => simpa using maskAvg_lower ht hu n f hbase
  | succ K ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hK)
    | succ n =>
      have htail : ∀ j < K, F (j+1) ≤ 1 := fun j hj => hF _ (Nat.succ_lt_succ hj)
      have ha := ih n (Nat.le_of_succ_le_succ hK) (fun j => F (j+1)) htail
        (fun j hj M hm => hpair _ (Nat.succ_lt_succ hj) M (by simpa using hm))
      have hb := maskAvg_lower ht hu n (fun M => f (insert n M))
        (c := F 0) (fun M => hpair 0 (Nat.succ_pos _) _ (by simp))
      have hs : (∑ j ∈ range K, F (j+1)) ≤ (K:ℝ) := by
        calc
          _ ≤ ∑ _j ∈ range K, (1:ℝ) := sum_le_sum fun j hj => htail _ (mem_range.mp hj)
          _ = _ := by simp
      rw [maskAvg, sum_range_succ', Nat.cast_succ]
      linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_left hb ht, mul_le_mul_of_nonneg_left hs (sq_nonneg t),
        show 0 ≤ (K:ℝ)*t^2*B by positivity, show 0 ≤ (K:ℝ)^2*t^3 by positivity,
        show 0 ≤ (K:ℝ)*t^2 by positivity, sq_nonneg t]

end
run_cmd do
  for result in #[``maskAvg_lower, ``maskAvg_gap, ``maskAvg_pair] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
