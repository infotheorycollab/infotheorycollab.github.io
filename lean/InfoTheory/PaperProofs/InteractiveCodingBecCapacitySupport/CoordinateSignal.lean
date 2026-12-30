import InfoTheory.Bridge.CoverThomas
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- The three informative coordinate types, with the old symbol taken as false. -/
inductive CoordinateType where
  | newness
  | flagsZero
  | flagsOne
  deriving DecidableEq

instance : Fintype CoordinateType where
  elems := {.newness, .flagsZero, .flagsOne}
  complete c := by cases c <;> decide

namespace CoordinateType

def changed (b : Bool) : CoordinateType → Bool
  | .newness => true
  | .flagsZero => !b
  | .flagsOne => b

def distinguishes : CoordinateType → Bool
  | .newness => false
  | _ => true

def law (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1 / 2) : ProbDist CoordinateType where
  pmf
    | .newness => 1 - 2 * p
    | _ => p
  nonneg c := by cases c <;> dsimp <;> linarith
  sum_one := by
    have huniv : (Finset.univ : Finset CoordinateType) =
      {.newness, .flagsZero, .flagsOne} := by
      ext c
      cases c <;> simp
    rw [huniv]
    simp <;> ring

private theorem iid_none {α : Type*} [Fintype α] (P : ProbDist α) (flag : α → Bool)
    (n : ℕ) :
    (∑ z : Fin n → α, (Bridge.iidDist P n).pmf z *
      (if ∀ i, flag (z i) = false then 1 else 0)) =
        (∑ c : α, P.pmf c * (if flag c = false then 1 else 0)) ^ n := by
  classical
  trans ∏ _ : Fin n, ∑ c : α, P.pmf c * (if flag c = false then 1 else 0)
  · rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [Bridge.iidDist]
    rw [Finset.prod_mul_distrib]
    congr 1
    split_ifs with h
    · simp [h]
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · simp

noncomputable def wait {α : Type*} [Fintype α] (P : ProbDist α) (flag : α → Bool) (n : ℕ) : ℝ :=
  ∑ z : Fin n → α, (Bridge.iidDist P n).pmf z * (if ∀ i, flag (z i) = false then 1 else 0)

private theorem wait_changed (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1 / 2) (b : Bool) (n : ℕ) :
    wait (law p hp hp') (changed b) n = p ^ n := by
  unfold wait
  rw [iid_none]
  congr 1
  have huniv : (Finset.univ : Finset CoordinateType) =
      {.newness, .flagsZero, .flagsOne} := by
    ext c
    cases c <;> simp
  rw [huniv]
  cases b <;> simp [law, changed]

private theorem wait_distinguishes (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1 / 2) (n : ℕ) :
    wait (law p hp hp') distinguishes n = (1 - 2 * p) ^ n := by
  unfold wait
  rw [iid_none]
  congr 1
  have huniv : (Finset.univ : Finset CoordinateType) =
      {.newness, .flagsZero, .flagsOne} := by
    ext c
    cases c <;> simp
  rw [huniv]
  simp [law, distinguishes]

/-- The tail sum for time until update certification plus the tail sum for time
until a distinguishing sample, weighted by the probability that the first
certifying sample has the newness-only type. The type sequence is independent
and identically distributed, including across the two stages. -/
noncomputable def usefulDeliveries (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1 / 2) (b : Bool) : ℝ :=
  (∑' n, wait (law p hp hp') (changed b) n) +
    (∑' n, wait (law p hp hp') (changed b) n * (law p hp hp').pmf .newness) *
      (∑' n, wait (law p hp hp') distinguishes n)

theorem non_speculative_bound (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1 / 2) (b : Bool) :
    usefulDeliveries p hp hp' b =
      1 / (1 - p) + (1 - 2 * p) / ((1 - p) * (2 * p)) ∧
    usefulDeliveries p hp hp' b = 1 / (2 * p * (1 - p)) ∧
    2 ≤ usefulDeliveries p hp hp' b ∧
    (usefulDeliveries p hp hp' b = 2 ↔ p = 1 / 2) := by
  have hp1 : 0 < 1 - p := by linarith
  have h := hasSum_geometric_of_lt_one hp.le (by linarith : p < 1)
  have h' := hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - 2*p)
    (by linarith : 1 - 2*p < 1)
  have heq : usefulDeliveries p hp hp' b = 1 / (2 * p * (1 - p)) := by
    unfold usefulDeliveries
    simp only [wait_changed, wait_distinguishes]
    change (∑' n : ℕ, p^n) + (∑' n : ℕ, p^n * (1 - 2*p)) *
      (∑' n : ℕ, (1 - 2*p)^n) = _
    rw [h.tsum_eq, (h.mul_right (1 - 2*p)).tsum_eq, h'.tsum_eq]
    field_simp [hp.ne', hp1.ne', show 1 - (1 - 2*p) ≠ 0 by linarith]
    <;> ring
  have hden : 0 < 2 * p * (1 - p) := by positivity
  rw [heq]
  refine ⟨?_, rfl, (le_div_iff₀ hden).mpr ?_, ?_⟩
  · field_simp [hp.ne', hp1.ne'] <;> ring
  · nlinarith [sq_nonneg (p - 1/2)]
  · rw [div_eq_iff hden.ne']
    constructor
    · intro h
      have hz : (p - 1/2)^2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · rintro rfl
      norm_num

end CoordinateType
end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
