import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import Mathlib.Algebra.Order.Floor.Semiring

/-! The integer window used in the subcritical finite-alphabet lower bound. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Geometric survival written in terms of the log-arrival parameter. -/
theorem xGrid_eq_exp_aParam {q : ℝ} (hq1 : q < 1) (t : ℕ) :
    xGrid q t = Real.exp (-aParam q * (t : ℝ)) := by
  rw [xGrid, ← Real.exp_log (sub_pos.mpr hq1), ← Real.exp_nat_mul]
  unfold aParam
  congr 1 <;> ring

/-- The window contains more than `m` slots. Survival at its lower endpoint
is small relative to the optimal tail at the upper endpoint, and that upper
endpoint retains the exact exponent in the alphabet size. -/
theorem exists_subcritical_slot_window {a c A : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hca : c < a) (hA : 0 < A) (t₀ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, ∃ k N : ℕ, t₀ ≤ k ∧ m < N - k ∧
      Real.exp (-a * ((k + 1 : ℕ) : ℝ)) ≤ A / 2 * Real.exp (-c * (N : ℝ)) ∧
      K * Real.exp (-c * (m : ℝ) / (1 - c / a)) ≤ Real.exp (-c * (N : ℝ)) := by
  let α := c / a
  let w := 1 - α
  have hα : 0 < α := div_pos hc ha
  have hw : 0 < w := sub_pos.mpr ((div_lt_one ha).mpr hca)
  have haα : a * α = c := by
    rw [mul_comm]
    exact div_mul_cancel₀ c ha.ne'
  let d := max t₀ (Nat.ceil (-Real.log (A / 2) / a))
  have hd : -Real.log (A / 2) / a ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hdLog : -a * (d : ℝ) ≤ Real.log (A / 2) := by
    have h := (div_le_iff₀ ha).mp hd
    linarith only [h]
  let K := Real.exp (-c * (((d : ℝ) + 2) / w + 1))
  refine ⟨K, Real.exp_pos _, fun m => ?_⟩
  let y := ((m : ℝ) + (d : ℝ) + 2) / w
  let N := Nat.ceil y
  let j := Nat.ceil (α * (N : ℝ))
  let k := j + d
  have hCast : (k : ℝ) = (j : ℝ) + (d : ℝ) := Nat.cast_add _ _
  have hNlo : (m : ℝ) + (d : ℝ) + 2 ≤ (N : ℝ) * w := (div_le_iff₀ hw).mp (Nat.le_ceil y)
  have hNhi : (N : ℝ) < y + 1 := Nat.ceil_lt_add_one (div_nonneg (by positivity) hw.le)
  have hjlo : α * (N : ℝ) ≤ (j : ℝ) := Nat.le_ceil _
  have hjhi : (j : ℝ) < α * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hWindow : (m : ℝ) + (k : ℝ) < (N : ℝ) := by
    rw [hCast]
    dsimp only [w] at hNlo
    linarith only [hNlo, hjhi]
  have hWindowNat : m + k < N := by exact_mod_cast hWindow
  have hd₀ : t₀ ≤ d := le_max_left _ _
  have hk₀ : d ≤ k := by dsimp only [k]; omega
  refine ⟨k, N, hd₀.trans hk₀, by omega, ?_, ?_⟩
  · have hLate : c * (N : ℝ) ≤ a * (j : ℝ) := by
      simpa only [← mul_assoc, haα] using mul_le_mul_of_nonneg_left hjlo ha.le
    calc
      Real.exp (-a * ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-c * (N : ℝ) - a * (d : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_add, Nat.cast_one, hCast]
        nlinarith only [hLate, ha]
      _ = Real.exp (-a * (d : ℝ)) * Real.exp (-c * (N : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ A / 2 * Real.exp (-c * (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (Real.exp_le_exp.mpr hdLog).trans_eq (Real.exp_log (half_pos hA))
  · change K * Real.exp (-c * (m : ℝ) / w) ≤ _
    rw [show K = Real.exp (-c * (((d : ℝ) + 2) / w + 1)) from rfl, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hNhi.le hc.le
    calc
      _ = -(c * (y + 1)) := by dsimp only [y]; ring
      _ ≤ -c * (N : ℝ) := by linarith only [h]

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``xGrid_eq_exp_aParam, ``exists_subcritical_slot_window] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
