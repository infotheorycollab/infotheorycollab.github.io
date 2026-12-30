import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.LiminfLimsup
import Lean.Util.CollectAxioms

/-! Equivalent formulations of finite Cesàro mean delay. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

open Filter
open scoped ENNReal

/-- Finiteness of the limsup of the mean total delay per slot is equivalent
to an eventual finite linear bound on total delay. The latter can be used
directly with the pathwise backlog estimate. -/
theorem finite_cesaro_delay_iff_eventually_le (D : ℕ → ℝ≥0∞) :
    limsup (fun t => D t / (t : ℝ≥0∞)) atTop < ∞ ↔
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t : ℕ in atTop, D t ≤ ENNReal.ofReal (L * t) := by
  constructor
  · intro h
    obtain ⟨B, hB₀, hBtop⟩ := exists_between h
    refine ⟨B.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hB₀, eventually_gt_atTop (0 : ℕ)] with t ht ht₀
    have htENN : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht₀.ne'
    have hmul := (ENNReal.div_le_iff htENN (ENNReal.natCast_ne_top t)).mp ht.le
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hBtop.ne,
      ENNReal.ofReal_natCast]
    exact hmul
  · rintro ⟨L, hL, hbound⟩
    refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) (ENNReal.ofReal_lt_top (r := L))
    filter_upwards [hbound, eventually_gt_atTop (0 : ℕ)] with t ht ht₀
    have htENN : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht₀.ne'
    apply (ENNReal.div_le_iff htENN (ENNReal.natCast_ne_top t)).mpr
    simpa only [ENNReal.ofReal_mul hL, ENNReal.ofReal_natCast] using ht

open Lean Elab Command in
run_cmd do
  let extra := (← Lean.collectAxioms ``finite_cesaro_delay_iff_eventually_le).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "finite_cesaro_delay_iff_eventually_le depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
