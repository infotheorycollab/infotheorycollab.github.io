import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar estimates for the binary ISI converse and the quartic KL expansion. -/

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-- Scalar part of the Padé–Cauchy–Schwarz converse, including the zero eigenvalue. -/
theorem pade_log_gap {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 * (1 + 2 / 3 * x)) ≤ x - Real.log (1 + x) := by
  let f := fun t : ℝ => t - Real.log (1 + t) - t ^ 2 / (2 * (1 + 2 / 3 * t))
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (t ^ 3 / ((1 + t) * (3 + 2 * t) ^ 2)) t := by
    have h := hasDerivAt_id' t
    have ha : 1 + t ≠ 0 := by positivity
    have hb : 2 * (1 + 2 / 3 * t) ≠ 0 := by positivity
    convert (h.sub ((h.const_add 1).log ha)).sub
      ((h.pow 2).div ((((h.const_mul (2 / 3)).const_add 1).const_mul 2)) hb) using 1
    simp only [Pi.pow_apply]
    field_simp
    <;> ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(hd t ht').deriv]
      positivity
  have h := hm (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (show x ∈ Set.Ici 0 from hx) hx
  simpa [f, sub_nonneg] using h

/-- The cubic Taylor polynomial majorizes log on the whole positive half-line. -/
theorem log_le_cubic {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ (x - 1) - (x - 1) ^ 2 / 2 + (x - 1) ^ 3 / 3 := by
  let f := fun t : ℝ => (t - 1) - (t - 1) ^ 2 / 2 + (t - 1) ^ 3 / 3 - Real.log t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f ((t - 1) ^ 3 / t) t := by
    have h := (hasDerivAt_id' t).sub_const 1
    convert ((h.sub ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).sub
      (Real.hasDerivAt_log ht.ne') using 1
    field_simp
    <;> ring
  have hmin : f 1 ≤ f x := by
    rcases le_total x 1 with h | h
    · have hm : AntitoneOn f (Set.Icc x 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc x 1)
        · exact fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
        · exact fun t ht => (hd t (hx.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc x 1 := interior_subset ht
          have hp := hx.trans_le ht'.1
          rw [(hd t hp).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide : Odd 3)
            (sub_nonpos.mpr ht'.2)) hp.le
      exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    · have hm : MonotoneOn f (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · exact fun t ht => (hd t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
        · exact fun t ht => (hd t (lt_of_lt_of_le zero_lt_one (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : 1 ≤ t := interior_subset ht
          have hp := zero_lt_one.trans_le ht'
          rw [(hd t hp).deriv]
          exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht') _) hp.le
      exact hm (show (1 : ℝ) ∈ Set.Ici 1 from Set.mem_Ici.mpr le_rfl) (show x ∈ Set.Ici 1 from h) h
  simpa [f, sub_nonneg] using hmin

/-- Equation quartic-scalar, obtained by multiplying the cubic bound by x. -/
theorem quartic_kl {x : ℝ} (hx : 0 < x) :
    x * Real.log x - x + 1 ≤
      1 / 2 * (x - 1) ^ 2 - 1 / 6 * (x - 1) ^ 3 + 1 / 3 * (x - 1) ^ 4 := by
  linarith only [mul_le_mul_of_nonneg_left (log_le_cubic hx) hx.le]

open Lean Elab Command in
run_cmd do
  for n in [``pade_log_gap, ``log_le_cubic, ``quartic_kl] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
