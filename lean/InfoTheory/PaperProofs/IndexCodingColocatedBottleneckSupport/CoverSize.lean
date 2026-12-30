import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open Real
variable {v a k : ℕ}

def copies (v a : ℕ) := ⌈(v:ℝ) / a * (1 + log v)⌉₊

theorem copies_pos (ha : 0 < a) (hv : a ≤ v) : 0 < copies v a := by
  have hp := ha.trans_le hv
  have hl := log_nonneg (show (1:ℝ) ≤ v by exact_mod_cast hp)
  exact Nat.ceil_pos.mpr (by positivity)

theorem copies_work (ha : 0 < a) (hv : a ≤ v) :
    v * (v-a)^(copies v a) < v^(copies v a) := by
  have hp := ha.trans_le hv
  have hp' : 0 < (v:ℝ) := by positivity
  let r : ℝ := a / (v:ℝ)
  let k := copies v a
  have he : (v:ℝ)/a * (1+log v) ≤ (k:ℝ) := Nat.le_ceil _
  have hr : r * k ≥ 1 + log v := by
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ r by unfold r; positivity)
    rw [← mul_assoc,show r * (v/a:ℝ) = 1 by unfold r;field_simp,one_mul] at h
    exact h
  have hh : ((v:ℝ)-a)/v ≤ exp (-r) := by
    rw [sub_div,div_self hp'.ne']
    exact (by unfold r; linarith [add_one_le_exp (-((a:ℝ)/v))])
  have hu := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hv)) hp'.le) hh k
  rw [← exp_nat_mul] at hu
  have h : (v:ℝ)*(((v:ℝ)-a)/v)^k < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hp'.le)
    conv_lhs => lhs;rw [← exp_log hp']
    rw [← exp_add,exp_lt_one_iff]
    linarith
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← Nat.cast_sub hv] at h
  exact_mod_cast h

theorem copies_upper (ha : 0 < a) (hv : a ≤ v) :
    (copies v a : ℝ)*a ≤ v*(2+log v) := by
  have he : (copies v a : ℝ) < (v:ℝ)/a*(1+log v)+1 := Nat.ceil_lt_add_one (by
    have hl := log_nonneg (show (1:ℝ) ≤ v by exact_mod_cast ha.trans_le hv)
    positivity)
  apply le_trans (mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg a))
  have hf : ((v:ℝ)/a*(1+log v)+1)*a = v*(1+log v)+a := by field_simp
  rw [hf]
  linarith [show (a:ℝ) ≤ v by exact_mod_cast hv]

open Lean in
run_cmd do
  for n in #[``copies, ``copies_pos, ``copies_work, ``copies_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
