import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.LabelEntropy

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {r s : ℝ}
def degree (r : ℝ) := ⌈Real.logb 2 (1/r)⌉₊
def dyadic (r : ℝ) := 1/(2:ℝ)^degree r

lemma dyadic_bounds (hr : 0 < r) (hr' : r ≤ 1/4) :
    2 ≤ degree r ∧ dyadic r ≤ r ∧ r < 2 * dyadic r := by
  have h1 : (1:ℝ) < 2 := by norm_num
  have h2 : 0 < 1/r := by positivity
  have hl : 2 ≤ Real.logb 2 (1/r) := by
    rw [Real.le_logb_iff_rpow_le h1 h2, Real.rpow_two]
    exact (le_div_iff₀ hr).mpr (by linarith)
  have hu : Real.logb 2 (1/r) ≤ (degree r : ℝ) := Nat.le_ceil _
  have hd : 2 ≤ degree r := by exact_mod_cast hl.trans hu
  have hu' := (Real.logb_le_iff_le_rpow h1 h2).mp hu
  rw [Real.rpow_natCast] at hu'
  have ht : (degree r : ℝ)-1 < Real.logb 2 (1/r) := by
    apply sub_lt_iff_lt_add.mpr
    exact Nat.ceil_lt_add_one (by linarith)
  rw [Real.lt_logb_iff_rpow_lt h1 h2,Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    Real.rpow_natCast,Real.rpow_one] at ht
  unfold dyadic
  refine ⟨hd,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hr).mp hu'
  · field_simp at ht ⊢
    linarith

lemma dyadic_pos (r : ℝ) : 0 < dyadic r := by unfold dyadic; positivity

lemma dyadic_mono (hr : 0 < r) (hs : r ≤ s) : dyadic r ≤ dyadic s := by
  have hd : degree s ≤ degree r := Nat.ceil_mono
    (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (one_div_pos.mpr (hr.trans_le hs)) (one_div_le_one_div_of_le hr hs))
  unfold dyadic
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hd)

open Lean in
run_cmd do
  for nm in #[``dyadic_bounds, ``dyadic_pos, ``dyadic_mono] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
