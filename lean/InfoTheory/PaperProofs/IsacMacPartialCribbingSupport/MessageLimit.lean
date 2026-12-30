import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Book
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RowColumn
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology
namespace Thinning

theorem growth {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (count r n : ℝ)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => log 2 * ((n:ℝ)*r)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hr).const_mul_atTop (log_pos (by norm_num))
  apply tendsto_atTop_mono _ (Real.tendsto_exp_atTop.comp h)
  intro n
  simp only [Function.comp_apply,← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  exact Nat.le_ceil _

theorem allowance {r δ : ℝ} (hr : 0 ≤ r) (hd : 0 < δ) (B : ℝ)
    (m : ℕ → ℕ) (h0 : r = 0 → ∀ n, m n = 1) :
    ∀ᶠ n in atTop, count r n = m n ∨ 3*B^2 ≤ (count r n : ℝ)*δ^2 := by
  rcases hr.eq_or_lt with h|h
  · exact Eventually.of_forall fun n => Or.inl (by simp [count,← h,h0 h.symm])
  filter_upwards [(growth h).eventually (eventually_ge_atTop (3*B^2/δ^2))] with n hn
  exact Or.inr ((div_le_iff₀ (by positivity : 0 < δ^2)).mp hn)

theorem padded_count {r s : ℝ} (hr : 0 ≤ r) (hs : r < s) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, count r n ≤ count (k*s) (n/k) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (k*s/(s-r)))] with n hn
  have ha := (div_le_iff₀ (sub_pos.mpr hs)).mp hn
  have hb : (n:ℝ) ≤ k*((n/k:ℕ):ℝ) + k := by
    exact_mod_cast (show n ≤ k*(n/k)+k by have := Nat.mod_add_div n k; have := Nat.mod_lt n hk; omega)
  apply Nat.ceil_mono
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [ha,mul_le_mul_of_nonneg_right hb (hr.trans hs.le)]
end Thinning
open Lean in
run_cmd do
  for n in #[``Thinning.growth, ``Thinning.allowance, ``Thinning.padded_count] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
