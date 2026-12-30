import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Scales
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open Filter

theorem eventually_exp {r : ℝ} (hr : 0 < r) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*((n:ℝ)+1)^k ≤ exp (n*r) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)*r) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hr
  have ht := (tendsto_exp_div_pow_atTop k).comp h
  filter_upwards [ht.eventually (eventually_ge_atTop (C*exp r/r^k))] with n hn
  change C*exp r/r^k ≤ exp (((n:ℝ)+1)*r)/(((n:ℝ)+1)*r)^k at hn
  rw [mul_pow,add_mul,one_mul,exp_add] at hn
  field_simp at hn
  linarith only [hn]

theorem eventually_compare {r l : ℝ} (hr : r < l) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*((n:ℝ)+1)^k * exp (n*r) ≤ exp (n*l) := by
  filter_upwards [eventually_exp (sub_pos.mpr hr) C k] with n hn
  rwa [mul_sub,exp_sub,le_div_iff₀ (exp_pos _)] at hn

open Lean in
run_cmd do
  for n in #[``eventually_exp, ``eventually_compare] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
