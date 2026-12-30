import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterExistence
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterNonlinear

/-! Elementary finite conditions on lengths and rates suffice for the
outer-code failure probabilities to be strictly below one. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Real

variable {N n q M k : ℕ}

lemma risk_tail (h : 8*n ≤ N) : n*exp (-(N:ℝ)) ≤ 1/8 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<8)]
  have hh : 8*(n:ℝ) ≤ N := by exact_mod_cast h
  linarith [add_one_le_exp (N:ℝ)]

lemma ratio_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : log 8 + log x ≤ log y) :
    x/y ≤ 1/8 := by
  rw [div_le_div_iff₀ hy (by norm_num : (0:ℝ)<8),one_mul,mul_comm]
  rw [← log_le_log_iff (by positivity) hy,log_mul (by norm_num) hx.ne']
  exact hh

lemma linear_budget (hq : 0 < q) (hM : 0 < M) (hn : 8*n ≤ N)
    (ha : log 8 + log M ≤ N*log q)
    (hb : log 8 + (N*log 2 + k*log q) ≤ log M) :
    linearFailure q N M k n < 1 := by
  have h₁ : (M:ℝ)/(q:ℝ)^N ≤ 1/8 := ratio_bound (by positivity) (by positivity)
    (by rwa [log_pow])
  have h₂ : 2^N*(q:ℝ)^k/M ≤ 1/8 := ratio_bound (by positivity) (by positivity)
    (by rwa [log_mul (by positivity) (by positivity),log_pow,log_pow])
  unfold linearFailure
  linarith [risk_tail hn]

lemma nonlinear_budget (hq : 0 < q) (hM : 0 < M) (hn : 8*n ≤ N)
    (ha : log 8 + log M ≤ N*log q) :
    nonlinearFailure q N M n < 1 := by
  have h₁ : (M:ℝ)/(q:ℝ)^N ≤ 1/8 := ratio_bound (by positivity) (by positivity)
    (by rwa [log_pow])
  unfold nonlinearFailure
  rw [mul_div_assoc]
  linarith [risk_tail hn]

open Lean in
run_cmd do
  for n in #[``risk_tail, ``ratio_bound, ``linear_budget, ``nonlinear_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
