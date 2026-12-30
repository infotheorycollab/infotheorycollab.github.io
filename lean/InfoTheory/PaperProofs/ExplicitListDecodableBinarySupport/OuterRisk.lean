import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterLists

/-! A logarithmic slack condition yielding exponentially small failure. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Real Finset
open scoped Classical

def slack (q N M ℓ g : ℕ) : Prop :=
  log M + N*(2*log 2+1) ≤ g * (log q-log ℓ)

theorem risk_bound {q N M ℓ g : ℕ} (hq : 0 < q) (hM : 0 < M) (hℓ : 0 < ℓ)
    (h : slack q N M ℓ g) :
    risk q N M q ℓ g ≤ exp (-(N:ℝ)) := by
  unfold risk frac
  rw [← Real.log_le_log_iff (by positivity) (exp_pos _),log_exp]
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_div (by positivity) (by positivity), Nat.cast_mul]
  unfold slack at h
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg N)]

theorem count_or {A : Type} [Fintype A] (P Q : A → Prop) :
    count (fun a => P a ∨ Q a) ≤ count P + count Q := by
  simp_rw [count_eq]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp,hq] <;> norm_num

open Lean in
run_cmd do
  for n in #[``slack, ``risk_bound, ``count_or] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
