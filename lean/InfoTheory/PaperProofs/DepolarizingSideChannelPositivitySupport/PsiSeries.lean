import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClosedBkm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The power series for the scalar BKM function in Lemma 2. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

/-- The odd logarithmic series gives the power series for ψ on its full stated domain. -/
theorem psiFn_hasSum {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    HasSum (fun k : ℕ => x ^ k / (2 * (k : ℝ) + 1)) (psiFn x) := by
  rcases eq_or_lt_of_le hx₀ with hx | hx
  · subst x
    rw [psiFn_zero]
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    funext k
    cases k <;> simp
  · let t := Real.sqrt x
    have ht₀ : 0 < t := Real.sqrt_pos.mpr hx
    have ht₁ : t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hx₁)
    have hSq : t ^ 2 = x := Real.sq_sqrt hx.le
    have hAbs : |t| < 1 := by rwa [abs_of_pos ht₀]
    have hLog : psiFn x = (Real.log (1 + t) - Real.log (1 - t)) / (2 * t) := by
      rw [psiFn_eq_log hx hx₁]
      change Real.log ((1 + t) / (1 - t)) / (2 * t) = _
      rw [Real.log_div (by linarith : 1 + t ≠ 0) (by linarith : 1 - t ≠ 0)]
    rw [hLog]
    have hTerm (k : ℕ) :
        2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1) / (2 * t) =
          x ^ k / (2 * (k : ℝ) + 1) := by
      rw [pow_succ, pow_mul, hSq, div_eq_iff (by positivity : 2 * t ≠ 0)]
      simp only [one_div, div_eq_mul_inv]
      ring
    simpa only [hTerm] using (Real.hasSum_log_sub_log_of_abs_lt_one hAbs).div_const (2 * t)

/-- The power-series identity as written in Lemma 2. -/
theorem psiFn_eq_tsum {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    psiFn x = ∑' k : ℕ, x ^ k / (2 * (k : ℝ) + 1) :=
  (psiFn_hasSum hx₀ hx₁).tsum_eq.symm

run_cmd do
  for result in #[``psiFn_hasSum, ``psiFn_eq_tsum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
