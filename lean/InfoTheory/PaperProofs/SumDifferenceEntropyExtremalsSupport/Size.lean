import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Prime
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real


theorem compression_budget {m t x y e p : ℝ}
    (hm : 16 ≤ m) (ht : 8 ≤ t) (hx : m/2 ≤ x) (hu : x ≤ 2*m)
    (hp : m^2*t^5 < p) (he : e ≤ m^2/t^5)
    (hy : (x-y)*(m/t^2) ≤ e + 4*(x^4/p)) : m/4 ≤ y := by
  have hm' : 0 < m := by linarith
  have ht' : 0 < t := by linarith
  have h₁ : x^4/p ≤ (2*m)^4/(m^2*t^5) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (by linarith) hu 4) (by positivity) hp.le
  have h₂ : (2*m)^4/(m^2*t^5) = 16*(m^2/t^5) := by field_simp; ring
  have h₃ : 260 ≤ t^3 := by
    have h := pow_le_pow_left₀ (by norm_num) ht 3
    linarith
  have h₄ : 65*(m^2/t^5) ≤ (m/4)*(m/t^2) := by
    field_simp
    nlinarith only [h₃]
  have h₅ : (x-y)*(m/t^2) ≤ (m/4)*(m/t^2) := by linarith only [hy,h₁,h₂,he,h₄]
  linarith [(le_of_mul_le_mul_right h₅ (by positivity : 0 < m/t^2))]

theorem projection_scale {m t x : ℝ} (_hm : 16 ≤ m) (ht : 8 ≤ t)
    (hx : 0 ≤ x) (hu : x ≤ 2*m) : 4*x^2 ≤ m^2*t^5 := by
  have h₁ := pow_le_pow_left₀ hx hu 2
  have h₂ : 16 ≤ t^5 := by linarith [pow_le_pow_left₀ (by norm_num) ht 5]
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg m)]

open Lean in
run_cmd do
  for n in #[``compression_budget, ``projection_scale] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
