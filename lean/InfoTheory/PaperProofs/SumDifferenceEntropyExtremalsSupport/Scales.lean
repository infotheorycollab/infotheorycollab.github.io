import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Size
import Mathlib.Analysis.SpecialFunctions.Exp
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real


theorem choose_scale {M N D : ℝ} (hN : 0 < N) (hd : 1 ≤ D) (hu : D*8*N ≤ M) :
    ∃ q : ℕ, q.Prime ∧ D < q ∧ 4*N ≤ M*(1/(q:ℝ)) ∧ M*(1/(q:ℝ)) ≤ 8*N := by
  have h : D ≤ M/(8*N) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨q,hq,hl,he⟩ := find_prime _ (hd.trans h)
  have hq' : 0 < (q:ℝ) := lt_trans (by linarith : (0:ℝ) < M/(8*N)) hl
  refine ⟨q,hq,h.trans_lt hl,?_,?_⟩
  · rw [← mul_div_assoc,mul_one,le_div_iff₀ hq']
    field_simp at he
    linarith
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hq']
  linarith [(div_lt_iff₀ (by positivity : 0 < 8*N)).mp hl]

theorem label_budget {M N q a b n v h B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hm : exp (n*h)/a ≤ M) (hu : M*(1/q) ≤ 8*N)
    (hc : B ≤ b*exp (n*(h+v))) :
    8*(B*(1/q)+1) ≤ 64*N*a*b*exp (n*v)+8 := by
  rw [mul_add, exp_add] at hc
  have h₁ := (div_le_iff₀ ha).mp hm
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ b * exp (n*v))
  have h₃ := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ a*b*exp (n*v))
  have h₄ : B ≤ M*a*b*exp (n*v) := by linarith only [h₂,hc]
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ 1/q)]

open Lean in
run_cmd do
  for n in #[``choose_scale, ``label_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
