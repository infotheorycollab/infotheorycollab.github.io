import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Fraction
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.JS
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Hel
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Tri

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



/-- Generator values, derivatives, and exclusions in Example 1. -/
theorem named_generators :
    Profile hellinger 1 (1/2) ∧ Profile js (log 2 / 2) (1/4) ∧ Profile triangular 1 1 :=
  ⟨hellinger_profile,js_profile,triangular_profile⟩

/-- Scope of the necessary endpoint test in Remark 2. -/
theorem intermediate_slope_test {a : ℝ} (hl : golden ≤ a) (hu : a < 1) :
    0 < a ∧ (-1)/(a*(a-1))+2*(1/(a-1))+1 ≤ 0 := by
  have hr : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  unfold golden at hl
  have ha : 0 < a := by nlinarith
  have hb : a-1 < 0 := sub_neg.mpr hu
  have heq : ((-1)/(a*(a-1))+2*(1/(a-1))+1)*(a*(a-1)) = -(1-a-a^2) := by
    field_simp [hb.ne]
    ring
  refine ⟨ha,?_⟩
  by_contra! h
  have he := mul_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg ha hb)
  rw [heq] at he
  nlinarith [mul_nonneg (show 0 ≤ 2*a+1-Real.sqrt 5 by linarith)
    (show 0 ≤ 2*a+1+Real.sqrt 5 by linarith)]

open Lean in
run_cmd do
  for n in #[``named_generators, ``intermediate_slope_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
