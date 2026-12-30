import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Decomposition
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Tangent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem F_identity (q : Weight) (h : 0 < q.val) (k : q.val < 1) :
    F q = q.val*(1-2*q.val)*(-log q.val) - 2*q.val*(1-q.val)*log 2 +
      (1-q.val^2)*log (1+q.val) + q.val*(1-q.val)*log (1-q.val) := by
  have h₀ := sub_pos.mpr k
  have h₁ : 0 < 1+q.val := by positivity
  have h₂ : 1-(single q).val = (1-q.val)/(1+q.val) := by
    simp only [single]
    field_simp
    ring
  have he {x : ℝ} (hx : 0 < x) : entTerm x = -x*log x := by
    rw [entTerm,ite_eq_right hx.not_ge]
  unfold F binEnt
  rw [h₂,he h,he h₀,he (div_pos h₀ h₁)]
  simp only [single]
  rw [he (div_pos (by positivity : 0 < 2*q.val) h₁),
    log_div (by positivity) h₁.ne',log_mul (by norm_num) h.ne',log_div h₀.ne' h₁.ne']
  field_simp
  ring

theorem F_lower (q : Weight) (h : 0 < q.val) (k : q.val < 1) :
    (1-2*q.val)*(-log q.val) - (2-q.val)*log 2 + (1-2*q.val) ≤
    (F q-q.val^2*log 2)/q.val := by
  have h₀ := sub_pos.mpr k
  have h₁ : 0 < 1+q.val := by positivity
  have a := tangent (x := 1+q.val) h₁.le zero_lt_one
  have b := tangent (x := 1-q.val) h₀.le zero_lt_one
  rw [entTerm,ite_eq_right h₁.not_ge,log_one] at a
  rw [entTerm,ite_eq_right h₀.not_ge,log_one] at b
  rw [le_div_iff₀ h,F_identity q h k]
  linarith only [mul_le_mul_of_nonneg_left a h₀.le,mul_le_mul_of_nonneg_left b h.le]

open Lean in
run_cmd do
  for n in #[``F_identity, ``F_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
