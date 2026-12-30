import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Slice
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Budget
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TypeData
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {s : Bool} {D : ℤ} {n N : ℕ} {l u v w δ a b c t : ℝ}

def thresholdD (D : ℤ) : ℝ := 1 + 2*(D:ℝ)^2 + 2*D

structure Tuned (D : ℤ) (n N : ℕ) (l u δ a b c t : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  ht : 8 ≤ t
  hn : 4 ≤ (N:ℝ)
  hd : 2*(D:ℝ) ≤ 4*N
  mass : thresholdD D*8*N*a ≤ exp (n*l)
  diag : 12*t^5 ≤ 4*N
  bad : 12*t^5*c*a^2 ≤ exp (n*δ)
  rival : 12*t^5*b*(8*N) ≤ exp (n*u)

variable (X : TypeData s D n l u v w δ a b c)

def TypeData.L (X : TypeData s D n l u v w δ a b c) :=
  (X.T.card:ℝ)^2 * (b/exp (n*(X.h+u)))

theorem TypeData.error (H : Tuned D n N l u δ a b c t) {q : ℕ} (hq : 0 < (q:ℝ))
    (hl : 4*N ≤ X.T.card*(1/(q:ℝ))) (hu : X.T.card*(1/(q:ℝ)) ≤ 8*N) :
    4*pairError q X.T X.G X.L ≤ (X.T.card*(1/(q:ℝ)))^2/t^5 := by
  have ht : 0 < t := by linarith [H.ht]
  have hb := H.hb
  have hm : 0 < (X.T.card:ℝ) := by exact_mod_cast X.nonempty.card_pos
  apply pair_budget hm hq ht (H.diag.trans hl)
  · exact (mul_le_mul_of_nonneg_left X.bad (by positivity : 0 ≤ 12*t^5)).trans
      (bad_budget H.ha ht X.lower H.bad)
  exact rival_budget hm hb ht hq X.upper
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans H.rival)

open Lean in
run_cmd do
  for n in #[``thresholdD, ``TypeData.L, ``TypeData.error] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
