import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ObserverScore
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue Record
open scoped Classical
namespace Xor
variable {n : ℕ}

theorem word_bits (p : ProbDist (Fin n → Bool)) : shannonEntropy p ≤ n := by
  have h := word_subadd p
  apply h.trans
  simpa using (sum_le_sum (s:=univ) fun i _ => bit_bound (p.map (fun w => w i)))

/-- A relaxation of the first branch of (10a), separately for each
public auxiliary value. Each strategy is a projection of a private draw.
The output predictor may read any function of the enlarged observation.
The coarse transcript laws are the two directional binary words given
the corresponding receiver side information. -/
structure Report (F : Frame n) where
  K : Type
  J : Type
  [fk : Fintype K]
  [fj : Fintype J]
  f : F.M → K
  g : F.N → J
  P : Observer F.N F.L K n
  Q : Observer F.M F.L J n
  hp : ∀ x y, 0 < F.left.pmf x → 0 < F.right.pmf y →
      0 < (P (label F.c x y) y x.1).pmf (f x.2)
  hq : ∀ x y, 0 < F.left.pmf x → 0 < F.right.pmf y →
      0 < (Q (label F.c x y) x y.1).pmf (g y.2)
  a : ProbDist (Fin n → Bool)
  b : ProbDist (Fin n → Bool)
  cost₁ : ℝ
  cost₂ : ℝ
  ha : 0 ≤ cost₁
  hb : 0 ≤ cost₂

namespace Report
attribute [instance] fk fj
variable {F : Frame n} (T : Report F)

def first := shannonEntropy T.a - F.spent₁ T.f + F.gain₁ T.f T.P - T.cost₁
def second := shannonEntropy T.b - F.spent₂ T.g + F.gain₂ T.g T.Q - T.cost₂

theorem first_le : T.first / n ≤ F.available₁ := by
  rw [← F.cancel₁ T.f]
  unfold first
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [word_bits T.a,F.gain₁_le T.f T.P T.hp,T.ha]

theorem second_le : T.second / n ≤ F.available₂ := by
  rw [← F.cancel₂ T.g]
  unfold second
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [word_bits T.b,F.gain₂_le T.g T.Q T.hq,T.hb]
end Report
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.word_bits, ``Xor.Report.first, ``Xor.Report.second, ``Xor.Report.first_le, ``Xor.Report.second_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
