import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Channel
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Skip
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.EntropyDebit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O]
namespace Channel
variable (C : Channel A B X Y G H O D E) (U : Cloud X Y)

def inside (v u : ℝ) := v = 0 ∨ v < u

theorem room {v u r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) (hv : 0 ≤ v) (h : v ≤ u) :
    inside (r*v) u := by
  rcases hv.eq_or_lt with he|he
  · exact Or.inl (by rw [← he,mul_zero])
  exact Or.inr ((mul_lt_of_lt_one_left he hr.2).trans_le h)

def strict (z x : Point) :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ z.2.2.1 ≤ x.2.2.1 ∧ z.2.2.2 ≤ x.2.2.2 ∧
  ∃ r s : ℝ, r ∈ Set.Icc 0 x.1 ∧ s ∈ Set.Icc 0 x.2.1 ∧
    inside (x.1-r+(shannonEntropy C.a-z.1)) (C.budget₁ U) ∧
    inside (x.2.1-s+(shannonEntropy C.b-z.2.1)) (C.budget₂ U) ∧
    inside r (C.cut U C.first) ∧ inside s (C.cut U C.second) ∧
    inside (r+s) (C.cut U C.tag) ∧ inside (total x) (C.joint U)

def adjust (x y : Point) (r : ℝ) : Point :=
  (r*x.1,r*x.2.1,(1-r)*y.2.2.1+r*x.2.2.1,(1-r)*y.2.2.2+r*x.2.2.2)

theorem room_budget {r a b h z u : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1)
    (hb : b ≤ a) (hz : z ≤ h) (hu : a-b+(h-z) ≤ u) :
    inside (r*a-r*b+(h-((1-r)*h+r*z))) u := by
  rw [show r*a-r*b+(h-((1-r)*h+r*z)) = r*(a-b+(h-z)) by ring]
  exact room hr (by linarith) hu
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.inside, ``Channel.room, ``Channel.strict, ``Channel.adjust, ``Channel.room_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
