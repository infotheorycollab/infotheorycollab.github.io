import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CommonCharge
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ConstantTests
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue
namespace Xor

/-- Rate test data conditioned on the public triple. Each receiver
observation is a function of the dialogue label, opposite private
record and own state. The coarse laws condition on the coarser
side information used before revealing the sender's public letter. -/
structure PublicTests (n : ℕ) where
  a : WordLaw n
  b : WordLaw n
  y : WordLaw n
  j : ℕ
  p : ProbDist (Fin j)
  F : Fin j → Frame n
  T : ∀ i, Projection (F i)
  ok : ∀ i, (T i).causal
  private₁ : ℝ
  private₂ : ℝ
  ha : 0 ≤ private₁
  hb : 0 ≤ private₂
  joint : ℝ
  outputDebit : ℝ
  hy : 0 ≤ outputDebit

namespace PublicTests
variable {n : ℕ} (V : PublicTests n)

def test : Tests where
  crib₁ := V.a.bits - (∑ i, V.p.pmf i * Projection.fine₁ (F:=V.F i)) -
    ∑ i, V.p.pmf i * (V.T i).common₁
  crib₂ := V.b.bits - (∑ i, V.p.pmf i * Projection.fine₂ (F:=V.F i)) -
    ∑ i, V.p.pmf i * (V.T i).common₂
  own₁ := (∑ i, V.p.pmf i * mutualInfo ((V.F i).law₁ (V.T i).f (V.T i).v)) - V.private₁
  own₂ := (∑ i, V.p.pmf i * mutualInfo ((V.F i).law₂ (V.T i).g (V.T i).w)) - V.private₂
  both := V.joint
  outputRoom := V.y.bits - V.outputDebit
  loss₁ := ∑ i, V.p.pmf i * (V.F i).loss₁
  loss₂ := ∑ i, V.p.pmf i * (V.F i).loss₂

theorem net₁ :
    V.test.crib₁ + V.test.own₁ ≤ V.a.bits + ∑ i, V.p.pmf i * (V.T i).net₁ := by
  simp only [test,fun i => ((V.T i).price₁ (V.ok i)).symm,mul_sub,mul_add,
    sum_add_distrib,sum_sub_distrib]
  linarith only [V.ha]

theorem net₂ :
    V.test.crib₂ + V.test.own₂ ≤ V.b.bits + ∑ i, V.p.pmf i * (V.T i).net₂ := by
  simp only [test,fun i => ((V.T i).price₂ (V.ok i)).symm,mul_sub,mul_add,
    sum_add_distrib,sum_sub_distrib]
  linarith only [V.hb]
end PublicTests
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.PublicTests.test, ``Xor.PublicTests.net₁, ``Xor.PublicTests.net₂] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
