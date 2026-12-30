import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.StrategyOutput
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Disclosure
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Relaxed
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue Record Known.Operational Bridge
open scoped Classical
namespace Xor
variable {n : ℕ}

/-- Conditional entropy of a binary input word with finite side information. -/
structure WordLaw (n : ℕ) where
  j : ℕ
  p : ProbDist (Fin j)
  q : Fin j → ProbDist (Fin n → Bool)

def WordLaw.bits (W : WordLaw n) := ∑ i, W.p.pmf i * shannonEntropy (W.q i)

theorem WordLaw.bound (W : WordLaw n) : W.bits ≤ n := by
  calc
    _ ≤ ∑ i, W.p.pmf i * n := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (word_bits _) (W.p.nonneg _)
    _ = _ := by rw [← sum_mul,W.p.sum_one,one_mul]

/-- Conditional on a public auxiliary value, retain only the strategy
indices and the two receiver observations in the positive information terms. -/
structure Projection (F : Frame n) where
  K : Type
  J : Type
  O : Type
  P : Type
  [fk : Fintype K]
  [fj : Fintype J]
  [fo : Fintype O]
  [fp : Fintype P]
  [nk : Nonempty K]
  [nj : Nonempty J]
  f : F.M → K
  g : F.N → J
  v : Frame.Result F.N F.L O n
  w : Frame.Result F.M F.L P n

namespace Projection
attribute [instance] fk fj fo fp nk nj
variable {F : Frame n} (T : Projection F)

def report : Report F where
  K := T.K
  J := T.J
  f := T.f
  g := T.g
  P := F.best₁ T.f T.v
  Q := F.best₂ T.g T.w
  hp := F.supp₁ T.f T.v
  hq := F.supp₂ T.g T.w
  a := iidDist fair n
  b := iidDist fair n
  cost₁ := 0
  cost₂ := 0
  ha := le_rfl
  hb := le_rfl

def net₁ := mutualInfo (F.law₁ T.f T.v) -
  disclosure F.c F.left F.right (Prod.map id T.f)
def net₂ := mutualInfo (F.law₂ T.g T.w) -
  disclosure F.c.mirror F.right F.left (Prod.map id T.g)

theorem first : T.report.first = n + T.net₁ := by
  simp only [Report.first,report,shannonEntropy_iidDist,fair_entropy,net₁,
    Frame.gain₁_eq,Frame.first_debit]
  ring!

theorem second : T.report.second = n + T.net₂ := by
  simp only [Report.second,report,shannonEntropy_iidDist,fair_entropy,net₂,
    Frame.gain₂_eq,Frame.second_debit]
  ring!
end Projection
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.WordLaw.bits, ``Xor.WordLaw.bound, ``Xor.Projection.report, ``Xor.Projection.net₁, ``Xor.Projection.net₂, ``Xor.Projection.first, ``Xor.Projection.second] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
