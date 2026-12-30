import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Unused
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SourceBlock
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Margin
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Bridge Filter
variable {t m : ℕ}

namespace Sensing
variable (a : ProbDist A) (b : ProbDist B) (d : A → B → D → ℝ) (e : B → A → E → ℝ)

def quality (z : Point) (η : ℝ) (L R : Prop) (S : Sensing A B D E m t) :=
  S.firstLoss a b d ≤ z.2.2.1 + η ∧ S.secondLoss a b e ≤ z.2.2.2 + η ∧
  rate S.Left m ≤ shannonEntropy a - z.1 + η ∧
  rate S.Right m ≤ shannonEntropy b - z.2.1 + η ∧
  (¬L → Fintype.card S.Left = 1) ∧ (¬R → Fintype.card S.Right = 1)

/-- Source-only coding input, Ma–Ishwar (2011), Theorem 1, (3.1), and
Section III-B in the author version. Independent records make the
directional information sums the entropy drops. Fixed schedules can use
null turns. Time sharing is over a finite public alphabet. A terminal
absent from every schedule has an empty index tuple. -/
def sourceCoding :=
  ∀ (z : Point) (L R : Prop), Protocol.available d e a b z L R →
    ∀ η : ℝ, 0 < η → ∃ t : ℕ, ∀ᶠ m : ℕ in atTop,
      ∃ S : Sensing A B D E m t, quality a b d e z η L R S

def packed (z : Point) (η : ℝ) (S : Sensing A B D E m t) :=
  quality a b d e z η (z.1 < shannonEntropy a) (z.2.1 < shannonEntropy b) S

theorem pack [Nonempty D] [Nonempty E] (hc : sourceCoding a b d e)
    {z : Point} (hp : protocol d e t a b z) {η : ℝ} (he : 0 < η) :
    ∃ k : ℕ, ∀ᶠ m : ℕ in atTop, ∃ S : Sensing A B D E m k, packed a b d e z η S :=
  hc z _ _ (Protocol.choose_speakers hp) η he
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.quality, ``Sensing.sourceCoding, ``Sensing.packed, ``Sensing.pack] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
