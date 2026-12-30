import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.BookRisk
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MissLimit
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Ensemble
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Bridge
open scoped Classical
set_option synthInstance.maxSize 2048
namespace Packing
variable {A B D E X Y G H O L R J K M N : Type} {m : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype L] [Fintype R] [Fintype J] [Fintype K] [Fintype M] [Fintype N]
  [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K] [DecidableEq M] [DecidableEq N]
  (C : Channel A B X Y G H O D E) (U : Cloud X Y)
  (t : Tests) (seed : M × N) (l₀ : L) (r₀ : R) (j₀ : J) (k₀ : K)


def expected (c : ℕ) (f : A → B → Fin U.n × X × Y → O → ℝ) (d : ℝ) (m : ℕ) :=
  missCost C U f d m + fee c d m

theorem expected_price (c : ℕ) (f : A → B → Fin U.n × X × Y → O → ℝ) (d : ℝ) :
    Dialogue.average (iidDist C.a m) (iidDist C.b m) (fun a b => price C U a b c f d) =
      expected C U c f d m := by
  unfold price
  rw [Dialogue.average_add,Dialogue.average_const,miss_mean]
  rfl

def bound (x y j k z : ℕ) (m : ℕ) :=
  ((missed (input U) (leftWeight C U) t.left m + fee x t.left m) +
   (missed (input U) (rightWeight C U) t.right m + fee y t.right m)) +
    (expected C U j (privateMetric C U C.first) t.x m +
    (expected C U k (privateMetric C U C.second) t.y m +
    (expected C U (j*k) (privateMetric C U C.tag) t.both m +
     expected C U z (fullMetric C U) t.all m)))

theorem random_book (m : ℕ) :
    Link.ensemble C (iidDist (tables C U (M × N) (M × L) (N × R) J K) m)
      (code C U t seed l₀ r₀ j₀ k₀)
      (bound C U t (Fintype.card (M × L)) (Fintype.card (N × R))
        (Fintype.card J) (Fintype.card K) (Fintype.card (Candidates (M × N) J K)) m) := by
  refine ⟨fun a b => cribCost C U t (M × L) (N × R) m + charges C U a b t (M × N) J K,
    ?_,code_bound C U t seed l₀ r₀ j₀ k₀⟩
  apply le_of_eq
  simp only [charges,Dialogue.average_add,Dialogue.average_const,expected_price,cribCost,
    bound,Candidates,Fintype.card_prod]
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.expected, ``Packing.expected_price, ``Packing.bound, ``Packing.random_book] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
