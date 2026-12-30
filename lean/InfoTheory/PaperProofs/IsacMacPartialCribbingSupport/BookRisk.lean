import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.BookCode
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TagLeft
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TagRight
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

variable (w z : M × N) (l : L) (r : R) (j : J) (k : K)
  (a : Fin m → A) (b : Fin m → B)

def cribCost (T S : Type) [Fintype T] [Fintype S] (m : ℕ) :=
  (missed (input U) (leftWeight C U) t.left m + fee (Fintype.card T) t.left m) +
  (missed (input U) (rightWeight C U) t.right m + fee (Fintype.card S) t.right m)

theorem seen_bound (m : ℕ) :
    riskOf (iidDist (tables C U (M × N) (M × L) (N × R) J K) m)
      (fun s => (code C U t seed l₀ r₀ j₀ k₀ s).sees C w z l r j k) ≤
      cribCost C U t (M × L) (N × R) m := by
  unfold Link.sees
  refine (risk_and _ _ _).trans (add_le_add ?_ ?_)
  · exact left_risk C U (z.1,l) (z.2,r) (w,j,k) (seed.1,l₀) j₀ t.left m
  · exact right_risk C U (z.1,l) (z.2,r) (w,j,k) (seed.2,r₀) k₀ t.right m

theorem code_bound :
    mean (iidDist (tables C U (M × N) (M × L) (N × R) J K) m)
      (fun s => (code C U t seed l₀ r₀ j₀ k₀ s).risk C w z l r j k a b) ≤
      cribCost C U t (M × L) (N × R) m + charges C U a b t (M × N) J K := by
  let P := tables C U (M × N) (M × L) (N × R) J K
  let W := noiseLaw C U (z.1,l) (z.2,r) (w,j,k) a b
  let f := fun (s : Fin m → Book U M N L R J K) =>
    (code C U t seed l₀ r₀ j₀ k₀ s).success C w z l r j k a b
  refine (average_risk P W f).trans_le ?_
  unfold f Link.success
  refine (risk_and _ _ _).trans (add_le_add ?_ ?_)
  · refine (exposure P W (fun s =>
      (code C U t seed l₀ r₀ j₀ k₀ s).sees C w z l r j k)).trans_le ?_
    exact seen_bound C U t seed l₀ r₀ j₀ k₀ w z l r j k m
  · exact decision_risk C U (z.1,l) (z.2,r) (w,j,k) a b t (seed,j₀,k₀)
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.cribCost, ``Packing.seen_bound, ``Packing.code_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
