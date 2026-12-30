import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Decision
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MatchTag
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LinkRisk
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

abbrev Book (U : Cloud X Y) (M N L R J K : Type) := Table U (M × N) (M × L) (N × R) J K

def code (s : Fin m → Book U M N L R J K) : Link A B X Y G H O M N J K L R m where
  tx w u l j i := (s i w).2.1 (u,l) j
  ty w v r k i := (s i w).2.2 (v,r) k
  cribX w := matchTag (seed.1,l₀) (fun x u => C.g ((x w).2.1 u j₀)) s
  cribY w := matchTag (seed.2,r₀) (fun x v => C.h ((x w).2.2 v k₀)) s
  test z l r a b o := decide C U (z.1,l) (z.2,r) a b t (seed,j₀,k₀) (fun i => (s i,o i))

variable (w z : M × N) (l : L) (r : R) (j : J) (k : K)
  (a : Fin m → A) (b : Fin m → B)
theorem exposure {Ω : Type} [Fintype Ω] (P : ProbDist Ω) (W : Fin m → Ω → ProbDist O)
    (f : (Fin m → Ω) → Prop) :
    riskOf (piProdDist (fun i => join P (W i))) (fun s => f (fun i => (s i).1)) =
      riskOf (iidDist P m) f := by
  rw [riskOf,zip_mean (fun _ => P) W]
  exact mean_congr _ fun x _ => mean_const (piProdDist (fun i => W i (x i))) (fault (f x))

theorem average_risk {Ω : Type} [Fintype Ω] (P : ProbDist Ω) (W : Fin m → Ω → ProbDist O)
    (f : (Fin m → Ω) → (Fin m → O) → Prop) :
    mean (iidDist P m) (fun s => riskOf (piProdDist (fun i => W i (s i))) (f s)) =
      riskOf (piProdDist (fun i => join P (W i)))
        (fun v => f (fun i => (v i).1) (fun i => (v i).2)) :=
  (zip_mean (fun _ => P) W (fun v =>
    fault (f (fun i => (v i).1) (fun i => (v i).2)))).symm
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.code, ``Packing.exposure, ``Packing.average_risk] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
