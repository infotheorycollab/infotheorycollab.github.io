import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Risk
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Link
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Channel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Decode Bridge Finset
variable {A B D E X Y G H O U V J K L R : Type} {m : ℕ}
  [Fintype A] [Fintype B] [Fintype O]
namespace Link
variable (T : Link A B X Y G H O U V J K L R m)
  (C : Channel A B X Y G H O D E) (w z : U × V) (l : L) (r : R)
  (j : J) (k : K) (a : Fin m → A) (c : Fin m → B)

def sees :=
  T.cribX w (C.g ∘ T.tx w z.1 l j) = (z.1,l) ∧
  T.cribY w (C.h ∘ T.ty w z.2 r k) = (z.2,r)

def noise (i : Fin m) :=
  C.W (a i) (c i) (T.tx w z.1 l j i,T.ty w z.2 r k i)

def success (o : Fin m → O) :=
  T.sees C w z l r j k ∧ T.test z l r a c o = (w,j,k)

def risk :=
  ∑ o, (piProdDist (T.noise C w z l r j k a c)).pmf o *
    fault (T.success C w z l r j k a c o)

theorem risk_ge :
    fault (T.sees C w z l r j k) ≤ T.risk C w z l r j k a c := by
  let P := piProdDist (T.noise C w z l r j k a c)
  calc
    _ = ∑ o, P.pmf o * fault (T.sees C w z l r j k) := by rw [← sum_mul,P.sum_one,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg o)
      by_cases h : T.sees C w z l r j k
      · rw [fault,if_pos h]; exact fault_nonneg _
      · simp [success,h,fault]
end Link
open Lean in
run_cmd do
  for n in #[``Link.sees, ``Link.noise, ``Link.success, ``Link.risk, ``Link.risk_ge] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
