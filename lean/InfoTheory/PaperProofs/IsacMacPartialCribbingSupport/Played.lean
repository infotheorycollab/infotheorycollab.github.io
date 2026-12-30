import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.BlockUse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Crib
variable {A B D E X Y G H O U V J K : Type} {m t b : ℕ}

namespace Sensing
variable [Fintype A] [Fintype B]
variable (S : Sensing A B D E m t) (T : S.Books X Y G H O U V J K)

open Block Record
variable {n : ℕ} [NeZero m] {M N : Type} [Fintype M] [Fintype N]
  [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  (a : A) (c : B) (d : G × H)
  (g : X → G) (h : Y → H)
  (u : M → ℕ → U) (v : N → ℕ → V)
  (j : M → ℕ → J) (k : N → ℕ → K) (u₀ : U) (v₀ : V)

variable (p : ProbDist (Record M A n)) (q : ProbDist (Record N B n))
    (z : Fin n → Node (Record M A n) (Record N B n) X Y G H)
    (x : Record M A n) (y : Record N B n)

def played (b : ℕ) (i : Fin n) :=
  let P := S.frame T a c d g h u v j k u₀ v₀ b n
  let st := P.history p q [] z (List.finRange n) x y i
  (st.f x,st.k y)

theorem played_eq (b : ℕ) (r : ℕ) (i : Fin m) (hr : (r+1)*m ≤ n) :
    let w := S.played T a c d g h u v j k u₀ v₀ p q z x y b
    ∃ l, (∀ s, s < r → ∀ i : Fin m, ∀ hs : (s+1)*m ≤ n,
      observe d l s i = (g (w (useAt s i hs)).1,h (w (useAt s i hs)).2)) ∧
    w (useAt r i hr) =
      (S.transmitX T (view (b:=b) a x.1) (u x.2) (j x.2) v₀ r
        (fun s i => (observe d l s i).2) i,
       S.transmitY T (view (b:=b) c y.1) (v y.2) (k y.2) u₀ r
        (fun s i => (observe d l s i).1) i) := by
  intro w
  let P := S.frame T a c d g h u v j k u₀ v₀ b n
  obtain ⟨l,hl,ha,hx,hy⟩ := P.actual_history p q z x y (useAt r i hr)
  refine ⟨l,fun s hs i' _ => Block.lookup r i hr d _ l hl ha s hs i',?_⟩
  change (((P.history p q [] z (List.finRange n) x y (useAt r i hr)).f x),
    ((P.history p q [] z (List.finRange n) x y (useAt r i hr)).k y)) = _
  rw [hx,hy]
  have he : (⟨(useAt r i hr).val % m,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩ : Fin m) = i :=
    Fin.ext (remainder r i hr)
  simp only [P,frame,quotient,he]
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.played, ``Sensing.played_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
