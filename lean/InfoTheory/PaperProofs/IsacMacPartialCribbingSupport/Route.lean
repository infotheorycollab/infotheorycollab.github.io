import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Allowance
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PublicTag
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Record
variable {M N : Type} [Fintype M] [Fintype N] {n : ℕ}

namespace Policy
variable {G H : Type} [Fintype G] [Fintype H]
variable (P : Policy (Record M A n) (Record N B n) X Y G H n)
  (p : ProbDist (Record M A n)) (q : ProbDist (Record N B n)) (l : List (G × H))
  (z : Fin n → Node (Record M A n) (Record N B n) X Y G H)
  (a : ProbDist A) (b : ProbDist B)

variable [NeZero n] [Nonempty M] [Nonempty N]

variable {O : Type} [Fintype O] [Nonempty O] (C : Channel A B X Y G H O D E)
open Decode

variable (decoder : ((Fin n → A) × (Fin n → B)) → (Fin n → O) → M × N)

variable {R S T : Type} [Fintype R] [Fintype S]
  (f : Record M A n → R) (g : Record N B n → S)
  (u : R → Fin n → A) (w : S → Fin n → B)
  (tag : X × Y → T)
  (readTag : Node (Record M A n) (Record N B n) X Y G H → R → S → T)

def route (v : Fin n → Node (Record M A n) (Record N B n) X Y G H) (r : R × S) (i : Fin n) :=
  forecast ((v i).px.prod (v i).py) (C.W (u r.1 i) (w r.2 i)) tag (readTag (v i) r.1 r.2)

theorem routing (hg : P.g = C.g) (hh : P.h = C.h)
    (hu : ∀ x, u (f x) = x.1) (hw : ∀ y, w (g y) = y.1)
    (ht : ∀ (v : Node (Record M A n) (Record N B n) X Y G H) x y, v.obs = C.tag (v.f x,v.k y) →
      readTag v (f x) (g y) = tag (v.f x,v.k y))
    (x : Record M A n) (y : Record N B n) (i : Fin n) :
    route C u w tag readTag (label (P.serialized z C) x y) (f x,g y) i =
      P.localLaw z C tag x y i := by
  have e := P.correct_tag (inputs M n C.a) (inputs N n C.b) [] z (List.finRange n)
    x y i (List.mem_finRange i)
  simp only [hg,hh] at e
  unfold route
  rw [hu,hw]
  let v := P.active z C.a C.b x y i
  exact congrArg (forecast (v.px.prod v.py) (C.W (x.1 i) (y.1 i)) tag) (ht v x y e)

theorem local_ac (x : Record M A n) (y : Record N B n) (hx : 0 < (inputs M n C.a).pmf x)
    (hy : 0 < (inputs N n C.b).pmf y) (i : Fin n) :
    AbsCont (P.transition z C (x,y) i) (P.localLaw z C tag x y i) := by
  have hv := P.valid_path (inputs M n C.a) (inputs N n C.b) [] z (List.finRange n)
    hx hy i (List.mem_finRange i)
  let v := P.active z C.a C.b x y i
  exact forecast_ac (v.px.prod v.py) (C.W (x.1 i) (y.1 i)) tag (v.f x,v.k y)
    (mul_pos hv.2.1 hv.2.2)
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.route, ``Policy.routing, ``Policy.local_ac] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
