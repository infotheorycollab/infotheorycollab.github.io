import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Route
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SumCut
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

theorem private_cut (hc : P.causal) (hg : P.g = C.g) (hh : P.h = C.h)
    (hu : ∀ x, u (f x) = x.1) (hw : ∀ y, w (g y) = y.1)
    (ht : ∀ (v : Node (Record M A n) (Record N B n) X Y G H) x y, v.obs = C.tag (v.f x,v.k y) →
      readTag v (f x) (g y) = tag (v.f x,v.k y)) :
    let p := inputs M n C.a
    let q := inputs N n C.b
    let c := P.serialized z C
    (expect (fun a _ _ => Decode.hidden a f) c p q +
      expect (fun _ b _ => Decode.hidden b g) c p q) / n ≤
      C.cut (P.induced z C.a C.b) tag + P.allowance z C decoder := by
  intro p q c
  have he := P.routing z C f g u w tag readTag hg hh hu hw ht
  have hi : Function.Injective (fun v => (Prod.map f g v,messages v)) := by
    intro x y e
    apply msg_injective
    have eq := congrArg (fun z => (Prod.map u w z.1,z.2)) e
    simpa only [Prod.map,hu,hw] using eq
  have h := path_bound c p q (P.transition z C) f g messages (route C u w tag readTag)
    (fun t => decoder (u t.1,w t.2)) hi (by
      intro x y hx hy i
      unfold c
      rw [he]
      exact P.local_ac z C tag x y hx hy i)
  unfold bill fine at h
  unfold c at h
  simp_rw [he,hu,hw] at h
  rw [← P.local_cost z C tag hc,allowance,← add_div]
  rw [add_assoc] at h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.private_cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
