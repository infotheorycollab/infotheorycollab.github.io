import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PrivateCut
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

theorem three_cuts (hc : P.causal) (hg : P.g = C.g) (hh : P.h = C.h) :
    let r := private1 (P.serialized z C) C.a C.b
    let s := private2 (P.serialized z C) C.a C.b
    let U := P.induced z C.a C.b
    let η := P.allowance z C decoder
    r ≤ C.cut U C.first + η ∧ s ≤ C.cut U C.second + η ∧ r+s ≤ C.cut U C.tag + η := by
  intro r s U η
  have h1 := P.private_cut z C decoder Prod.fst id id Prod.fst C.first
    (fun v _ y => (v.obs,v.k y)) hc hg hh (fun _ => rfl) (fun _ => rfl)
    (fun v x y e => congrArg (fun t => (t,v.k y)) e)
  have h2 := P.private_cut z C decoder id Prod.fst Prod.fst id C.second
    (fun v x _ => (v.obs,v.f x)) hc hg hh (fun _ => rfl) (fun _ => rfl)
    (fun v x y e => congrArg (fun t => (t,v.f x)) e)
  have h3 := P.private_cut z C decoder Prod.fst Prod.fst id id C.tag
    (fun v _ _ => v.obs) hc hg hh (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ e => e)
  simp only [state_hidden,all_seen,Dialogue.expect_const,zero_div,zero_add,add_zero,add_div] at h1 h2 h3
  exact ⟨h1,h2,h3⟩
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.three_cuts] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
