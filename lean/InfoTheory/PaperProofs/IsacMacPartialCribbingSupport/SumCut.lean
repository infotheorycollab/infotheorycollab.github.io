import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Allowance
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

theorem msg_injective :
    Function.Injective (fun v : Record M A n × Record N B n =>
      (Prod.map Prod.fst Prod.fst v,messages v)) := by
  rintro ⟨⟨a,m⟩,⟨b,r⟩⟩ ⟨⟨u,s⟩,⟨v,t⟩⟩ h
  simp only [messages,Prod.map,Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩

theorem sum_cut (hc : P.causal) :
    rate M n + rate N n ≤ C.joint (P.induced z C.a C.b) + P.allowance z C decoder := by
  have h := leaf_bound (inputs M n C.a) (inputs N n C.b) (P.transition z C)
    Prod.fst Prod.fst messages (fun _ : Unit => P.unconditional z C) decoder ()
    msg_injective (P.joint_ac z C)
  rw [source_hidden,source_hidden,add_assoc] at h
  rw [← P.joint_cost z C hc,allowance,rate,rate,← add_div,← add_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.msg_injective, ``Policy.sum_cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
