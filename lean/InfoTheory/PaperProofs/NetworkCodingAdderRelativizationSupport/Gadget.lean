import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Simulation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

variable {Ω A B : Type}

/-- Symbols on v₁→v₂, v₁→z, v₁→t₂, v₂→z, v₂→t₁, z→t₁, z→t₂. -/
structure Wings (Ω B : Type) where
  link : Ω → B
  left : Ω → B
  side₂ : Ω → B
  right : Ω → B
  side₁ : Ω → B
  tip₁ : Ω → B
  tip₂ : Ω → B

structure Butterfly (i : Fin K) (first : Ω → A) (rest : Ω → Fin K → A)
    (Y : Ω → Fin K → B) (w : Wings Ω B) (G : Ω → Prop) : Prop where
  early : ∀ x y, first x = first y →
    w.link x = w.link y ∧ w.left x = w.left y ∧ w.side₂ x = w.side₂ y
  late : ∀ x y, rest x = rest y → w.link x = w.link y →
    Y x = Y y ∧ w.right x = w.right y ∧ w.side₁ x = w.side₁ y
  relay : ∀ x y, w.left x = w.left y → w.right x = w.right y →
    w.tip₁ x = w.tip₁ y ∧ w.tip₂ x = w.tip₂ y
  sink₁ : ∀ x, G x → ∀ y, G y → w.tip₁ x = w.tip₁ y → w.side₁ x = w.side₁ y → first x = first y
  sink₂ : ∀ x, G x → ∀ y, G y → w.tip₂ x = w.tip₂ y → w.side₂ x = w.side₂ y → rest x i = rest y i

/-- Each added sink sees only a function of Yᵢ, so forwarding Yᵢ itself
is equivalent. The original source vertices have no incoming old edges. -/
structure RelayHub (N : MultiSourceDAG V K) (rest : Ω → Fin K → A) (Y : Ω → Fin K → B)
    (e : Ω → Fin V → Fin V → B) (G : Ω → Prop) : Prop extends Simulates N rest Y e G where
  extra : ∀ i x, G x → ∀ y, G y → Y x i = Y y i → rest x i = rest y i

def HubCode (N : MultiSourceDAG V K) (M t : ℕ) (G : Finset (Msg K M)) :=
  ∃ (Y : Msg K M → Fin K → Fin (2^t)) (e : Msg K M → Fin V → Fin V → Fin (2^t)),
    RelayHub N id Y e (· ∈ G)

abbrev JointMsg (K M : ℕ) := Fin M × Msg K M

def JoinedCode (N : MultiSourceDAG V K) (i : Fin K) (M t : ℕ)
    (G : Finset (JointMsg K M)) :=
  ∃ (Y : JointMsg K M → Fin K → Fin (2^t)) (e : JointMsg K M → Fin V → Fin V → Fin (2^t))
    (w : Wings (JointMsg K M) (Fin (2^t))),
    RelayHub N Prod.snd Y e (· ∈ G) ∧ Butterfly i Prod.fst Prod.snd Y w (· ∈ G)

open Lean in
run_cmd do
  for n in #[``Wings.link, ``Butterfly.early, ``Butterfly.late, ``Butterfly.relay, ``Butterfly.sink₁, ``Butterfly.sink₂, ``RelayHub.extra, ``HubCode, ``JointMsg, ``JoinedCode] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
