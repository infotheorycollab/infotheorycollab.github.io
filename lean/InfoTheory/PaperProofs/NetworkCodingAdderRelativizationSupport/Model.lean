import InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

abbrev Msg (K M : ℕ) := Fin K → Fin M
abbrev Edge (V : ℕ) := Fin V → Fin V → ℕ
abbrev Wire (V K : ℕ) := Fin K ⊕ (Fin V × Fin V)

def active (N : MultiSourceDAG V K) (u v : Fin V) := u < v ∧ N.adj u v = true

def view (N : MultiSourceDAG V K) (e : Msg K M → Edge V) (v : Fin V)
    (x y : Msg K M) : Prop :=
  (∀ w, e x w v = e y w v) ∧ (∀ i, N.src i = v → x i = y i)

structure Encoder (N : MultiSourceDAG V K) (M : ℕ) (cap : Edge V) where
  send : Msg K M → Edge V
  off : ∀ x u v, ¬active N u v → send x u v = 0
  fits : ∀ x u v, send x u v < cap u v
  causal : ∀ x y u, view N send u x y → ∀ v, send x u v = send y u v

variable {cap : Edge V}

def Decodes (e : Encoder N M cap) (S : Finset (Msg K M)) : Prop :=
  ∀ v i, N.dem v i = true → ∀ x ∈ S, ∀ y ∈ S, view N e.send v x y → x i = y i

def units (V t : ℕ) : Edge V := fun _ _ => 2^t

def messages (t : ℕ) (R : ℝ) := max 1 ⌊(2:ℝ)^((t:ℝ)*R)⌋₊

def loss (S : Finset (Msg K M)) : ℝ := (Sᶜ.card : ℝ) / (M:ℝ)^K

def symbol (e : Encoder N M cap) (x : Msg K M) : Wire V K → ℕ
  | .inl i => x i
  | .inr (u,v) => e.send x u v

def agrees (e : Encoder N M cap) (I : Set (Wire V K)) (x y : Msg K M) :=
  ∀ i ∈ I, symbol e x i = symbol e y i

open Lean in
run_cmd do
  for n in #[``active, ``view, ``Decodes, ``units, ``messages, ``loss, ``symbol, ``agrees] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
