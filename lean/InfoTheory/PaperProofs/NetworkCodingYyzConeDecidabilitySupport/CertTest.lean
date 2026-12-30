import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertAverage
import Lean.Util.CollectAxioms

section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

/-- Product of the sizes of the fibers encountered by a uniform input.
Every sampled fiber is nonempty, so the logarithm of this product is finite. -/
def multiplicity [DecidableEq Y] (f : X → Y) (x : X) :=
  (Finset.univ.filter fun u => f u = f x).card

def weight [DecidableEq Y] (f : X → Y) := ∏ x, multiplicity f x

def strict [DecidableEq Y] [DecidableEq Z] (f : X → Y) (g : X → Z) (a b : ℕ) : Bool :=
  decide (2^(a * Fintype.card X) * (weight f * weight g)^b <
    ((Fintype.card X)^(Fintype.card X) * weight (fun x => (f x,g x)))^b)

abbrev Msg (K M : ℕ) := Fin K → Fin M
abbrev Edge (V K t M : ℕ) := Msg K M → Fin V → Fin V → Fin (2 ^ t)
abbrev View (V K t M : ℕ) := (Fin V → Fin (2^t)) × Msg K M

def valid (net : MultiSourceDAG V K) (F : Edge V K t M) : Prop :=
  (∀ msg u v, ¬ (u.val < v.val ∧ net.adj u v = true) → (F msg u v).val = 0) ∧
  (∀ x y u, (∀ w, F x w u = F y w u) →
    (∀ i, net.src i = u → x i = y i) → ∀ v, F x u v = F y u v)

instance validDecidable (net : MultiSourceDAG V K) (F : Edge V K t M) : Decidable (valid net F) := by
  unfold valid
  infer_instance

def restrictMsg (net : MultiSourceDAG V K) (v : Fin V) (x : Msg K M) : Msg K M :=
  fun i => if net.src i = v then x i else ⟨0,Nat.zero_lt_of_lt (x i).isLt⟩

def view (net : MultiSourceDAG V K) (F : Edge V K t M) (v : Fin V) (x : Msg K M) :
    View V K t M := (fun w => F x w v, restrictMsg net v x)

/-- One finite trial on the diagonal t + M = b + 2. -/
def trial (net : MultiSourceDAG V K) (p q b : ℕ) : Bool :=
  decide (∃ k : Fin (b+1), ∃ F : Edge V K (k.val+1) (b-k.val+1), valid net F ∧
    ∀ v i, net.dem v i = true →
      strict (fun x => x i) (view net F v) (p*(k.val+1)) q = true)

open Lean in
run_cmd do
  for n in #[``Msg, ``Edge, ``View, ``validDecidable, ``multiplicity, ``weight, ``strict, ``valid, ``restrictMsg, ``view, ``trial] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
