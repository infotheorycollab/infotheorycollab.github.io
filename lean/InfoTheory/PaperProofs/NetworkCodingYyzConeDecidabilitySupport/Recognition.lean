import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.WeakComparison
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Sandwich
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability
namespace Algorithm
variable {M : Type} [Primcodable M] {a : M → ℝ}

open Gadget InfoTheory.Problems.NetworkCodingCapacityDecidability Threshold

structure Input where
  n : ℕ
  hn : 2 ≤ n
  q : Finset (Fin n) → ℚ
  hp : IsPolymatroid n (realRank q)

instance (x : Input) : NeZero x.n := ⟨by have := x.hn;omega⟩

def Input.accept (x : Input) := InAlmostEntropicCone x.n (realRank x.q)

/-- An endpoint comparison on a promised family. -/
structure Endpoint (x : Input) (z a : ℝ) : Prop where
  exact_rate : z = a
  ceiling : a ≤ 1
  recognize : a = 1 ↔ x.accept

theorem endpoint_of_bounds (x : Input) {g : Space x.n} {b : ℝ} {V K : ℕ}
    {N : MultiSourceDAG V K} (h : Bounds (realRank x.q) g b N) :
    Endpoint x (dagZeroErrorCapacity N) (dagAsympCapacity N) :=
  ⟨h.exact_rate,h.ceiling,h.rate_one x.hn⟩

variable {f : M → Input} {z : M → ℝ}

theorem core_of_weak (h : ∀ m, Endpoint (f m) (z m) (a m)) (ha : Weak a) :
    CoREPred (fun m => (f m).accept) :=
  core_of_upper (fun m => (h m).ceiling) (fun m => (h m).recognize) ha.below_one

/-- The only group-theoretic assumptions concern the trivial-word
predicate and the finite-list reduction of Section 7.2. -/
theorem obstruction {W : Type} [Primcodable W] {trivial : W → Prop} {family : W → List M}
    (hre : REPred trivial) (hu : ¬ ComputablePred trivial)
    (hc : Computable family) (hr : ∀ w, ¬ trivial w ↔ ∃ m ∈ family w, (f m).accept)
    (h : ∀ m, Endpoint (f m) (z m) (a m)) (hl : Lower a) :
    Hard a ∧ Hard z := by
  have he : z = a := funext fun m => (h m).exact_rate
  have hi : Computable (fun x : M × ℕ => (x.1,x.2,x.2)) :=
    Computable.fst.pair (Computable.snd.pair Computable.snd)
  have hlow : REPred (fun x : M × ℕ => (x.2:ℝ)/(x.2+1:ℝ) < a x.1) :=
    (re_preimage (p:=fun x : M × ℕ × ℕ => (x.2.1:ℝ)/(x.2.2+1:ℝ) < a x.1) hl hi).of_eq
      (fun _ => Iff.rfl)
  have hhard := hard_of_family (a:=a) (accept:=fun m => (f m).accept) hre hu hc hr
    (fun m => (h m).ceiling) (fun m => (h m).recognize) hlow
  exact ⟨hhard,he.symm ▸ hhard⟩

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.endpoint_of_bounds, ``Algorithm.core_of_weak, ``Algorithm.obstruction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
