import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Signals

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
variable {L X Y : Type} {d : ℕ} [Fintype L] [Fintype Y]

/-- These inputs are tensor-product unitary invariance and the two- and
three-subsystem entropy inequalities on mixtures of product states. -/
structure EntropyLaws (p : ProbDist L) : Prop where
  empty_zero : S p (empty L) = 0
  unit : ∀ a, S p ((empty L).pair a) = S p a
  assoc : ∀ a b c : Wire L, S p (a.pair (b.pair c)) = S p ((a.pair b).pair c)
  swap : ∀ a b : Wire L, S p (a.pair b) = S p (b.pair a)
  perm : ∀ a b c : Wire L, S p (a.pair (b.pair c)) = S p (a.pair (c.pair b))
  exchange : ∀ w a v z : Wire L, S p (((w.pair a).pair v).pair z) = S p (((w.pair v).pair a).pair z)
  subadd : ∀ a b : Wire L, S p (a.pair b) ≤ S p a + S p b
  ssa : ∀ a b c : Wire L, S p ((a.pair b).pair c) + S p b ≤ S p (a.pair b) + S p (b.pair c)

abbrev Input (L X : Type) := L → X
abbrev Step (L X : Type) := Input L X × Wire L

def block (f : Input L X → Wire L) : List (Input L X) → Wire L
  | [] => empty L
  | x :: xs => (f x).pair (block f xs)

variable (N : Channel X Y d) (p : ProbDist L)

def steps (q : Wire L) : List (Input L X) → List (Step L X)
  | [] => []
  | x :: xs => (x,q.pair (block (first N) xs)) ::
    steps (q.pair (second N x)) xs

lemma length_steps (q : Wire L) (xs : List (Input L X)) :
    (steps N q xs).length = xs.length := by
  induction xs generalizing q <;> simp_all [steps]

lemma EntropyLaws.rotate {p : ProbDist L} (h : EntropyLaws p) (a b c : Wire L) :
    S p (a.pair (b.pair c)) = S p ((a.pair c).pair b) := by
  rw [h.perm,h.assoc]

theorem hybrid (h : EntropyLaws p) (q : Wire L) (xs : List (Input L X)) :
    S p (q.pair (block (first N) xs)) - S p (q.pair (block (second N) xs)) =
      ((steps N q xs).map fun z => gap N p z.1 z.2).sum := by
  induction xs generalizing q with
  | nil => simp [block,steps]
  | cons x xs ih =>
    simp only [block,steps,List.map_cons,List.sum_cons,← ih]
    unfold gap
    linarith only [h.rotate q (first N x) (block (first N) xs),
      h.rotate q (second N x) (block (first N) xs),
      h.assoc q (second N x) (block (first N) xs),
      h.assoc q (second N x) (block (second N) xs)]

theorem telescoping (h : EntropyLaws p) (xs : List (Input L X)) :
    S p (block (first N) xs) - S p (block (second N) xs) =
      ((steps N (empty L) xs).map fun z => gap N p z.1 z.2).sum := by
  simpa only [h.unit] using hybrid N p h (empty L) xs

lemma terms_le {G : ℝ} (hg : G ∈ upperBounds (gaps N)) (zs : List (Step L X)) :
    (zs.map fun z => gap N p z.1 z.2).sum ≤ zs.length * G := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_*G) G]
    exact add_le_add (hg (show gap N p z.1 z.2 ∈ gaps N from ⟨L,_,p,z.1,z.2,rfl⟩)) ih

theorem block_bound (h : EntropyLaws p) {G : ℝ} (hg : G ∈ upperBounds (gaps N))
    (xs : List (Input L X)) :
    S p (block (first N) xs) - S p (block (second N) xs) ≤ xs.length * G := by
  rw [telescoping N p h]
  simpa only [length_steps] using terms_le N p hg (steps N (empty L) xs)

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.hybrid, ``CQ.telescoping, ``CQ.block_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
