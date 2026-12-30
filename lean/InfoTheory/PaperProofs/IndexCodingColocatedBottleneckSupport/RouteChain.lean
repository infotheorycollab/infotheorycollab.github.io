import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RouteData
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.FragmentLoss
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Gadget.Signals
namespace Route
variable {n m : ℕ} [NeZero n] {F : Signals n m} {h : Space m} {g : Space n} {ε : ℝ}

open Chain Known Known.MapEntropy
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {t d : ℕ} {G : IndexCodingInstance m} {X : Block m}

/-- For each original sink select the chain carrying its demanded
source. E is the set of auxiliary fragments of all the other chains. -/
structure Layout (G : IndexCodingInstance m) (F : Signals n m)
    (g : Space n) (d : ℕ) (X : Block m) : Prop where
  joint : Derive G X univ
  sub : ∀ A, F.Z A ⊆ X
  sep : ∀ A B, A ≠ B → Disjoint (F.Z A) (F.Z B)
  srcCost : ∀ A, ((F.Z A).card:ℝ)/d = g A.val
  sigCost : ∀ x, ((F.Y x).card:ℝ)/d ≤ cost g x
  enc : ∀ x, Derive G (F.obs (inputs x)) (F.Y x)
  path : ∀ p : Sink n, ∃ O P us T E b,
    Network G (F.Z (target p)) P us T b ∧
    F.obs (side p) ∈ P::us ∧
    (∀ U ∈ P::us, Derive G O (U ∪ F.Z (target p))) ∧
    X = O ∪ (T ∪ E) ∧ X.card = O.card + b + E.card

variable (I : Finset (TupleOf m t)) [Nonempty I]

theorem sink_loss (L : Layout G F g d X) (hs : Stable G I) (ht : 0 < t)
    (p : Sink n) : extra (normalized I d) (F.Z (target p)) (F.obs (side p)) ≤
      (X.card:ℝ)/d - normalized I d X := by
  obtain ⟨O,P,us,T,E,b,hc,hm,ho,hX,hb⟩ := L.path p
  rw [extra,union_comm]
  refine Chain.chain_bound (norm_poly I d) (stages I hs ht d hc) O E _ _ _
    (norm_cap I d ht O) (norm_cap I d ht E) ?_
    (fun U hU => sound I hs d (ho U hU)) _ hm
  rw [hb,Nat.cast_add,Nat.cast_add,add_div,add_div,← hX]
  exact le_of_eq (sub_sub_cancel _ _)

theorem norm_cone : InAlmostEntropicCone m (normalized I d) := by
  have he : InAlmostEntropicCone m (Chain.rank I) :=
    StrictLinearIipUndecidability.entropic_almostEntropic
      ⟨_,(ProbDist.uniform : ProbDist I).map (pack I),fun _ => rfl⟩
  have e : normalized I d = (1 / (t*d:ℝ)) • Chain.rank I := by
    ext A
    simp only [normalized,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,one_mul,mul_one,mul_comm]
  rw [e]
  exact (almost_cone _).scale (by positivity) he

theorem on_stable (L : Layout G F g d X) (hs : Stable G I) (ht : 0 < t) :
    Data F (normalized I d) g ((X.card:ℝ)/d - normalized I d X) := by
  refine ⟨norm_cone I,fun x => (norm_cap I d ht _).trans (L.sigCost x),
    ?_,sink_loss I L hs ht,?_,?_⟩
  · intro x
    have he := sound I hs d (L.enc x)
    rw [extra,union_comm,show normalized I d (F.obs (inputs x) ∪ F.Y x) =
      normalized I d (F.obs (inputs x)) from he,sub_self]
  · intro A
    rw [← L.srcCost A]
    exact marginal_loss I ht d X (L.sub A)
  intro A B hne
  rw [← L.srcCost A]
  exact fragment_loss I ht d X (L.sub A) (L.sub B) (L.sep A B hne)

end Route

open Lean in
run_cmd do
  for n in #[``Route.Layout, ``Route.sink_loss, ``Route.norm_cone, ``Route.on_stable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
