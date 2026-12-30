import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainCut
import InfoTheory.Known.EntropyRegion
import InfoTheory.Known.Entropy
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.Mathlib
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chain
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {A B C D : Finset (Fin n)}
open Known Known.MapEntropy
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {t : ℕ} (I : Finset (TupleOf n t)) [Nonempty I]

def pack (x : I) (i : Fin n) := Fintype.equivFin (Word t) (x.val i)

def rank := subsetEntropyVec ((ProbDist.uniform : ProbDist I).map (pack I))

def view (A : Finset (Fin n)) (x : I) := fun i : A => pack I x i.val

theorem rank_eq (A : Finset (Fin n)) :
    rank I A = shannonEntropy ((ProbDist.uniform : ProbDist I).map (view I A)) := by
  unfold rank subsetEntropyVec
  rw [Bridge.map_comp_eq]
  rfl

theorem poly : IsPolymatroid n (rank I) :=
  entropic_isPolymatroid ⟨_,(ProbDist.uniform : ProbDist I).map (pack I),fun _ => rfl⟩

theorem view_eq (A : Finset (Fin n)) (x y : I) :
    view I A x = view I A y ↔ ∀ i ∈ A, x.val i = y.val i := by
  simp [view,funext_iff,pack]

theorem local_rule (he : ∀ x y : I, (∀ i ∈ A, x.val i = y.val i) →
    ∀ i ∈ B, x.val i = y.val i) : Recovers (rank I) A B := by
  rw [Recovers,rank_eq,rank_eq]
  apply entropy_map_eq_of_ker
  intro x y
  rw [view_eq,view_eq]
  constructor
  · intro hx i hi
    exact (mem_union.mp hi).elim (hx i) (he x y hx i)
  exact fun hx i hi => hx i (mem_union_left _ hi)

theorem total : rank I univ = log2 I.card := by
  rw [rank_eq]
  rw [entropy_map_eq_of_ker ProbDist.uniform (f:=id) (g:=view I univ)
    (by
      intro x y
      rw [view_eq]
      constructor
      · intro he
        change x = y at he
        subst y
        exact fun _ _ => rfl
      intro he
      exact Subtype.ext (funext (fun i => he i (mem_univ _))))]
  have e : shannonEntropy ((ProbDist.uniform : ProbDist I).map id) =
      shannonEntropy (ProbDist.uniform : ProbDist I) :=
    Bridge.shannonEntropy_map_equiv (Equiv.refl _) _
  rw [e,shannonEntropy_uniform,Fintype.card_coe]

theorem cap (A : Finset (Fin n)) : rank I A ≤ (t:ℝ)*A.card := by
  rw [rank_eq]
  refine (Bridge.shannonEntropy_le_log2_card _).trans_eq ?_
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Word,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,← pow_mul,log2_two_pow,Nat.cast_mul]

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.pack, ``Chain.rank, ``Chain.view, ``Chain.rank_eq, ``Chain.poly, ``Chain.view_eq, ``Chain.local_rule, ``Chain.total, ``Chain.cap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
