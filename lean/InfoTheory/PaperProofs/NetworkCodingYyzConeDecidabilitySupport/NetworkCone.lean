import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Generation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

theorem closed_all {α β : Type} [TopologicalSpace α] {P : β → α → Prop}
    (hp : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter hp

theorem closed_all_mem {α β : Type} [TopologicalSpace α] (S : Finset β) {P : β → α → Prop}
    (hp : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i ∈ S, P i x} := by
  have e : {x | ∀ i ∈ S, P i x} = ⋂ i : S, {x | P i x} := by
    ext x
    simp
  rw [e]
  exact isClosed_iInter (fun i => hp i)

namespace System
variable (D : System n)

def admissible : Set (Space n) := {x | D.independent x ∧ D.deterministic x}

def yyz := generated ({x | IsEntropicVector n x} ∩ D.admissible)

def outer := {x | InAlmostEntropicCone n x} ∩ D.admissible

theorem admissible_cone : ClosedCone D.admissible where
  closed := by
    unfold admissible independent deterministic
    refine IsClosed.inter (isClosed_eq (continuous_apply _) ?_) (closed_all_mem D.edges ?_)
    · exact continuous_finsetSum _ (fun _ _ => continuous_apply _)
    · exact fun _ => isClosed_eq (continuous_apply _) (continuous_apply _)
  zero := by simp [admissible,independent,deterministic]
  add x y hx hy := by
    obtain ⟨hx,hx'⟩ := hx
    obtain ⟨hy,hy'⟩ := hy
    unfold independent at hx hy
    constructor
    · simp only [independent,Pi.add_apply,hx,hy,sum_add_distrib]
    · intro i hi
      simp only [Pi.add_apply,hx' i hi,hy' i hi]
  scale a _ x hx := by
    obtain ⟨hx,hx'⟩ := hx
    unfold independent at hx
    constructor
    · simp only [independent,Pi.smul_apply,smul_eq_mul,hx,mul_sum]
    · intro i hi
      simp only [Pi.smul_apply,hx' i hi]

theorem yyz_cone : ClosedCone D.yyz := generated_closed _
theorem outer_cone : ClosedCone D.outer := (almost_cone n).inter D.admissible_cone

theorem yyz_subset_outer : D.yyz ⊆ D.outer :=
  fun _ hx => hx _ D.outer_cone (fun _ hy =>
    ⟨StrictLinearIipUndecidability.entropic_almostEntropic hy.1,hy.2⟩)

theorem outer_poly {h : Space n} (hh : h ∈ D.outer) : IsPolymatroid n h :=
  Known.almostEntropic_isPolymatroid hh.1

end System

open Lean in
run_cmd do
  for n in #[``closed_all, ``closed_all_mem, ``System.admissible, ``System.yyz, ``System.outer, ``System.admissible_cone, ``System.yyz_cone, ``System.outer_cone, ``System.yyz_subset_outer, ``System.outer_poly] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
