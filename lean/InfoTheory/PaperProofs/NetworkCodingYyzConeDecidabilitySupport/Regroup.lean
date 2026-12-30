import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Generation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

open InfoTheory.Known StrictLinearIipUndecidability
variable {m : ℕ}

/-- Joint variables may overlap. Their joint entropy is indexed by the union
of all constituent coordinates. No independence assumption is used. -/
theorem entropic_biUnion (hh : IsEntropicVector n h) (B : Fin m → Finset (Fin n)) :
    IsEntropicVector m (fun A => h (A.biUnion B)) := by
  classical
  obtain ⟨k,P,hP⟩ := hh
  let e := Fintype.equivFin (Fin n → Option (Fin k))
  let f (a : Fin n → Fin k) (i : Fin m) :=
    e (fun j => if j ∈ B i then some (a j) else none)
  convert entropic_of_rows P f using 1
  funext A
  rw [hP]
  unfold subsetEntropyVec
  apply MapEntropy.entropy_map_eq_of_ker
  intro a b
  symm
  constructor
  · intro hab
    funext i
    apply congrArg e
    funext j
    by_cases hj : j ∈ B i
    · have he := congrFun hab ⟨j,mem_biUnion.mpr ⟨i,i.property,hj⟩⟩
      simp only [if_pos hj]
      exact congrArg some he
    · simp [hj]
  · intro hab
    funext j
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp j.property
    have he := congrFun (e.injective (congrFun hab ⟨i,hi⟩)) j.val
    simpa only [if_pos hj,Option.some.injEq] using he

theorem almost_biUnion (hh : InAlmostEntropicCone n h) (B : Fin m → Finset (Fin n)) :
    InAlmostEntropicCone m (fun A => h (A.biUnion B)) := by
  intro ε hε
  obtain ⟨g,hg,hg'⟩ := hh ε hε
  exact ⟨_,entropic_biUnion hg B,fun A => hg' _⟩

open Lean in
run_cmd do
  for n in #[``entropic_biUnion, ``almost_biUnion] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
