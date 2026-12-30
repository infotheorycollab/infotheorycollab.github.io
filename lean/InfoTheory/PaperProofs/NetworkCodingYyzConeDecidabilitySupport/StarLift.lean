import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.NetworkCone
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.StarGraph
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Regroup
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Dag CertRec Screening Finset StrictLinearIipUndecidability
namespace Star
variable (n : ℕ)


def bundle (j : L n) : Finset (Fin n) :=
  if j = root n then univ else univ.filter (fun i => edgeAt n i = j)

lemma edge_bundle (i : Fin n) : bundle n (edgeAt n i) = {i} := by
  have h : edgeAt n i ≠ root n := by
    intro he
    apply edge_label (N n) (branch n i)
    change edgeAt n i ∈ Dag.sources (N n)
    rw [he]
    exact source_label _ _
  rw [bundle,if_neg h]
  ext j
  rw [mem_filter,and_iff_right (mem_univ _),mem_singleton]
  refine ⟨fun he => ?_,fun he => he ▸ rfl⟩
  have he' : branch n j = branch n i := Sum.inr.inj ((label (N n)).injective he)
  exact Fin.ext (Nat.succ.inj (congrArg (fun a => (tip (N n) a).val) he'))

def liftPoint (x : Space n) (A : Finset (L n)) := x (A.biUnion (bundle n))

lemma all (A : Finset (L n)) (ha : root n ∈ A) : A.biUnion (bundle n) = univ := by
  exact eq_univ_of_forall fun i => mem_biUnion.mpr ⟨_,ha,by simp [bundle]⟩

lemma lift_admissible (x : Space n) : liftPoint n x ∈ (system (N n)).admissible := by
  constructor
  · simp [System.independent,one_source]
  intro j hj
  rcases label_cases (N n) j with ⟨i,rfl⟩|⟨a,rfl⟩
  · exact (mem_compl.mp hj (source_label _ _)).elim
  obtain ⟨i,rfl⟩ := onto n a
  have hp : root n ∈ (system (N n)).prev (edgeAt n i) := by
    change s (N n) _ ∈ inputs (N n) (e (N n) _)
    rw [inputs_edge,sees_source]
    exact Fin.ext (Nat.zero_mod _)
  exact congrArg x ((all n _ (mem_insert_of_mem hp)).trans (all n _ hp).symm)

theorem lift_mem {x : Space n} (hx : InAlmostEntropicCone n x) :
    liftPoint n x ∈ (system (N n)).yyz := by
  have hc : Continuous (liftPoint n) := continuous_pi fun _ => continuous_apply _
  exact closure_minimal (s:={y | IsEntropicVector n y})
    (t:=liftPoint n ⁻¹' (system (N n)).yyz)
    (fun _ hy => subset_generated _ ⟨entropic_biUnion hy _,lift_admissible _ _⟩)
    ((system (N n)).yyz_cone.closed.preimage hc) (almostEntropic_iff_mem_closure.mp hx)

end Star

open Lean in
run_cmd do
  for n in #[``Star.edge_bundle, ``Star.all, ``Star.lift_admissible, ``Star.lift_mem] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
