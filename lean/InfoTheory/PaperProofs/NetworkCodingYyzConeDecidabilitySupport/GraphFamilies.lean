import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetIndexIso
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetColMain
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.BothNetworks
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RankReduction
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenCapacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace Algorithm
open Gadget InfoTheory.Problems.NetworkCodingCapacityDecidability
open Screening

def ColClass (g : Graph) := Cert.Nonlocal (net g) ∧ ∀ i j, (net g).src i = (net g).src j

def ICClass (g : Graph) :=
  ∃ (n : ℕ) (J : IC n) (c : ℕ), J.demands.Nonempty ∧ (∀ p ∈ J.demands, p.1 ∉ p.2) ∧
    (c = J.bc ∨ c = 1) ∧ J.outer ≤ c ∧ Nonempty (CertIso.Iso (J.dag c) (net g))

def zero (g : Graph) := dagZeroErrorCapacity (net g)

/-- External entropy-region results used in the comparison reductions. -/
structure Literature : Prop where
  tight : ∀ n, 2 ≤ n → TightPreservation n
  dense : ∀ n, 0 < n → Density n
  yyz : ∀ {V K} (N : MultiSourceDAG V K), Cert.Nonlocal N → Dag.YYZ N
  coloc : ∀ {V K} (N : MultiSourceDAG V K), Cert.Nonlocal N → Colocated N
  region : ∀ g, ColClass g → dagAsympCapacity (net g) = sSup (Dag.system (net g)).outerRates

lemma col_mem (v : Code) (hv : promise v) : ColClass (col v) :=
  ⟨(col_spec hv).1,same_source hv⟩

lemma idx_mem (v : Code) (hv : promise v) : ICClass (idx v) :=
  ⟨_,I.model hv,1,ic_nonempty _ _,ic_fresh _ _,Or.inr rfl,direct_outer_le_one _ _,⟨I.iso hv⟩⟩

def atOne (v : Code) (g : Graph) := capacity g ≤ 1 ∧ (capacity g = 1 ↔ AMEM v)

theorem endpoints (l : Literature) (v : Code) (hv : promise v) :
    atOne v (col v) ∧ atOne v (idx v) := by
  have hn := hv.1
  have h := both_networks (q v) hv.2 hn (l.tight _ hn) (l.dense _ (by omega))
    (l.dense _ (Nat.succ_pos _))
    (l.coloc _ (Col.nonlocal _ (integer_pos _ hv.2)))
    (l.yyz _ (Col.nonlocal _ (integer_pos _ hv.2)))
    (l.yyz _ (I.nonlocal (I.model hv) (ic_nonempty _ _)))
  obtain ⟨_,_,hc,hi⟩ := h
  have he : AMEM v ↔ InAlmostEntropicCone _ (realRank (q v)) := by
    rw [real_q,AMEM_iff_numerator]
  unfold atOne capacity
  rw [if_pos (col_spec hv).1,if_pos (idx_spec hv).1,(col_spec hv).2,(idx_spec hv).2,he]
  exact ⟨⟨hc.ceiling,hc.rate_one hn⟩,⟨hi.ceiling,hi.rate_one hn⟩⟩

theorem atOne.below {v : Code} {g : Graph} (h : atOne v g) : capacity g < 1 ↔ ¬ AMEM v := by
  rw [← h.2,lt_iff_le_and_ne]
  exact and_iff_right h.1

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.col_mem, ``Algorithm.idx_mem, ``Algorithm.endpoints, ``Algorithm.atOne.below] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
