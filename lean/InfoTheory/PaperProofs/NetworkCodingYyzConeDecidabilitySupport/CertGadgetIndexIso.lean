import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetIndexLink
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec CertIso Gadget
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Problems.LinearInformationInequalityDecidability
open Finset
open scoped Classical
variable {X Y A B : Type}

def idx (v : RationalEntropyCode) : Graph :=
  render (levels (I.nodes v) I.phase) (I.fragments v).dedup (fun a => I.origin a.1)
    (I.link v) (I.ask v.1.arity)

namespace I
variable {v : RationalEntropyCode} (hv : promise v)
lemma phase_bound (x : Node) : phase x < 16 := by
  rcases x with _|_|_|_|_ <;> norm_num [phase]

lemma earlier_abstract {x y : (model hv).Node 1} (h : (model hv).Link 1 x y) :
    phase (node hv x) < phase (node hv y) := by
  cases h <;> norm_num [IC.origin,IC.relay,IC.hub,IC.bus,IC.sink,node,phase]

set_option maxHeartbeats 600000 in
def iso : Iso ((model hv).dag 1) (net (idx v)) := by
  have hx := levels_enum (node_enum hv) phase (fun x => phase_bound _)
  apply compile (home:=fun a : Frag => origin a.1) (r:=link v) (req:=ask v.1.arity)
    ((model hv).dag 1) ((model hv).number 1) (model hv).frag hx (frag_enum hv).dedup
    (List.nodup_dedup _) (List.nodup_dedup _)
  · exact List.length_pos_of_mem (hx.at_mem ((model hv).hub 1))
  · intro x z
    rw [IC.adj]
    exact ⟨fun e => link_forward hv e.2,fun h =>
      ⟨Fin.lt_def.mp ((model hv).forward 1 (link_back hv h)),link_back hv h⟩⟩
  · intro x z h
    exact earlier (hx.at_mem x) (hx.at_mem z) (earlier_abstract hv (link_back hv h))
  · intro y
    rw [IC.src,Equiv.symm_apply_apply]
    rfl
  intro x y
  rw [IC.dem,ask_iff hv]

lemma nonlocal {n : ℕ} (J : IC n) (hd : J.demands.Nonempty) : Nonlocal (J.dag 1) := by
  obtain ⟨p,hp⟩ := hd
  let r : J.demands := ⟨p,hp⟩
  let a : J.Fragment := ⟨p.1,⟨0,J.pos p.1⟩⟩
  refine ⟨J.number 1 (J.sink 1 r),J.frag a,(J.dem 1 _ _).mpr (.ask r _),?_⟩
  rw [J.src]
  exact fun e => by cases (J.number 1).injective e
end I

theorem idx_spec {v : RationalEntropyCode} (hv : promise v) :
    Nonlocal (net (idx v)) ∧ dagAsympCapacity (net (idx v)) =
      dagAsympCapacity ((I.model hv).dag 1) :=
  ⟨(I.iso hv).nonlocal_iff.mp (I.nonlocal _ (ic_nonempty _ _)),(I.iso hv).capacity.symm⟩

open Lean in
run_cmd do
  for n in #[``idx, ``I.phase_bound, ``I.earlier_abstract, ``I.iso, ``I.nonlocal, ``idx_spec] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
