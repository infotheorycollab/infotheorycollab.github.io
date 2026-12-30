import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetColData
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

def col (v : RationalEntropyCode) : Graph :=
  render (levels (C.nodes v) C.phase) (C.fragments v).dedup (fun _ => C.home)
    (C.link v) (C.ask v.1.arity)

namespace C
variable {v : RationalEntropyCode}

lemma depth_eq {n : ℕ} (l : Label n) : depth (label l) = Col.depth l := by
  rcases l with A|(_|_|_|_|_) <;> rfl

lemma stage_eq {n : ℕ} (p : Col.Port n) : stage (port p) = Col.stage p := by
  rcases p with (_|_|_|_|_)|(_|_|_|_) <;> rfl

lemma phase_eq (x : Col.Node (w v)) : phase (node x) = Col.phase (w v) x := by
  rcases x with a | l | p | ⟨l,(_|p),k⟩
  · rfl
  · exact congrArg (fun d => 4*d + 2) (depth_eq l)
  · exact congrArg (fun d => 4*d) (stage_eq p)
  · exact congrArg (fun d => 4*d + 1) (depth_eq l)
  exact congrArg (fun d => 4*d + 3) (depth_eq l)

lemma depth_bound (z : Tag) : depth z ≤ 2 := by unfold depth; split_ifs <;> decide
lemma phase_bound (x : Node) : phase x < 16 := by
  rcases x with u|z|p|a
  · exact Nat.zero_lt_succ _
  · change 4 * depth z + 2 < 16
    have := depth_bound z; omega
  · change 4 * stage p < 16
    have := depth_bound p; unfold stage; split <;> omega
  change 4 * depth a.1 + (if a.2.1.isSome then 3 else 1) < 16
  have := depth_bound a.1; split <;> omega

lemma endpoints (a : Col.Wire (w v)) :
    start (wire a) = node (Col.start (w v) a) ∧
    finish (wire a) = node (Col.finish (w v) a) := by
  rcases a with ⟨(A|(_|_|_|_|_)),(_|p),k⟩ <;> exact ⟨rfl,rfl⟩

lemma live_iff (a : Col.Wire (w v)) : live v.1.arity (wire a) ↔ Col.live (w v) a := by
  rcases a with ⟨l,(_|(_|_)),k⟩
  · simp [live,wire,Col.live]
  · simp [live,wire,Col.live,Col.need,port,needs_input]
  simp [live,wire,Col.live,Col.need,port,needs_side]

lemma link_iff (hv : promise v) (x y : Col.Node (w v)) :
    Col.Link (w v) x y ↔ link v (node x) (node y) := by
  constructor
  · intro h
    cases h with
    | send a ha => exact ⟨_,(wire_enum hv).at_mem a,(live_iff a).mpr ha,.inl ⟨(endpoints a).1.symm,rfl⟩⟩
    | recv a ha => exact ⟨_,(wire_enum hv).at_mem a,(live_iff a).mpr ha,.inr ⟨rfl,(endpoints a).2.symm⟩⟩
  rintro ⟨a,ha,hl,h⟩
  obtain ⟨a,rfl⟩ := ((wire_enum hv).mem _).mp ha
  rw [(endpoints a).1,(endpoints a).2] at h
  have he : relay (wire a) = node (Col.relay (w v) a) := rfl
  simp only [he,(node_enum hv).inj.eq_iff] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .send a ((live_iff a).mp hl)
  exact .recv a ((live_iff a).mp hl)

lemma ask_iff (hv : promise v) (x : Col.Node (w v)) (i : Col.Fragment (w v)) :
    Col.Ask (w v) x i ↔ ask v.1.arity (node x) (frag i) := by
  constructor
  · intro h
    cases h with
    | source => exact .inl rfl
    | sink p k => exact .inr ⟨_,(enum_sinks _).at_mem p,rfl,target_eq p⟩
  rcases i with ⟨A,k⟩
  rintro (e|⟨t,ht,e,h⟩)
  · have hx : x = Col.store (w v) (src A) := (node_enum hv).inj e
    subst x; exact .source A k
  obtain ⟨p,rfl⟩ := ((enum_sinks _).mem _).mp ht
  have hx : x = Col.gate (w v) (.inr p) := (node_enum hv).inj e
  have ha : target p = A := part_inj ((target_eq p).symm.trans h)
  subst x A
  exact .sink p k

set_option maxHeartbeats 500000 in
def iso (hv : promise v) : Iso (Col.dag (w v)) (net (col v)) := by
  have hx := levels_enum (node_enum hv) phase (fun x => phase_bound _)
  apply compile (home:=fun _ => home) (r:=link v) (req:=ask v.1.arity)
    (Col.dag (w v)) (Col.number (w v)) (Col.frag (w v)) hx (frag_enum hv).dedup
    (List.nodup_dedup _) (List.nodup_dedup _)
  · exact List.length_pos_of_mem (hx.at_mem (Col.home _))
  · intro x z
    rw [Col.adj,← link_iff hv]
    exact ⟨And.right,fun h => ⟨Fin.lt_def.mp (Col.forward (w v) h),h⟩⟩
  · intro x z h
    apply earlier (hx.at_mem x) (hx.at_mem z)
    rw [phase_eq,phase_eq]
    cases (link_iff hv x z).mpr h with
    | send a ha => exact (Col.steps _ a ha).1
    | recv a ha => exact (Col.steps _ a ha).2
  · intro y
    change home = node ((Col.number (w v)).symm (Col.number (w v) (Col.home (w v))))
    rw [Equiv.symm_apply_apply]
    rfl
  intro x y
  rw [Col.dem,ask_iff hv]
end C

open Lean in
run_cmd do
  for n in #[``col, ``C.depth_eq, ``C.stage_eq, ``C.phase_eq, ``C.depth_bound, ``C.phase_bound, ``C.endpoints, ``C.live_iff, ``C.link_iff, ``C.ask_iff, ``C.iso] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
