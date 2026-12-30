import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetIndexData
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

namespace I
variable {v : RationalEntropyCode} (hv : promise v)

lemma live_side (i : Index v.1.arity) (p : (model hv).demands)
    (j : Fin ((model hv).w i * 1)) :
    live (wire hv ⟨i,some p,j⟩) ↔ i ∈ p.val.2 := by
  simp only [live,wire,Option.map_some,Option.toList_some,List.mem_singleton,
    forall_eq,req,side_key]

lemma live_feed (i : Index v.1.arity) (j : Fin ((model hv).w i * 1)) :
    live (wire hv ⟨i,none,j⟩) := by simp [live,wire]

lemma link_forward {x y : (model hv).Node 1} (h : (model hv).Link 1 x y) :
    link v (node hv x) (node hv y) := by
  have hm := (wire_enum hv).at_mem
  have hd := (req_enum hv).at_mem
  have hb (j : Fin (model hv).bc) : j.val < buses v := by rw [buses_eq hv]; exact j.isLt
  cases h with
  | source i k => exact .inl ⟨_,hm ⟨i,none,k⟩,live_feed hv i k,.inl ⟨rfl,rfl⟩⟩
  | feed i k => exact .inl ⟨_,hm ⟨i,none,k⟩,live_feed hv i k,.inr ⟨rfl,rfl⟩⟩
  | side i p k h => exact .inl ⟨_,hm ⟨i,some p,k⟩,(live_side hv i p k).mpr h,.inl ⟨rfl,rfl⟩⟩
  | deliver i p k h => exact .inl ⟨_,hm ⟨i,some p,k⟩,(live_side hv i p k).mpr h,.inr ⟨rfl,rfl⟩⟩
  | encode j => exact .inr ⟨j,hb j,.inl ⟨rfl,rfl⟩⟩
  | fan j p => exact .inr ⟨j,hb j,.inr ⟨rfl,_,hd p,rfl⟩⟩

lemma link_back {x y : (model hv).Node 1} (h : link v (node hv x) (node hv y)) :
    (model hv).Link 1 x y := by
  have hin := (node_enum hv).inj
  rcases h with ⟨a,ha,hl,h⟩|⟨j,hj,h⟩
  · obtain ⟨⟨i,(_|p),k⟩,rfl⟩ := ((wire_enum hv).mem _).mp ha
    · rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
      · rw [hin (show _ = node hv ((model hv).origin 1 i) from hx),
          hin (show _ = node hv ((model hv).relay 1 ⟨i,none,k⟩) from hy)]
        exact .source i k
      rw [hin (show _ = node hv ((model hv).relay 1 ⟨i,none,k⟩) from hx),
        hin (show _ = node hv ((model hv).hub 1) from hy)]
      exact .feed i k
    have hs := (live_side hv i p k).mp hl
    rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [hin (show _ = node hv ((model hv).origin 1 i) from hx),
        hin (show _ = node hv ((model hv).relay 1 ⟨i,some p,k⟩) from hy)]
      exact .side i p k hs
    rw [hin (show _ = node hv ((model hv).relay 1 ⟨i,some p,k⟩) from hx),
      hin (show _ = node hv ((model hv).sink 1 p) from hy)]
    exact .deliver i p k hs
  rw [buses_eq hv] at hj
  let k : Fin (model hv).bc := ⟨j,hj⟩
  rcases h with ⟨hx,hy⟩|⟨hx,p,hp,hy⟩
  · rw [hin (show _ = node hv ((model hv).hub 1) from hx),
      hin (show _ = node hv ((model hv).bus 1 k) from hy)]
    exact .encode k
  obtain ⟨p,rfl⟩ := ((req_enum hv).mem _).mp hp
  rw [hin (show _ = node hv ((model hv).bus 1 k) from hx),
    hin (show _ = node hv ((model hv).sink 1 p) from hy)]
  exact .fan k p

lemma ask_iff (x : (model hv).Node 1) (i : (model hv).Fragment) :
    (model hv).Request 1 x i ↔ ask v.1.arity (node hv x) (frag hv i) := by
  constructor
  · intro h
    cases h with
    | ask p k => exact ⟨_,(req_enum hv).at_mem p,rfl,rfl⟩
  rintro ⟨d,hd,hx,hi⟩
  obtain ⟨p,rfl⟩ := ((req_enum hv).mem _).mp hd
  have he : x = (model hv).sink 1 p := (node_enum hv).inj hx
  subst x
  rcases i with ⟨a,k⟩
  have ha : a = p.val.1 := (key_enum _).inj hi
  subst a
  exact .ask p k

end I

open Lean in
run_cmd do
  for n in #[``I.live_side, ``I.live_feed, ``I.link_forward, ``I.link_back, ``I.ask_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
