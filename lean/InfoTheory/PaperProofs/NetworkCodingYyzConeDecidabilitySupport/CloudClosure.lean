import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CloudAcceptance
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec Metric StrictLinearIipUndecidability
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α]

open System

lemma cover_correct {u v : Stream} (h : ClosureIdentity) (x : Request)
    (hd : Cert.Nonlocal (net x.1)) (hu : InnerData u x) (hv : OuterData v x)
    {m : ℕ} (hm : accepts u v (x,m)) :
    (family u x m).Nonempty ∧ hausdorffDist (target x) (family u x m) ≤ mesh x.2.2.2 := by
  obtain ⟨hl,hc⟩ := (accepts_iff u v x m hd).mp hm
  have ht := target_eq h x hd
  have hn := nonempty_target x
  have hs := hu.sound m
  rw [ht] at hs hn ⊢
  exact (D x.1).fits_sound (A:=ambient x) (Radial.compact _ _)
    (hn.mono Set.inter_subset_left) (finite_family v x m) (hv.nonempty m) (hv.error m)
    hl hs hn hc

set_option maxHeartbeats 1300000 in
theorem hcl_of_inner (h : ClosureIdentity) (hi : Inner) (ho : Radial.HCG) : HCL := by
  obtain ⟨u,hu,hs⟩ := inner_data hi
  obtain ⟨v,hv,ht⟩ := outer_data ho
  have he (x : Request) : ∃ m, accepts u v (x,m) := by
    by_cases hd : Cert.Nonlocal (net x.1)
    · exact terminates h x hd (hs x hd) (ht x hd)
    exact ⟨0,.inl hd⟩
  have hf : Computable (fun x => Nat.find (he x)) := by
    apply Computable.find _ he
    exact (prim_good.computablePred.decide.comp (Computable.id.pair (hv.pair hu))).computablePred
  refine ⟨_,hu.comp (Computable.id.pair hf),fun g hd p q k => ?_⟩
  let x : Request := (g,p,q,k)
  exact cover_correct h x hd (hs x hd) (ht x hd) (Nat.find_spec (he x))

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.cover_correct, ``Screening.hcl_of_inner] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
