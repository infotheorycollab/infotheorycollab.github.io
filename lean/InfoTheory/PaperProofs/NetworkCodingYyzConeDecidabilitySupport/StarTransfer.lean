import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.StarProjection
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.StarAddress
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ConeNets
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Dag CertRec Screening Finset StrictLinearIipUndecidability
namespace Star
variable (n : ℕ)


open InfoTheory.Problems.LinearInformationInequalityDecidability
theorem extract_point (a : ℕ) (p : Point) :
    codePoint a (extract a p) = project (a+1) (point (width (graph (a+1))) p) := by
  funext S
  obtain ⟨m,rfl⟩ := (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective
    (a+1)).2 S
  rw [Radial.mask a _ m,project,← selected]
  simp only [extract,IneqCode.atMask_table _ m.isLt,point,pick]

def query (x : Radial.Request) : Screening.Request :=
  (graph (x.1+1),x.2.1,x.2.2.1,x.2.2.2+1)

lemma prim_query : Primrec query :=
  (prim_graph.comp (Primrec.succ.comp Primrec.fst)).pair
    ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
    (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

def run (out : Screening.Request → List Point) (x : Radial.Request) :=
  (out (query x)).map (extract x.1)

lemma computable_run {out : Screening.Request → List Point} (ho : Computable out) :
    Computable (run out) := by
  have h : Primrec (fun z : ℕ × List Point => z.2.map (extract z.1)) :=
    Primrec.list_map Primrec.snd
      (prim_extract.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (h.to_comp.comp (Computable.fst.pair (ho.comp prim_query.to_comp))).of_eq (fun _ => rfl)

theorem direct (h : HCL) : Radial.HCG := by
  obtain ⟨out,ho,hs⟩ := h
  refine ⟨run out,computable_run ho,fun a p q k => ?_⟩
  obtain ⟨hn,he⟩ := hs _ (demanded (a+1) (Nat.succ_pos _)) p q (k+1)
  let x : Radial.Request := (a,p,q,k)
  have hF : (cloud out (query x)).Finite := (out (query x)).finite_toSet.image _
  have eq : codePoint a '' {v | v ∈ run out x} = project (a+1) '' cloud out (query x) := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact ⟨_,⟨v,hv,rfl⟩,(extract_point a v).symm⟩
    rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨extract a v,List.mem_map.mpr ⟨v,hv,rfl⟩,extract_point a v⟩
  dsimp only
  rw [eq]
  exact ⟨hn.image _,transfer _ (by positivity) (by positivity) hF hn
    (he.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by simp)))⟩

end Star

open Lean in
run_cmd do
  for n in #[``Star.extract_point, ``Star.prim_query, ``Star.computable_run, ``Star.direct] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
