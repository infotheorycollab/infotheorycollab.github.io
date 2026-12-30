import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.CodeConverse

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Problems.TwoObserverDmcCapacity

structure FaceCode (G : Type) (n : ℕ) where
  M : ℕ
  K : ℕ
  L : ℕ
  [hm : NeZero M]
  [hk : NeZero K]
  [hl : NeZero L]
  enc : Fin M → Word G n
  fst : Word G n → Fin K
  snd : Word (G × G) n → Fin L
  dec : Fin K × Fin L → Fin M

attribute [instance] FaceCode.hm FaceCode.hk FaceCode.hl

namespace FaceCode
variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (C : FaceCode G n)
abbrev Ω := Sample (Fin C.M) (Word G n)
def x : C.Ω → Word G n := C.enc ∘ input
def b : C.Ω → Word G n := C.x + noise
def d := pair pad C.b
def u : C.Ω → Fin C.K := C.fst ∘ (pad + noise)
def v : C.Ω → Fin C.L := unzipObs C.snd ∘ C.d
def law (ν : ProbDist G) := sampleLaw (ProbDist.uniform : ProbDist (Fin C.M)) (iidDist ν n)
def error (ν : ProbDist G) :=
  twoObserverAvgError (km ν) n C.M C.K C.L C.enc C.fst C.snd C.dec

variable (ν : ProbDist G)
theorem state : State (C.law ν) C.x noise C.b C.u C.v C.d := by
  let P := (ProbDist.uniform : ProbDist (Fin C.M))
  let N := iidDist ν n
  let T := (ProbDist.uniform : ProbDist (Word G n))
  apply additive_state (C.law ν) C.x id noise pad
  · refine le_antisymm ?_ (info_nonnegative _ _ _)
    rw [info_flip]
    have h := info_le (C.law ν) noise C.x input (fun _ _ e => congrArg C.enc e)
    rw [info_flip _ noise input] at h
    refine h.trans ((info_le (C.law ν) input noise (pair noise pad)
      (fun _ _ e => congrArg Prod.fst e)).trans_eq (Frontier.sample_independent P N))
  · refine le_antisymm ?_ (info_nonnegative _ _ _)
    have h := info_le (C.law ν) pad (pair C.x noise) (@Prod.fst (Fin C.M × Word G n)
      (Word G n)) (by
        intro i j e
        change (C.x i,noise i) = (C.x j,noise j)
        exact Prod.ext (congrArg (C.enc ∘ Prod.fst) e) (congrArg (@Prod.snd (Fin C.M) (Word G n)) e))
    refine h.trans_eq ?_
    rw [info_flip]
    change H ((P.prod N).prod T) Prod.fst + H ((P.prod N).prod T) Prod.snd -
      H ((P.prod N).prod T) id = 0
    rw [H,H,H,Known.Operational.map_fst_eq_fst,Known.Operational.map_snd_eq_snd,
      shannonEntropy_prod_fst,shannonEntropy_prod_snd]
    rw [show shannonEntropy (((P.prod N).prod T).map id) = shannonEntropy ((P.prod N).prod T)
      from shannonEntropy_map_equiv (Equiv.refl _) _,shannonEntropy_prod (P.prod N) T,sub_self]
  · change H ((P.prod N).prod T) Prod.snd = _
    rw [H,Known.Operational.map_snd_eq_snd,shannonEntropy_prod_snd]
    exact shannonEntropy_uniform
  · exact fun _ _ e => congrArg C.fst e
  exact fun _ _ e => congrArg (unzipObs C.snd) e

theorem delivered :
    log2 C.M - 1 - C.error ν * log2 C.M ≤ info (C.law ν) C.x (pair C.u C.v) := by
  have h := fano (C.law ν) input (received C.enc C.fst C.snd) C.dec
  unfold law at h
  rw [message_entropy,Fintype.card_fin,← error_identity] at h
  apply h.trans
  apply Frontier.independent_encoder _ input C.x (pair noise pad) _
  · exact fun _ _ e => congrArg C.enc e
  · exact Frontier.sample_independent _ _
  intro i j e
  have hx : C.x i = C.x j := congrArg Prod.fst e
  have hz : noise i = noise j := congrArg (Prod.fst ∘ Prod.snd) e
  have ht : pad i = pad j := congrArg (Prod.snd ∘ Prod.snd) e
  change (C.u i,C.v i) = (C.u j,C.v j)
  simp only [u,v,d,b,Function.comp_apply,pair,Pi.add_apply,hx,hz,ht]

theorem source_bound : H (C.law ν) C.x ≤ log2 C.M := by
  have h : H (C.law ν) input = log2 C.M := by
    unfold law
    rw [message_entropy,Fintype.card_fin]
  rw [← h]
  exact H_le _ (fun _ _ e => congrArg C.enc e)
end FaceCode

open Lean in
run_cmd do
  for n in #[``FaceCode.state, ``FaceCode.delivered, ``FaceCode.source_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
