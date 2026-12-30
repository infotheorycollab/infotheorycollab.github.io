import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRepeat
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

variable {net : MultiSourceDAG V K}

def Nonlocal (net : MultiSourceDAG V K) :=
  ∃ v i, net.dem v i = true ∧ net.src i ≠ v

lemma demands (h : Nonlocal net) : Nonempty (Demand net) := by
  obtain ⟨v,i,hv,_⟩ := h
  exact ⟨⟨(v,i),hv⟩⟩

lemma unpack_error {s : ℕ} [NeZero B] (C : Fin K → Book (Fin M) B (s/t))
    (e : (Fin (s/t) → Fin (2^t)) ↪ Fin (2^s)) (F : Edge V K t M)
    (d : Demand net → (Fin (s/t) → View V K t M) → Fin B) (m : Msg K B) :
    (∃ v i, net.dem v i = true ∧
      decode C e net d v i (fun w => repeatEdge C e F m w v) m ≠ m i) ↔
    ∃ z : Demand net, d z (fun j => view net F z.val.1 (stream C m j)) ≠ m z.val.2 := by
  constructor
  · rintro ⟨v,i,hv,he⟩
    refine ⟨⟨(v,i),hv⟩,?_⟩
    simpa [decode,hv,read_eq] using he
  rintro ⟨⟨⟨v,i⟩,hv⟩,he⟩
  refine ⟨v,i,hv,?_⟩
  simpa [decode,hv,read_eq] using he

theorem achievable (h : Nonlocal net) {r : ℝ} (hr : 0 ≤ r) (ha : Hit net r) :
    IsAsympAchievable net r := by
  obtain ⟨t,M,ht,hm,ha⟩ := ha
  letI : NeZero M := ⟨hm.ne'⟩
  haveI := demands h
  obtain ⟨F,hF,hI⟩ := ha
  refine ⟨hr,fun ε hε => ?_⟩
  let a := fun z : Demand net => z.val.2
  let f := fun z : Demand net => view net F z.val.1
  obtain ⟨N,hN⟩ := eventually_atTop.1 (simultaneous a f hr ht hI hε)
  refine ⟨N+1,by omega,fun s hs => ?_⟩
  obtain ⟨C,d,hd⟩ := hN s (by omega)
  obtain ⟨e,he⟩ := packing s t
  have hV := repeat_valid C e hF he
  refine ⟨repeatEdge C e F,decode (B := size s r) C e net d,hV.1,hV.2,decoder_local C e d,?_⟩
  let bad := fun m : Msg K (size s r) => ∃ v i, net.dem v i = true ∧
    decode C e net d v i (fun w => repeatEdge C e F m w v) m ≠ m i
  have hbad : avg (fun m => if bad m then 1 else 0) ≤ ε := by
    simpa only [a,f,bad,unpack_error] using hd
  rw [error_count] at hbad
  simp only [Msg,Fintype.card_fun,Fintype.card_fin] at hbad
  exact hbad

open Lean in
run_cmd do
  for n in #[``Nonlocal, ``demands, ``unpack_error, ``achievable] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
