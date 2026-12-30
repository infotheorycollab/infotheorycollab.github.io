import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertSimultaneous
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

lemma packing (s t : ℕ) :
    ∃ (e : (Fin (s/t) → Fin (2^t)) ↪ Fin (2^s)), (e (fun _ => 0)).val = 0 := by
  have hc : Fintype.card (Fin (s/t) → Fin (2^t)) ≤ Fintype.card (Fin (2^s)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,← pow_mul,
      Nat.mul_comm t]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self s t)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨e.trans (Equiv.swap (e (fun _ => 0)) 0).toEmbedding,?_⟩
  simp

variable {net : MultiSourceDAG V K} {F : Edge V K t M}
variable {s : ℕ} (C : Fin K → Book (Fin M) B (s/t))
    (e : (Fin (s/t) → Fin (2^t)) ↪ Fin (2^s))

def repeatEdge (F : Edge V K t M) : Edge V K s B :=
  fun m u v => e (fun j => F (stream C m j) u v)

lemma repeat_valid (h : valid net F) (he : (e (fun _ => 0)).val = 0) :
    valid net (repeatEdge C e F) := by
  constructor
  · intro m u v huv
    have hz : (fun j => F (stream C m j) u v) = (fun _ => 0) :=
      funext fun j => Fin.ext (h.1 _ u v huv)
    unfold repeatEdge
    rw [hz,he]
  intro m m' u hm hl v
  apply e.injective.eq_iff.mpr
  funext j
  exact h.2 _ _ u (fun w => congrFun (e.injective (hm w)) j)
    (fun i hi => by simp [stream,hl i hi]) v

def read (net : MultiSourceDAG V K) (v : Fin V) (inc : Fin V → Fin (2^s))
    (m : Msg K B) (j : Fin (s/t)) : View V K t M :=
  (fun w => Function.invFun e (inc w) j,restrictMsg net v (stream C m j))

lemma read_eq (v : Fin V) (m : Msg K B) :
    read C e net v (fun w => repeatEdge C e F m w v) m =
      (fun j => view net F v (stream C m j)) := by
  funext j
  simp [read,view,repeatEdge,Function.leftInverse_invFun e.injective _]

lemma read_local (v : Fin V) (inc : Fin V → Fin (2^s)) (m m' : Msg K B)
    (h : ∀ i, net.src i = v → m i = m' i) :
    read C e net v inc m = read C e net v inc m' := by
  funext j
  refine Prod.ext rfl ?_
  funext i
  by_cases hi : net.src i = v
  · simp [read,restrictMsg,hi,stream,h i hi]
  simp [read,restrictMsg,hi]

def decode [NeZero B] (net : MultiSourceDAG V K)
    (d : Demand net → (Fin (s/t) → View V K t M) → Fin B)
    (v : Fin V) (i : Fin K) (inc : Fin V → Fin (2^s)) (m : Msg K B) : Fin B :=
  if h : net.dem v i = true then d ⟨(v,i),h⟩ (read C e net v inc m) else 0

lemma decoder_local [NeZero B] (d : Demand net → (Fin (s/t) → View V K t M) → Fin B)
    (v : Fin V) (i : Fin K) (inc : Fin V → Fin (2^s)) (m m' : Msg K B)
    (h : ∀ j, net.src j = v → m j = m' j) :
    decode C e net d v i inc m = decode C e net d v i inc m' := by
  unfold decode
  rw [read_local C e v inc m m' h]

open Lean in
run_cmd do
  for n in #[``packing, ``repeatEdge, ``repeat_valid, ``read, ``read_eq, ``read_local, ``decode, ``decoder_local] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
