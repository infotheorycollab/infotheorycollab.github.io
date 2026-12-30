import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RepeatLoss
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Scaling
variable {V K : ℕ} {N : MultiSourceDAG V K}
namespace Code
variable (C : Code N) {k M t : ℕ}

theorem edge_pack (h : C.b ^ k ≤ 2 ^ t) :
    ∃ e : (Fin k → Fin C.b) ↪ Fin (2^t), (e (fun _ => ⟨0,C.pos⟩)).val = 0 := by
  have hc : Fintype.card (Fin k → Fin C.b) ≤ Fintype.card (Fin (2^t)) := by
    simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨e.trans (Equiv.swap (e (fun _ => ⟨0,C.pos⟩)) 0).toEmbedding,?_⟩
  simp

variable (f : ∀ i, Fin M ↪ (Fin k → C.A i)) (e : (Fin k → Fin C.b) ↪ Fin (2^t))

def pack (x : Fin K → Fin M) (u v : Fin V) :=
  e (fun j => C.send (fun i => f i (x i) j) u v)

theorem pack_dead (he : (e (fun _ => ⟨0,C.pos⟩)).val = 0)
    (x : Fin K → Fin M) (u v : Fin V) (h : ¬ (u.val < v.val ∧ N.adj u v = true)) :
    (C.pack f e x u v).val = 0 := by
  have hh (j : Fin k) : C.send (fun i => f i (x i) j) u v = ⟨0,C.pos⟩ :=
    Fin.ext (C.dead _ u v h)
  simpa only [pack,hh] using he

theorem pack_causal (x y : Fin K → Fin M) (u : Fin V)
    (hi : ∀ w, C.pack f e x w u = C.pack f e y w u)
    (hs : ∀ i, N.src i = u → x i = y i) (v : Fin V) :
    C.pack f e x u v = C.pack f e y u v := by
  apply congrArg e
  funext j
  exact C.causal _ _ u (fun w => congrFun (e.injective (hi w)) j)
    (fun i hi => by rw [hs i hi]) v

variable [NeZero M]
def unpack (v : Fin V) (i : Fin K) (a : Fin V → Fin (2^t)) (x : Fin K → Fin M) :=
  letI : NeZero C.b := ⟨C.pos.ne'⟩
  Function.invFun (f i) (fun j =>
    C.read v i (fun w => Function.invFun e (a w) j) (fun l => f l (x l) j))

theorem unpack_local (v : Fin V) (i : Fin K) (a : Fin V → Fin (2^t))
    (x y : Fin K → Fin M) (hs : ∀ l, N.src l = v → x l = y l) :
    C.unpack f e v i a x = C.unpack f e v i a y := by
  apply congrArg (Function.invFun (f i))
  funext j
  exact C.locality _ _ _ _ _ (fun l hl => by rw [hs l hl])

theorem unpack_correct (x : Fin K → Fin M)
    (h : ∀ j, ¬ C.error (fun i => f i (x i) j))
    (v : Fin V) (i : Fin K) (hd : N.dem v i = true) :
    C.unpack f e v i (fun w => C.pack f e x w v) x = x i := by
  letI : NeZero C.b := ⟨C.pos.ne'⟩
  unfold unpack pack
  simp only [Function.leftInverse_invFun e.injective _]
  refine (congrArg (Function.invFun (f i)) ?_).trans
    (Function.leftInverse_invFun (f i).injective (x i))
  funext j
  exact Classical.byContradiction fun hn => h j ⟨v,i,hd,hn⟩

end Code
end Scaling

open Lean in
run_cmd do
  for n in #[``Scaling.Code.edge_pack, ``Scaling.Code.pack_dead, ``Scaling.Code.pack_causal, ``Scaling.Code.unpack_local, ``Scaling.Code.unpack_correct] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
