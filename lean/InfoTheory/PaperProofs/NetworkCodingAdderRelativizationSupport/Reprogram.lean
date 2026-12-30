import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Payload
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

namespace Schedule
variable {P : Schedule N b} {h : n^b ≤ 2^t} {e : Encoder N M (units V t)}
    {w : Msg K n → Msg K M} {x y : Msg K n} {v : Fin V}

theorem old_view (hw : OrderedWord N w) (hv : view N (P.rewriteEdges h e w) v x y) :
    view N e.send v (w x) (w y) := by
  constructor
  · intro u
    by_cases hc : (P.load u v).Nonempty
    · obtain ⟨i,hi⟩ := hc
      obtain ⟨_,hs,ha,_⟩ := P.valid u v i hi
      exact hw.old_edge e x y u v ha fun j hj => learns hv hs j hj.le
    simpa only [rewriteEdges,if_neg hc] using hv.1 u
  intro i hi
  apply hw.causalPrefix
  exact fun j hj => learns hv (hi ▸ P.hosts i) j (hj.trans hi.le)

def reprogram (P : Schedule N b) (h : n^b ≤ 2^t) (e : Encoder N M (units V t))
    (hw : OrderedWord N w) : Encoder N n (units V t) where
  send := P.rewriteEdges h e w
  off x u v hu := by
    have hc : ¬(P.load u v).Nonempty := fun ⟨i,hi⟩ => hu (P.valid u v i hi).2.2.1
    rw [rewriteEdges,if_neg hc,e.off _ _ _ hu]
  fits x u v := by
    rw [rewriteEdges]
    split
    · exact (P.pack h u v fun i => x i.val).isLt
    exact e.fits _ _ _
  causal x y u hv v := by
    by_cases hc : (P.load u v).Nonempty
    · simp only [rewriteEdges,if_pos hc,payload]
      have hh : (fun i : ↥(P.load u v) => x i.val) = (fun i => y i.val) := by
        funext i
        have hi := P.valid u v i.val i.property
        exact learns hv hi.1 i.val hi.2.2.2
      rw [hh]
    simp only [rewriteEdges,if_neg hc]
    exact e.causal _ _ _ (old_view hw hv) v

theorem exact_code (P : Schedule N b) (h : n^b ≤ 2^t) (hw : OrderedWord N w)
    {G : Finset (Msg K M)} (hd : Decodes e G) (hg : ∀ x, w x ∈ G) :
    Decodes (P.reprogram h e hw) univ :=
  fun v i hi x _ y _ hv => hw.recover _ _ i
    (hd v i hi _ (hg x) _ (hg y) (old_view hw hv))

end Schedule

open Lean in
run_cmd do
  for n in #[``Schedule.old_view, ``Schedule.reprogram, ``Schedule.exact_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
