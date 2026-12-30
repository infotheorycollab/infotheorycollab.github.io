import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Schedule
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

namespace Schedule
variable (P : Schedule N b)

def pack (h : n^b ≤ 2^t) (u v : Fin V) :
    (↥(P.load u v) → Fin n) ↪ Fin (2^t) :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin]
    by_cases hn : n = 0
    · subst n
      rcases Nat.eq_zero_or_pos (P.load u v).card with he|he
      · rw [he,pow_zero]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [zero_pow he.ne']; exact Nat.zero_le _
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (P.bound u v)).trans h)).some

def payload (h : n^b ≤ 2^t) (x : Msg K n) (u v : Fin V) :=
  (P.pack h u v fun i => x i.val).val

def rewriteEdges (h : n^b ≤ 2^t) (e : Encoder N M (units V t)) (w : Msg K n → Msg K M)
    (x : Msg K n) (u v : Fin V) :=
  if (P.load u v).Nonempty then P.payload h x u v else e.send (w x) u v

variable {P} {h : n^b ≤ 2^t} {e : Encoder N M (units V t)} {w : Msg K n → Msg K M}
    {x y : Msg K n} {v : Fin V}

theorem learns (hv : view N (P.rewriteEdges h e w) v x y) (hs : P.station v) :
    ∀ i, N.src i ≤ v → x i = y i := by
  intro i hi
  rcases hi.eq_or_lt with he|hl
  · exact hv.2 i he
  obtain ⟨u,hu⟩ := P.covers v hs i hl
  have hh := hv.1 u
  have hc : (P.load u v).Nonempty := ⟨i,hu⟩
  simp only [rewriteEdges,if_pos hc,payload] at hh
  exact congrFun ((P.pack h u v).injective (Fin.ext hh)) ⟨i,hu⟩

end Schedule

open Lean in
run_cmd do
  for n in #[``Schedule.pack, ``Schedule.payload, ``Schedule.rewriteEdges, ``Schedule.learns] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
