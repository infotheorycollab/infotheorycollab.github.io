import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Model
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

structure Schedule (N : MultiSourceDAG V K) (b : ℕ) where
  station : Fin V → Prop
  hosts : ∀ i, station (N.src i)
  load : Fin V → Fin V → Finset (Fin K)
  valid : ∀ u v i, i ∈ load u v → station u ∧ station v ∧ active N u v ∧ N.src i ≤ u
  covers : ∀ v, station v → ∀ i, N.src i < v → ∃ u, i ∈ load u v
  bound : ∀ u v, (load u v).card ≤ b

structure OrderedWord (N : MultiSourceDAG V K) (w : Msg K n → Msg K M) : Prop where
  causalPrefix : ∀ x y i, (∀ j, N.src j ≤ N.src i → x j = y j) → w x i = w y i
  recover : ∀ x y i, w x i = w y i → x i = y i

theorem before_edge {cap : Edge V} (e : Encoder N M cap) (x y : Msg K M)
    (u : Fin V) (h : ∀ i, N.src i ≤ u → x i = y i) :
    ∀ v, e.send x u v = e.send y u v := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    refine e.causal x y u ⟨fun z => ?_,fun i hi => h i hi.le⟩
    by_cases hz : active N z u
    · exact ih z hz.1 (fun i hi => h i (hi.trans hz.1.le)) u
    rw [e.off x _ _ hz,e.off y _ _ hz]

theorem OrderedWord.old_edge {cap : Edge V} (e : Encoder N M cap)
    {w : Msg K n → Msg K M} (hw : OrderedWord N w)
    (x y : Msg K n) (u v : Fin V) (hz : active N u v)
    (h : ∀ i, N.src i < v → x i = y i) :
    e.send (w x) u v = e.send (w y) u v :=
  before_edge e _ _ u (fun i hi => hw.causalPrefix x y i
    (fun j hj => h j (lt_of_le_of_lt (hj.trans hi) hz.1))) v

open Lean in
run_cmd do
  for n in #[``Schedule.valid, ``Schedule.covers, ``Schedule.bound, ``OrderedWord.causalPrefix, ``OrderedWord.recover, ``before_edge, ``OrderedWord.old_edge] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
